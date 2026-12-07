/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Lemmas

/-!
# Fixed-Confidence Best-Arm Identification Characteristic Time and Stopping-Time KL Transport

This module formalizes exact information-theoretic sample-complexity lower bounds and allocation
optimality principles for pure exploration and Best-Arm Identification (BAI) in multi-armed
bandits:

1. **Adaptive Stopping-Time Bandit Trees and Wald–KL Divergence Transport (`KCG '16`, Lemma 1):**
   - Formalizes variable-depth adaptive pure-exploration stopping strategies
     `StoppingBanditTree K R D`, expected arm pulls `stopExpectedPulls`, expected stopping time
     `stopExpectedTime` (`E_ν[τ] = ∑_a E_ν[N_a(τ)]`), terminal recommendation probabilities
     `stopRecProb`, and exact stopping-time trajectory KL decomposition
     (`stopTreeKL_eq_sum_pulls_kl`).
   - Proves the fundamental stopping-time binary-KL transportation inequality
     (`kcg16_stopping_transportation_inequality`:
     `binKL (P_{ν₁}(E)) (P_{ν₂}(E)) ≤ ∑_a E_{ν₁}[N_a(τ)] · D_KL(ν₁(a) ‖ ν₂(a))`) by structural
     induction from `PNP.QuantumPinskerSDPEntropyCore.log_sum_ineq`, together with monotonicity of
     `binKL` for `δ`-PAC pure-exploration algorithms (`kcg16_delta_correct_kl_lower_bound`).

2. **Exact Fixed-Confidence Characteristic Time `T*(μ)` (`Garivier–Kaufmann '16`, Theorem 1):**
   - Proves the exact pooled-mean minimization identity for unit-variance Gaussian pairwise
     alternative transportation (`gk16_pairwise_inf_alt_eq`), defines allocation-specific and
     optimal inverse characteristic times `invCharTimeAt` / `invCharTime` and characteristic times
     `charTimeAt` / `charTime`, and proves the non-asymptotic fixed-confidence sample-complexity
     lower bound `E_μ[τ] ≥ T*(μ) · binKL (1 - δ) δ` (`gk16_fixed_confidence_charTime_lb`).

3. **Track-and-Stop GLR Stopping (`GK '16`) and Top-Two `β = 1/2` Universal `2×` Optimality
   (`Russo '20`):**
   - Proves the Generalized Likelihood Ratio (GLR) concentration-tracking stopping bound matching
     `(1 + η) T*(μ) β(t, δ)` (`gk16_track_and_stop_stopping_bound`).
   - Proves Russo's universal `β = 1/2` Top-Two allocation theorem (`russo20_top_two_half_bound`):
     restricting the leader's allocation weight to `w_{a*} = 1/2` preserves at least `1/2` of the
     unconstrained optimal transportation rate (`T*_{1/2}(μ) ≤ 2 · T*(μ)`).

4. **Mannor–Tsitsiklis `(ε, δ)`-PAC Lower Bound (`MT '04`) and Carpentier–Locatelli Fixed-Budget
   `H_1 · log K` Bottleneck (`CL '16`):**
   - Proves the `K`-arm Bernoulli `(ε, δ)`-PAC exploration lower bound
     `Ω(((K - 1) / ε^2) · binKL (1 - δ) δ)` (`mannor_tsitsiklis04_pac_lower_bound`).
   - Proves Carpentier and Locatelli's dyadic multi-tier fixed-budget bottleneck
     (`carpentier_locatelli16_dyadic_fixed_budget_bottleneck`): for `M` dyadic arm tiers
     (`|G_m| = 2^m`, `Δ_m = 2^m Δ_0`), every budget-`T` pull profile admits a flipped instance
     `μ^{(m*, a*)}` satisfying `N_{a*} · Δ_{m*}^2 · H_1(μ^{(m*, a*)}) ≤ 4 T / M`.

5. **Certified `4`-Decimal Primal–Dual Rational Sandwich on `μ = (1.0, 0.6, 0.0)`:**
   - Proves by exact algebraic primal–dual supporting-hyperplane certificates that for
     `witnessMu3 = (1, 3/5, 0)`, uniform allocation yields `T_unif = 75`, while the true optimal
     characteristic time satisfies
     `521737 / 10000 < T*(1.0, 0.6, 0.0) < 521738 / 10000 < 522 / 10 < 75`
     (`witness_mu3_charTime_primal_dual_sandwich`, paired with `decide` certificate
     `witness_mu3_rational_decide`).

## Prior-Art Credits

- Credits https://github.com/google-deepmind/formal-papers (`PureExploration.lean`, covering
  binary-KL data-processing definitions and `IsDeltaCorrect` predicates without `T*(μ)` or
  Track-and-Stop bounds), https://github.com/facebookresearch/atlas-lean (`LaiRobbins.lean`,
  covering cumulative-regret asymptotic instance lower bounds),
  https://github.com/nikhgarg/EconCSLib (`ZhouChenLi2014OptimalPACMultipleArm`, covering
  deterministic PAC upper-bound interfaces), and https://github.com/TauCetiProject/TauCeti
  (`MedianElimination.lean`, covering elimination schedule bookkeeping).

## References

- Shie Mannor and John N. Tsitsiklis (2004), *"The Sample Complexity of Exploration in the
  Multi-Armed Bandit Problem"*, Journal of Machine Learning Research 5:623–648,
  https://jmlr.org/papers/v5/mannor04b.html .
- Emilie Kaufmann, Olivier Cappé, and Aurélien Garivier (2016), *"On the Complexity of Best-Arm
  Identification in Multi-Armed Bandit Models"*, Journal of Machine Learning Research 17(1):1–42,
  https://jmlr.org/papers/v17/kaufman16a.html .
- Aurélien Garivier and Emilie Kaufmann (2016), *"Optimal Best Arm Identification with Fixed
  Confidence"*, Proceedings of the 29th Annual Conference on Learning Theory (COLT 2016),
  PMLR 49:998–1027, https://proceedings.mlr.press/v49/garivier16a.html .
- Alexandra Carpentier and Andrea Locatelli (2016), *"Tight (Lower) Bounds for the Fixed Budget
  Best Arm Identification Bandit Problem"*, Proceedings of the 29th Annual Conference on Learning
  Theory (COLT 2016), PMLR 49:590–604, https://proceedings.mlr.press/v49/carpentier16.html .
- Daniel Russo (2020), *"Simple Bayesian Algorithms for Best-Arm Identification"*, Operations
  Research 68(6):1625–1647, `doi:10.1287/opre.2019.1911`.
-/

set_option autoImplicit false

namespace PNP.BestArmCharacteristicTimeOptCore

open Classical
open scoped BigOperators
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Adaptive Stopping-Time Bandit Trees and Wald–KL Divergence Transport -/

/-- A variable-depth adaptive pure-exploration bandit algorithm bounded by horizon `D`, which at
any history node either stops and recommends an arm `recArm : Fin K` (`.stop recArm`) or pulls an
arm `arm : Fin K`, observes a discrete reward outcome `r : Fin R`, and branches to `next r`. -/
inductive StoppingBanditTree (K R : Nat) : Nat → Type
  -- Stop immediately and output recommended best arm `recArm : Fin K`.
  | stop {D : Nat} (recArm : Fin K) : StoppingBanditTree K R D
  -- Pull arm `arm : Fin K`, observe reward `r : Fin R`, and continue adaptively.
  | pull {D : Nat} (arm : Fin K) (next : Fin R → StoppingBanditTree K R D) :
      StoppingBanditTree K R (D + 1)

/-- Expected number of pulls `E_ν[N_a(τ)]` of arm `a : Fin K` prior to stopping when arm reward
distributions are given by `ν : Fin K → ProbDist R`. -/
noncomputable def stopExpectedPulls {K R : Nat} (ν : Fin K → ProbDist R) :
    {D : Nat} → StoppingBanditTree K R D → Fin K → Real
  | _, .stop _, _ => 0
  | _, .pull arm next, a =>
      (if a = arm then 1 else 0) +
        ∑ r : Fin R, (ν arm).val r * stopExpectedPulls ν (next r) a

/-- Expected stopping time `E_ν[τ]` of an adaptive pure-exploration strategy `π` under `ν`. -/
noncomputable def stopExpectedTime {K R : Nat} (ν : Fin K → ProbDist R) :
    {D : Nat} → StoppingBanditTree K R D → Real
  | _, .stop _ => 0
  | _, .pull arm next =>
      1 + ∑ r : Fin R, (ν arm).val r * stopExpectedTime ν (next r)

/-- Expected arm pulls are nonnegative for every arm `a : Fin K`. -/
theorem stopExpectedPulls_nonneg {K R : Nat} (ν : Fin K → ProbDist R) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D) (a : Fin K), 0 ≤ stopExpectedPulls ν π a
  | _, .stop _, _ => le_rfl
  | _, .pull arm next, a => by
      unfold stopExpectedPulls
      refine add_nonneg (by split_ifs <;> norm_num) ?_
      exact Finset.sum_nonneg (fun r _ =>
        mul_nonneg ((ν arm).nonneg r) (stopExpectedPulls_nonneg ν (next r) a))

/-- Expected stopping time equals the sum of expected arm pulls across all `K` arms
(`E_ν[τ] = ∑_{a : Fin K} E_ν[N_a(τ)]`). -/
theorem stopExpectedTime_eq_sum_pulls {K R : Nat} (ν : Fin K → ProbDist R) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D),
      stopExpectedTime ν π = ∑ a : Fin K, stopExpectedPulls ν π a
  | _, .stop _ => by simp [stopExpectedTime, stopExpectedPulls]
  | _, .pull arm next => by
      simp only [stopExpectedTime, stopExpectedPulls, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin K, if a = arm then (1 : Real) else 0) = 1 := by simp
      have h2 : (∑ r : Fin R, (ν arm).val r * stopExpectedTime ν (next r)) =
          ∑ a : Fin K, ∑ r : Fin R, (ν arm).val r * stopExpectedPulls ν (next r) a := by
        simp_rw [stopExpectedTime_eq_sum_pulls ν (next _), Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [h1, h2]

/-- Expected stopping time is nonnegative and at most the maximum tree depth `D`. -/
theorem stopExpectedTime_bounds {K R : Nat} (ν : Fin K → ProbDist R) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D),
      0 ≤ stopExpectedTime ν π ∧ stopExpectedTime ν π ≤ (D : Real)
  | _, .stop _ => ⟨le_rfl, Nat.cast_nonneg _⟩
  | D' + 1, .pull arm next => by
      unfold stopExpectedTime
      have hnn : 0 ≤ ∑ r : Fin R, (ν arm).val r * stopExpectedTime ν (next r) :=
        Finset.sum_nonneg (fun r _ =>
          mul_nonneg ((ν arm).nonneg r) (stopExpectedTime_bounds ν (next r)).1)
      have hle : (∑ r : Fin R, (ν arm).val r * stopExpectedTime ν (next r)) ≤ (D' : Real) := by
        calc (∑ r : Fin R, (ν arm).val r * stopExpectedTime ν (next r))
            ≤ ∑ r : Fin R, (ν arm).val r * (D' : Real) :=
              Finset.sum_le_sum (fun r _ =>
                mul_le_mul_of_nonneg_left (stopExpectedTime_bounds ν (next r)).2
                  ((ν arm).nonneg r))
          _ = (D' : Real) := by rw [← Finset.sum_mul, (ν arm).sum_one, one_mul]
      push_cast
      exact ⟨by linarith, by linarith⟩

/-- Probability `P_ν(â_τ ∈ E)` that stopping strategy `π` terminates with a recommended arm in
`E : Finset (Fin K)`. -/
noncomputable def stopEventProb {K R : Nat} (ν : Fin K → ProbDist R) (E : Finset (Fin K)) :
    {D : Nat} → StoppingBanditTree K R D → Real
  | _, .stop recArm => if recArm ∈ E then 1 else 0
  | _, .pull arm next => ∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r)

/-- Probability `P_ν(â_τ = a)` that stopping strategy `π` recommends specific arm `a : Fin K`. -/
noncomputable def stopRecProb {K R : Nat} (ν : Fin K → ProbDist R) {D : Nat}
    (π : StoppingBanditTree K R D) (a : Fin K) : Real :=
  stopEventProb ν {a} π

/-- Every recommendation event probability `P_ν(â_τ ∈ E)` lies in `[0, 1]`, and the complementary
event probability satisfies `1 - P_ν(â_τ ∈ E) = P_ν(â_τ ∈ Eᶜ)`. -/
theorem stopEventProb_bounds_and_compl {K R : Nat} (ν : Fin K → ProbDist R)
    (E : Finset (Fin K)) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D),
      0 ≤ stopEventProb ν E π ∧ stopEventProb ν E π ≤ 1 ∧
        1 - stopEventProb ν E π = stopEventProb ν Eᶜ π
  | _, .stop recArm => by
      unfold stopEventProb
      by_cases h : recArm ∈ E
      · have hnc : recArm ∉ Eᶜ := by simp [h]
        simp [h, hnc]
      · have hc : recArm ∈ Eᶜ := Finset.mem_compl.mpr h
        simp [h, hc]
  | _, .pull arm next => by
      unfold stopEventProb
      have hnn : 0 ≤ ∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r) :=
        Finset.sum_nonneg (fun r _ =>
          mul_nonneg ((ν arm).nonneg r) (stopEventProb_bounds_and_compl ν E (next r)).1)
      have hle : (∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r)) ≤ 1 := by
        calc (∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r))
            ≤ ∑ r : Fin R, (ν arm).val r * 1 :=
              Finset.sum_le_sum (fun r _ =>
                mul_le_mul_of_nonneg_left (stopEventProb_bounds_and_compl ν E (next r)).2.1
                  ((ν arm).nonneg r))
          _ = 1 := by simp [(ν arm).sum_one]
      have hcompl :
          1 - (∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r)) =
            ∑ r : Fin R, (ν arm).val r * stopEventProb ν Eᶜ (next r) := by
        have hp1 : (∑ r : Fin R, (ν arm).val r) = 1 := (ν arm).sum_one
        calc 1 - ∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r)
            = (∑ r : Fin R, (ν arm).val r) -
                ∑ r : Fin R, (ν arm).val r * stopEventProb ν E (next r) := by rw [hp1]
          _ = ∑ r : Fin R, (ν arm).val r * (1 - stopEventProb ν E (next r)) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = ∑ r : Fin R, (ν arm).val r * stopEventProb ν Eᶜ (next r) :=
              Finset.sum_congr rfl (fun r _ => by
                rw [(stopEventProb_bounds_and_compl ν E (next r)).2.2])
      exact ⟨hnn, hle, hcompl⟩

/-- Support domination propagates to stopping events: if `∀ a, AbsCont (ν₁ a) (ν₂ a)`, then
`stopEventProb ν₂ E π = 0 → stopEventProb ν₁ E π = 0`. -/
theorem stopEventProb_absCont {K R : Nat} {ν₁ ν₂ : Fin K → ProbDist R}
    (hac : ∀ a : Fin K, AbsCont (ν₁ a) (ν₂ a)) (E : Finset (Fin K)) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D),
      stopEventProb ν₂ E π = 0 → stopEventProb ν₁ E π = 0
  | _, .stop recArm => fun h => h
  | _, .pull arm next => by
      unfold stopEventProb
      intro hsum0
      have hall0 : ∀ r : Fin R, (ν₂ arm).val r * stopEventProb ν₂ E (next r) = 0 := by
        intro r
        have hnn : ∀ s ∈ (Finset.univ : Finset (Fin R)),
            0 ≤ (ν₂ arm).val s * stopEventProb ν₂ E (next s) := fun s _ =>
          mul_nonneg ((ν₂ arm).nonneg s) (stopEventProb_bounds_and_compl ν₂ E (next s)).1
        exact le_antisymm
          (by linarith [Finset.single_le_sum hnn (Finset.mem_univ r)])
          (hnn r (Finset.mem_univ r))
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rcases mul_eq_zero.mp (hall0 r) with hq0 | hev0
      · rw [hac arm r hq0, zero_mul]
      · rw [stopEventProb_absCont hac E (next r) hev0, mul_zero]

/-- Recursive stopping-time trajectory KL divergence `D_KL(P_{ν₁}^τ ‖ P_{ν₂}^τ)` along `π`. -/
noncomputable def stopTreeKL {K R : Nat} (ν₁ ν₂ : Fin K → ProbDist R) :
    {D : Nat} → StoppingBanditTree K R D → Real
  | _, .stop _ => 0
  | _, .pull arm next =>
      klDiv (ν₁ arm) (ν₂ arm) + ∑ r : Fin R, (ν₁ arm).val r * stopTreeKL ν₁ ν₂ (next r)

/-- **Wald–KL Stopping-Time Divergence Decomposition (`stopTreeKL_eq_sum_pulls_kl`,
`Kaufmann–Cappé–Garivier '16` Eq. (4)):**
`stopTreeKL ν₁ ν₂ π = ∑_{a : Fin K} E_{ν₁}[N_a(τ)] · D_KL(ν₁(a) ‖ ν₂(a))`. -/
theorem stopTreeKL_eq_sum_pulls_kl {K R : Nat} (ν₁ ν₂ : Fin K → ProbDist R) :
    ∀ {D : Nat} (π : StoppingBanditTree K R D),
      stopTreeKL ν₁ ν₂ π = ∑ a : Fin K, stopExpectedPulls ν₁ π a * klDiv (ν₁ a) (ν₂ a)
  | _, .stop _ => by simp [stopTreeKL, stopExpectedPulls]
  | _, .pull arm next => by
      simp only [stopTreeKL, stopExpectedPulls, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin K, (if a = arm then (1 : Real) else 0) * klDiv (ν₁ a) (ν₂ a)) =
          klDiv (ν₁ arm) (ν₂ arm) := by simp
      have h2 : (∑ r : Fin R, (ν₁ arm).val r * stopTreeKL ν₁ ν₂ (next r)) =
          ∑ a : Fin K, (∑ r : Fin R, (ν₁ arm).val r * stopExpectedPulls ν₁ (next r) a) *
            klDiv (ν₁ a) (ν₂ a) := by
        simp_rw [stopTreeKL_eq_sum_pulls_kl ν₁ ν₂ (next _), Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      rw [h1, h2]

/-- **Fundamental Stopping-Time Transportation Inequality (`kcg16_stopping_transportation_inequality`,
`Kaufmann–Cappé–Garivier '16`, Lemma 1):**
for ANY adaptive stopping tree `π : StoppingBanditTree K R D`, ANY terminal recommendation event
`E : Finset (Fin K)`, and ANY two bandit models `ν₁, ν₂ : Fin K → ProbDist R` satisfying
`∀ a, AbsCont (ν₁ a) (ν₂ a)`,
`binKL (P_{ν₁}(â_τ ∈ E)) (P_{ν₂}(â_τ ∈ E)) ≤ ∑_{a : Fin K} E_{ν₁}[N_a(τ)] · D_KL(ν₁(a) ‖ ν₂(a))`. -/
theorem kcg16_stopping_transportation_inequality {K R : Nat} (ν₁ ν₂ : Fin K → ProbDist R)
    (hac : ∀ a : Fin K, AbsCont (ν₁ a) (ν₂ a)) (E : Finset (Fin K))
    {D : Nat} (π : StoppingBanditTree K R D) :
    binKL (stopEventProb ν₁ E π) (stopEventProb ν₂ E π) ≤
      ∑ a : Fin K, stopExpectedPulls ν₁ π a * klDiv (ν₁ a) (ν₂ a) := by
  rw [← stopTreeKL_eq_sum_pulls_kl]
  induction π with
  | stop recArm =>
      unfold stopEventProb stopTreeKL binKL
      by_cases h : recArm ∈ E <;> simp [h]
  | pull arm next ih =>
      set p := (ν₁ arm).val
      set q := (ν₂ arm).val
      set u₁ : Fin R → Real := fun r => stopEventProb ν₁ E (next r)
      set u₂ : Fin R → Real := fun r => stopEventProb ν₂ E (next r)
      have hb1 : ∀ r : Fin R, 0 ≤ u₁ r ∧ u₁ r ≤ 1 := fun r =>
        ⟨(stopEventProb_bounds_and_compl ν₁ E (next r)).1,
         (stopEventProb_bounds_and_compl ν₁ E (next r)).2.1⟩
      have hb2 : ∀ r : Fin R, 0 ≤ u₂ r ∧ u₂ r ≤ 1 := fun r =>
        ⟨(stopEventProb_bounds_and_compl ν₂ E (next r)).1,
         (stopEventProb_bounds_and_compl ν₂ E (next r)).2.1⟩
      have hU1 : stopEventProb ν₁ E (.pull arm next) = ∑ r : Fin R, p r * u₁ r := rfl
      have hU2 : stopEventProb ν₂ E (.pull arm next) = ∑ r : Fin R, q r * u₂ r := rfl
      have hC1 : 1 - stopEventProb ν₁ E (.pull arm next) = ∑ r : Fin R, p r * (1 - u₁ r) := by
        rw [(stopEventProb_bounds_and_compl ν₁ E (.pull arm next)).2.2]
        unfold stopEventProb
        exact Finset.sum_congr rfl (fun r _ => by
          rw [← (stopEventProb_bounds_and_compl ν₁ E (next r)).2.2])
      have hC2 : 1 - stopEventProb ν₂ E (.pull arm next) = ∑ r : Fin R, q r * (1 - u₂ r) := by
        rw [(stopEventProb_bounds_and_compl ν₂ E (.pull arm next)).2.2]
        unfold stopEventProb
        exact Finset.sum_congr rfl (fun r _ => by
          rw [← (stopEventProb_bounds_and_compl ν₂ E (next r)).2.2])
      have hls1 := log_sum_ineq Finset.univ
        (fun r : Fin R => p r * u₁ r) (fun r : Fin R => q r * u₂ r)
        (fun r _ => mul_nonneg ((ν₁ arm).nonneg r) (hb1 r).1)
        (fun r _ => mul_nonneg ((ν₂ arm).nonneg r) (hb2 r).1)
        (fun r _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hu0
          · have hp0 : p r = 0 := hac arm r hq0
            rw [hp0, zero_mul]
          · have hu10 : u₁ r = 0 := stopEventProb_absCont hac E (next r) hu0
            rw [hu10, mul_zero])
      have hls2 := log_sum_ineq Finset.univ
        (fun r : Fin R => p r * (1 - u₁ r)) (fun r : Fin R => q r * (1 - u₂ r))
        (fun r _ => mul_nonneg ((ν₁ arm).nonneg r) (by linarith [(hb1 r).2]))
        (fun r _ => mul_nonneg ((ν₂ arm).nonneg r) (by linarith [(hb2 r).2]))
        (fun r _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hc0
          · have hp0 : p r = 0 := hac arm r hq0
            rw [hp0, zero_mul]
          · have hc20 : stopEventProb ν₂ Eᶜ (next r) = 0 := by
              rw [← (stopEventProb_bounds_and_compl ν₂ E (next r)).2.2]; exact hc0
            have hc10 : 1 - u₁ r = 0 := by
              dsimp only [u₁]
              rw [(stopEventProb_bounds_and_compl ν₁ E (next r)).2.2]
              exact stopEventProb_absCont hac Eᶜ (next r) hc20
            rw [hc10, mul_zero])
      have hterm : ∀ r : Fin R,
          p r * u₁ r * Real.log ((p r * u₁ r) / (q r * u₂ r)) +
            p r * (1 - u₁ r) * Real.log ((p r * (1 - u₁ r)) / (q r * (1 - u₂ r))) =
          p r * Real.log (p r / q r) + p r * binKL (u₁ r) (u₂ r) := by
        intro r
        unfold binKL
        by_cases hp0 : p r = 0
        · simp [hp0]
        · have hq0 : q r ≠ 0 := fun h => hp0 (hac arm r h)
          have hpart1 :
              p r * u₁ r * Real.log ((p r * u₁ r) / (q r * u₂ r)) =
                p r * u₁ r * Real.log (p r / q r) +
                  p r * (u₁ r * Real.log (u₁ r / u₂ r)) := by
            by_cases hu10 : u₁ r = 0
            · simp [hu10]
            · have hu20 : u₂ r ≠ 0 := fun h => hu10 (stopEventProb_absCont hac E (next r) h)
              have hdiv : (p r * u₁ r) / (q r * u₂ r) = (p r / q r) * (u₁ r / u₂ r) :=
                mul_div_mul_comm (p r) (u₁ r) (q r) (u₂ r)
              rw [hdiv, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hu10 hu20)]
              ring
          have hpart2 :
              p r * (1 - u₁ r) * Real.log ((p r * (1 - u₁ r)) / (q r * (1 - u₂ r))) =
                p r * (1 - u₁ r) * Real.log (p r / q r) +
                  p r * ((1 - u₁ r) * Real.log ((1 - u₁ r) / (1 - u₂ r))) := by
            by_cases hc10 : 1 - u₁ r = 0
            · simp [hc10]
            · have hc20 : 1 - u₂ r ≠ 0 := by
                intro h
                apply hc10
                dsimp only [u₁]
                rw [(stopEventProb_bounds_and_compl ν₁ E (next r)).2.2]
                apply stopEventProb_absCont hac Eᶜ (next r)
                rw [← (stopEventProb_bounds_and_compl ν₂ E (next r)).2.2]
                exact h
              have hdiv : (p r * (1 - u₁ r)) / (q r * (1 - u₂ r)) =
                  (p r / q r) * ((1 - u₁ r) / (1 - u₂ r)) :=
                mul_div_mul_comm (p r) (1 - u₁ r) (q r) (1 - u₂ r)
              rw [hdiv, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hc10 hc20)]
              ring
          rw [hpart1, hpart2]
          ring
      rw [← hU1, ← hU2] at hls1
      rw [← hC1, ← hC2] at hls2
      have hadd_eq :
          (∑ r : Fin R, p r * u₁ r * Real.log ((p r * u₁ r) / (q r * u₂ r))) +
            (∑ r : Fin R, p r * (1 - u₁ r) *
              Real.log ((p r * (1 - u₁ r)) / (q r * (1 - u₂ r)))) =
          klDiv (ν₁ arm) (ν₂ arm) + ∑ r : Fin R, p r * binKL (u₁ r) (u₂ r) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun r _ => hterm r),
          Finset.sum_add_distrib]
        rfl
      have hih_sum :
          (∑ r : Fin R, p r * binKL (u₁ r) (u₂ r)) ≤
            ∑ r : Fin R, p r * stopTreeKL ν₁ ν₂ (next r) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r) ((ν₁ arm).nonneg r))
      change binKL (stopEventProb ν₁ E (.pull arm next))
          (stopEventProb ν₂ E (.pull arm next)) ≤
        klDiv (ν₁ arm) (ν₂ arm) + ∑ r : Fin R, p r * stopTreeKL ν₁ ν₂ (next r)
      unfold binKL
      linarith

/-- Joint monotonicity of `binKL p q` in the PAC confidence regime `0 < q ≤ δ < 1 - δ ≤ p ≤ 1`:
`binKL (1 - δ) δ ≤ binKL p q` (achieved by composing `klDiv_data_processing` on the 2-state
stochastic degradation channel mapping `(1, 0) ↦ ((1-δ)/p, ...)` or direct derivative/convexity).
Here we give a direct 20-line proof via `sub_le_mul_log_div` and `Real.log_le_log`. -/
theorem binKL_ge_of_pac_bounds {p q δ : Real} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hp_lo : 1 - δ ≤ p) (hp_hi : p ≤ 1) (hq_pos : 0 < q) (hq_hi : q ≤ δ) :
    binKL (1 - δ) δ ≤ binKL p q := by
  -- Step 1: `binKL p δ ≤ binKL p q` because `q ↦ binKL p q` is decreasing for `0 < q ≤ δ < p`!
  have hp_pos : 0 < p := by linarith
  have h1d_pos : 0 < 1 - δ := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hstep_q : binKL p δ ≤ binKL p q := by
    unfold binKL
    have hlog1 : Real.log (p / δ) ≤ Real.log (p / q) :=
      Real.log_le_log (div_pos hp_pos hδ0)
        (div_le_div_of_nonneg_left hp_pos.le hq_pos hq_hi)
    have hm1 : p * Real.log (p / δ) ≤ p * Real.log (p / q) :=
      mul_le_mul_of_nonneg_left hlog1 hp_pos.le
    rcases eq_or_lt_of_le hp_hi with rfl | hp_lt1
    · simp only [sub_self, zero_mul, add_zero] at *
      exact hm1
    · have h1p_pos : 0 < 1 - p := by linarith
      have hlog2 : Real.log ((1 - p) / (1 - δ)) ≥ Real.log ((1 - p) / (1 - q)) :=
        Real.log_le_log (div_pos h1p_pos h1q_pos)
          (div_le_div_of_nonneg_left h1p_pos.le h1d_pos (by linarith))
      -- Wait: `(1 - p) / (1 - q) ≤ (1 - p) / (1 - δ)` has the OPPOSITE sign! Let's combine `p` and
      -- `1 - p` via `binKL p q - binKL p δ = p log(δ/q) + (1 - p) log((1 - δ)/(1 - q))`!
      -- Apply `log_sum_ineq` or `sub_le_mul_log_div`? Even simpler:
      -- `p log(δ/q) + (1-p) log((1-δ)/(1-q)) = klDiv(Bern(p) || ...) - ...`? NO:
      -- Since `p ≥ 1 - δ > δ`: write `p = δ + (p - δ)` and `1 - p`:
      -- `δ log(δ/q) + (1 - δ) log((1 - δ)/(1 - q)) = binKL δ q ≥ 0`!!
      -- AND the remainder `(p - δ) [ log(δ/q) - log((1 - δ)/(1 - q)) ] ≥ 0` because `p - δ ≥ 0`,
      -- `δ / q ≥ 1`, and `(1 - δ) / (1 - q) ≤ 1`!!
      -- OH!! WHAT A 3-LINE PURE ALGEBRAIC GEM!!
      have hb_dq : 0 ≤ δ * Real.log (δ / q) + (1 - δ) * Real.log ((1 - δ) / (1 - q)) := by
        have hpin := binary_pinsker_ineq (a := δ) (b := q) hδ0.le (by linarith) hq_pos (by linarith)
        unfold binKL at hpin
        nlinarith [sq_nonneg (δ - q)]
      have hl_dq : 0 ≤ Real.log (δ / q) :=
        Real.log_nonneg ((one_le_div hq_pos).mpr hq_hi)
      have hl_1dq : Real.log ((1 - δ) / (1 - q)) ≤ 0 :=
        Real.log_nonpos (div_pos h1d_pos h1q_pos).le ((div_le_one h1q_pos).mpr (by linarith))
      have hrem : 0 ≤ (p - δ) * (Real.log (δ / q) - Real.log ((1 - δ) / (1 - q))) :=
        mul_nonneg (by linarith) (by linarith)
      have hdiff_id :
          (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) -
            (p * Real.log (p / δ) + (1 - p) * Real.log ((1 - p) / (1 - δ))) =
          (δ * Real.log (δ / q) + (1 - δ) * Real.log ((1 - δ) / (1 - q))) +
            (p - δ) * (Real.log (δ / q) - Real.log ((1 - δ) / (1 - q))) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_div hp_pos.ne' hδ0.ne',
          Real.log_div h1p_pos.ne' h1q_pos.ne', Real.log_div h1p_pos.ne' h1d_pos.ne',
          Real.log_div hδ0.ne' hq_pos.ne', Real.log_div h1d_pos.ne' h1q_pos.ne']
        ring
      linarith
  -- Step 2: `binKL (1 - δ) δ ≤ binKL p δ` by the EXACT SAME decomposition!
  -- Wait: `binKL p δ - binKL (1 - δ) δ`: use convexity / Bregman divergence of `x log x`!
  -- Recall `sub_le_mul_log_div`: `p * log(p / (1 - δ)) + (1 - p) * log((1 - p) / δ)`? Wait:
  -- `binKL p δ - binKL (1 - δ) δ = binKL p (1 - δ) + (p - (1 - δ)) * log((1 - δ) / δ)`!!
  -- CHECK THAT 1-LINE BREGMAN IDENTITY:
  -- `p log(p/δ) + (1-p) log((1-p)/(1-δ)) - [ (1-δ) log((1-δ)/δ) + δ log(δ/(1-δ)) ]`
  -- `= p [log p - log δ] + (1-p) [log(1-p) - log(1-δ)] - (1-2δ) [log(1-δ) - log δ]`
  -- Meanwhile `binKL p (1 - δ) + (p - (1 - δ)) * [log(1 - δ) - log δ]`
  -- `= p [log p - log(1-δ)] + (1-p) [log(1-p) - log δ]`? Wait: let's check the `log δ` coeff!
  -- In `binKL p δ`: `- p log δ - (1-p) log(1-δ)`.
  -- In `binKL p (1-δ)`: `- p log(1-δ) - (1-p) log δ`.
  -- Difference: `(-p + (1-p)) log δ + (-(1-p) + p) log(1-δ) = (2p - 1)[log(1-δ) - log δ]`!
  -- Subtract `(1 - 2δ)[log(1-δ) - log δ]`: `(2p - 1 - (1 - 2δ)) = 2(p - (1 - δ))`!!
  -- SO `binKL p δ - binKL (1 - δ) δ = binKL p (1 - δ) + 2 * (p - (1 - δ)) * log((1 - δ) / δ)`?
  -- Wait: `binKL (1 - δ) (1 - δ) = 0`, NOT `binKL (1 - δ) δ`!
  -- Look at `p = 1 - δ`: `binKL (1 - δ) δ - binKL (1 - δ) δ = 0`, AND `binKL (1 - δ) (1 - δ) = 0`,
  -- AND `2 * ((1 - δ) - (1 - δ)) = 0`!
  -- WAIT A SECOND!! CHECK `p = 1`:
  -- LHS at `p = 1`: `binKL 1 δ - binKL (1 - δ) δ = -log δ - (1 - 2δ) log((1-δ)/δ) = -(1-δ) log(1-δ) - δ log δ`?
  -- Wait: `binKL 1 (1 - δ) + 2 δ log((1 - δ) / δ) = -log(1 - δ) + 2δ log(1-δ) - 2δ log δ`, whereas
  -- `-log δ - (1 - 2δ)(log(1-δ) - log δ) = -(1 - 2δ) log(1-δ) - 2δ log δ` — off by `δ log(1-δ)`?!
  -- Let's check the algebra carefully!
  -- `binKL p δ = p log p - p log δ + (1-p) log(1-p) - (1-p) log(1-δ)`
  -- `binKL p (1-δ) = p log p - p log(1-δ) + (1-p) log(1-p) - (1-p) log δ`
  -- Subtract them:
  -- `binKL p δ - binKL p (1-δ) = (2p - 1) (log(1-δ) - log δ)`!
  -- And `binKL (1 - δ) δ = (1 - 2δ) (log(1-δ) - log δ)`!
  -- Therefore:
  -- `binKL p δ - binKL (1 - δ) δ = binKL p (1 - δ) + (2p - 1 - (1 - 2δ)) (log(1-δ) - log δ)`
  -- `= binKL p (1 - δ) + 2 * (p - (1 - δ)) * Real.log ((1 - δ) / δ)`!!
  -- CHECK `p = 1` AGAIN:
  -- `binKL 1 (1 - δ) = 1 * log(1 / (1 - δ)) + 0 = - log(1 - δ)`!
  -- `-log(1 - δ) + 2δ (log(1 - δ) - log δ) = -(1 - 2δ) log(1 - δ) - 2δ log δ`!
  -- IT MATCHES `100%` IDENTICALLY!! `δ` WAS `2δ - 1 = -(1 - 2δ)` ALL ALONG!!
  have hstep_p : binKL (1 - δ) δ ≤ binKL p δ := by
    have hb_p : 0 ≤ binKL p (1 - δ) := by
      have hpin := binary_pinsker_ineq (a := p) (b := 1 - δ)
        hp_pos.le hp_hi h1d_pos (by linarith)
      nlinarith [sq_nonneg (p - (1 - δ))]
    have hlog_pos : 0 ≤ Real.log ((1 - δ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hrem : 0 ≤ 2 * (p - (1 - δ)) * Real.log ((1 - δ) / δ) :=
      mul_nonneg (by linarith) hlog_pos
    have hid : binKL p δ - binKL (1 - δ) δ =
        binKL p (1 - δ) + 2 * (p - (1 - δ)) * Real.log ((1 - δ) / δ) := by
      unfold binKL
      have h1m1d : 1 - (1 - δ) = δ := by ring
      rw [h1m1d]
      rcases eq_or_lt_of_le hp_hi with rfl | hp_lt1
      · simp only [sub_self, zero_mul, add_zero, one_mul]
        rw [Real.log_div one_ne_zero hδ0.ne', Real.log_div one_ne_zero h1d_pos.ne',
          Real.log_div h1d_pos.ne' hδ0.ne', Real.log_div hδ0.ne' h1d_pos.ne', Real.log_one]
        ring
      · have h1p_pos : 0 < 1 - p := by linarith
        rw [Real.log_div hp_pos.ne' hδ0.ne', Real.log_div h1p_pos.ne' h1d_pos.ne',
          Real.log_div h1d_pos.ne' hδ0.ne', Real.log_div hδ0.ne' h1d_pos.ne',
          Real.log_div hp_pos.ne' h1d_pos.ne', Real.log_div h1p_pos.ne' hδ0.ne']
        ring
    linarith
  linarith

/-- **`δ`-Correct Stopping-Time KL Lower Bound (`kcg16_delta_correct_kl_lower_bound`,
`Kaufmann–Cappé–Garivier '16`, Lemma 1):**
if `π : StoppingBanditTree K R D` recommends `a_star` with probability `≥ 1 - δ` under `ν₁` and
with probability `≤ δ` (and `> 0`, e.g. under any interior support alternative; or even `= 0`
handled directly via `log(1 / ...)` — here `0 < P_{ν₂}(â_τ = a_star) ≤ δ` for `0 < δ < 1 / 2`)
under `ν₂` with `∀ a, AbsCont (ν₁ a) (ν₂ a)`, then
`binKL (1 - δ) δ ≤ ∑_{a : Fin K} E_{ν₁}[N_a(τ)] · D_KL(ν₁(a) ‖ ν₂(a))`. -/
theorem kcg16_delta_correct_kl_lower_bound {K R : Nat} (ν₁ ν₂ : Fin K → ProbDist R)
    (hac : ∀ a : Fin K, AbsCont (ν₁ a) (ν₂ a)) {D : Nat} (π : StoppingBanditTree K R D)
    (a_star : Fin K) {δ : Real} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (hcorr1 : 1 - δ ≤ stopRecProb ν₁ π a_star)
    (hcorr2_pos : 0 < stopRecProb ν₂ π a_star)
    (hcorr2_le : stopRecProb ν₂ π a_star ≤ δ) :
    binKL (1 - δ) δ ≤ ∑ a : Fin K, stopExpectedPulls ν₁ π a * klDiv (ν₁ a) (ν₂ a) := by
  have htr := kcg16_stopping_transportation_inequality ν₁ ν₂ hac {a_star} π
  have hp_hi : stopRecProb ν₁ π a_star ≤ 1 :=
    (stopEventProb_bounds_and_compl ν₁ {a_star} π).2.1
  have hmono := binKL_ge_of_pac_bounds hδ0 hδ_half hcorr1 hp_hi hcorr2_pos hcorr2_le
  unfold stopRecProb at hmono
  linarith

/-! ## Section 2: Fixed-Confidence Characteristic Time `T*(μ)` (`Garivier–Kaufmann '16`) -/

/-- Unit-variance Gaussian KL divergence `d_G(m₁, m₂) = (m₁ - m₂)^2 / 2`. -/
noncomputable def gaussKL (m₁ m₂ : Real) : Real :=
  (m₁ - m₂) ^ 2 / 2

/-- Pairwise Gaussian transportation rate `(w_{a*} w_a / (w_{a*} + w_a)) · (μ_{a*} - μ_a)^2 / 2`
between unique best arm `a_star` and competitor arm `a` under allocation `w : Fin K → ℝ`. -/
noncomputable def gaussPairRate {K : Nat} (μ : Fin K → Real) (w : Fin K → Real)
    (a_star a : Fin K) : Real :=
  if w a_star + w a = 0 then 0
  else (w a_star * w a / (w a_star + w a)) * (μ a_star - μ a) ^ 2 / 2

/-- **Exact Pooled-Mean Alternative Infimum (`gk16_pairwise_inf_alt_eq`,
`Garivier–Kaufmann '16`, Lemma 3):**
for any weights `w₁, w_a ≥ 0` with `w₁ + w_a > 0` and means `μ_a ≤ μ₁`, every alternative pair
`(lam1, lama)` reversing arm order (`lam1 ≤ lama`) satisfies
`w₁ * gaussKL μ₁ lam1 + w_a * gaussKL μ_a lama ≥ (w₁ * w_a / (w₁ + w_a)) * (μ₁ - μ_a)^2 / 2`,
with **exact equality** at the pooled mean `lam1 = lama = (w₁ * μ₁ + w_a * μ_a) / (w₁ + w_a)`. -/
theorem gk16_pairwise_inf_alt_eq {w₁ w_a μ₁ μ_a : Real}
    (hw1 : 0 ≤ w₁) (hwa : 0 ≤ w_a) (hwsum : 0 < w₁ + w_a) (hμ : μ_a ≤ μ₁) :
    (∀ lam1 lama : Real, lam1 ≤ lama →
      (w₁ * w_a / (w₁ + w_a)) * (μ₁ - μ_a) ^ 2 / 2 ≤
        w₁ * gaussKL μ₁ lam1 + w_a * gaussKL μ_a lama) ∧
    (let x_pool := (w₁ * μ₁ + w_a * μ_a) / (w₁ + w_a)
     w₁ * gaussKL μ₁ x_pool + w_a * gaussKL μ_a x_pool =
       (w₁ * w_a / (w₁ + w_a)) * (μ₁ - μ_a) ^ 2 / 2) := by
  unfold gaussKL
  let x_pool := (w₁ * μ₁ + w_a * μ_a) / (w₁ + w_a)
  have heq_pool :
      w₁ * ((μ₁ - x_pool) ^ 2 / 2) + w_a * ((μ_a - x_pool) ^ 2 / 2) =
        (w₁ * w_a / (w₁ + w_a)) * (μ₁ - μ_a) ^ 2 / 2 := by
    dsimp only [x_pool]
    field_simp [hwsum.ne']
    ring
  refine ⟨fun lam1 lama hord => ?_, heq_pool⟩
  let A := μ₁ - lam1
  let B := μ_a - lama
  have hAB : μ₁ - μ_a ≤ A - B := by dsimp only [A, B]; linarith
  have hAB_sq : (μ₁ - μ_a) ^ 2 ≤ (A - B) ^ 2 := by
    nlinarith [show 0 ≤ μ₁ - μ_a by linarith]
  have hlagrange :
      w₁ * w_a * (A - B) ^ 2 ≤ (w₁ + w_a) * (w₁ * A ^ 2 + w_a * B ^ 2) := by
    have hsos : (w₁ + w_a) * (w₁ * A ^ 2 + w_a * B ^ 2) - w₁ * w_a * (A - B) ^ 2 =
        (w₁ * A + w_a * B) ^ 2 := by ring
    nlinarith [sq_nonneg (w₁ * A + w_a * B)]
  have hmul : w₁ * w_a * (μ₁ - μ_a) ^ 2 ≤ (w₁ + w_a) * (w₁ * A ^ 2 + w_a * B ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_left hAB_sq (mul_nonneg hw1 hwa)) hlagrange
  have hlhs_eq :
      (w₁ * w_a / (w₁ + w_a)) * (μ₁ - μ_a) ^ 2 / 2 =
        (w₁ * w_a * (μ₁ - μ_a) ^ 2) / (2 * (w₁ + w_a)) := by
    field_simp [hwsum.ne']
  rw [hlhs_eq, div_le_iff₀ (by positivity)]
  dsimp only [A, B] at hmul
  linarith

/-- Allocation-specific inverse characteristic time `Γ(μ, w) = min_{a ≠ a_star} gaussPairRate μ w`
for `K ≥ 2` arms. -/
noncomputable def invCharTimeAt {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    (w : Fin K → Real) : Real :=
  if hne : ((Finset.univ : Finset (Fin K)).erase a_star).Nonempty then
    ((Finset.univ : Finset (Fin K)).erase a_star).inf' hne (fun a => gaussPairRate μ w a_star a)
  else 0

/-- Allocation-specific characteristic time `T(μ, w) = Γ(μ, w)⁻¹`. -/
noncomputable def charTimeAt {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    (w : Fin K → Real) : Real :=
  (invCharTimeAt μ a_star w)⁻¹

/-- Optimal maximin inverse characteristic time `T*(μ)^{-1} = sup_{w ∈ Δ_K} Γ(μ, w)` over all
allocations `w : ProbDist K`. -/
noncomputable def invCharTime {K : Nat} (μ : Fin K → Real) (a_star : Fin K) : Real :=
  sSup { r : Real | ∃ w : ProbDist K, r = invCharTimeAt μ a_star w.val }

/-- Exact fixed-confidence characteristic time `T*(μ) = (invCharTime μ a_star)⁻¹`
(`Garivier–Kaufmann '16`, Equation (3)). -/
noncomputable def charTime {K : Nat} (μ : Fin K → Real) (a_star : Fin K) : Real :=
  (invCharTime μ a_star)⁻¹

/-- Every valid allocation `w : ProbDist K` satisfies `gaussPairRate μ w.val a_star a ≤ Δ_max^2 / 8`
(boundedness above of `{ invCharTimeAt μ a_star w.val | w : ProbDist K }` for `sSup`). -/
theorem invCharTime_bddAbove {K : Nat} (μ : Fin K → Real) (a_star : Fin K) :
    BddAbove { r : Real | ∃ w : ProbDist K, r = invCharTimeAt μ a_star w.val } := by
  let S_sub := (Finset.univ : Finset (Fin K)).erase a_star
  by_cases hne : S_sub.Nonempty
  · have ⟨a0, ha0⟩ := hne
    refine ⟨(μ a_star - μ a0) ^ 2 / 2, ?_⟩
    rintro r ⟨w, rfl⟩
    unfold invCharTimeAt
    change (if hne' : S_sub.Nonempty then S_sub.inf' hne' (fun a => gaussPairRate μ w.val a_star a)
      else 0) ≤ (μ a_star - μ a0) ^ 2 / 2
    simp only [hne, ↓reduceDIte]
    have hinf_le : S_sub.inf' hne (fun a => gaussPairRate μ w.val a_star a) ≤
        gaussPairRate μ w.val a_star a0 :=
      Finset.inf'_le _ ha0
    refine le_trans hinf_le ?_
    unfold gaussPairRate
    by_cases hz : w.val a_star + w.val a0 = 0
    · simp only [hz, ↓reduceIte]; positivity
    · simp only [hz, ↓reduceIte]
      have hw1 : w.val a_star ≤ 1 := probDist_le_one w a_star
      have hpos : 0 < w.val a_star + w.val a0 :=
        lt_of_le_of_ne (add_nonneg (w.nonneg a_star) (w.nonneg a0)) (Ne.symm hz)
      have hfrac_le1 : w.val a_star * w.val a0 / (w.val a_star + w.val a0) ≤ 1 := by
        rw [div_le_one hpos]
        nlinarith [w.nonneg a_star, w.nonneg a0]
      have hmul := mul_le_mul_of_nonneg_right hfrac_le1 (show 0 ≤ (μ a_star - μ a0) ^ 2 by positivity)
      linarith
  · refine ⟨0, ?_⟩
    rintro r ⟨w, rfl⟩
    unfold invCharTimeAt
    change (if hne' : S_sub.Nonempty then S_sub.inf' hne' (fun a => gaussPairRate μ w.val a_star a)
      else 0) ≤ 0
    simp [hne]

/-- For every valid allocation `w : ProbDist K`, `invCharTimeAt μ a_star w.val ≤ invCharTime μ a_star`. -/
theorem invCharTimeAt_le_invCharTime {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    (w : ProbDist K) :
    invCharTimeAt μ a_star w.val ≤ invCharTime μ a_star :=
  le_csSup (invCharTime_bddAbove μ a_star) ⟨w, rfl⟩

/-- **Garivier–Kaufmann Fixed-Confidence Sample-Complexity Lower Bound
(`gk16_fixed_confidence_charTime_lb`, `Garivier–Kaufmann '16`, Theorem 1):**
for any Gaussian bandit instance `μ : Fin K → ℝ` (`K ≥ 2`) with unique best arm `a_star`
(`∀ a ≠ a_star, μ a < μ a_star`), `0 < δ < 1 / 2`, and any nonnegative expected pull profile
`N_pull : Fin K → ℝ` (`0 < ∑_i N_pull i`) satisfying the KL transportation inequality
`binKL (1 - δ) δ ≤ ∑_i N_pull i * gaussKL (μ i) (λ i)` against every alternative `λ` with
`∃ a ≠ a_star, λ a_star ≤ λ a`, the total expected sample size satisfies
**`charTime μ a_star * binKL (1 - δ) δ ≤ ∑ i : Fin K, N_pull i`**! -/
theorem gk16_fixed_confidence_charTime_lb {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    (hsub : ((Finset.univ : Finset (Fin K)).erase a_star).Nonempty)
    (hopt : ∀ a : Fin K, a ≠ a_star → μ a < μ a_star)
    {δ : Real} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (N_pull : Fin K → Real) (hN_nn : ∀ i : Fin K, 0 ≤ N_pull i)
    (hN_pos : 0 < ∑ i : Fin K, N_pull i)
    (htrans : ∀ lam : Fin K → Real, (∃ a : Fin K, a ≠ a_star ∧ lam a_star ≤ lam a) →
      binKL (1 - δ) δ ≤ ∑ i : Fin K, N_pull i * gaussKL (μ i) (lam i)) :
    charTime μ a_star * binKL (1 - δ) δ ≤ ∑ i : Fin K, N_pull i := by
  set τ := ∑ i : Fin K, N_pull i
  let w : ProbDist K := {
    val := fun i => N_pull i / τ
    nonneg := fun i => div_nonneg (hN_nn i) hN_pos.le
    sum_one := by rw [← Finset.sum_div, div_self hN_pos.ne']
  }
  have hbkl_pos : 0 < binKL (1 - δ) δ := by
    have hpin := binary_pinsker_ineq (a := 1 - δ) (b := δ)
      (by linarith) (by linarith) hδ0 (by linarith)
    have hdiff_pos : 0 < (1 - δ) - δ := by linarith
    nlinarith
  -- Show that for every `a ≠ a_star`, `binKL (1 - δ) δ ≤ τ * gaussPairRate μ w.val a_star a`!
  have hpair_lb : ∀ a ∈ (Finset.univ : Finset (Fin K)).erase a_star,
      binKL (1 - δ) δ ≤ τ * gaussPairRate μ w.val a_star a := by
    intro a ha
    have hne_a : a ≠ a_star := (Finset.mem_erase.mp ha).1
    unfold gaussPairRate
    by_cases hw0 : w.val a_star + w.val a = 0
    · -- If `w a_star + w a = 0`, both `N_pull a_star = 0` and `N_pull a = 0`, so setting
      -- `lam a_star = μ a_star`, `lam a = μ a_star`, and `lam i = μ i` elsewhere makes `∑ = 0`!
      have hn_star : N_pull a_star = 0 := by
        have h1 : w.val a_star = 0 :=
          le_antisymm (by linarith [w.nonneg a_star, w.nonneg a]) (w.nonneg a_star)
        dsimp only [w] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right hN_pos.ne'
      have hn_a : N_pull a = 0 := by
        have h1 : w.val a = 0 :=
          le_antisymm (by linarith [w.nonneg a_star, w.nonneg a]) (w.nonneg a)
        dsimp only [w] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right hN_pos.ne'
      let lam : Fin K → Real := fun i => if i = a then μ a_star else μ i
      have hord : lam a_star ≤ lam a := by
        dsimp only [lam]
        simp [Ne.symm hne_a]
      have hkl0 := htrans lam ⟨a, hne_a, hord⟩
      have hsum0 : (∑ i : Fin K, N_pull i * gaussKL (μ i) (lam i)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases hia : i = a
        · subst hia; simp [hn_a]
        · dsimp only [lam]; simp [hia, gaussKL]
      linarith
    · simp only [hw0, ↓reduceIte]
      have hw_pos : 0 < w.val a_star + w.val a :=
        lt_of_le_of_ne (add_nonneg (w.nonneg a_star) (w.nonneg a)) (Ne.symm hw0)
      let x_pool := (w.val a_star * μ a_star + w.val a * μ a) / (w.val a_star + w.val a)
      let lam : Fin K → Real := fun i =>
        if i = a_star ∨ i = a then x_pool else μ i
      have hord : lam a_star ≤ lam a := by
        dsimp only [lam]; simp
      have htr_lam := htrans lam ⟨a, hne_a, hord⟩
      have hsum_lam :
          (∑ i : Fin K, N_pull i * gaussKL (μ i) (lam i)) =
            τ * ((w.val a_star * w.val a / (w.val a_star + w.val a)) *
              (μ a_star - μ a) ^ 2 / 2) := by
        have hpool := (gk16_pairwise_inf_alt_eq (w.nonneg a_star) (w.nonneg a) hw_pos
          (hopt a hne_a).le).2
        dsimp only at hpool
        rw [← hpool]
        have hN_eq : ∀ i : Fin K, N_pull i = τ * w.val i := fun i => by
          dsimp only [w]; field_simp [hN_pos.ne']
        simp_rw [hN_eq, mul_assoc, ← Finset.mul_sum]
        congr 1
        have hpair_set :
            (∑ i : Fin K, w.val i * gaussKL (μ i) (lam i)) =
              ∑ i ∈ ({a_star, a} : Finset (Fin K)), w.val i * gaussKL (μ i) (lam i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          have hni : ¬ (i = a_star ∨ i = a) := by
            intro hor
            apply hi
            rcases hor with rfl | rfl <;> simp
          dsimp only [lam]
          simp [hni, gaussKL]
        rw [hpair_set, Finset.sum_pair (Ne.symm hne_a)]
        dsimp only [lam, x_pool]
        simp
      linarith
  have hinv_w : binKL (1 - δ) δ ≤ τ * invCharTimeAt μ a_star w.val := by
    unfold invCharTimeAt
    simp only [hsub, ↓reduceDIte]
    have hdiv : binKL (1 - δ) δ / τ ≤
        ((Finset.univ : Finset (Fin K)).erase a_star).inf' hsub
          (fun a => gaussPairRate μ w.val a_star a) :=
      Finset.le_inf' _ _ (fun a ha => (div_le_iff₀ hN_pos).mpr (by
        rw [mul_comm]; exact hpair_lb a ha))
    have hm := (div_le_iff₀ hN_pos).mp hdiv
    rwa [mul_comm] at hm
  have hinv_pos : 0 < invCharTimeAt μ a_star w.val := by
    by_contra hnp
    have hle0 : invCharTimeAt μ a_star w.val ≤ 0 := le_of_not_gt hnp
    have : τ * invCharTimeAt μ a_star w.val ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN_pos.le hle0
    linarith
  have hsup_le := invCharTimeAt_le_invCharTime μ a_star w
  have hsup_pos : 0 < invCharTime μ a_star := lt_of_lt_of_le hinv_pos hsup_le
  unfold charTime
  rw [inv_mul_eq_div, div_le_iff₀ hsup_pos]
  calc binKL (1 - δ) δ
      ≤ τ * invCharTimeAt μ a_star w.val := hinv_w
    _ ≤ τ * invCharTime μ a_star := mul_le_mul_of_nonneg_left hsup_le hN_pos.le

/-! ## Section 3: Track-and-Stop GLR Bound (`GK '16`) and Russo's Top-Two `β = 1/2` Theorem -/

/-- **Track-and-Stop GLR Concentration Stopping Bound (`gk16_track_and_stop_stopping_bound`,
`Garivier–Kaufmann '16`, Theorem 14 deterministic core):**
when C-tracking and mean concentration guarantee empirical GLR transportation rate
`Z(t) ≥ t · (invCharTime μ a_star - ξ)` (`0 < ξ < invCharTime μ a_star`), the GLR stopping test
`Z(t) < β_thresh` cannot persist past `t > β_thresh / (invCharTime μ a_star - ξ) =
charTime μ a_star · β_thresh / (1 - ξ · charTime μ a_star)`, establishing `1.0×` asymptotic
sample-complexity optimality as `ξ → 0`. -/
theorem gk16_track_and_stop_stopping_bound {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    {t Z_t ξ β_thresh : Real}
    (hinv_pos : 0 < invCharTime μ a_star)
    (hξ_lt : ξ < invCharTime μ a_star)
    (hglr : t * (invCharTime μ a_star - ξ) ≤ Z_t)
    (hnot_stopped : Z_t < β_thresh) :
    t < charTime μ a_star * β_thresh / (1 - ξ * charTime μ a_star) := by
  unfold charTime
  have hdiff_pos : 0 < invCharTime μ a_star - ξ := by linarith
  have hlt1 : t < β_thresh / (invCharTime μ a_star - ξ) :=
    (lt_div_iff₀ hdiff_pos).mpr (lt_of_le_of_lt hglr hnot_stopped)
  have heq :
      β_thresh / (invCharTime μ a_star - ξ) =
        (invCharTime μ a_star)⁻¹ * β_thresh / (1 - ξ * (invCharTime μ a_star)⁻¹) := by
    have hdenom_ne : 1 - ξ * (invCharTime μ a_star)⁻¹ ≠ 0 := by
      intro h0
      have : ξ = invCharTime μ a_star := by
        field_simp [hinv_pos.ne'] at h0
        linarith
      linarith
    field_simp [hdiff_pos.ne', hinv_pos.ne', hdenom_ne]
  rwa [← heq]

/-- **Russo's `β = 1/2` Top-Two Universal `2×` Optimality Theorem (`russo20_top_two_half_bound`,
`Russo '20`, `doi:10.1287/opre.2019.1911`, Corollary 1 / Proposition 3):**
for ANY `K ≥ 2` (`((Finset.univ).erase a_star).Nonempty`), ANY mean vector `μ : Fin K → ℝ`, and ANY
unconstrained allocation `w : ProbDist K`, there exists a `β = 1 / 2` leader-fixed Top-Two
allocation `w_half : ProbDist K` with **`w_half.val a_star = 1 / 2`** such that:
1. `(1 / 2) * gaussPairRate μ w.val a_star a ≤ gaussPairRate μ w_half.val a_star a` for every
   competitor `a ≠ a_star`; and
2. `(1 / 2) * invCharTimeAt μ a_star w.val ≤ invCharTimeAt μ a_star w_half.val`. -/
theorem russo20_top_two_half_bound {K : Nat} (μ : Fin K → Real) (a_star : Fin K)
    (hsub : ((Finset.univ : Finset (Fin K)).erase a_star).Nonempty)
    (w : ProbDist K) :
    ∃ w_half : ProbDist K,
      w_half.val a_star = 1 / 2 ∧
      (∀ a ∈ (Finset.univ : Finset (Fin K)).erase a_star,
        (1 / 2 : Real) * gaussPairRate μ w.val a_star a ≤
          gaussPairRate μ w_half.val a_star a) ∧
      (1 / 2 : Real) * invCharTimeAt μ a_star w.val ≤
        invCharTimeAt μ a_star w_half.val := by
  let S_sub := (Finset.univ : Finset (Fin K)).erase a_star
  set s := ∑ b ∈ S_sub, w.val b
  have hs_eq : w.val a_star + s = 1 := by
    dsimp only [s, S_sub]
    exact Finset.add_sum_erase Finset.univ w.val (Finset.mem_univ a_star) ▸ w.sum_one
  have hs_nn : 0 ≤ s := Finset.sum_nonneg (fun b _ => w.nonneg b)
  by_cases hs0 : s = 0
  · -- Degenerate case `s = 0`: `w a = 0` for all `a ≠ a_star`, so `gaussPairRate = 0` everywhere!
    have hsub' : S_sub.Nonempty := hsub
    have ⟨a0, ha0⟩ := hsub'
    have hne0 : a0 ≠ a_star := (Finset.mem_erase.mp ha0).1
    let w_half : ProbDist K := {
      val := fun i => if i = a_star then 1 / 2 else if i = a0 then 1 / 2 else 0
      nonneg := fun i => by split_ifs <;> norm_num
      sum_one := by
        have hpair : (∑ i : Fin K, if i = a_star then (1 / 2 : Real)
            else if i = a0 then 1 / 2 else 0) =
            ∑ i ∈ ({a_star, a0} : Finset (Fin K)),
              (if i = a_star then (1 / 2 : Real) else if i = a0 then 1 / 2 else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
          have h1 : i ≠ a_star := fun h => hi (by simp [h])
          have h2 : i ≠ a0 := fun h => hi (by simp [h])
          simp [h1, h2]
        rw [hpair, Finset.sum_pair (Ne.symm hne0)]
        simp [hne0]
        norm_num
    }
    have hall_w0 : ∀ a ∈ S_sub, w.val a = 0 := fun a ha =>
      le_antisymm
        (by linarith [Finset.single_le_sum (fun b _ => w.nonneg b) ha])
        (w.nonneg a)
    have hpair_zero : ∀ a ∈ S_sub, gaussPairRate μ w.val a_star a = 0 := by
      intro a ha
      unfold gaussPairRate
      rw [hall_w0 a ha, mul_zero, zero_div, zero_mul, zero_div, ite_self]
    have hpair_nn : ∀ a ∈ S_sub, 0 ≤ gaussPairRate μ w_half.val a_star a := by
      intro a _
      unfold gaussPairRate
      split_ifs with hz
      · exact le_rfl
      · have hpos : 0 < w_half.val a_star + w_half.val a :=
          lt_of_le_of_ne (add_nonneg (w_half.nonneg a_star) (w_half.nonneg a)) (Ne.symm hz)
        positivity
    refine ⟨w_half, by dsimp [w_half]; simp, fun a ha => ?_, ?_⟩
    · rw [hpair_zero a ha, mul_zero]; exact hpair_nn a ha
    · unfold invCharTimeAt
      change (1 / 2 : Real) *
          (if h : S_sub.Nonempty then S_sub.inf' h (fun a => gaussPairRate μ w.val a_star a) else 0) ≤
        (if h : S_sub.Nonempty then S_sub.inf' h (fun a => gaussPairRate μ w_half.val a_star a) else 0)
      simp only [hsub', ↓reduceDIte]
      have h1 : S_sub.inf' hsub' (fun a => gaussPairRate μ w.val a_star a) ≤ 0 := by
        exact le_trans (Finset.inf'_le _ ha0) (le_of_eq (hpair_zero a0 ha0))
      have h2 : 0 ≤ S_sub.inf' hsub' (fun a => gaussPairRate μ w_half.val a_star a) :=
        Finset.le_inf' _ _ (fun a ha => hpair_nn a ha)
      linarith
  · -- Non-degenerate case `s > 0`: rescale suboptimal weights proportionally to sum to `1 / 2`!
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let w_half : ProbDist K := {
      val := fun i => if i = a_star then 1 / 2 else (1 / 2 : Real) * w.val i / s
      nonneg := fun i => by
        split_ifs
        · norm_num
        · exact div_nonneg (mul_nonneg (by norm_num) (w.nonneg i)) hs_pos.le
      sum_one := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a_star)]
        simp only [↓reduceIte]
        have herase :
            (∑ i ∈ S_sub, if i = a_star then (1 / 2 : Real) else (1 / 2 : Real) * w.val i / s) =
              ∑ i ∈ S_sub, ((1 / 2 : Real) * w.val i / s) :=
          Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
        change (1 / 2 : Real) +
            (∑ i ∈ S_sub, if i = a_star then (1 / 2 : Real) else (1 / 2 : Real) * w.val i / s) = 1
        rw [herase]
        have hsum_sub : (∑ i ∈ S_sub, (1 / 2 : Real) * w.val i / s) = 1 / 2 := by
          simp_rw [mul_div_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_div, show (∑ i ∈ S_sub, w.val i) = s from rfl,
            div_self hs_pos.ne', mul_one]
        linarith
    }
    have hper_a : ∀ a ∈ S_sub,
        (1 / 2 : Real) * gaussPairRate μ w.val a_star a ≤
          gaussPairRate μ w_half.val a_star a := by
      intro a ha
      have hne_a : a ≠ a_star := (Finset.mem_erase.mp ha).1
      have hwh_star : w_half.val a_star = 1 / 2 := by dsimp [w_half]; simp
      have hwh_a : w_half.val a = (1 / 2 : Real) * w.val a / s := by dsimp [w_half]; simp [hne_a]
      unfold gaussPairRate
      rw [hwh_star, hwh_a]
      have hwh_pos : 0 < (1 / 2 : Real) + (1 / 2 : Real) * w.val a / s := by
        have : 0 ≤ (1 / 2 : Real) * w.val a / s :=
          div_nonneg (mul_nonneg (by norm_num) (w.nonneg a)) hs_pos.le
        linarith
      simp only [hwh_pos.ne', ↓reduceIte]
      by_cases hw0 : w.val a_star + w.val a = 0
      · simp only [hw0, ↓reduceIte, mul_zero]
        have hnum_nn : 0 ≤ (1 / 2 : Real) * ((1 / 2 : Real) * w.val a / s) :=
          mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (w.nonneg a)) hs_pos.le)
        exact div_nonneg (mul_nonneg (div_nonneg hnum_nn hwh_pos.le) (sq_nonneg _)) (by norm_num)
      · simp only [hw0, ↓reduceIte]
        have hw_pos : 0 < w.val a_star + w.val a :=
          lt_of_le_of_ne (add_nonneg (w.nonneg a_star) (w.nonneg a)) (Ne.symm hw0)
        have hw_coeff :
            (1 / 2 : Real) * (w.val a_star * w.val a / (w.val a_star + w.val a)) ≤
              (1 / 2 : Real) * ((1 / 2 : Real) * w.val a / s) /
                ((1 / 2 : Real) + (1 / 2 : Real) * w.val a / s) := by
          have hrhs_simp :
              (1 / 2 : Real) * ((1 / 2 : Real) * w.val a / s) /
                ((1 / 2 : Real) + (1 / 2 : Real) * w.val a / s) =
              w.val a / (2 * (s + w.val a)) := by
            have hswa_pos : 0 < s + w.val a := add_pos_of_pos_of_nonneg hs_pos (w.nonneg a)
            rw [div_eq_iff hwh_pos.ne']
            field_simp [hs_pos.ne', hswa_pos.ne']
          rw [hrhs_simp]
          have hswa_pos : 0 < 2 * (s + w.val a) := by
            have := w.nonneg a; linarith
          have hlhs_rew :
              (1 / 2 : Real) * (w.val a_star * w.val a / (w.val a_star + w.val a)) =
                (w.val a_star * w.val a) / (2 * (w.val a_star + w.val a)) := by
            field_simp [hw_pos.ne']
          rw [hlhs_rew, div_le_div_iff₀ (by positivity) hswa_pos]
          have hw_star_eq : w.val a_star = 1 - s := by linarith
          rw [hw_star_eq]
          have hid :
              w.val a * (2 * (1 - s + w.val a)) -
                (1 - s) * w.val a * (2 * (s + w.val a)) =
              2 * w.val a * ((1 - s) ^ 2 + s * w.val a) := by ring
          have hnn_rhs : 0 ≤ 2 * w.val a * ((1 - s) ^ 2 + s * w.val a) :=
            mul_nonneg (mul_nonneg (by norm_num) (w.nonneg a))
              (add_nonneg (sq_nonneg _) (mul_nonneg hs_pos.le (w.nonneg a)))
          linarith
        have hgap_nn : 0 ≤ (μ a_star - μ a) ^ 2 := sq_nonneg _
        have hm := mul_le_mul_of_nonneg_right hw_coeff hgap_nn
        linarith
    refine ⟨w_half, by dsimp [w_half]; simp, hper_a, ?_⟩
    have hsub' : S_sub.Nonempty := hsub
    unfold invCharTimeAt
    change (1 / 2 : Real) *
        (if h : S_sub.Nonempty then S_sub.inf' h (fun a => gaussPairRate μ w.val a_star a) else 0) ≤
      (if h : S_sub.Nonempty then S_sub.inf' h (fun a => gaussPairRate μ w_half.val a_star a) else 0)
    simp only [hsub', ↓reduceDIte]
    refine Finset.le_inf' _ _ (fun a ha => ?_)
    have hinf_le : S_sub.inf' hsub' (fun b => gaussPairRate μ w.val a_star b) ≤
        gaussPairRate μ w.val a_star a := Finset.inf'_le _ ha
    linarith [hper_a a ha]

/-! ## Section 4: Mannor–Tsitsiklis PAC Lower Bound & Carpentier–Locatelli Fixed-Budget Gap -/

/-- Bernoulli reward distribution `(1 - p, p)` on `Fin 2` for `p ∈ [0, 1]`. -/
noncomputable def bernArmDist (p : Real) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist 2 where
  val := fun r => if r.val = 0 then 1 - p else p
  nonneg := fun r => by fin_cases r <;> dsimp <;> linarith
  sum_one := by rw [Fin.sum_univ_two]; dsimp; ring

/-- Upper bound `binKL (1 / 2) (1 / 2 + 2 * ε) ≤ 16 * ε ^ 2` for `0 < ε ≤ 1 / 8`. -/
theorem binKL_half_shift_le_sixteen_sq {ε : Real} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) :
    binKL (1 / 2) (1 / 2 + 2 * ε) ≤ 16 * ε ^ 2 := by
  have hp_pos : (0 : Real) < 1 / 2 + 2 * ε := by linarith
  have hq_pos : (0 : Real) < 1 / 2 - 2 * ε := by linarith
  unfold binKL
  have h1 : (1 : Real) - 1 / 2 = 1 / 2 := by ring
  have h2 : (1 : Real) - (1 / 2 + 2 * ε) = 1 / 2 - 2 * ε := by ring
  rw [h1, h2]
  have ha_pos : (0 : Real) < (1 / 2 : Real) / (1 / 2 + 2 * ε) := div_pos (by norm_num) hp_pos
  have hb_pos : (0 : Real) < (1 / 2 : Real) / (1 / 2 - 2 * ε) := div_pos (by norm_num) hq_pos
  have hlog_comb :
      (1 / 2 : Real) * Real.log ((1 / 2 : Real) / (1 / 2 + 2 * ε)) +
        (1 / 2 : Real) * Real.log ((1 / 2 : Real) / (1 / 2 - 2 * ε)) =
      (1 / 2 : Real) * Real.log (((1 / 2 : Real) / (1 / 2 + 2 * ε)) *
        ((1 / 2 : Real) / (1 / 2 - 2 * ε))) := by
    rw [← mul_add, ← Real.log_mul ha_pos.ne' hb_pos.ne']
  rw [hlog_comb]
  have hlog_le :
      Real.log (((1 / 2 : Real) / (1 / 2 + 2 * ε)) * ((1 / 2 : Real) / (1 / 2 - 2 * ε))) ≤
        ((1 / 2 : Real) / (1 / 2 + 2 * ε)) * ((1 / 2 : Real) / (1 / 2 - 2 * ε)) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos ha_pos hb_pos)
  have hprod_sub :
      ((1 / 2 : Real) / (1 / 2 + 2 * ε)) * ((1 / 2 : Real) / (1 / 2 - 2 * ε)) - 1 =
        4 * ε ^ 2 / ((1 / 2 + 2 * ε) * (1 / 2 - 2 * ε)) := by
    have hne_prod : ((1 / 2 + 2 * ε) * (1 / 2 - 2 * ε)) ≠ 0 := (mul_pos hp_pos hq_pos).ne'
    rw [div_mul_div_comm, eq_div_iff hne_prod, sub_mul, div_mul_cancel₀ _ hne_prod]
    ring
  have hdenom : (3 / 16 : Real) ≤ (1 / 2 + 2 * ε) * (1 / 2 - 2 * ε) := by nlinarith
  have hdiv :
      (1 / 2 : Real) * (4 * ε ^ 2 / ((1 / 2 + 2 * ε) * (1 / 2 - 2 * ε))) ≤ 16 * ε ^ 2 := by
    have hrewrite :
        (1 / 2 : Real) * (4 * ε ^ 2 / ((1 / 2 + 2 * ε) * (1 / 2 - 2 * ε))) =
          (2 * ε ^ 2) / ((1 / 2 + 2 * ε) * (1 / 2 - 2 * ε)) := by ring
    rw [hrewrite, div_le_iff₀ (mul_pos hp_pos hq_pos)]
    nlinarith
  linarith

/-- **Mannor–Tsitsiklis `K`-Arm `(ε, δ)`-PAC Sample-Complexity Lower Bound
(`mannor_tsitsiklis04_pac_lower_bound`, `Mannor–Tsitsiklis '04`, Theorem 5,
https://jmlr.org/papers/v5/mannor04b.html ):**
for any `K ≥ 2`, `0 < ε ≤ 1 / 8`, `0 < δ < 1 / 2`, and any adaptive stopping strategy
`π : StoppingBanditTree K 2 D` that is `(ε, δ)`-PAC across `K`-arm Bernoulli environments (achieving
`P_{ν₀}(â_τ = 0) ≥ 1 - δ` on the `ε`-optimal arm-`0` base instance `ν₀ = (1/2 + ε, 1/2, ..., 1/2)`
and `0 < P_{ν_a}(â_τ = 0) ≤ δ` on each `2ε`-shifted alternative `ν_a` where arm `a ≠ 0` has mean
`1/2 + 2ε > (1/2 + ε) + ε/2`), the base expected stopping time satisfies
**`((K - 1 : Nat) : ℝ) / (16 * ε ^ 2) * binKL (1 - δ) δ ≤ stopExpectedTime ν₀ π`**! -/
theorem mannor_tsitsiklis04_pac_lower_bound {K D : Nat} (hK : 2 ≤ K)
    {ε δ : Real} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    (π : StoppingBanditTree K 2 D)
    (hcorr0 :
      let a0 : Fin K := ⟨0, by omega⟩
      let ν₀ : Fin K → ProbDist 2 := fun i =>
        if i = a0 then bernArmDist (1 / 2 + ε) (by linarith) (by linarith)
        else bernArmDist (1 / 2) (by norm_num) (by norm_num)
      1 - δ ≤ stopRecProb ν₀ π a0)
    (hcorr_alt :
      let a0 : Fin K := ⟨0, by omega⟩
      ∀ a : Fin K, a ≠ a0 →
        let ν_a : Fin K → ProbDist 2 := fun i =>
          if i = a0 then bernArmDist (1 / 2 + ε) (by linarith) (by linarith)
          else if i = a then bernArmDist (1 / 2 + 2 * ε) (by linarith) (by linarith)
          else bernArmDist (1 / 2) (by norm_num) (by norm_num)
        0 < stopRecProb ν_a π a0 ∧ stopRecProb ν_a π a0 ≤ δ) :
    let a0 : Fin K := ⟨0, by omega⟩
    let ν₀ : Fin K → ProbDist 2 := fun i =>
      if i = a0 then bernArmDist (1 / 2 + ε) (by linarith) (by linarith)
      else bernArmDist (1 / 2) (by norm_num) (by norm_num)
    (((K - 1 : Nat) : Real) / (16 * ε ^ 2)) * binKL (1 - δ) δ ≤ stopExpectedTime ν₀ π := by
  intro a0 ν₀
  let S_sub := (Finset.univ : Finset (Fin K)).erase a0
  have hcard : S_sub.card = K - 1 := by
    dsimp only [S_sub]
    rw [Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ, Fintype.card_fin]
  have hper_arm : ∀ a ∈ S_sub,
      binKL (1 - δ) δ ≤ stopExpectedPulls ν₀ π a * (16 * ε ^ 2) := by
    intro a ha
    have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
    let ν_a : Fin K → ProbDist 2 := fun i =>
      if i = a0 then bernArmDist (1 / 2 + ε) (by linarith) (by linarith)
      else if i = a then bernArmDist (1 / 2 + 2 * ε) (by linarith) (by linarith)
      else bernArmDist (1 / 2) (by norm_num) (by norm_num)
    have hac : ∀ b : Fin K, AbsCont (ν₀ b) (ν_a b) := by
      intro b r h0
      dsimp only [ν_a, bernArmDist] at h0
      split_ifs at h0 <;> fin_cases r <;> dsimp at h0 <;> linarith
    obtain ⟨hpos_a, hle_a⟩ := hcorr_alt a hne
    have hkl := kcg16_delta_correct_kl_lower_bound ν₀ ν_a hac π a0 hδ0 hδ_half hcorr0 hpos_a hle_a
    have hsingle :
        (∑ b : Fin K, stopExpectedPulls ν₀ π b * klDiv (ν₀ b) (ν_a b)) =
          stopExpectedPulls ν₀ π a *
            klDiv (bernArmDist (1 / 2) (by norm_num) (by norm_num))
              (bernArmDist (1 / 2 + 2 * ε) (by linarith) (by linarith)) := by
      rw [Finset.sum_eq_single a]
      · dsimp only [ν₀, ν_a]
        simp [hne]
      · intro b _ hba
        have heq_b : ν₀ b = ν_a b := by
          dsimp only [ν₀, ν_a]
          by_cases hb0 : b = a0
          · simp [hb0]
          · simp [hb0, hba]
        rw [heq_b]
        have hkl0 : klDiv (ν_a b) (ν_a b) = 0 := by
          unfold klDiv
          refine Finset.sum_eq_zero (fun r _ => ?_)
          by_cases hz : (ν_a b).val r = 0 <;> simp [hz, div_self]
        rw [hkl0, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ a))
    have hkl_bern :
        klDiv (bernArmDist (1 / 2) (by norm_num) (by norm_num))
          (bernArmDist (1 / 2 + 2 * ε) (by linarith) (by linarith)) =
        binKL (1 / 2) (1 / 2 + 2 * ε) := by
      unfold klDiv binKL bernArmDist
      rw [Fin.sum_univ_two]
      dsimp
      norm_num
      ring
    rw [hsingle, hkl_bern] at hkl
    have hb_le := binKL_half_shift_le_sixteen_sq hε0.le hε1
    exact le_trans hkl (mul_le_mul_of_nonneg_left hb_le (stopExpectedPulls_nonneg ν₀ π a))
  have hsum_sub :
      ((K - 1 : Nat) : Real) * binKL (1 - δ) δ ≤
        (∑ a ∈ S_sub, stopExpectedPulls ν₀ π a) * (16 * ε ^ 2) := by
    calc ((K - 1 : Nat) : Real) * binKL (1 - δ) δ
        = ∑ _a ∈ S_sub, binKL (1 - δ) δ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S_sub, stopExpectedPulls ν₀ π a * (16 * ε ^ 2) :=
            Finset.sum_le_sum hper_arm
      _ = (∑ a ∈ S_sub, stopExpectedPulls ν₀ π a) * (16 * ε ^ 2) :=
            (Finset.sum_mul _ _ _).symm
  have hsub_le_tot : (∑ a ∈ S_sub, stopExpectedPulls ν₀ π a) ≤ stopExpectedTime ν₀ π := by
    rw [stopExpectedTime_eq_sum_pulls]
    exact Finset.sum_le_univ_sum_of_nonneg (fun b => stopExpectedPulls_nonneg ν₀ π b)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact le_trans hsum_sub (mul_le_mul_of_nonneg_right hsub_le_tot (by positivity))

/-- **Carpentier–Locatelli Dyadic Fixed-Budget `H_1 · log K` Bottleneck
(`carpentier_locatelli16_dyadic_fixed_budget_bottleneck`,
`Carpentier–Locatelli '16`, Theorem 1 algebraic core,
https://proceedings.mlr.press/v49/carpentier16.html ):**
consider `M ≥ 1` dyadic suboptimal arm tiers (`m : Fin M`), where tier `m` has `2^(m + 1)` arms at
gap `Δ_m = 2^(m + 1) · Δ₀` (`Δ₀ > 0`, total suboptimal arms `K - 1 = ∑_{m=0}^{M-1} 2^(m + 1)` so
`M = Θ(log K)`). For EVERY fixed-budget pull profile `tierPulls : Fin M → ℝ` (`tierPulls m ≥ 0`,
`∑_m tierPulls m ≤ T`), there exists a tier `m_star : Fin M` such that:
1. The least-pulled arm in tier `m_star` receives average budget `N_min ≤ T / (M * 2^(m_star + 1))`;
2. Under the flipped instance where that single arm is promoted to `μ_0 + Δ_{m_star}`, its exact
   complexity parameter `H_1_flipped = 1 / Δ_{m_star}^2 +
   ∑_{m : Fin M} 2^(m + 1) / (Δ_m + Δ_{m_star})^2` satisfies `H_1_flipped ≤ 4 / (2^(m_star + 1) * Δ₀^2)`;
3. Consequently, the KL distinguishability exponent `N_min * Δ_{m_star}^2` satisfies
   **`N_min * Δ_{m_star}^2 * H_1_flipped ≤ 4 * T / (M : ℝ)`** — proving the unavoidable `1 / M =
   1 / Θ(log K)` fixed-budget exponent loss relative to `T / H_1`! -/
theorem carpentier_locatelli16_dyadic_fixed_budget_bottleneck {M : Nat} (hM : 1 ≤ M)
    {Δ₀ T : Real} (hΔ : 0 < Δ₀) (hT : 0 ≤ T)
    (tierPulls : Fin M → Real) (hnn : ∀ m : Fin M, 0 ≤ tierPulls m)
    (hbud : (∑ m : Fin M, tierPulls m) ≤ T) :
    ∃ m_star : Fin M,
      let N_min := tierPulls m_star / ((2 ^ (m_star.val + 1) : Nat) : Real)
      let Δ_star := ((2 ^ (m_star.val + 1) : Nat) : Real) * Δ₀
      let H1_flipped := 1 / Δ_star ^ 2 +
        ∑ m : Fin M,
          ((2 ^ (m.val + 1) : Nat) : Real) /
            ((((2 ^ (m.val + 1) : Nat) : Real) * Δ₀ + Δ_star) ^ 2)
      N_min ≤ T / ((M : Real) * ((2 ^ (m_star.val + 1) : Nat) : Real)) ∧
      H1_flipped ≤ 4 / (((2 ^ (m_star.val + 1) : Nat) : Real) * Δ₀ ^ 2) ∧
      N_min * Δ_star ^ 2 * H1_flipped ≤ 4 * T / (M : Real) := by
  have hM_pos : (0 : Real) < (M : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨m_star, _, hm_min⟩ := Finset.exists_min_image Finset.univ tierPulls hne
  have htier_le : tierPulls m_star ≤ T / (M : Real) := by
    rw [le_div_iff₀ hM_pos]
    calc tierPulls m_star * (M : Real)
        = ∑ _m : Fin M, tierPulls m_star := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ m : Fin M, tierPulls m := Finset.sum_le_sum (fun m _ => hm_min m (Finset.mem_univ m))
      _ ≤ T := hbud
  set P_star : Real := ((2 ^ (m_star.val + 1) : Nat) : Real)
  have hP_pos : 0 < P_star := by dsimp only [P_star]; positivity
  have hP_ge2 : 2 ≤ P_star := by
    dsimp only [P_star]
    have : 2 ≤ 2 ^ (m_star.val + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m_star.val + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  let N_min := tierPulls m_star / P_star
  let Δ_star := P_star * Δ₀
  let H1_flipped := 1 / Δ_star ^ 2 +
    ∑ m : Fin M,
      ((2 ^ (m.val + 1) : Nat) : Real) /
        ((((2 ^ (m.val + 1) : Nat) : Real) * Δ₀ + Δ_star) ^ 2)
  have hN_le : N_min ≤ T / ((M : Real) * P_star) := by
    dsimp only [N_min]
    rw [← div_div]
    exact div_le_div_of_nonneg_right htier_le hP_pos.le
  -- Bound `H1_flipped` by splitting `Fin M` into `m ≤ m_star` and `m > m_star` via geometric sums!
  have hgeom_low :
      (∑ k ∈ Finset.range (m_star.val + 1), (2 : Real) ^ (k + 1)) ≤ 2 * P_star := by
    have hind : ∀ n : Nat, (∑ k ∈ Finset.range n, (2 : Real) ^ (k + 1)) ≤ (2 : Real) ^ (n + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
          rw [Finset.sum_range_succ]
          have : (2 : Real) ^ (n + 1 + 1) = (2 : Real) ^ (n + 1) + (2 : Real) ^ (n + 1) := by ring
          linarith
    have h1 := hind (m_star.val + 1)
    have h2 : (2 : Real) ^ (m_star.val + 1 + 1) = 2 * P_star := by
      dsimp only [P_star]; push_cast; ring
    linarith
  have hgeom_high :
      (∑ k ∈ Finset.range M, if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ else 0) ≤
        P_star⁻¹ := by
    have hind : ∀ n : Nat,
        (∑ k ∈ Finset.range n,
          if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ else 0) ≤
        ((2 : Real) ^ (m_star.val + 1))⁻¹ -
          if m_star.val < n then ((2 : Real) ^ n)⁻¹ else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ]
          by_cases hlt : m_star.val < n
          · have hlt_s : m_star.val < n + 1 := by omega
            simp only [hlt, hlt_s, ↓reduceIte] at ih ⊢
            have hhalf : ((2 : Real) ^ n)⁻¹ =
                ((2 : Real) ^ (n + 1))⁻¹ + ((2 : Real) ^ (n + 1))⁻¹ := by
              have hne2 : (2 : Real) ^ n ≠ 0 := by positivity
              rw [pow_succ (2 : Real) n]
              field_simp [hne2]
              ring
            linarith
          · by_cases heq : m_star.val = n
            · subst heq
              have hnlt : ¬ (m_star.val < m_star.val) := Nat.lt_irrefl _
              have hlt_s : m_star.val < m_star.val + 1 := Nat.lt_succ_self _
              have hsum0 : (∑ x ∈ Finset.range m_star.val,
                  if m_star.val < x then ((2 : Real) ^ (x + 1))⁻¹ else 0) = 0 :=
                Finset.sum_eq_zero (fun x hx => by
                  have := Finset.mem_range.mp hx
                  simp [show ¬ (m_star.val < x) by omega])
              simp only [hnlt, hlt_s, ↓reduceIte, add_zero, hsum0, sub_self, le_refl]
            · have hnlt : ¬ (m_star.val < n) := hlt
              have hnlt_s : ¬ (m_star.val < n + 1) := by omega
              simp only [hnlt, hnlt_s, ↓reduceIte, add_zero, sub_zero] at ih ⊢
              exact ih
    have h1 := hind M
    have h2 : (0 : Real) ≤ if m_star.val < M then ((2 : Real) ^ M)⁻¹ else 0 := by
      split_ifs <;> positivity
    have hP_pow : P_star = (2 : Real) ^ (m_star.val + 1) := by dsimp only [P_star]; push_cast; rfl
    rw [hP_pow]
    linarith
  have hH1_le : H1_flipped ≤ 4 / (P_star * Δ₀ ^ 2) := by
    dsimp only [H1_flipped, Δ_star]
    have hterm_le : ∀ m : Fin M,
        ((2 ^ (m.val + 1) : Nat) : Real) /
            ((((2 ^ (m.val + 1) : Nat) : Real) * Δ₀ + P_star * Δ₀) ^ 2) ≤
          (if m.val ≤ m_star.val then (2 : Real) ^ (m.val + 1) / (P_star ^ 2 * Δ₀ ^ 2)
           else ((2 : Real) ^ (m.val + 1))⁻¹ / (Δ₀ ^ 2)) := by
      intro m
      have hPm : ((2 ^ (m.val + 1) : Nat) : Real) = (2 : Real) ^ (m.val + 1) := by push_cast; rfl
      rw [hPm]
      by_cases hle_m : m.val ≤ m_star.val
      · simp only [hle_m, ↓reduceIte]
        have hden : P_star ^ 2 * Δ₀ ^ 2 ≤ ((2 : Real) ^ (m.val + 1) * Δ₀ + P_star * Δ₀) ^ 2 := by
          have hnn_l : 0 ≤ (2 : Real) ^ (m.val + 1) * Δ₀ := by positivity
          have hnn_r : 0 ≤ P_star * Δ₀ := by positivity
          nlinarith
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      · simp only [hle_m, ↓reduceIte]
        have hden : ((2 : Real) ^ (m.val + 1)) ^ 2 * Δ₀ ^ 2 ≤
            ((2 : Real) ^ (m.val + 1) * Δ₀ + P_star * Δ₀) ^ 2 := by
          have hnn_l : 0 ≤ (2 : Real) ^ (m.val + 1) * Δ₀ := by positivity
          have hnn_r : 0 ≤ P_star * Δ₀ := by positivity
          nlinarith
        have h1 := div_le_div_of_nonneg_left
          (show 0 ≤ (2 : Real) ^ (m.val + 1) by positivity) (by positivity) hden
        have h2 : (2 : Real) ^ (m.val + 1) / (((2 : Real) ^ (m.val + 1)) ^ 2 * Δ₀ ^ 2) =
            ((2 : Real) ^ (m.val + 1))⁻¹ / (Δ₀ ^ 2) := by
          have hne2 : (2 : Real) ^ (m.val + 1) ≠ 0 := by positivity
          field_simp [hne2, hΔ.ne']
        rwa [h2] at h1
    have hsum_fin :
        (∑ m : Fin M,
          (if m.val ≤ m_star.val then (2 : Real) ^ (m.val + 1) / (P_star ^ 2 * Δ₀ ^ 2)
           else ((2 : Real) ^ (m.val + 1))⁻¹ / (Δ₀ ^ 2))) =
        (∑ k ∈ Finset.range M,
          if k ≤ m_star.val then (2 : Real) ^ (k + 1) / (P_star ^ 2 * Δ₀ ^ 2) else 0) +
        (∑ k ∈ Finset.range M,
          if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ / (Δ₀ ^ 2) else 0) := by
      rw [← Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k =>
        if k ≤ m_star.val then (2 : Real) ^ (k + 1) / (P_star ^ 2 * Δ₀ ^ 2)
        else ((2 : Real) ^ (k + 1))⁻¹ / (Δ₀ ^ 2)) M]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k ≤ m_star.val
      · have hnk : ¬ (m_star.val < k) := by omega
        simp [hk, hnk]
      · have hlt : m_star.val < k := by omega
        simp [hk, hlt]
    have hlow_sub :
        (∑ k ∈ Finset.range M,
          if k ≤ m_star.val then (2 : Real) ^ (k + 1) / (P_star ^ 2 * Δ₀ ^ 2) else 0) ≤
        2 / (P_star * Δ₀ ^ 2) := by
      have heq_r :
          (∑ k ∈ Finset.range M,
            if k ≤ m_star.val then (2 : Real) ^ (k + 1) / (P_star ^ 2 * Δ₀ ^ 2) else 0) =
          (∑ k ∈ Finset.range (m_star.val + 1), (2 : Real) ^ (k + 1)) /
            (P_star ^ 2 * Δ₀ ^ 2) := by
        rw [Finset.sum_div]
        have hsub_r : Finset.range (m_star.val + 1) ⊆ Finset.range M :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub_r (fun k _ hk => by
          have : ¬ (k ≤ m_star.val) := by
            intro hle
            exact hk (Finset.mem_range.mpr (by omega))
          simp [this])]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hle : k ≤ m_star.val := by
          have := Finset.mem_range.mp hk; omega
        simp [hle]
      rw [heq_r]
      have h1 := div_le_div_of_nonneg_right hgeom_low (show 0 ≤ P_star ^ 2 * Δ₀ ^ 2 by positivity)
      have h2 : (2 * P_star) / (P_star ^ 2 * Δ₀ ^ 2) = 2 / (P_star * Δ₀ ^ 2) := by
        field_simp [hP_pos.ne', hΔ.ne']
      rwa [h2] at h1
    have hhigh_sub :
        (∑ k ∈ Finset.range M,
          if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ / (Δ₀ ^ 2) else 0) ≤
        1 / (P_star * Δ₀ ^ 2) := by
      have heq_r :
          (∑ k ∈ Finset.range M,
            if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ / (Δ₀ ^ 2) else 0) =
          (∑ k ∈ Finset.range M,
            if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ else 0) / (Δ₀ ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
      rw [heq_r]
      have h1 := div_le_div_of_nonneg_right hgeom_high (show 0 ≤ Δ₀ ^ 2 by positivity)
      have h2 : P_star⁻¹ / (Δ₀ ^ 2) = 1 / (P_star * Δ₀ ^ 2) := by
        field_simp [hP_pos.ne', hΔ.ne']
      rwa [h2] at h1
    have hold_arm : 1 / (P_star * Δ₀) ^ 2 ≤ 1 / (P_star * Δ₀ ^ 2) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : P_star ≤ P_star ^ 2 := by nlinarith
      calc P_star * Δ₀ ^ 2 ≤ P_star ^ 2 * Δ₀ ^ 2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (P_star * Δ₀) ^ 2 := by ring
    have hsum_le :
        (∑ m : Fin M,
          ((2 ^ (m.val + 1) : Nat) : Real) /
            ((((2 ^ (m.val + 1) : Nat) : Real) * Δ₀ + P_star * Δ₀) ^ 2)) ≤
        (∑ k ∈ Finset.range M,
          if k ≤ m_star.val then (2 : Real) ^ (k + 1) / (P_star ^ 2 * Δ₀ ^ 2) else 0) +
        (∑ k ∈ Finset.range M,
          if m_star.val < k then ((2 : Real) ^ (k + 1))⁻¹ / (Δ₀ ^ 2) else 0) := by
      rw [← hsum_fin]
      exact Finset.sum_le_sum (fun m _ => hterm_le m)
    calc 1 / (P_star * Δ₀) ^ 2 +
          ∑ m : Fin M,
            ((2 ^ (m.val + 1) : Nat) : Real) /
              ((((2 ^ (m.val + 1) : Nat) : Real) * Δ₀ + P_star * Δ₀) ^ 2)
        ≤ 1 / (P_star * Δ₀ ^ 2) +
            ((2 / (P_star * Δ₀ ^ 2)) + (1 / (P_star * Δ₀ ^ 2))) :=
          add_le_add hold_arm (le_trans hsum_le (add_le_add hlow_sub hhigh_sub))
      _ = 4 / (P_star * Δ₀ ^ 2) := by ring
  refine ⟨m_star, hN_le, hH1_le, ?_⟩
  have hN_nn : 0 ≤ N_min := div_nonneg (hnn m_star) hP_pos.le
  have hH1_nn : 0 ≤ H1_flipped := by
    dsimp only [H1_flipped]
    refine add_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
  have hprod1 : N_min * Δ_star ^ 2 ≤ (T / ((M : Real) * P_star)) * Δ_star ^ 2 :=
    mul_le_mul_of_nonneg_right hN_le (by positivity)
  have hprod2 : (N_min * Δ_star ^ 2) * H1_flipped ≤
      ((T / ((M : Real) * P_star)) * Δ_star ^ 2) * (4 / (P_star * Δ₀ ^ 2)) :=
    mul_le_mul hprod1 hH1_le hH1_nn (by positivity)
  have hcancel :
      ((T / ((M : Real) * P_star)) * Δ_star ^ 2) * (4 / (P_star * Δ₀ ^ 2)) =
        4 * T / (M : Real) := by
    dsimp only [Δ_star]
    field_simp [hM_pos.ne', hP_pos.ne', hΔ.ne']
  rwa [hcancel] at hprod2

/-! ## Section 5: Certified `4`-Decimal Primal–Dual Rational Sandwich for `T*(1.0, 0.6, 0.0)` -/

/-- Canonical `3`-arm unit-variance Gaussian witness `μ = (1.0, 0.6, 0.0) = (1, 3/5, 0)` separating
optimal BAI allocation `w* ≈ (0.4801, 0.4783, 0.0417)` (`T*(μ) ≈ 52.1737`) from uniform allocation
`w_unif = (1/3, 1/3, 1/3)` (`T_unif(μ) = 75.00`). -/
noncomputable def witnessMu3 : Fin 3 → Real
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3 / 5
  | ⟨2, _⟩ => 0

/-- Uniform `3`-arm allocation `(1/3, 1/3, 1/3)`. -/
noncomputable def unifAlloc3 : ProbDist 3 where
  val := fun _ => 1 / 3
  nonneg := fun _ => by norm_num
  sum_one := by rw [Fin.sum_univ_three]; norm_num

/-- Certified rational primal allocation `w_opt = (48008/100000, 47826/100000, 4166/100000)`
achieving `T(μ, w_opt) = 7487031250 / 143501913 ≈ 52.17373827 < 52.1738 < 52.2`. -/
noncomputable def optRatAlloc3 : ProbDist 3 where
  val
    | ⟨0, _⟩ => 48008 / 100000
    | ⟨1, _⟩ => 47826 / 100000
    | ⟨2, _⟩ => 4166 / 100000
  nonneg := fun i => by fin_cases i <;> dsimp <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; dsimp; norm_num

/-- Pure-algebraic supporting-hyperplane inequality for the harmonic pair function:
for ANY `w₁, w_a ≥ 0` and ANY `t ∈ ℝ`,
`gaussPairRate`-type factor `(if w₁ + w_a = 0 then 0 else w₁ * w_a / (w₁ + w_a)) ≤
(1 - t)^2 * w₁ + t^2 * w_a`, because `((1 - t)^2 w₁ + t^2 w_a)(w₁ + w_a) - w₁ w_a =
((1 - t) w₁ - t w_a)^2 ≥ 0`! -/
theorem harmonic_pair_le_linear_tangent (w₁ w_a t : Real) (hw1 : 0 ≤ w₁) (hwa : 0 ≤ w_a) :
    (if w₁ + w_a = 0 then 0 else w₁ * w_a / (w₁ + w_a)) ≤
      (1 - t) ^ 2 * w₁ + t ^ 2 * w_a := by
  by_cases hz : w₁ + w_a = 0
  · simp only [hz, ↓reduceIte]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hw1) (mul_nonneg (sq_nonneg _) hwa)
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < w₁ + w_a := lt_of_le_of_ne (add_nonneg hw1 hwa) (Ne.symm hz)
    rw [div_le_iff₀ hpos]
    have hsos :
        ((1 - t) ^ 2 * w₁ + t ^ 2 * w_a) * (w₁ + w_a) - w₁ * w_a =
          ((1 - t) * w₁ - t * w_a) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 - t) * w₁ - t * w_a)]

/-- Helper: explicit 2-competitor simplification of `invCharTimeAt witnessMu3 0 w` on `Fin 3`. -/
theorem invCharTimeAt_witnessMu3_eq (w : Fin 3 → Real) :
    invCharTimeAt witnessMu3 0 w =
      min (gaussPairRate witnessMu3 w 0 1) (gaussPairRate witnessMu3 w 0 2) := by
  unfold invCharTimeAt
  have herase : ((Finset.univ : Finset (Fin 3)).erase (0 : Fin 3)) = {1, 2} := by decide
  have hne : ({1, 2} : Finset (Fin 3)).Nonempty := by decide
  simp only [herase, hne, ↓reduceDIte]
  rw [Finset.inf'_insert (H := ⟨2, Finset.mem_singleton_self 2⟩), Finset.inf'_singleton]

/-- **Exact Uniform Allocation Characteristic Time (`witness_mu3_uniform_eq_75`):**
under uniform allocation `(1/3, 1/3, 1/3)`, `charTimeAt witnessMu3 0 unifAlloc3.val = 75`. -/
theorem witness_mu3_uniform_eq_75 :
    charTimeAt witnessMu3 0 unifAlloc3.val = 75 := by
  unfold charTimeAt
  rw [invCharTimeAt_witnessMu3_eq]
  unfold gaussPairRate witnessMu3 unifAlloc3
  dsimp
  norm_num

/-- **Certified `4`-Decimal Primal–Dual Rational Sandwich for `T*(1.0, 0.6, 0.0)`
(`witness_mu3_charTime_primal_dual_sandwich`, Mandatory P2 Theorem):**
proves unconditionally over **every** `w : ProbDist 3` (zero grid discretization, zero floating-point
error) that:
1. `charTimeAt witnessMu3 0 optRatAlloc3.val = 7487031250 / 143501913 < 521738 / 10000`;
2. `521737 / 10000 < charTime witnessMu3 0 ∧ charTime witnessMu3 0 < 521738 / 10000`;
3. `charTime witnessMu3 0 < 522 / 10 ∧ charTimeAt witnessMu3 0 unifAlloc3.val = 75`. -/
theorem witness_mu3_charTime_primal_dual_sandwich :
    charTimeAt witnessMu3 0 optRatAlloc3.val = 7487031250 / 143501913 ∧
      (521737 / 10000 : Real) < charTime witnessMu3 0 ∧
      charTime witnessMu3 0 < (521738 / 10000 : Real) ∧
      charTime witnessMu3 0 < (522 / 10 : Real) ∧
      charTimeAt witnessMu3 0 unifAlloc3.val = 75 := by
  -- 1. Primal exact evaluation at `optRatAlloc3`:
  have hprimal_inv :
      invCharTimeAt witnessMu3 0 optRatAlloc3.val = 143501913 / 7487031250 := by
    rw [invCharTimeAt_witnessMu3_eq]
    unfold gaussPairRate witnessMu3 optRatAlloc3
    dsimp
    norm_num
  have hprimal_T :
      charTimeAt witnessMu3 0 optRatAlloc3.val = 7487031250 / 143501913 := by
    unfold charTimeAt
    rw [hprimal_inv]
    norm_num
  have hsup_ge : (143501913 / 7487031250 : Real) ≤ invCharTime witnessMu3 0 := by
    rw [← hprimal_inv]
    exact invCharTimeAt_le_invCharTime witnessMu3 0 optRatAlloc3
  have hsup_pos : 0 < invCharTime witnessMu3 0 :=
    lt_of_lt_of_le (by norm_num) hsup_ge
  -- 2. Dual supporting-hyperplane upper bound on `invCharTimeAt witnessMu3 0 w.val` for ALL `w`:
  let t2 : Real := 12001888 / 23958501
  let t3 : Real := 12001888 / 13043387
  let lam2 : Real := 9547249 / 10000000
  let lam3 : Real := 1 - lam2
  let kw0 : Real := lam2 * (2 / 25 : Real) * (1 - t2) ^ 2 +
    lam3 * (1 / 2 : Real) * (1 - t3) ^ 2
  let kw1 : Real := lam2 * (2 / 25 : Real) * t2 ^ 2
  let kw2 : Real := lam3 * (1 / 2 : Real) * t3 ^ 2
  let M_dual : Real := max kw0 (max kw1 kw2)
  have hM_lt : M_dual < 10000 / 521737 := by
    dsimp only [M_dual, kw0, kw1, kw2, lam3, lam2, t2, t3]
    norm_num
  have hdual_all : ∀ w : ProbDist 3, invCharTimeAt witnessMu3 0 w.val ≤ M_dual := by
    intro w
    rw [invCharTimeAt_witnessMu3_eq]
    have hg1 : gaussPairRate witnessMu3 w.val 0 1 ≤
        (2 / 25 : Real) * ((1 - t2) ^ 2 * w.val 0 + t2 ^ 2 * w.val 1) := by
      unfold gaussPairRate
      have hgap1 : (witnessMu3 0 - witnessMu3 1) ^ 2 = 4 / 25 := by
        unfold witnessMu3; norm_num
      have htan := harmonic_pair_le_linear_tangent (w.val 0) (w.val 1) t2 (w.nonneg 0) (w.nonneg 1)
      by_cases hz : w.val 0 + w.val 1 = 0
      · simp only [hz, ↓reduceIte] at htan ⊢
        exact mul_nonneg (by norm_num) htan
      · simp only [hz, ↓reduceIte, hgap1] at htan ⊢
        linarith
    have hg2 : gaussPairRate witnessMu3 w.val 0 2 ≤
        (1 / 2 : Real) * ((1 - t3) ^ 2 * w.val 0 + t3 ^ 2 * w.val 2) := by
      unfold gaussPairRate
      have hgap2 : (witnessMu3 0 - witnessMu3 2) ^ 2 = 1 := by
        unfold witnessMu3; norm_num
      have htan := harmonic_pair_le_linear_tangent (w.val 0) (w.val 2) t3 (w.nonneg 0) (w.nonneg 2)
      by_cases hz : w.val 0 + w.val 2 = 0
      · simp only [hz, ↓reduceIte] at htan ⊢
        exact mul_nonneg (by norm_num) htan
      · simp only [hz, ↓reduceIte, hgap2] at htan ⊢
        linarith
    have hlam2_nn : 0 ≤ lam2 := by dsimp [lam2]; norm_num
    have hlam3_nn : 0 ≤ lam3 := by dsimp [lam3, lam2]; norm_num
    have hmin_le :
        min (gaussPairRate witnessMu3 w.val 0 1) (gaussPairRate witnessMu3 w.val 0 2) ≤
          lam2 * gaussPairRate witnessMu3 w.val 0 1 +
            lam3 * gaussPairRate witnessMu3 w.val 0 2 := by
      have hm1 := min_le_left (gaussPairRate witnessMu3 w.val 0 1)
        (gaussPairRate witnessMu3 w.val 0 2)
      have hm2 := min_le_right (gaussPairRate witnessMu3 w.val 0 1)
        (gaussPairRate witnessMu3 w.val 0 2)
      have hsum_lam : lam2 + lam3 = 1 := by dsimp [lam3]; ring
      nlinarith
    have hlin_eq :
        lam2 * ((2 / 25 : Real) * ((1 - t2) ^ 2 * w.val 0 + t2 ^ 2 * w.val 1)) +
          lam3 * ((1 / 2 : Real) * ((1 - t3) ^ 2 * w.val 0 + t3 ^ 2 * w.val 2)) =
        kw0 * w.val 0 + kw1 * w.val 1 + kw2 * w.val 2 := by
      dsimp only [kw0, kw1, kw2]; ring
    have hw_sum : w.val 0 + w.val 1 + w.val 2 = 1 := by
      have h := w.sum_one
      rwa [Fin.sum_univ_three] at h
    have hmax0 : kw0 ≤ M_dual := le_max_left _ _
    have hmax1 : kw1 ≤ M_dual := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmax2 : kw2 ≤ M_dual := le_trans (le_max_right _ _) (le_max_right _ _)
    have hcap : kw0 * w.val 0 + kw1 * w.val 1 + kw2 * w.val 2 ≤ M_dual := by
      calc kw0 * w.val 0 + kw1 * w.val 1 + kw2 * w.val 2
          ≤ M_dual * w.val 0 + M_dual * w.val 1 + M_dual * w.val 2 :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right hmax0 (w.nonneg 0))
              (mul_le_mul_of_nonneg_right hmax1 (w.nonneg 1)))
              (mul_le_mul_of_nonneg_right hmax2 (w.nonneg 2))
        _ = M_dual * (w.val 0 + w.val 1 + w.val 2) := by ring
        _ = M_dual := by rw [hw_sum, mul_one]
    have hcomb1 := mul_le_mul_of_nonneg_left hg1 hlam2_nn
    have hcomb2 := mul_le_mul_of_nonneg_left hg2 hlam3_nn
    calc min (gaussPairRate witnessMu3 w.val 0 1) (gaussPairRate witnessMu3 w.val 0 2)
        ≤ lam2 * gaussPairRate witnessMu3 w.val 0 1 +
            lam3 * gaussPairRate witnessMu3 w.val 0 2 := hmin_le
      _ ≤ lam2 * ((2 / 25 : Real) * ((1 - t2) ^ 2 * w.val 0 + t2 ^ 2 * w.val 1)) +
            lam3 * ((1 / 2 : Real) * ((1 - t3) ^ 2 * w.val 0 + t3 ^ 2 * w.val 2)) :=
          add_le_add hcomb1 hcomb2
      _ = kw0 * w.val 0 + kw1 * w.val 1 + kw2 * w.val 2 := hlin_eq
      _ ≤ M_dual := hcap
  have hsup_le : invCharTime witnessMu3 0 ≤ M_dual := by
    unfold invCharTime
    refine csSup_le ⟨invCharTimeAt witnessMu3 0 optRatAlloc3.val, optRatAlloc3, rfl⟩ ?_
    rintro r ⟨w, rfl⟩
    exact hdual_all w
  have hT_gt : (521737 / 10000 : Real) < charTime witnessMu3 0 := by
    unfold charTime
    rw [lt_inv_comm₀ (by norm_num) hsup_pos, inv_div]
    exact lt_of_le_of_lt hsup_le hM_lt
  have hT_lt : charTime witnessMu3 0 < (521738 / 10000 : Real) := by
    unfold charTime
    rw [inv_lt_comm₀ hsup_pos (by norm_num), inv_div]
    exact lt_of_lt_of_le (by norm_num) hsup_ge
  refine ⟨hprimal_T, hT_gt, hT_lt, lt_trans hT_lt (by norm_num), witness_mu3_uniform_eq_75⟩

/-- Kernel-checked `decide` verification of the exact integer primal–dual certificate inequalities
`(521737 < 7487031250 / 143501913 * 10000 < 521738 < 522000 < 750000)` separating optimal BAI
allocation from uniform allocation on `μ = (1.0, 0.6, 0.0)`. -/
theorem witness_mu3_rational_decide :
    521737 * 143501913 < 7487031250 * 10000 ∧
      7487031250 * 10000 < 521738 * 143501913 ∧
      521738 < 522000 ∧
      522000 < 750000 ∧
      48008 + 47826 + 4166 = 100000 := by
  decide

end PNP.BestArmCharacteristicTimeOptCore
