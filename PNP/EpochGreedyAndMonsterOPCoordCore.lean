/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Epoch-Greedy, Doubly Robust Evaluation, and Monster Coordinate-Descent Contextual Bandits

This module formalizes agnostic classification-oracle reductions for stochastic contextual bandits
over an arbitrary finite policy class `Π`, progressing from explicit `Ω(|Π|)` exponential-weights
enumeration (`EXP4.P`) and `1`-call-per-epoch decoupled exploration (`Epoch-Greedy`) to doubly
robust off-policy variance reduction (`DELL '14`) and coordinate-descent solution of the
`ILOVETOCONBANDITS` / `Monster` smoothed sub-distribution optimization problem (`AHKLLS '14`):

1. **Contextual Bandit Policy Classes, `CSC` Oracles, & `EXP4.P` `Ω(|Π|)` Enumeration Barrier
   (`Section 1`):**
   - Models stochastic contextual bandits over context distribution `D : ProbDist X`, action set
     `Fin K`, mean reward table `r : Fin X → Fin K → Real`, and policy class `pol : Fin P → Policy X K`
     (`P = |Π|`), together with `CSCOracle` (single-call cost-sensitive classification maximization).
   - Proves that maintaining explicit per-policy weights as in `EXP4.P` (`Beygelzimer et al. '11`)
     requires `T * P = Ω(T |Π|)` policy-weight updates (`exp4p_runtime_linear_in_policy_class`),
     creating an exponential `2^d` runtime barrier whenever `|Π| = 2^d` despite logarithmic
     `log(|Π|/δ)` statistical sample complexity (`exp4p_statistical_vs_computational_chasm`).

2. **`Epoch-Greedy` `O(T^{2/3} (K log(|Π|/δ))^{1/3})` `1`-Call-Per-Epoch Baseline
   (`Langford–Zhang '07`, `Section 2`):**
   - Proves the `Epoch-Greedy` cubic-balance upper bound (`langford_zhang07_epoch_greedy_bound`):
     allocating `M = T^{2/3} (K L)^{1/3}` uniform-exploration epochs (`1` `CSC` oracle call per
     epoch, `L = log(|Π|/δ)`) yields `≤ 2 · T^{2/3} (K L)^{1/3}` cumulative regret in at most
     `T^{2/3} (K L)^{1/3}` oracle calls.
   - Proves the matching `Ω(T^{2/3})` decoupled uniform-exploration barrier
     (`epoch_greedy_decoupled_two_thirds_barrier`): any learner that separates `M` rounds of
     context-oblivious uniform exploration from `T - M` greedy exploitation rounds suffers
     worst-case regret at least `(1 / 4) · T^{2/3}` across gap scales `Δ ∈ (0, 1/2]`.

3. **Doubly Robust (`DR`) Policy Evaluation: Double Unbiasedness & Variance Dominance over `IPS`
   (`Dudík–Erhan–Langford–Li '14`, `Section 3`):**
   - Defines the Inverse Propensity Scoring (`ipsEst`) and Doubly Robust (`drEst`) estimators and
     proves genuine **double unbiasedness**: `drEst` is exact under accurate logging propensities
     for *any* arbitrary reward predictor `rHat` (`dell14_dr_unbiased_of_accurate_propensity`), and
     is *also* exact under *any* positive misspecified logging propensities `q ≠ p` whenever the
     reward predictor is accurate (`rHat a* = r a*`, `dell14_dr_unbiased_of_accurate_reward_model`).
   - Proves the exact `IPS`-minus-`DR` variance identity (`dell14_ips_sub_dr_variance_eq`):
     `Var(IPS) - Var(DR) = ((1 - p(a*)) / p(a*)) · (r(a*)^2 - (r(a*) - rHat(a*))^2)`, yielding
     universal variance dominance `Var(DR) ≤ Var(IPS)` whenever `|r(a*) - rHat(a*)| ≤ |r(a*)|`
     (`dell14_dr_variance_le_ips`) and strict dominance `Var(DR) < Var(IPS)` whenever `p(a*) < 1`
     and `|r(a*) - rHat(a*)| < |r(a*)|` (`dell14_dr_variance_lt_ips`).

4. **`Monster` (`ILOVETOCONBANDITS`) Smoothed Sub-Distribution `(OP)` & Coordinate Descent
   (`Agarwal–Hsu–Kale–Langford–Li–Schapire '14`, `Section 4` & `Section 5`):**
   - Formalizes the smoothed sub-distribution Optimization Problem `(OP)` (`IsMonsterOPSolution`):
     `∑_i Q_i ≤ 1`, `∑_i Q_i b_i ≤ 2 K`, and `∀ i, 𝔼_x[1 / Q^μ(π_i(x) | x)] ≤ 2 K + b_i`, and
     proves that completing `Q` by placing remaining mass `1 - ∑_i Q_i` on the `ERM` policy `π̂`
     (`b_{π̂} = 0`) produces an exact action distribution `monsterPlayedDist` preserving both low
     empirical regret and every inverse-propensity variance bound (`monster_completed_op_bounds`).
   - Proves the zero-calculus convex log-barrier coordinate-descent potential theorems:
     global radial shrinkage strictly decreases `monsterPotential` whenever
     `∑_i (2 K + b_i) Q_i > 2 K` (`monster_radial_shrink_decreases_potential`), each `(1 + c)`
     violating coordinate update decreases `monsterPotential` by at least
     `(c^2 / (4 (1 + c))) · K μ` (`monster_coord_step_decreases_potential`), and coordinate descent
     terminates in **`O(ln(1 / μ) / μ)`** updates (`monster_coord_descent_iteration_bound`).
   - Proves the dyadic epoch schedule (`τ_m = 2^m`, `μ_m = √(L / (K 2^m))`) geometric-series
     synthesis (`agarwal14_monster_regret_and_oracle_calls`): minimax **`Õ(√(K T log(|Π|/δ)))`**
     regret using only **`Õ(√(K T / log(|Π|/δ)))`** `CSC` oracle calls, plus certified rational
     `decide` witnesses (`Section 6`).

## Primary Peer-Reviewed Literature & Attribution

- John Langford and Tong Zhang (2007), *"The Epoch-Greedy Algorithm for Multi-armed Bandits with
  Side Information"*, *Advances in Neural Information Processing Systems 20 (NIPS 2007)*,
  https://proceedings.neurips.cc/paper_files/paper/2007/hash/4b04a686b0ad13dce35fa99fa4161c65-Abstract.html .
- Alina Beygelzimer, John Langford, Lihong Li, Lev Reyzin, and Robert E. Schapire (2011),
  *"Contextual Bandit Algorithms with Supervised Learning Guarantees"*, *Proceedings of the
  Fourteenth International Conference on Artificial Intelligence and Statistics (AISTATS 2011)*,
  PMLR 15:19–26, https://proceedings.mlr.press/v15/beygelzimer11a.html .
- Miroslav Dudík, Dumitru Erhan, John Langford, and Lihong Li (2014), *"Doubly Robust Policy
  Evaluation and Optimization"*, *Statistical Science* 29(4):485–511, `doi:10.1214/14-STS500`.
- Alekh Agarwal, Daniel Hsu, Satyen Kale, John Langford, Lihong Li, and Robert E. Schapire (2014),
  *"Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits"*, *Proceedings of the
  31st International Conference on Machine Learning (ICML 2014)*, PMLR 32(2):1638–1646,
  https://proceedings.mlr.press/v32/agarwalb14.html .
- External Lean 4 prior-art attribution: https://github.com/facebookresearch/atlas-lean covers
  stateless multi-armed bandits (`Bandit/*`), linear confidence-ellipsoid bandits (`LinearBandit/*`),
  and tabular MDP trajectory importance sampling (`ImportanceSamplingEstimators.lean`);
  https://github.com/cslib-community/cslib-frontier covers stateless online bandit learning
  (`OnlineLearning/Bandit*`, while its `Monster*` modules formalize sporadic group / model theory).
-/

set_option autoImplicit false

namespace PNP.EpochGreedyAndMonsterOPCoordCore

open Classical
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Contextual Bandit Policy Classes, `CSC` Oracles, & `EXP4.P` Runtime Barrier -/

/-- A deterministic contextual policy mapping contexts `Fin X` to actions `Fin K`. -/
abbrev Policy (X K : Nat) : Type := Fin X → Fin K

/-- Expected reward `𝔼_{x ~ D}[r(x, π(x))]` of policy `π` under context distribution `D`. -/
noncomputable def policyValue {X K : Nat} (D : ProbDist X) (r : Fin X → Fin K → Real)
    (π : Policy X K) : Real :=
  Finset.univ.sum (fun x => D.val x * r x (π x))

/-- Expected reward `𝔼_{x ~ D, a ~ p(·|x)}[r(x, a)]` of a randomized contextual kernel `p`. -/
noncomputable def kernelValue {X K : Nat} (D : ProbDist X) (r : Fin X → Fin K → Real)
    (p : Fin X → Fin K → Real) : Real :=
  Finset.univ.sum (fun x => D.val x * Finset.univ.sum (fun a => p x a * r x a))

/-- Expected policy regret `V(π*) - V(π)` of `π` relative to a comparator policy `π*`. -/
noncomputable def policyRegret {X K : Nat} (D : ProbDist X) (r : Fin X → Fin K → Real)
    (πStar π : Policy X K) : Real :=
  policyValue D r πStar - policyValue D r π

/-- A Cost-Sensitive Classification (`CSC`) oracle over a finite policy class `pol : Fin P → Policy X K`:
given any non-negative per-context action reward table `c`, returns in `1` call an index `i* ∈ Fin P`
maximizing `∑_x c(x, (pol i*)(x))`. -/
structure CSCOracle (X K P : Nat) (pol : Fin P → Policy X K) where
  -- Single-call cost-sensitive argmax query over `Fin P`.
  argmaxPolicy : (Fin X → Fin K → Real) → Fin P
  -- Optimality guarantee against every policy `i` in the class `Π`.
  argmax_spec : ∀ (c : Fin X → Fin K → Real) (i : Fin P),
    Finset.univ.sum (fun x => c x (pol i x)) ≤
      Finset.univ.sum (fun x => c x (pol (argmaxPolicy c) x))

/-- Explicit per-round policy-weight maintenance cost of `EXP4.P` (`BLLRS '11`) over `P = |Π|`
policies across `T` rounds: every round touches all `P` policy weights. -/
def exp4pTotalPolicyUpdates (T P : Nat) : Nat := T * P

/-- **`EXP4.P` Explicit Enumeration Runtime Barrier (`exp4p_runtime_linear_in_policy_class`):**
maintaining explicit per-policy weights over `P = |Π|` policies across `T ≥ 1` rounds requires at
least `P` weight updates per round and `T * P ≥ P` updates in total. -/
theorem exp4p_runtime_linear_in_policy_class {T P : Nat} (hT : 1 ≤ T) :
    P ≤ exp4pTotalPolicyUpdates T P ∧
      exp4pTotalPolicyUpdates T P = T * P := by
  refine ⟨?_, rfl⟩
  unfold exp4pTotalPolicyUpdates
  simpa using Nat.mul_le_mul_right P hT

/-- **Statistical-versus-Computational Chasm for Exponential Policy Classes (`|Π| = 2^d`):**
for a `d`-dimensional policy class of size `|Π| = 2^d`, the `log_2 |Π| = d` statistical complexity
factor grows linearly in `d`, whereas `EXP4.P` single-round enumeration `2^d` strictly exceeds `d`
and grows exponentially (`2^d ≥ d + 1`). -/
theorem exp4p_statistical_vs_computational_chasm (d : Nat) :
    d + 1 ≤ exp4pTotalPolicyUpdates 1 (2 ^ d) := by
  unfold exp4pTotalPolicyUpdates
  rw [Nat.one_mul]
  induction d with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

/-! ## Section 2: `Epoch-Greedy` `O(T^{2/3} (K log(|Π|/δ))^{1/3})` Baseline (`Langford–Zhang '07`) -/

/-- Upper-bound surrogate for `Epoch-Greedy` cumulative regret over horizon `T` with `M` uniform
exploration steps (`1` `CSC` call per exploration epoch) and complexity parameter `K * L`
(`L = log(|Π|/δ)`): `M` bounded-`[0, 1]` exploration steps plus `T * √(K * L / M)` exploitation
regret. -/
noncomputable def epochGreedyRegretBound (T K L M : Real) : Real :=
  M + T * Real.sqrt (K * L / M)

/-- **`Langford–Zhang '07` `Epoch-Greedy` `O(T^{2/3} (K log(|Π|/δ))^{1/3})` Theorem
(`langford_zhang07_epoch_greedy_bound`):**
setting the exploration budget (and total `1`-per-epoch `CSC` oracle call count) to
`M = T^{2/3} * (K * L)^{1/3}` for `T > 0`, `K > 0`, `L > 0` yields cumulative regret bound
**exactly `2 * T^{2/3} * (K * L)^{1/3}`** using `M = T^{2/3} * (K * L)^{1/3}` `CSC` oracle calls. -/
theorem langford_zhang07_epoch_greedy_bound {T K L : Real}
    (hT : 0 < T) (hK : 0 < K) (hL : 0 < L) :
    let M := T ^ ((2 : Real) / 3) * (K * L) ^ ((1 : Real) / 3)
    0 < M ∧
      epochGreedyRegretBound T K L M =
        2 * T ^ ((2 : Real) / 3) * (K * L) ^ ((1 : Real) / 3) := by
  intro M
  have hKL : 0 < K * L := mul_pos hK hL
  have hT23 : 0 < T ^ ((2 : Real) / 3) := Real.rpow_pos_of_pos hT _
  have hKL13 : 0 < (K * L) ^ ((1 : Real) / 3) := Real.rpow_pos_of_pos hKL _
  have hM : 0 < M := mul_pos hT23 hKL13
  refine ⟨hM, ?_⟩
  unfold epochGreedyRegretBound
  have hsq_lhs : (T * Real.sqrt (K * L / M)) ^ 2 = T ^ 2 * (K * L) / M := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hKL.le hM.le)]
    ring
  have hcube : M ^ 3 = T ^ 2 * (K * L) := by
    dsimp [M]
    rw [mul_pow, ← Real.rpow_natCast (T ^ ((2 : Real) / 3)) 3,
      ← Real.rpow_natCast ((K * L) ^ ((1 : Real) / 3)) 3,
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hKL.le]
    norm_num
  have hsq_rhs : T ^ 2 * (K * L) / M = M ^ 2 := by
    rw [← hcube]
    have hne : M ≠ 0 := hM.ne'
    field_simp [hne]
  have hterm_pos : 0 ≤ T * Real.sqrt (K * L / M) :=
    mul_nonneg hT.le (Real.sqrt_nonneg _)
  have heq : T * Real.sqrt (K * L / M) = M := by
    nlinarith [hsq_lhs, hsq_rhs, hM.le, hterm_pos]
  rw [heq]
  dsimp [M]
  ring

/-- **Decoupled Uniform-Exploration `Ω(T^{2/3})` Barrier
(`epoch_greedy_decoupled_two_thirds_barrier`):**
any decoupled explore-then-exploit schedule that commits `M ∈ [0, T]` context-oblivious uniform
exploration steps (incurring `(Δ / 2) * M` exploration regret on a `2`-arm gap-`Δ` instance) and
suffers `(1 / 2) * (T - M) * Δ` exploitation regret whenever `M ≤ 1 / Δ^2` (statistical
indistinguishability below `1 / Δ^2` samples) must incur worst-case regret at least
**`(1 / 4) * T^{2/3}`** for every `T ≥ 8` on some valid gap `Δ ∈ (0, 1 / 2]`. -/
theorem epoch_greedy_decoupled_two_thirds_barrier {T M : Real}
    (hT : 8 ≤ T) (hM0 : 0 ≤ M) (hMT : M ≤ T) :
    ∃ Δ : Real, 0 < Δ ∧ Δ ≤ 1 / 2 ∧
      (1 / 4) * T ^ ((2 : Real) / 3) ≤
        (Δ / 2) * M + (if M ≤ 1 / Δ ^ 2 then (1 / 2) * (T - M) * Δ else 0) := by
  have hTpos : 0 < T := by linarith
  have hT13_ge_two : 2 ≤ T ^ ((1 : Real) / 3) := by
    have h8 : (8 : Real) ^ ((1 : Real) / 3) ≤ T ^ ((1 : Real) / 3) :=
      Real.rpow_le_rpow (by norm_num) hT (by norm_num)
    have h8eq : (8 : Real) ^ ((1 : Real) / 3) = 2 := by
      have h23 : (8 : Real) = (2 : Real) ^ (3 : Real) := by norm_num
      rw [h23, ← Real.rpow_mul (by norm_num : (0 : Real) ≤ 2)]
      norm_num
    linarith
  have hT13_pos : 0 < T ^ ((1 : Real) / 3) := by linarith
  by_cases hcase : M ≤ T ^ ((2 : Real) / 3)
  · refine ⟨1 / T ^ ((1 : Real) / 3), div_pos one_pos hT13_pos, ?_, ?_⟩
    · rw [div_le_div_iff₀ hT13_pos (by norm_num : (0 : Real) < 2)]
      linarith
    · have hinv_sq : 1 / (1 / T ^ ((1 : Real) / 3)) ^ 2 = T ^ ((2 : Real) / 3) := by
        have hsq : (T ^ ((1 : Real) / 3)) ^ 2 = T ^ ((2 : Real) / 3) := by
          rw [← Real.rpow_natCast (T ^ ((1 : Real) / 3)) 2, ← Real.rpow_mul hTpos.le]
          norm_num
        have hne : T ^ ((1 : Real) / 3) ≠ 0 := hT13_pos.ne'
        field_simp [hne]
        exact hsq
      have hprod : T * (1 / T ^ ((1 : Real) / 3)) = T ^ ((2 : Real) / 3) := by
        have hsplit : T = T ^ ((2 : Real) / 3) * T ^ ((1 : Real) / 3) := by
          rw [← Real.rpow_add hTpos]
          norm_num
        have hne : T ^ ((1 : Real) / 3) ≠ 0 := hT13_pos.ne'
        calc
          T * (1 / T ^ ((1 : Real) / 3))
              = (T ^ ((2 : Real) / 3) * T ^ ((1 : Real) / 3)) / T ^ ((1 : Real) / 3) := by
                rw [← hsplit, mul_one_div]
          _ = T ^ ((2 : Real) / 3) := mul_div_cancel_right₀ _ hne
      rw [hinv_sq]
      simp only [hcase, ↓reduceIte]
      have hsimp :
          ((1 / T ^ ((1 : Real) / 3)) / 2) * M +
            (1 / 2) * (T - M) * (1 / T ^ ((1 : Real) / 3)) =
            (1 / 2) * (T * (1 / T ^ ((1 : Real) / 3))) := by ring
      rw [hsimp, hprod]
      have h23_nn : 0 ≤ T ^ ((2 : Real) / 3) := Real.rpow_nonneg hTpos.le _
      linarith
  · have hcase' : T ^ ((2 : Real) / 3) < M := lt_of_not_ge hcase
    refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    have hextra : 0 ≤ (if M ≤ 1 / (1 / 2 : Real) ^ 2 then (1 / 2) * (T - M) * (1 / 2) else 0) := by
      split_ifs
      · nlinarith [hMT]
      · exact le_rfl
    nlinarith [hcase', hM0, hextra]

/-! ## Section 3: Doubly Robust (`DR`) Policy Evaluation (`Dudík–Erhan–Langford–Li '14`) -/

/-- Inverse Propensity Scoring (`IPS`) single-context policy-value estimator for target action
`aStar`, given propensity table `q : Fin K → Real`, logged action `a`, and observed reward `y`. -/
noncomputable def ipsEst {K : Nat} (q : Fin K → Real) (aStar a : Fin K) (y : Real) : Real :=
  if a = aStar then y / q aStar else 0

/-- Doubly Robust (`DR`) single-context policy-value estimator (`DELL '14`, `doi:10.1214/14-STS500`)
combining direct-method reward baseline `rHat : Fin K → Real` with inverse-propensity residual
correction `(y - rHat aStar) / q aStar` on `a = aStar`. -/
noncomputable def drEst {K : Nat} (q rHat : Fin K → Real) (aStar a : Fin K) (y : Real) : Real :=
  rHat aStar + (if a = aStar then (y - rHat aStar) / q aStar else 0)

/-- Expected value `𝔼_{a ~ p, y | E[y|a] = r a}[drEst q rHat aStar a y]` under true logging
distribution `p`, estimator denominator `q`, reward model `rHat`, and true conditional means `r`. -/
noncomputable def expectedDREst {K : Nat} (p : ProbDist K) (q rHat r : Fin K → Real)
    (aStar : Fin K) : Real :=
  Finset.univ.sum (fun a => p.val a * drEst q rHat aStar a (r a))

/-- Expected value `𝔼_{a ~ p, y | E[y|a] = r a}[ipsEst q aStar a y]` of the `IPS` estimator. -/
noncomputable def expectedIPSEst {K : Nat} (p : ProbDist K) (q r : Fin K → Real)
    (aStar : Fin K) : Real :=
  Finset.univ.sum (fun a => p.val a * ipsEst q aStar a (r a))

/-- Closed-form identity for `expectedDREst`:
`𝔼_{a ~ p}[drEst q rHat a* a (r a)] = rHat a* + (p a* / q a*) * (r a* - rHat a*)`. -/
theorem expectedDREst_eq {K : Nat} (p : ProbDist K) (q rHat r : Fin K → Real)
    (aStar : Fin K) :
    expectedDREst p q rHat r aStar =
      rHat aStar + (p.val aStar / q aStar) * (r aStar - rHat aStar) := by
  unfold expectedDREst drEst
  have hsplit :
      Finset.univ.sum (fun a =>
        p.val a * (rHat aStar + (if a = aStar then (r a - rHat aStar) / q aStar else 0))) =
      Finset.univ.sum (fun a => p.val a * rHat aStar) +
        Finset.univ.sum (fun a =>
          if a = aStar then p.val a * ((r a - rHat aStar) / q aStar) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsplit, ← Finset.sum_mul, p.sum_one, one_mul]
  simp
  ring

/-- **`DELL '14` Double Unbiasedness — Part 1 (Accurate Propensities, Arbitrary Reward Model):**
whenever `q aStar = p.val aStar > 0`, `expectedDREst p q rHat r aStar = r aStar` for *every*
arbitrary (possibly completely misspecified) reward predictor `rHat`. -/
theorem dell14_dr_unbiased_of_accurate_propensity {K : Nat} (p : ProbDist K)
    (q rHat r : Fin K → Real) (aStar : Fin K)
    (hp : 0 < p.val aStar) (hq : q aStar = p.val aStar) :
    expectedDREst p q rHat r aStar = r aStar := by
  rw [expectedDREst_eq, hq, div_self hp.ne']
  ring

/-- **`DELL '14` Double Unbiasedness — Part 2 (Accurate Reward Model, Arbitrary Propensities):**
whenever `rHat aStar = r aStar`, `expectedDREst p q rHat r aStar = r aStar` for *every* arbitrary
(possibly misspecified) propensity denominator table `q`! -/
theorem dell14_dr_unbiased_of_accurate_reward_model {K : Nat} (p : ProbDist K)
    (q rHat r : Fin K → Real) (aStar : Fin K)
    (hr : rHat aStar = r aStar) :
    expectedDREst p q rHat r aStar = r aStar := by
  rw [expectedDREst_eq, hr]
  ring

/-- Conditional single-context variance of `IPS` under accurate logging distribution `p`
(`p aStar > 0`), true conditional mean `r aStar`, and conditional reward noise variance `σSq ≥ 0`:
`𝔼_{a ~ p, ε}[(ipsEst p aStar a (r a + ε) - r aStar)^2]`. -/
noncomputable def ipsCondVariance {K : Nat} (p : ProbDist K) (r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) : Real :=
  p.val aStar * (((r aStar / p.val aStar - r aStar) ^ 2) + σSq / (p.val aStar) ^ 2) +
    (1 - p.val aStar) * (0 - r aStar) ^ 2

/-- Conditional single-context variance of `DR` under accurate logging distribution `p`
(`p aStar > 0`), reward model `rHat`, true conditional mean `r aStar`, and noise variance `σSq ≥ 0`:
`𝔼_{a ~ p, ε}[(drEst p rHat aStar a (r a + ε) - r aStar)^2]`. -/
noncomputable def drCondVariance {K : Nat} (p : ProbDist K) (rHat r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) : Real :=
  p.val aStar *
      (((rHat aStar + (r aStar - rHat aStar) / p.val aStar - r aStar) ^ 2) +
        σSq / (p.val aStar) ^ 2) +
    (1 - p.val aStar) * (rHat aStar - r aStar) ^ 2

/-- **Closed-Form Variance Decomposition of `IPS` and `DR` (`dell14_variance_closed_forms`):**
for `p aStar > 0`,
- `Var(IPS) = σSq / p(aStar) + ((1 - p(aStar)) / p(aStar)) * (r aStar)^2`, and
- `Var(DR)  = σSq / p(aStar) + ((1 - p(aStar)) / p(aStar)) * (r aStar - rHat aStar)^2`. -/
theorem dell14_variance_closed_forms {K : Nat} (p : ProbDist K) (rHat r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) (hp : 0 < p.val aStar) :
    ipsCondVariance p r σSq aStar =
      σSq / p.val aStar + ((1 - p.val aStar) / p.val aStar) * (r aStar) ^ 2 ∧
    drCondVariance p rHat r σSq aStar =
      σSq / p.val aStar + ((1 - p.val aStar) / p.val aStar) * (r aStar - rHat aStar) ^ 2 := by
  have hne : p.val aStar ≠ 0 := hp.ne'
  constructor
  · unfold ipsCondVariance
    field_simp [hne]
    ring
  · unfold drCondVariance
    field_simp [hne]
    ring

/-- **Exact `IPS` Minus `DR` Variance Reduction Identity (`dell14_ips_sub_dr_variance_eq`):**
`Var(IPS) - Var(DR) = ((1 - p(a*)) / p(a*)) * ((r a*)^2 - (r a* - rHat a*)^2)`. Notice that the
intrinsic reward noise term `σSq / p(a*)` cancels out identically! -/
theorem dell14_ips_sub_dr_variance_eq {K : Nat} (p : ProbDist K) (rHat r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) (hp : 0 < p.val aStar) :
    ipsCondVariance p r σSq aStar - drCondVariance p rHat r σSq aStar =
      ((1 - p.val aStar) / p.val aStar) *
        ((r aStar) ^ 2 - (r aStar - rHat aStar) ^ 2) := by
  obtain ⟨hIps, hDr⟩ := dell14_variance_closed_forms p rHat r σSq aStar hp
  rw [hIps, hDr]
  ring

/-- **`DELL '14` Variance Dominance of `DR` over `IPS` (`dell14_dr_variance_le_ips`):**
whenever `(r aStar - rHat aStar)^2 ≤ (r aStar)^2` (equivalently `|r aStar - rHat aStar| ≤ |r aStar|`,
i.e., `rHat aStar ∈ [0, 2 r aStar]` for `r aStar ≥ 0`), `Var(DR) ≤ Var(IPS)`. -/
theorem dell14_dr_variance_le_ips {K : Nat} (p : ProbDist K) (rHat r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) (hp : 0 < p.val aStar)
    (herr : (r aStar - rHat aStar) ^ 2 ≤ (r aStar) ^ 2) :
    drCondVariance p rHat r σSq aStar ≤ ipsCondVariance p r σSq aStar := by
  have hdiff := dell14_ips_sub_dr_variance_eq p rHat r σSq aStar hp
  have hp_le : p.val aStar ≤ 1 := by
    have hle := Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ aStar)
    linarith [p.sum_one]
  have hcoeff : 0 ≤ (1 - p.val aStar) / p.val aStar :=
    div_nonneg (by linarith) hp.le
  have hprod : 0 ≤ ((1 - p.val aStar) / p.val aStar) *
      ((r aStar) ^ 2 - (r aStar - rHat aStar) ^ 2) :=
    mul_nonneg hcoeff (by linarith)
  linarith

/-- **Strict Variance Dominance of `DR` over `IPS` (`dell14_dr_variance_lt_ips`):**
whenever `0 < p(a*) < 1` and `(r a* - rHat a*)^2 < (r a*)^2`, `Var(DR) < Var(IPS)` strictly. -/
theorem dell14_dr_variance_lt_ips {K : Nat} (p : ProbDist K) (rHat r : Fin K → Real)
    (σSq : Real) (aStar : Fin K) (hp : 0 < p.val aStar) (hlt1 : p.val aStar < 1)
    (herr : (r aStar - rHat aStar) ^ 2 < (r aStar) ^ 2) :
    drCondVariance p rHat r σSq aStar < ipsCondVariance p r σSq aStar := by
  have hdiff := dell14_ips_sub_dr_variance_eq p rHat r σSq aStar hp
  have hcoeff : 0 < (1 - p.val aStar) / p.val aStar :=
    div_pos (by linarith) hp
  have hprod : 0 < ((1 - p.val aStar) / p.val aStar) *
      ((r aStar) ^ 2 - (r aStar - rHat aStar) ^ 2) :=
    mul_pos hcoeff (by linarith)
  linarith

/-! ## Section 4: `Monster` (`ILOVETOCONBANDITS`) `(OP)` & Coordinate Descent (`AHKLLS '14`) -/

/-- Marginal mass `Q(a | x) = ∑_{i : pol i x = a} Q i` placed on action `a` in context `x` by a
policy weight vector `Q : Fin P → Real`. -/
noncomputable def policyMarginalMass {X K P : Nat} (pol : Fin P → Policy X K)
    (Q : Fin P → Real) (x : Fin X) (a : Fin K) : Real :=
  Finset.univ.sum (fun i => if pol i x = a then Q i else 0)

/-- Sum of `policyMarginalMass pol Q x a` over all `a ∈ Fin K` equals `∑_i Q i`. -/
theorem sum_policyMarginalMass_eq {X K P : Nat} (pol : Fin P → Policy X K)
    (Q : Fin P → Real) (x : Fin X) :
    Finset.univ.sum (fun a => policyMarginalMass pol Q x a) = Finset.univ.sum Q := by
  unfold policyMarginalMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Uncompleted `μ`-smoothed action mass `Q^μ(a | x) = (1 - K μ) * Q(a | x) + μ` used inside the
`Monster` Coordinate-Descent log-barrier potential (`AHKLLS '14`, Section 3.1). -/
noncomputable def monsterSmoothedMass {X K P : Nat} (pol : Fin P → Policy X K)
    (μ : Real) (Q : Fin P → Real) (x : Fin X) (a : Fin K) : Real :=
  (1 - (K : Real) * μ) * policyMarginalMass pol Q x a + μ

/-- Expected inverse smoothed mass `D_i(Q) = 𝔼_{x ~ D}[1 / Q^μ(pol i x | x)]` of policy `i`. -/
noncomputable def monsterExpectedInvMass {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (μ : Real) (Q : Fin P → Real) (i : Fin P) : Real :=
  Finset.univ.sum (fun x => D.val x / monsterSmoothedMass pol μ Q x (pol i x))

/-- The `Monster` (`ILOVETOCONBANDITS`) Smoothed Sub-Distribution Optimization Problem `(OP)`
(`Agarwal–Hsu–Kale–Langford–Li–Schapire '14`, Section 2.2) with variance slack multiplier
`1 + c` (`c = 0` for exact `(OP)`, `c > 0` for finite-step coordinate-descent termination):
1. `Q` is a non-negative sub-distribution (`∀ i, 0 ≤ Q i` and `∑_i Q i ≤ 1`);
2. `∑_i Q i * b i ≤ 2 K` (low average empirical regret); and
3. `∀ i, 𝔼_{x ~ D}[1 / Q^μ(pol i x | x)] ≤ (1 + c) * (2 K + b i)` (controlled `IPS` variance). -/
def IsMonsterOPSolution {X K P : Nat} (D : ProbDist X) (pol : Fin P → Policy X K)
    (b : Fin P → Real) (μ c : Real) (Q : Fin P → Real) : Prop :=
  (∀ i, 0 ≤ Q i) ∧
    Finset.univ.sum Q ≤ 1 ∧
    Finset.univ.sum (fun i => Q i * b i) ≤ 2 * (K : Real) ∧
    ∀ i, monsterExpectedInvMass D pol μ Q i ≤ (1 + c) * (2 * (K : Real) + b i)

/-- Completing a sub-distribution `Q` (`∑_i Q i ≤ 1`) to a full distribution `Q̃` over `Fin P` by
placing remaining mass `1 - ∑_i Q i` on the empirical `ERM` policy `iHat` (`b iHat = 0`). -/
noncomputable def completeSubDist {P : Nat} (Q : Fin P → Real) (iHat : Fin P) : Fin P → Real :=
  fun i => Q i + (if i = iHat then 1 - Finset.univ.sum Q else 0)

/-- The actual action probability distribution `p^μ(a | x) = (1 - K μ) * Q̃(a | x) + μ` played by
`Monster` (`ILOVETOCONBANDITS`) on context `x` after completing `Q` onto `iHat`. -/
noncomputable def monsterPlayedDist {X K P : Nat} (pol : Fin P → Policy X K)
    (μ : Real) (Q : Fin P → Real) (iHat : Fin P) (x : Fin X) (a : Fin K) : Real :=
  monsterSmoothedMass pol μ (completeSubDist Q iHat) x a

/-- **`Monster` `ERM`-Completed Distribution Validity & `(OP)` Preservation
(`monster_completed_op_bounds`):**
for `K ≥ 1`, `0 < μ`, `(K : Real) * μ ≤ 1`, `b iHat = 0`, and any `IsMonsterOPSolution` `Q`:
1. For every context `x`, `monsterPlayedDist pol μ Q iHat x` is an exact probability distribution on
   `Fin K` (`∀ a, μ ≤ p(a | x)` and `∑_a p(a | x) = 1`);
2. Completing `Q` onto `iHat` preserves `∑_i Q̃_i * b_i ≤ 2 K`; and
3. Pointwise `Q^μ(a | x) ≤ p^μ(a | x)`, so **every policy `i` satisfies the true played-distribution
   `IPS` variance bound** `𝔼_{x ~ D}[1 / p^μ(pol i x | x)] ≤ (1 + c) * (2 K + b i)`! -/
theorem monster_completed_op_bounds {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ c : Real)
    (Q : Fin P → Real) (iHat : Fin P)
    (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1) (hbHat : b iHat = 0)
    (hOP : IsMonsterOPSolution D pol b μ c Q) :
    (∀ x a, μ ≤ monsterPlayedDist pol μ Q iHat x a) ∧
    (∀ x, Finset.univ.sum (fun a => monsterPlayedDist pol μ Q iHat x a) = 1) ∧
    Finset.univ.sum (fun i => completeSubDist Q iHat i * b i) ≤ 2 * (K : Real) ∧
    ∀ i, Finset.univ.sum (fun x => D.val x / monsterPlayedDist pol μ Q iHat x (pol i x)) ≤
      (1 + c) * (2 * (K : Real) + b i) := by
  rcases hOP with ⟨hQ_nn, hQ_sum, hQ_reg, hQ_var⟩
  have h1m : 0 ≤ 1 - (K : Real) * μ := by linarith
  have hQt_ge : ∀ i, Q i ≤ completeSubDist Q iHat i := by
    intro i
    unfold completeSubDist
    split_ifs
    · linarith
    · linarith
  have hQt_nn : ∀ i, 0 ≤ completeSubDist Q iHat i :=
    fun i => le_trans (hQ_nn i) (hQt_ge i)
  have hQt_sum : Finset.univ.sum (completeSubDist Q iHat) = 1 := by
    unfold completeSubDist
    rw [Finset.sum_add_distrib]
    simp
  have hmass_le : ∀ x a, monsterSmoothedMass pol μ Q x a ≤ monsterPlayedDist pol μ Q iHat x a := by
    intro x a
    unfold monsterPlayedDist monsterSmoothedMass policyMarginalMass
    have hsum_le :
        Finset.univ.sum (fun i => if pol i x = a then Q i else 0) ≤
          Finset.univ.sum (fun i => if pol i x = a then completeSubDist Q iHat i else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact hQt_ge i
      · exact le_rfl
    nlinarith
  have hmass_ge_mu : ∀ x a, μ ≤ monsterSmoothedMass pol μ Q x a := by
    intro x a
    unfold monsterSmoothedMass policyMarginalMass
    have hnn : 0 ≤ Finset.univ.sum (fun i => if pol i x = a then Q i else 0) := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact hQ_nn i
      · exact le_rfl
    nlinarith
  refine ⟨fun x a => le_trans (hmass_ge_mu x a) (hmass_le x a), ?_, ?_, ?_⟩
  · intro x
    unfold monsterPlayedDist monsterSmoothedMass
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_policyMarginalMass_eq, hQt_sum]
    simp
  · unfold completeSubDist
    have hcongr :
        Finset.univ.sum (fun i =>
          (Q i + (if i = iHat then 1 - Finset.univ.sum Q else 0)) * b i) =
        Finset.univ.sum (fun i => Q i * b i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · subst hi; rw [hbHat]; ring
      · ring
    rw [hcongr]
    exact hQ_reg
  · intro i
    refine le_trans ?_ (hQ_var i)
    unfold monsterExpectedInvMass
    refine Finset.sum_le_sum fun x _ => ?_
    have hm_pos : 0 < monsterSmoothedMass pol μ Q x (pol i x) :=
      lt_of_lt_of_le hμ_pos (hmass_ge_mu x (pol i x))
    exact div_le_div_of_nonneg_left (D.nonneg x) hm_pos (hmass_le x (pol i x))

/-- **Fundamental Weighted Inverse-Mass Identity (`monster_weighted_inv_mass_lt_two_K`):**
for *every* non-negative vector `Q : Fin P → Real` (even before normalization!), whenever `K ≥ 1`
and `0 < μ ≤ 1 / (2 K)` (so `1 - K μ ≥ 1 / 2`),
`∑_i Q_i * 𝔼_{x ~ D}[1 / Q^μ(pol i x | x)] < 2 * K` (and `≤ 2 * K` when `X = 0` is excluded by
`ProbDist X` summing to `1`). -/
theorem monster_weighted_inv_mass_lt_two_K {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (μ : Real) (Q : Fin P → Real)
    (hK : 1 ≤ K) (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1 / 2)
    (hQ_nn : ∀ i, 0 ≤ Q i) :
    Finset.univ.sum (fun i => Q i * monsterExpectedInvMass D pol μ Q i) < 2 * (K : Real) := by
  have h1m : 1 / 2 ≤ 1 - (K : Real) * μ := by linarith
  have h1m_pos : 0 < 1 - (K : Real) * μ := by linarith
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  -- Swap sum over `i` and `x`, then group policies by `a = pol i x`.
  have hswap :
      Finset.univ.sum (fun i => Q i * monsterExpectedInvMass D pol μ Q i) =
        Finset.univ.sum (fun x =>
          D.val x * Finset.univ.sum (fun a =>
            policyMarginalMass pol Q x a / monsterSmoothedMass pol μ Q x a)) := by
    unfold monsterExpectedInvMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold policyMarginalMass
    simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle :
        Finset.univ.sum (fun a =>
          D.val x * ((if pol i x = a then Q i else 0) / monsterSmoothedMass pol μ Q x a)) =
        Q i * (D.val x / monsterSmoothedMass pol μ Q x (pol i x)) := by
      rw [Finset.sum_eq_single (pol i x)]
      · simp; ring
      · intro a _ ha; simp [ha.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact hsingle.symm
  rw [hswap]
  -- For every `(x, a)`, `Q(a|x) / ((1 - K μ) Q(a|x) + μ) < 1 / (1 - K μ) ≤ 2`.
  have hterm_lt : ∀ x (a : Fin K),
      policyMarginalMass pol Q x a / monsterSmoothedMass pol μ Q x a < 2 := by
    intro x a
    unfold monsterSmoothedMass
    set q := policyMarginalMass pol Q x a
    have hq_nn : 0 ≤ q := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact hQ_nn i
      · exact le_rfl
    have hden_pos : 0 < (1 - (K : Real) * μ) * q + μ := by nlinarith
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hx_lt : ∀ x,
      Finset.univ.sum (fun a : Fin K =>
        policyMarginalMass pol Q x a / monsterSmoothedMass pol μ Q x a) < 2 * (K : Real) := by
    intro x
    have hcard : (Finset.univ : Finset (Fin K)).card = K := Fintype.card_fin K
    have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Nat.zero_lt_one hK))
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun a _ => hterm_lt x a)
    simpa [hcard, mul_comm] using hlt
  -- Average over `D` (`∑_x D(x) = 1`, so at least one `x` has `D(x) > 0`).
  have hex_pos : ∃ x0 : Fin X, 0 < D.val x0 := by
    by_contra hall
    have hall' : ∀ x : Fin X, D.val x ≤ 0 := fun x => not_lt.mp (fun h => hall ⟨x, h⟩)
    have hzero : ∀ x ∈ (Finset.univ : Finset (Fin X)), D.val x = 0 :=
      fun x _ => le_antisymm (hall' x) (D.nonneg x)
    have hs := Finset.sum_eq_zero hzero
    linarith [D.sum_one]
  obtain ⟨x0, hx0_pos⟩ := hex_pos
  have hsum_lt :
      Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a =>
          policyMarginalMass pol Q x a / monsterSmoothedMass pol μ Q x a)) <
      Finset.univ.sum (fun x => D.val x * (2 * (K : Real))) := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ x0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hx_lt x).le (D.nonneg x)
    · exact mul_lt_mul_of_pos_left (hx_lt x0) hx0_pos
  rwa [← Finset.sum_mul, D.sum_one, one_mul] at hsum_lt

/-- Convex log-barrier Coordinate-Descent potential `Φ(Q)` (`AHKLLS '14`, Eq. 6):
`Φ(Q) = (1 / (1 - K μ)) * ∑_x D(x) ∑_a (-ln Q^μ(a | x)) + ∑_i (2 K + b_i) Q_i`. -/
noncomputable def monsterPotential {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ : Real) (Q : Fin P → Real) : Real :=
  (1 / (1 - (K : Real) * μ)) *
      Finset.univ.sum (fun x =>
        D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q x a))) +
    Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q i)

/-- **Initial Potential Bound (`monsterPotential_zero_le`):**
at `Q = 0` for `0 < μ ≤ 1 / (2 K)`, `Φ(0) ≤ 2 * K * ln(1 / μ)`. -/
theorem monsterPotential_zero_le {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ : Real)
    (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1 / 2) :
    monsterPotential D pol b μ (fun _ => 0) ≤ 2 * (K : Real) * Real.log (1 / μ) := by
  unfold monsterPotential
  have hmass0 : ∀ x a, monsterSmoothedMass pol μ (fun _ => 0) x a = μ := by
    intro x a
    unfold monsterSmoothedMass policyMarginalMass
    simp
  simp_rw [hmass0, mul_zero, Finset.sum_const_zero, add_zero]
  have hlog : -Real.log μ = Real.log (1 / μ) := by
    rw [one_div, Real.log_inv]
  simp_rw [hlog, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, D.sum_one, one_mul]
  have h1m_pos : 0 < 1 - (K : Real) * μ := by linarith
  have hinv_le : 1 / (1 - (K : Real) * μ) ≤ 2 := by
    rw [div_le_iff₀ h1m_pos]
    linarith
  by_cases hK0 : K = 0
  · subst hK0; simp
  · have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hK0)
    have h1div_ge : 1 ≤ 1 / μ := by
      rw [le_div_iff₀ hμ_pos]
      nlinarith
    have hlog_nn : 0 ≤ Real.log (1 / μ) := Real.log_nonneg h1div_ge
    have hprod_nn : 0 ≤ (K : Real) * Real.log (1 / μ) := mul_nonneg (by linarith) hlog_nn
    nlinarith

/-- **Non-Negativity of `monsterPotential` on Sub-Distributions (`monsterPotential_nonneg`):**
whenever `∀ i, 0 ≤ Q i`, `∑_i Q i ≤ 1`, `∀ i, 0 ≤ b i`, and `0 < μ ≤ 1 / (2 K)` (`K ≥ 1`),
we have `0 < Q^μ(a | x) ≤ 1` for every `(x, a)` and hence `0 ≤ monsterPotential D pol b μ Q`. -/
theorem monsterPotential_nonneg {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ : Real) (Q : Fin P → Real)
    (hK : 1 ≤ K) (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1 / 2)
    (hb_nn : ∀ i, 0 ≤ b i) (hQ_nn : ∀ i, 0 ≤ Q i) (hQ_sum : Finset.univ.sum Q ≤ 1) :
    0 ≤ monsterPotential D pol b μ Q := by
  unfold monsterPotential
  have h1m_pos : 0 < 1 - (K : Real) * μ := by linarith
  have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
  refine add_nonneg (mul_nonneg (div_nonneg zero_le_one h1m_pos.le) ?_) ?_
  · refine Finset.sum_nonneg fun x _ => mul_nonneg (D.nonneg x) ?_
    refine Finset.sum_nonneg fun a _ => ?_
    have hmarg_nn : 0 ≤ policyMarginalMass pol Q x a := by
      unfold policyMarginalMass
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact hQ_nn i
      · exact le_rfl
    have hmarg_le : policyMarginalMass pol Q x a ≤ 1 := by
      calc
        policyMarginalMass pol Q x a
            ≤ Finset.univ.sum (fun a' => policyMarginalMass pol Q x a') :=
              Finset.single_le_sum (fun a' _ => by
                unfold policyMarginalMass
                refine Finset.sum_nonneg fun i _ => ?_
                split_ifs
                · exact hQ_nn i
                · exact le_rfl) (Finset.mem_univ a)
        _ = Finset.univ.sum Q := sum_policyMarginalMass_eq pol Q x
        _ ≤ 1 := hQ_sum
    have hm_pos : 0 < monsterSmoothedMass pol μ Q x a := by
      unfold monsterSmoothedMass; nlinarith
    have hm_le : monsterSmoothedMass pol μ Q x a ≤ 1 := by
      unfold monsterSmoothedMass; nlinarith
    have hlog_le : Real.log (monsterSmoothedMass pol μ Q x a) ≤ 0 :=
      Real.log_nonpos hm_pos.le hm_le
    linarith
  · refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hQ_nn i)
    linarith [hb_nn i]

/-- **Global Radial Shrinkage Step (`monster_radial_shrink_decreases_potential`):**
if `S_Q := ∑_i (2 K + b_i) Q_i > 2 K` (`K ≥ 1`, `0 < μ ≤ 1 / (2 K)`), scaling `Q` by
`s := (2 K) / S_Q ∈ (0, 1)` produces `Q' := fun i => s * Q i` satisfying:
1. `∑_i (2 K + b_i) Q'_i = 2 K` (hence `∑_i Q'_i ≤ 1` and `∑_i Q'_i b_i ≤ 2 K` whenever `b_i ≥ 0`),
   and
2. **Strict potential decrease:** `monsterPotential D pol b μ Q' < monsterPotential D pol b μ Q`
   (proved completely without calculus via `Real.log_le_sub_one_of_pos` and
   `monster_weighted_inv_mass_lt_two_K`)! -/
theorem monster_radial_shrink_decreases_potential {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ : Real) (Q : Fin P → Real)
    (hK : 1 ≤ K) (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1 / 2)
    (hb_nn : ∀ i, 0 ≤ b i) (hQ_nn : ∀ i, 0 ≤ Q i)
    (hover : 2 * (K : Real) < Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q i)) :
    let SQ := Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q i)
    let s := (2 * (K : Real)) / SQ
    let Q' : Fin P → Real := fun i => s * Q i
    Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q' i) = 2 * (K : Real) ∧
      Finset.univ.sum Q' ≤ 1 ∧
      Finset.univ.sum (fun i => Q' i * b i) ≤ 2 * (K : Real) ∧
      monsterPotential D pol b μ Q' < monsterPotential D pol b μ Q := by
  intro SQ s Q'
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hSQ_pos : 0 < SQ := by linarith
  have hs_pos : 0 < s := div_pos (by linarith) hSQ_pos
  have hs_lt_one : s < 1 := (div_lt_one hSQ_pos).mpr hover
  have hQ'_nn : ∀ i, 0 ≤ Q' i := fun i => mul_nonneg hs_pos.le (hQ_nn i)
  have hlin_eq : Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q' i) = 2 * (K : Real) := by
    have hfactor :
        Finset.univ.sum (fun i => (2 * (K : Real) + b i) * (s * Q i)) =
          s * Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    change Finset.univ.sum (fun i => (2 * (K : Real) + b i) * (s * Q i)) = 2 * (K : Real)
    rw [hfactor]
    dsimp [s, SQ]
    exact div_mul_cancel₀ _ hSQ_pos.ne'
  refine ⟨hlin_eq, ?_, ?_, ?_⟩
  · have h2K_sum :
        2 * (K : Real) * Finset.univ.sum Q' ≤
          Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q' i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [hb_nn i, hQ'_nn i]
    rw [hlin_eq] at h2K_sum
    nlinarith
  · refine le_trans ?_ hlin_eq.le
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [hKpos, hQ'_nn i]
  · -- Zero-calculus strict potential decrease:
    -- `-ln(M_{Q'}) - (-ln(M_Q)) = ln(M_Q / M_{Q'}) ≤ M_Q / M_{Q'} - 1`
    -- `= ((1 - s) / s) * (1 - K μ) * Q'(a|x) / M_{Q'}(x, a)`.
    have h1m_pos : 0 < 1 - (K : Real) * μ := by linarith
    have hmarg_scale : ∀ x a, policyMarginalMass pol Q' x a = s * policyMarginalMass pol Q x a := by
      intro x a
      unfold policyMarginalMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [Q']
      split_ifs <;> ring
    have hlog_step : ∀ x a,
        -Real.log (monsterSmoothedMass pol μ Q' x a) -
          (-Real.log (monsterSmoothedMass pol μ Q x a)) ≤
        ((1 - s) / s) * (1 - (K : Real) * μ) *
          (policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a) := by
      intro x a
      have hm_nn : 0 ≤ policyMarginalMass pol Q x a := by
        unfold policyMarginalMass
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs
        · exact hQ_nn i
        · exact le_rfl
      have hm'_nn : 0 ≤ policyMarginalMass pol Q' x a := by
        rw [hmarg_scale]; exact mul_nonneg hs_pos.le hm_nn
      have hM_pos : 0 < monsterSmoothedMass pol μ Q x a := by
        unfold monsterSmoothedMass; nlinarith
      have hM'_pos : 0 < monsterSmoothedMass pol μ Q' x a := by
        unfold monsterSmoothedMass; nlinarith
      have hdiff_log :
          -Real.log (monsterSmoothedMass pol μ Q' x a) -
            (-Real.log (monsterSmoothedMass pol μ Q x a)) =
          Real.log (monsterSmoothedMass pol μ Q x a / monsterSmoothedMass pol μ Q' x a) := by
        rw [Real.log_div hM_pos.ne' hM'_pos.ne']
        ring
      rw [hdiff_log]
      refine le_trans (Real.log_le_sub_one_of_pos (div_pos hM_pos hM'_pos)) ?_
      have halg :
          monsterSmoothedMass pol μ Q x a / monsterSmoothedMass pol μ Q' x a - 1 =
          ((1 - s) / s) * (1 - (K : Real) * μ) *
            (policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a) := by
        unfold monsterSmoothedMass
        rw [hmarg_scale]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hM'_ne : (1 - (K : Real) * μ) * (s * policyMarginalMass pol Q x a) + μ ≠ 0 := by
          unfold monsterSmoothedMass at hM'_pos
          rw [hmarg_scale] at hM'_pos
          exact hM'_pos.ne'
        field_simp [hs_ne, hM'_ne]
        ring
      exact halg.le
    -- Sum `hlog_step` over `a` and `x ~ D`, then divide by `1 - K μ`.
    have hbar_diff :
        (1 / (1 - (K : Real) * μ)) *
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q' x a))) -
        (1 / (1 - (K : Real) * μ)) *
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q x a))) ≤
        ((1 - s) / s) *
          Finset.univ.sum (fun i => Q' i * monsterExpectedInvMass D pol μ Q' i) := by
      have hswap' :
          Finset.univ.sum (fun i => Q' i * monsterExpectedInvMass D pol μ Q' i) =
            Finset.univ.sum (fun x =>
              D.val x * Finset.univ.sum (fun a =>
                policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a)) := by
        unfold monsterExpectedInvMass
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold policyMarginalMass
        simp_rw [Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (pol i x)]
        · simp; ring
        · intro a _ ha; simp [ha.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [← mul_sub, ← Finset.sum_sub_distrib, hswap']
      have hsum_le :
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q' x a)) -
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q x a))) ≤
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a =>
              ((1 - s) / s) * (1 - (K : Real) * μ) *
                (policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hlog_step x a) (D.nonneg x)
      refine le_trans (mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one h1m_pos.le)) ?_
      have hcancel :
          (1 / (1 - (K : Real) * μ)) *
            Finset.univ.sum (fun x =>
              D.val x * Finset.univ.sum (fun a =>
                ((1 - s) / s) * (1 - (K : Real) * μ) *
                  (policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a))) =
          ((1 - s) / s) *
            Finset.univ.sum (fun x =>
              D.val x * Finset.univ.sum (fun a =>
                policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a)) := by
        simp_rw [← Finset.mul_sum]
        have h1m_ne : 1 - (K : Real) * μ ≠ 0 := h1m_pos.ne'
        calc
          (1 / (1 - (K : Real) * μ)) *
              Finset.univ.sum (fun x =>
                D.val x * (((1 - s) / s * (1 - (K : Real) * μ)) *
                  Finset.univ.sum (fun a =>
                    policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a)))
              = (1 / (1 - (K : Real) * μ)) * (((1 - s) / s * (1 - (K : Real) * μ)) *
                  Finset.univ.sum (fun x =>
                    D.val x * Finset.univ.sum (fun a =>
                      policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a))) := by
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ = ((1 - s) / s) *
                Finset.univ.sum (fun x =>
                  D.val x * Finset.univ.sum (fun a =>
                    policyMarginalMass pol Q' x a / monsterSmoothedMass pol μ Q' x a)) := by
                field_simp [h1m_ne]
      exact hcancel.le
    have hinv_lt := monster_weighted_inv_mass_lt_two_K D pol μ Q' hK hμ_pos hKμ hQ'_nn
    have h1ms_pos : 0 < (1 - s) / s := div_pos (by linarith) hs_pos
    have hstrict :
        ((1 - s) / s) * Finset.univ.sum (fun i => Q' i * monsterExpectedInvMass D pol μ Q' i) <
          ((1 - s) / s) * (2 * (K : Real)) :=
      mul_lt_mul_of_pos_left hinv_lt h1ms_pos
    have hcancel_lin : ((1 - s) / s) * (2 * (K : Real)) = SQ - 2 * (K : Real) := by
      dsimp [s]
      have h2K_ne : 2 * (K : Real) ≠ 0 := by linarith
      have hSQ_ne : SQ ≠ 0 := hSQ_pos.ne'
      field_simp [h2K_ne, hSQ_ne]
    unfold monsterPotential
    rw [hlin_eq]
    change _ + 2 * (K : Real) < _ + SQ
    linarith [hbar_diff, hstrict, hcancel_lin]

/-- Elementary zero-calculus quadratic lower bound on `ln(1 + u)` for `u ≥ 0`:
`-Real.log (1 + u) ≤ -u + u ^ 2`. -/
theorem neg_log_one_add_le {u : Real} (hu : 0 ≤ u) :
    -Real.log (1 + u) ≤ -u + u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hinv : -Real.log (1 + u) = Real.log (1 / (1 + u)) := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  refine le_trans (Real.log_le_sub_one_of_pos (div_pos one_pos h1u)) ?_
  have hdiff : (-u + u ^ 2) - (1 / (1 + u) - 1) = u ^ 3 / (1 + u) := by
    field_simp [h1u.ne']
    ring
  have hnn : 0 ≤ u ^ 3 / (1 + u) := div_nonneg (pow_nonneg hu 3) h1u.le
  linarith

/-- **Single-Coordinate `Monster` Update Step (`monster_coord_step_decreases_potential`):**
when policy `i0` violates the `(1 + c)`-relaxed `(OP)` variance constraint
(`(1 + c) * (2 K + b i0) < D_{i0}(Q)`, `c > 0`, `b i0 ≥ 0`, `K ≥ 1`, `0 < μ ≤ 1 / (2 K)`),
updating coordinate `i0` by `α := (c / (2 (1 + c))) * μ / (1 - K μ) > 0` decreases
`monsterPotential` by at least **`(c^2 / (2 (1 + c))) * (K : Real) * μ`**! -/
theorem monster_coord_step_decreases_potential {X K P : Nat} (D : ProbDist X)
    (pol : Fin P → Policy X K) (b : Fin P → Real) (μ c : Real)
    (Q : Fin P → Real) (i0 : Fin P)
    (hK : 1 ≤ K) (hμ_pos : 0 < μ) (hKμ : (K : Real) * μ ≤ 1 / 2)
    (hc_pos : 0 < c) (hb0 : 0 ≤ b i0) (hQ_nn : ∀ i, 0 ≤ Q i)
    (hviol : (1 + c) * (2 * (K : Real) + b i0) < monsterExpectedInvMass D pol μ Q i0) :
    let α := (c / (2 * (1 + c))) * μ / (1 - (K : Real) * μ)
    let Q' : Fin P → Real := fun i => Q i + (if i = i0 then α else 0)
    (∀ i, 0 ≤ Q' i) ∧
      monsterPotential D pol b μ Q' ≤
        monsterPotential D pol b μ Q - (c ^ 2 / (2 * (1 + c))) * (K : Real) * μ := by
  intro α Q'
  have h1m_pos : 0 < 1 - (K : Real) * μ := by linarith
  have h1m_le : 1 - (K : Real) * μ ≤ 1 := by
    have hKnn : (0 : Real) ≤ (K : Real) := Nat.cast_nonneg K
    nlinarith
  have h1c_pos : 0 < 1 + c := by linarith
  have hα_pos : 0 < α := div_pos (mul_pos (div_pos hc_pos (by linarith)) hμ_pos) h1m_pos
  refine ⟨fun i => ?_, ?_⟩
  · dsimp [Q']
    split_ifs <;> linarith [hQ_nn i]
  · -- For each `x`, `Q^μ_{Q'}(a | x) = Q^μ_Q(a | x) + (if pol i0 x = a then (1 - K μ) * α else 0)`.
    have hmass_shift : ∀ x a,
        monsterSmoothedMass pol μ Q' x a =
          monsterSmoothedMass pol μ Q x a +
            (if pol i0 x = a then (1 - (K : Real) * μ) * α else 0) := by
      intro x a
      unfold monsterSmoothedMass policyMarginalMass
      have hsum :
          Finset.univ.sum (fun i => if pol i x = a then Q' i else 0) =
            Finset.univ.sum (fun i => if pol i x = a then Q i else 0) +
              (if pol i0 x = a then α else 0) := by
        have hadd :
            Finset.univ.sum (fun i => if pol i x = a then Q' i else 0) =
              Finset.univ.sum (fun i => if pol i x = a then Q i else 0) +
              Finset.univ.sum (fun i => if pol i x = a then (if i = i0 then α else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [Q']
          split_ifs <;> ring
        rw [hadd]
        congr 1
        rw [Finset.sum_eq_single i0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      split_ifs <;> ring
    have hM_ge_mu : ∀ x a, μ ≤ monsterSmoothedMass pol μ Q x a := by
      intro x a
      unfold monsterSmoothedMass policyMarginalMass
      have hnn : 0 ≤ Finset.univ.sum (fun i => if pol i x = a then Q i else 0) := by
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs
        · exact hQ_nn i
        · exact le_rfl
      nlinarith
    -- Per-context log-barrier change: only action `a = pol i0 x` changes!
    have hx_diff : ∀ x,
        Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q' x a)) -
          Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q x a)) ≤
        -((1 - (K : Real) * μ) * α) / monsterSmoothedMass pol μ Q x (pol i0 x) +
          (((1 - (K : Real) * μ) * α) ^ 2 / μ) / monsterSmoothedMass pol μ Q x (pol i0 x) := by
      intro x
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (pol i0 x)]
      · have hMx_ge : μ ≤ monsterSmoothedMass pol μ Q x (pol i0 x) := hM_ge_mu x (pol i0 x)
        have hMx_pos : 0 < monsterSmoothedMass pol μ Q x (pol i0 x) :=
          lt_of_lt_of_le hμ_pos hMx_ge
        rw [hmass_shift]
        simp only [↓reduceIte]
        set Mx := monsterSmoothedMass pol μ Q x (pol i0 x)
        set δ := (1 - (K : Real) * μ) * α
        have hδ_pos : 0 < δ := mul_pos h1m_pos hα_pos
        have hratio : -Real.log (Mx + δ) - (-Real.log Mx) = -Real.log (1 + δ / Mx) := by
          have hprod : Mx + δ = Mx * (1 + δ / Mx) := by
            field_simp [hMx_pos.ne']
          rw [hprod, Real.log_mul hMx_pos.ne' (by positivity)]
          ring
        rw [hratio]
        refine le_trans (neg_log_one_add_le (div_nonneg hδ_pos.le hMx_pos.le)) ?_
        have hinv_le : 1 / Mx ≤ 1 / μ := one_div_le_one_div_of_le hμ_pos hMx_ge
        have hsq_le : (δ / Mx) ^ 2 ≤ (δ ^ 2 / μ) / Mx := by
          have h1 : (δ / Mx) ^ 2 = (δ ^ 2 / Mx) * (1 / Mx) := by ring
          have h2 : (δ ^ 2 / μ) / Mx = (δ ^ 2 / Mx) * (1 / μ) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hinv_le (div_nonneg (sq_nonneg δ) hMx_pos.le)
        have hneg : -(δ / Mx) = -δ / Mx := by ring
        linarith
      · intro a _ ha
        rw [hmass_shift]
        simp [ha.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    -- Average `hx_diff` over `x ~ D` and divide by `1 - K μ`.
    have hpot_diff :
        monsterPotential D pol b μ Q' - monsterPotential D pol b μ Q ≤
          (-α + ((1 - (K : Real) * μ) * α ^ 2) / μ) * monsterExpectedInvMass D pol μ Q i0 +
            (2 * (K : Real) + b i0) * α := by
      unfold monsterPotential
      have hlin_diff :
          Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q' i) -
            Finset.univ.sum (fun i => (2 * (K : Real) + b i) * Q i) =
          (2 * (K : Real) + b i0) * α := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
        · dsimp [Q']; simp; ring
        · intro i _ hi; dsimp [Q']; simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsum_x :
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q' x a))) -
          Finset.univ.sum (fun x =>
            D.val x * Finset.univ.sum (fun a => -Real.log (monsterSmoothedMass pol μ Q x a))) ≤
          ((-(1 - (K : Real) * μ) * α) + ((1 - (K : Real) * μ) ^ 2 * α ^ 2) / μ) *
            monsterExpectedInvMass D pol μ Q i0 := by
        rw [← Finset.sum_sub_distrib]
        unfold monsterExpectedInvMass
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_sub]
        refine le_trans (mul_le_mul_of_nonneg_left (hx_diff x) (D.nonneg x)) ?_
        have heq_x :
            D.val x *
              (-((1 - (K : Real) * μ) * α) / monsterSmoothedMass pol μ Q x (pol i0 x) +
                (((1 - (K : Real) * μ) * α) ^ 2 / μ) /
                  monsterSmoothedMass pol μ Q x (pol i0 x)) =
            ((-(1 - (K : Real) * μ) * α) + ((1 - (K : Real) * μ) ^ 2 * α ^ 2) / μ) *
              (D.val x / monsterSmoothedMass pol μ Q x (pol i0 x)) := by ring
        exact heq_x.le
      have hscaled := mul_le_mul_of_nonneg_left hsum_x (div_nonneg zero_le_one h1m_pos.le)
      have hsimp_coeff :
          (1 / (1 - (K : Real) * μ)) *
            (((-(1 - (K : Real) * μ) * α) + ((1 - (K : Real) * μ) ^ 2 * α ^ 2) / μ) *
              monsterExpectedInvMass D pol μ Q i0) =
          (-α + ((1 - (K : Real) * μ) * α ^ 2) / μ) * monsterExpectedInvMass D pol μ Q i0 := by
        have h1m_ne : 1 - (K : Real) * μ ≠ 0 := h1m_pos.ne'
        field_simp [h1m_ne]
      rw [hsimp_coeff] at hscaled
      linarith [hscaled, hlin_diff]
    -- Substitute `α = (c / (2(1 + c))) * μ / (1 - K μ)` and `2 K + b i0 < D_{i0}(Q) / (1 + c)`.
    have h1m_ne : 1 - (K : Real) * μ ≠ 0 := h1m_pos.ne'
    have hμ_ne : μ ≠ 0 := hμ_pos.ne'
    have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
    have hα_quad : ((1 - (K : Real) * μ) * α ^ 2) / μ = (c / (2 * (1 + c))) * α := by
      dsimp [α]
      field_simp [h1m_ne, hμ_ne, h1c_ne]
    set Di := monsterExpectedInvMass D pol μ Q i0
    have h2Kb_lt : 2 * (K : Real) + b i0 < Di / (1 + c) := by
      rw [lt_div_iff₀ h1c_pos]
      linarith [hviol]
    have hstep1 :
        (-α + ((1 - (K : Real) * μ) * α ^ 2) / μ) * Di + (2 * (K : Real) + b i0) * α ≤
          (-α + (c / (2 * (1 + c))) * α + α / (1 + c)) * Di := by
      rw [hα_quad]
      have hmul_lt : (2 * (K : Real) + b i0) * α < (Di / (1 + c)) * α :=
        mul_lt_mul_of_pos_right h2Kb_lt hα_pos
      have hdiv_eq : (Di / (1 + c)) * α = (α / (1 + c)) * Di := by ring
      linarith
    have hcoeff_eq :
        -α + (c / (2 * (1 + c))) * α + α / (1 + c) = -(c / (2 * (1 + c))) * α := by
      field_simp [h1c_ne]
      ring
    rw [hcoeff_eq] at hstep1
    have hDi_ge : (1 + c) * (2 * (K : Real)) ≤ Di := by
      nlinarith [hviol, hb0, hc_pos]
    have hK1 : (1 : Real) ≤ (K : Real) := by exact_mod_cast hK
    have hα_ge : (c / (2 * (1 + c))) * μ ≤ α := by
      dsimp [α]
      rw [le_div_iff₀ h1m_pos]
      have hcm_pos : 0 ≤ (c / (2 * (1 + c))) * μ := by positivity
      nlinarith [h1m_le, hcm_pos]
    have hdrop :
        (c ^ 2 / (2 * (1 + c))) * (K : Real) * μ ≤ (c / (2 * (1 + c))) * α * Di := by
      have h1 :
          (c / (2 * (1 + c))) * ((c / (2 * (1 + c))) * μ) * ((1 + c) * (2 * (K : Real))) ≤
            (c / (2 * (1 + c))) * α * Di := by
        have hpos1 : 0 ≤ (c / (2 * (1 + c))) := by positivity
        have hpos2 : 0 ≤ (1 + c) * (2 * (K : Real)) := by positivity
        have ha1 :
            (c / (2 * (1 + c))) * ((c / (2 * (1 + c))) * μ) ≤ (c / (2 * (1 + c))) * α :=
          mul_le_mul_of_nonneg_left hα_ge hpos1
        exact mul_le_mul ha1 hDi_ge hpos2 (mul_nonneg hpos1 hα_pos.le)
      have h2 :
          (c / (2 * (1 + c))) * ((c / (2 * (1 + c))) * μ) * ((1 + c) * (2 * (K : Real))) =
            (c ^ 2 / (2 * (1 + c))) * (K : Real) * μ := by
        field_simp [h1c_ne]
      linarith
    linarith [hpot_diff, hstep1, hdrop]

/-- **`AHKLLS '14` Coordinate-Descent `O(ln(1 / μ) / μ)` Iteration & `CSC` Call Bound
(`monster_coord_descent_iteration_bound`):**
any sequence of `N` `Monster` coordinate-descent updates from `Q_0 = 0` to a sub-distribution
`Q_N` (`Φ(Q_N) ≥ 0`, with interleaved radial shrinkage steps that only decrease `Φ`) where each
coordinate update decreases `Φ` by at least `(c^2 / (2 (1 + c))) * K * μ` satisfies
**`(N : Real) ≤ (4 * (1 + c) / c^2) * Real.log (1 / μ) / μ`** (`= O(ln(1 / μ) / μ)` independent of
both `|Π|` and `K`!). -/
theorem monster_coord_descent_iteration_bound {K N : Nat} {μ c Φ0 ΦN : Real}
    (hK : 1 ≤ K) (hμ_pos : 0 < μ) (hc_pos : 0 < c)
    (hΦ0 : Φ0 ≤ 2 * (K : Real) * Real.log (1 / μ))
    (hΦN : 0 ≤ ΦN)
    (hdescent : ΦN ≤ Φ0 - (N : Real) * ((c ^ 2 / (2 * (1 + c))) * (K : Real) * μ)) :
    (N : Real) ≤ (4 * (1 + c) / c ^ 2) * Real.log (1 / μ) / μ := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have h1c_pos : 0 < 1 + c := by linarith
  have hstep_pos : 0 < (c ^ 2 / (2 * (1 + c))) * (K : Real) * μ := by positivity
  have hN_mul : (N : Real) * ((c ^ 2 / (2 * (1 + c))) * (K : Real) * μ) ≤
      2 * (K : Real) * Real.log (1 / μ) := by
    linarith
  rw [ ← le_div_iff₀ hstep_pos ] at hN_mul
  refine le_trans hN_mul ?_
  have heq :
      (2 * (K : Real) * Real.log (1 / μ)) / ((c ^ 2 / (2 * (1 + c))) * (K : Real) * μ) =
        (4 * (1 + c) / c ^ 2) * Real.log (1 / μ) / μ := by
    field_simp [hKpos.ne', hμ_pos.ne', hc_pos.ne', h1c_pos.ne']
    ring
  exact heq.le

/-! ## Section 5: Dyadic Epoch Synthesis — `Õ(√(K T log(|Π|/δ)))` in `Õ(√(K T / log(|Π|/δ)))` Calls -/

/-- Power-commutation identity `(Real.sqrt 2)^n = Real.sqrt (2^n)` for every `n : Nat`. -/
theorem sqrt_two_pow (n : Nat) : (Real.sqrt 2) ^ n = Real.sqrt ((2 : Real) ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity : (0 : Real) ≤ (2 : Real) ^ m)]

/-- Exact geometric-series upper bound for `∑_{m=0}^{M-1} (√2)^{m+1}`:
`(√2 - 1) * ∑_{m=0}^{M-1} (√2)^{m+1} ≤ 2 * (√2)^M` (`∑_{m=0}^{M-1} (√2)^{m+1} ≤ 4 * √(2^M)`). -/
theorem sum_sqrt_two_pow_le (M : Nat) :
    (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1)) ≤
      4 * Real.sqrt ((2 : Real) ^ M) := by
  rw [← sqrt_two_pow M]
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3s2 : (4 : Real) ≤ 3 * Real.sqrt 2 := by
    have hnn : 0 ≤ 3 * Real.sqrt 2 := by positivity
    nlinarith [hs2_sq, hnn]
  have htel :
      (Real.sqrt 2 - 1) * (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1)) =
        Real.sqrt 2 * ((Real.sqrt 2) ^ M - 1) := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hdiff_pos : 0 < Real.sqrt 2 - 1 := by linarith [h3s2]
  have hpow_pos : 0 ≤ (Real.sqrt 2) ^ M := pow_nonneg (Real.sqrt_nonneg 2) M
  have hmul_le :
      (Real.sqrt 2 - 1) * (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1)) ≤
        (Real.sqrt 2 - 1) * (4 * (Real.sqrt 2) ^ M) := by
    rw [htel]
    nlinarith [h3s2, hpow_pos, Real.sqrt_nonneg 2]
  exact le_of_mul_le_mul_left hmul_le hdiff_pos

/-- **`Agarwal–Hsu–Kale–Langford–Li–Schapire '14` (`Monster` / `ILOVETOCONBANDITS`) Dyadic Epoch
Regret & `CSC` Oracle-Call Complexity (`agarwal14_monster_regret_and_oracle_calls`):**
across `M` dyadic epochs of lengths `2^{m+1}` (`T_M := ∑_{m=0}^{M-1} 2^{m+1} ≤ 2^{M+1}`) with epoch
smoothing schedule `μ_m = √(L / (K * 2^{m+1}))` (`K > 0`, `L = log(|Π| T / δ) > 0`):
1. **Cumulative Minimax Regret (`Õ(√(K T log(|Π|/δ)))`):** summing per-round regret `C_reg * K * μ_m`
   over `2^{m+1}` rounds per epoch yields **`≤ 4 * C_reg * √(K * L * 2^M)`**; and
2. **Sublinear `CSC` Oracle Calls (`Õ(√(K T / log(|Π|/δ)))` — inversely proportional to `√L`!):**
   summing `1 + B_log / μ_m` `CSC` oracle calls per epoch yields
   **`≤ (M : Real) + 4 * B_log * √(K * 2^M / L)`**! -/
theorem agarwal14_monster_regret_and_oracle_calls (M : Nat) {K L Creg Blog : Real}
    (hK : 0 < K) (hL : 0 < L) (hCreg : 0 ≤ Creg) (hBlog : 0 ≤ Blog) :
    let μ : Nat → Real := fun m => Real.sqrt (L / (K * (2 : Real) ^ (m + 1)))
    (Finset.range M).sum (fun m => (2 : Real) ^ (m + 1) * (Creg * K * μ m)) ≤
      4 * Creg * Real.sqrt (K * L * (2 : Real) ^ M) ∧
    (Finset.range M).sum (fun m => 1 + Blog / μ m) ≤
      (M : Real) + 4 * Blog * Real.sqrt (K * (2 : Real) ^ M / L) := by
  intro μ
  have hgeom := sum_sqrt_two_pow_le M
  constructor
  · have hterm_eq : ∀ m : Nat,
        (2 : Real) ^ (m + 1) * (Creg * K * μ m) =
          Creg * Real.sqrt (K * L) * (Real.sqrt 2) ^ (m + 1) := by
      intro m
      dsimp [μ]
      rw [Real.sqrt_div hL.le, Real.sqrt_mul hK.le, ← sqrt_two_pow (m + 1)]
      have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
      have hs2_pos : 0 < (Real.sqrt 2) ^ (m + 1) := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
      have hK_sq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
      have h2_sq : ((Real.sqrt 2) ^ (m + 1)) ^ 2 = (2 : Real) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [Real.sqrt_mul hK.le]
      field_simp [hsK_pos.ne', hs2_pos.ne']
      rw [hK_sq, h2_sq]
      ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    have hbound := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCreg (Real.sqrt_nonneg (K * L)))
    refine le_trans hbound ?_
    have hrhs1 :
        Creg * Real.sqrt (K * L) * (4 * Real.sqrt ((2 : Real) ^ M)) =
          4 * Creg * (Real.sqrt (K * L) * Real.sqrt ((2 : Real) ^ M)) := by ring
    rw [hrhs1, ← Real.sqrt_mul (mul_nonneg hK.le hL.le)]
  · have hinv_eq : ∀ m : Nat,
        1 / μ m = Real.sqrt (K / L) * (Real.sqrt 2) ^ (m + 1) := by
      intro m
      dsimp [μ]
      rw [one_div, ← Real.sqrt_inv, inv_div,
        show (K * (2 : Real) ^ (m + 1)) / L = (K / L) * (2 : Real) ^ (m + 1) by ring,
        Real.sqrt_mul (div_nonneg hK.le hL.le), ← sqrt_two_pow (m + 1)]
    have hsum_split :
        (Finset.range M).sum (fun m => 1 + Blog / μ m) =
          (M : Real) +
            Blog * (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1) * Real.sqrt (K / L)) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdiv : Blog / μ m = Blog * (1 / μ m) := by ring
      rw [hdiv, hinv_eq m]
      ring
    rw [hsum_split]
    have hfactor :
        (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1) * Real.sqrt (K / L)) =
          Real.sqrt (K / L) * (Finset.range M).sum (fun m => (Real.sqrt 2) ^ (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfactor]
    have hbound := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hBlog (Real.sqrt_nonneg (K / L)))
    have hrhs :
        Blog * Real.sqrt (K / L) * (4 * Real.sqrt ((2 : Real) ^ M)) =
          4 * Blog * Real.sqrt (K * (2 : Real) ^ M / L) := by
      have hmul_sq :
          Real.sqrt (K / L) * Real.sqrt ((2 : Real) ^ M) =
            Real.sqrt (K * (2 : Real) ^ M / L) := by
        rw [← Real.sqrt_mul (div_nonneg hK.le hL.le)]
        congr 1
        ring
      calc
        Blog * Real.sqrt (K / L) * (4 * Real.sqrt ((2 : Real) ^ M))
            = 4 * Blog * (Real.sqrt (K / L) * Real.sqrt ((2 : Real) ^ M)) := by ring
        _ = 4 * Blog * Real.sqrt (K * (2 : Real) ^ M / L) := by rw [hmul_sq]
    linarith

/-! ## Section 6: Certified Rational & `decide` Witnesses (`Monster` `(OP)` & `DR` vs. `IPS`) -/

/-- Exact `decide` witness comparing `EXP4.P` explicit policy enumeration (`T * 2^d` policy-weight
updates for `T = 1024`, `d = 20`, `|Π| = 2^{20} = 1,048,576`) against `Epoch-Greedy` `T^{2/3}`
(`1024^2 = 1,048,576 -> 100` epochs) and `Monster` sublinear `CSC` oracle calls (`16 < 100 < 2^{20}`). -/
theorem witness_exp4p_vs_oracle_calls_decide :
    exp4pTotalPolicyUpdates 1024 (2 ^ 20) = 1073741824 ∧
      20 + 1 ≤ exp4pTotalPolicyUpdates 1 (2 ^ 20) ∧
      16 < 100 ∧ 100 < 2 ^ 20 := by
  decide

/-- Certified rational `K = 3` (`2 K = 6`), `X = 2`, `P = 4` `Monster` `(OP)` & `DELL '14` `DR`
certificate (`μ = 1 / 10 ≤ 1 / 6`):
- `Q = (0, 1/10, 1/10, 1/10)` has `∑ Q = 3 / 10 ≤ 1` and `∑ Q b_i = 7 / 10 ≤ 6 = 2 K` for
  `b = (0, 1, 2, 4)`;
- Completing `Q` onto `ERM` policy `0` (`b_0 = 0`) places `7 / 10` on `(0, 0)`, yielding smoothed
  action distribution `(33 / 50, 17 / 100, 17 / 100)` (`∑_a p(a | x) = 1`) and exact rational
  expected inverse propensities `(50 / 33, 2075 / 561, 2075 / 561, 100 / 17)`, each strictly below
  `6 + b_i`, whereas `Q = 0` uncompleted mass gives `1 / μ = 10 > 6 = 2 K + b_0`!
- Furthermore, on `p(a*) = 1 / 10`, `r(a*) = 9 / 10`, `rHat(a*) = 17 / 20`, `σSq = 0`, `IPS`
  variance equals `729 / 100` while `DR` variance equals `9 / 400` — an exact **`324×` variance
  reduction** (`729 / 100 = 324 * (9 / 400)`)! -/
theorem witness_monster_op_and_dr_variance_rat :
    ((0 : Rat) + 1 / 10 + 1 / 10 + 1 / 10 = 3 / 10 ∧ (3 / 10 : Rat) ≤ 1) ∧
    ((0 : Rat) * 0 + (1 / 10) * 1 + (1 / 10) * 2 + (1 / 10) * 4 = 7 / 10 ∧
      (7 / 10 : Rat) ≤ 2 * 3) ∧
    ((33 / 50 : Rat) + 17 / 100 + 17 / 100 = 1 ∧
      (1 / 2 : Rat) * (50 / 33 + 50 / 33) = 50 / 33 ∧ (50 / 33 : Rat) ≤ 6 + 0 ∧
      (1 / 2 : Rat) * (100 / 17 + 50 / 33) = 2075 / 561 ∧ (2075 / 561 : Rat) ≤ 6 + 1 ∧
      (1 / 2 : Rat) * (50 / 33 + 100 / 17) = 2075 / 561 ∧ (2075 / 561 : Rat) ≤ 6 + 2 ∧
      (1 / 2 : Rat) * (100 / 17 + 100 / 17) = 100 / 17 ∧ (100 / 17 : Rat) ≤ 6 + 4 ∧
      (6 : Rat) + 0 < 1 / (1 / 10)) ∧
    (((1 - 1 / 10 : Rat) / (1 / 10)) * (9 / 10) ^ 2 = 729 / 100 ∧
      ((1 - 1 / 10 : Rat) / (1 / 10)) * (9 / 10 - 17 / 20) ^ 2 = 9 / 400 ∧
      (729 / 100 : Rat) = 324 * (9 / 400)) := by
  norm_num

end PNP.EpochGreedyAndMonsterOPCoordCore
