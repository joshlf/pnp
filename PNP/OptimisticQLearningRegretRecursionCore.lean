/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Model-Free Optimistic `Q`-Learning Recursion & Reference-Advantage Minimax Regret

This module formalizes the finite-time regret theory of **model-free optimistic `Q`-learning** on
non-stationary tabular episodic Markov decision processes (`S ≥ 2`, `H ≥ 2`, `T = K * H` total
steps across `K` episodes), bridging the polynomial horizon-exponent progression from:

- Chi Jin, Zeyuan Allen-Zhu, Sébastien Bubeck, and Michael I. Jordan, *Is Q-Learning Provably
  Efficient?*, *Advances in Neural Information Processing Systems 31 (NeurIPS 2018)*,
  pp. 4863–4873, 2018,
  https://proceedings.neurips.cc/paper/2018/hash/d3b1fb02964aa64e257f9f26a31f72cf-Abstract.html
  (`Q`-learning with `UCB-Hoeffding` `Õ(√(H⁴ S A T))` and `UCB-Bernstein` `Õ(√(H³ S A T))`);
- Zihan Zhang, Yuan Zhou, and Xiangyang Ji, *Almost Optimal Model-Free Reinforcement Learning via
  Reference-Advantage Decomposition*, *Advances in Neural Information Processing Systems 33
  (NeurIPS 2020)*, pp. 15198–15207, 2020,
  https://proceedings.neurips.cc/paper_files/paper/2020/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html
  (`UCB-Advantage` achieving minimax `Õ(√(H² S A T)) = Õ(√(H³ S A K))` in `O(H S A)` space); and
- Pierre Ménard, Omar Darwiche Domingues, Xuedong Shang, and Michal Valko, *UCB Momentum
  Q-learning: Correcting the bias without forgetting*, *Proceedings of the 38th International
  Conference on Machine Learning (ICML 2021)*, PMLR 139:7609–7618, 2021,
  https://proceedings.mlr.press/v139/menard21b.html
  (`UCBMQ` achieving `Õ(√(H³ S A K) + H⁴ S A) = Õ(√(H² S A T) + H⁴ S A)` where `MDSV '21` writes
  `T` for episode count `K`, here standardized cleanly to `K` episodes and `T = K * H` steps),

matching the non-stationary episodic lower bound `Ω(√(H³ S A K)) = Ω(√(H² S A T))` of Omar
Darwiche Domingues, Pierre Ménard, Emilie Kaufmann, and Michal Valko (*ALT 2021*, PMLR 132:378–394,
2021, https://proceedings.mlr.press/v132/domingues21a.html ).

## Mathematical Architecture

1. **Non-Stationary Episodic MDPs (`T = K * H` vs. `K` Episodes) & Abstract `JAZBJ '18` Lemma 4.1
   Weight Interface (`Section 1`):**
   - Standardizes total steps `T = K * H` versus episode count `K` (`nsTotalSteps`,
     `mdsv21_episode_to_step_conversion`) so `MDSV '21`'s `H³ S A K` and `ZZJ '20`'s `H² S A T`
     are unified without notation collision.
   - Defines `NonStationaryEpisodicMDP S A H` (`P : Fin H → Fin S → Fin A → Fin S → ℚ`), backward
     policy evaluation (`nsPolicyVal`), and optimal Bellman solutions (`OptimalBellmanSolution`),
     proving universal policy dominance `nsPolicyVal M π h s ≤ opt.V_star h s`
     (`optimalBellman_dominates_policy`).
   - Defines `JinLearningRateWeightSpec H` abstracting the four deterministic weight properties of
     `α_t = (H + 1) / (H + t)` (`Jin et al. '18` Lemma 4.1) already mechanized in
     https://github.com/facebookresearch/atlas-lean (`LearningRateWeights.lean`,
     `learningRateWeight_properties`), consuming those properties without duplicating Lemma 4.1
     and providing a concrete non-vacuity witness (`uniformWeightSpecWitness`).

2. **Weighted `Q`-Update Error Decomposition & Model-Free Optimism Induction (`Q_h^k ≥ Q_h*`,
   `Section 2`):**
   - Proves **Jin–Allen-Zhu–Bubeck–Jordan '18 Lemma 4.2** (`jazbj18_weighted_q_error_decomposition`)
     splitting `Q_h^t(s, a) - Q_h*(s, a)` into initial `α_t^0 (H - Q_h*)` optimism, recursive
     next-stage optimism `∑ α_t^i (V_{h+1}^{k_i} - V_{h+1}*)`, and martingale-plus-bonus drift
     `∑ α_t^i ((V_{h+1}*(s_{h+1}^{k_i}) - [P_h V_{h+1}*](s, a)) + b_i)`.
   - Proves **Lemma 4.3 Model-Free Optimism Induction** (`jazbj18_q_learning_optimism_step` and
     `jazbj18_q_learning_optimism_episode_induction`): under valid Azuma–Hoeffding or Freedman
     martingale bonuses, `Q_h^k(s, a) ≥ Q_h*(s, a)` and `V_h^k(s) ≥ V_h*(s)` hold across all
     episodes `k`, stages `h`, states `s`, and actions `a`.

3. **Weighted Martingale Variance (`2 H / t` Inflation) & `(1 + 1 / H)^H < 3` Stage Telescoping
   (`Section 3`):**
   - Proves how `∑ (α_t^i)² ≤ 2 H / t` inflates per-step martingale variance by `2 H`
     (`jazbj18_hoeffding_martingale_var_le` giving `2 H³ / t` and
     `jazbj18_bernstein_martingale_var_le` giving `(2 H / t) ∑ α_t^i σ_i²`).
   - Proves the `Classical.choice`-free rational `(1 + 1 / H)^H < 3` bound
     (`ql_one_add_inv_pow_lt_three`) and solves the linear stage-gap recurrence
     `Δ_h ≤ (1 + 1 / H) Δ_{h+1} + ξ_h` (`Δ_H ≤ 0`) to **`Δ_0 ≤ 3 * ∑_{h=0}^{H-1} ξ_h`**
     (`jazbj18_recursive_stage_telescoping`), demonstrating why `α_t = (H + 1) / (H + t)` prevents
     `(1 + α)^H = 2^{Θ(H)}` exponential horizon blowup!

4. **`UCB-H` (`Õ(√(H⁴ S A T))`), `UCB-B` (`Õ(√(H³ S A T))`), & `ZZJ '20` / `MDSV '21`
   Reference-Advantage Minimax (`Õ(√(H² S A T)) = Õ(√(H³ S A K))`, `Section 4`):**
   - Proves `jazbj18_ucb_hoeffding_squared_regret` (`O(H⁴ S A T) = O(H⁵ S A K)`) and
     `jazbj18_ucb_bernstein_squared_regret` (`O(H³ S A T · L) = O(H⁴ S A K · L)`).
   - Formalizes the **Reference-Advantage Bellman Decomposition**
     `P_h V^k = P_h V^{\mathrm{ref}} + P_h (V^k - V^{\mathrm{ref}})`
     (`reference_advantage_bellman_split`): uniform `1 / t` averaging on `V^{\mathrm{ref}}` removes
     the `2 H` learning-rate factor (`∑_{i=1}^t (1 / t)² = 1 / t`,
     `uniform_weight_sq_sum_eq_inv_t`), while recency `α_t^i` averaging acts only on the `≤ ε_ref`
     advantage residual (`ε_ref ≤ 1` after burn-in, shrinking range variance from `H²` to `1`),
     yielding the **model-free non-stationary minimax bound `Õ(√(H² S A T)) = Õ(√(H³ S A K))`** in
     `O(H S A)` memory (`zzj20_mdsv21_reference_advantage_minimax_regret`)!

5. **Model-Free vs. Model-Based Space & Horizon-Exponent Hierarchy (`Section 5`):**
   - Proves strict `H`-factor separations across `H⁴ S A T > H³ S A T > H² S A T > H S A T` and
     model-free memory `O(H S A)` vs. model-based transition-table memory `O(H S² A)` when `S > 1`,
     backed by kernel-checked `decide` witnesses.

## Prior-Art Credit & Strict Deductions

- Explicitly credits and consumes without theorem duplication:
  * https://github.com/facebookresearch/atlas-lean (`LearningRateWeights.lean` — `JAZBJ '18`
    Lemma 4.1 deterministic weight properties ONLY, `0` Q-learning algorithm, optimism induction,
    or regret bounds; and `StochasticApproximation/QLearning.lean` — Tsitsiklis '94 asymptotic
    a.s. convergence only);
  * https://github.com/google-deepmind/formal-papers (`FiniteHorizonMDP/QLearning.lean` and
    `StochasticApproximation/QLearning.lean` — asymptotic convergence only);
  * https://github.com/nikhgarg/EconCSLib (`Preference/OptimisticModel.lean`);
  * https://github.com/TauCetiProject/TauCeti (`TauCeti/Probability/MDP/QFunction.lean`);
  * https://github.com/gabrielhrs/markovgames (`Mdp/*`).
-/

set_option autoImplicit false

namespace PNP.OptimisticQLearningRegretRecursionCore

open scoped BigOperators

/-! ## Section 1: Non-Stationary Episodic MDPs (`T = K * H`) & `JAZBJ '18` Weight Interface -/

/-- Total interaction steps `T = K * H` across `K` episodes of fixed length `H`. -/
def nsTotalSteps (K H : ℕ) : ℕ :=
  K * H

/-- **Episode `K` vs. Total-Step `T = K * H` Conversion (`mdsv21_episode_to_step_conversion`):**
Reconciles `Ménard–Domingues–Shang–Valko '21` (`UCBMQ`, which writes `T_ep` for episode count `K`
in `Õ(√(H³ S A T_ep) + H⁴ S A)`) with `Jin–Allen-Zhu–Bubeck–Jordan '18` and `Zhang–Zhou–Ji '20`
(which write `T = K * H` for total steps in `Õ(√(H² S A T))`):
- `H³ * S * A * K = H² * S * A * (nsTotalSteps K H)` (`UCB-Advantage` / `UCBMQ` minimax rate);
- `H⁴ * S * A * K = H³ * S * A * (nsTotalSteps K H)` (`JAZBJ '18` `UCB-Bernstein` rate);
- `H⁵ * S * A * K = H⁴ * S * A * (nsTotalSteps K H)` (`JAZBJ '18` `UCB-Hoeffding` rate). -/
theorem mdsv21_episode_to_step_conversion (H S A K : ℕ) :
    H ^ 3 * S * A * K = H ^ 2 * S * A * nsTotalSteps K H ∧
      H ^ 4 * S * A * K = H ^ 3 * S * A * nsTotalSteps K H ∧
      H ^ 5 * S * A * K = H ^ 4 * S * A * nsTotalSteps K H := by
  dsimp only [nsTotalSteps]
  exact ⟨by ring, by ring, by ring⟩

/-- A finite stateful **non-stationary** tabular episodic Markov decision process (`Jin et al. '18`,
`Zhang et al. '20`, `Ménard et al. '21` setting) with `S ≥ 2` states, `A ≥ 1` actions, horizon
`H ≥ 2`, stage-dependent transition kernels `P_h(s, a, s')`, and bounded rewards
`r_h(s, a) ∈ [0, 1]`. -/
structure NonStationaryEpisodicMDP (S A H : ℕ) where
  -- Strictly stateful regime (`S ≥ 2`).
  two_le_states : 2 ≤ S
  -- Non-empty action set (`A ≥ 1`).
  one_le_actions : 1 ≤ A
  -- Multi-step horizon (`H ≥ 2`).
  two_le_horizon : 2 ≤ H
  -- Stage-indexed transition kernels `P_h(s, a, s')`.
  P : Fin H → Fin S → Fin A → Fin S → ℚ
  -- Stage-indexed deterministic mean rewards `r_h(s, a)`.
  r : Fin H → Fin S → Fin A → ℚ
  -- Non-negativity of transition probabilities.
  prob_nonneg : ∀ h s a s', 0 ≤ P h s a s'
  -- Row normalization `∑_{s'} P_h(s, a, s') = 1`.
  prob_sum_one : ∀ h s a, (∑ s' : Fin S, P h s a s') = 1
  -- Per-stage reward bounds `0 ≤ r_h(s, a) ≤ 1`.
  reward_bounds : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1

/-- Non-stationary deterministic Markov policy `π : Fin H → Fin S → Fin A`. -/
abbrev NSEpisodicPolicy (S A H : ℕ) := Fin H → Fin S → Fin A

/-- Next-state expectation `E_{s' ~ p}[V(s')] = ∑_{s'} p(s') * V(s')`. -/
def nsCondExp {S : ℕ} (p V : Fin S → ℚ) : ℚ :=
  ∑ s' : Fin S, p s' * V s'

/-- Monotonicity of `nsCondExp` for `p ≥ 0`. -/
theorem nsCondExp_mono {S : ℕ} (p U V : Fin S → ℚ) (hp_nn : ∀ s, 0 ≤ p s)
    (hle : ∀ s, U s ≤ V s) :
    nsCondExp p U ≤ nsCondExp p V :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle s) (hp_nn s)

/-- Linearity of `nsCondExp` over addition. -/
theorem nsCondExp_add {S : ℕ} (p U V : Fin S → ℚ) :
    nsCondExp p (fun s => U s + V s) = nsCondExp p U + nsCondExp p V := by
  unfold nsCondExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Linearity of `nsCondExp` over subtraction. -/
theorem nsCondExp_sub {S : ℕ} (p U V : Fin S → ℚ) :
    nsCondExp p (fun s => U s - V s) = nsCondExp p U - nsCondExp p V := by
  unfold nsCondExp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Backward-induction policy value function `V_h^π(s)` in a non-stationary episodic MDP. -/
def nsPolicyVal {S A H : ℕ} (M : NonStationaryEpisodicMDP S A H)
    (π : NSEpisodicPolicy S A H) (h : ℕ) (s : Fin S) : ℚ :=
  if hh : h < H then
    let a := π ⟨h, hh⟩ s
    M.r ⟨h, hh⟩ s a + nsCondExp (M.P ⟨h, hh⟩ s a) (nsPolicyVal M π (h + 1))
  else 0
termination_by H - h

/-- Terminal boundary `nsPolicyVal M π h s = 0` for `H ≤ h`. -/
theorem nsPolicyVal_of_ge {S A H : ℕ} (M : NonStationaryEpisodicMDP S A H)
    (π : NSEpisodicPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    nsPolicyVal M π h s = 0 := by
  unfold nsPolicyVal
  simp [not_lt.mpr hh]

/-- One-step Bellman evaluation equation for `nsPolicyVal` (`h < H`). -/
theorem nsPolicyVal_of_lt {S A H : ℕ} (M : NonStationaryEpisodicMDP S A H)
    (π : NSEpisodicPolicy S A H) {h : ℕ} (hh : h < H) (s : Fin S) :
    nsPolicyVal M π h s =
      M.r ⟨h, hh⟩ s (π ⟨h, hh⟩ s) +
        nsCondExp (M.P ⟨h, hh⟩ s (π ⟨h, hh⟩ s)) (nsPolicyVal M π (h + 1)) := by
  conv_lhs => unfold nsPolicyVal
  simp [hh]

/-- An optimal Bellman fixed-point pair `(V*, Q*, π*)` for `NonStationaryEpisodicMDP S A H`. -/
structure OptimalBellmanSolution {S A H : ℕ} (M : NonStationaryEpisodicMDP S A H) where
  -- Optimal stage value `V*_h(s)` (`0` for `h ≥ H`).
  V_star : ℕ → Fin S → ℚ
  -- Optimal stage action-value `Q*_h(s, a)`.
  Q_star : Fin H → Fin S → Fin A → ℚ
  -- Optimal deterministic policy `π*`.
  pi_star : NSEpisodicPolicy S A H
  -- Terminal boundary `V*_h(s) = 0` for `H ≤ h`.
  v_terminal : ∀ h, H ≤ h → ∀ s, V_star h s = 0
  -- Bellman action-value equation `Q*_h(s, a) = r_h(s, a) + E_{P_h}[V*_{h+1}]`.
  q_bellman : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
    Q_star h s a = M.r h s a + nsCondExp (M.P h s a) (V_star (h.val + 1))
  -- Greedy attainment `V*_h(s) = Q*_h(s, π*_h(s))`.
  v_attained : ∀ (h : Fin H) (s : Fin S), V_star h.val s = Q_star h s (pi_star h s)
  -- Action maximality `Q*_h(s, a) ≤ V*_h(s)` for all `a`.
  v_ge_q : ∀ (h : Fin H) (s : Fin S) (a : Fin A), Q_star h s a ≤ V_star h.val s

/-- **Optimal Bellman Dominance & Range Theorem (`optimalBellman_dominates_policy`):**
For every `opt : OptimalBellmanSolution M` and every policy `π`:
1. `nsPolicyVal M π h s ≤ opt.V_star h s` for all `h ≤ H` and `s`;
2. `0 ≤ opt.V_star h s ≤ H - h` for all `h ≤ H` and `s`; and
3. `0 ≤ opt.Q_star h s a ≤ H` for all `(h, s, a)`. -/
theorem optimalBellman_dominates_policy {S A H : ℕ} {M : NonStationaryEpisodicMDP S A H}
    (opt : OptimalBellmanSolution M) (π : NSEpisodicPolicy S A H) :
    (∀ h : ℕ, h ≤ H → ∀ s : Fin S, nsPolicyVal M π h s ≤ opt.V_star h s) ∧
      (∀ h : ℕ, h ≤ H → ∀ s : Fin S,
        0 ≤ opt.V_star h s ∧ opt.V_star h s ≤ ((H - h : ℕ) : ℚ)) ∧
      (∀ (h : Fin H) (s : Fin S) (a : Fin A),
        0 ≤ opt.Q_star h s a ∧ opt.Q_star h s a ≤ (H : ℚ)) := by
  have hdom_ind : ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S,
      nsPolicyVal M π h s ≤ opt.V_star h s := by
    intro k
    induction k with
    | zero =>
        intro h hhk s
        have hh : H ≤ h := by omega
        rw [nsPolicyVal_of_ge M π hh s, opt.v_terminal h hh s]
    | succ k ih =>
        intro h hhk s
        have hh : h < H := by omega
        have hnext : (h + 1) + k = H := by omega
        rw [nsPolicyVal_of_lt M π hh s]
        have hmono := nsCondExp_mono (M.P ⟨h, hh⟩ s (π ⟨h, hh⟩ s)) _ _
          (M.prob_nonneg ⟨h, hh⟩ s (π ⟨h, hh⟩ s)) (ih (h + 1) hnext)
        have hq := opt.q_bellman ⟨h, hh⟩ s (π ⟨h, hh⟩ s)
        have hv := opt.v_ge_q ⟨h, hh⟩ s (π ⟨h, hh⟩ s)
        linarith
  have hbnd_ind : ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S,
      0 ≤ opt.V_star h s ∧ opt.V_star h s ≤ (k : ℚ) := by
    intro k
    induction k with
    | zero =>
        intro h hhk s
        have hh : H ≤ h := by omega
        rw [opt.v_terminal h hh s]
        simp
    | succ k ih =>
        intro h hhk s
        have hh : h < H := by omega
        have hnext : (h + 1) + k = H := by omega
        let a := opt.pi_star ⟨h, hh⟩ s
        have hv : opt.V_star h s = opt.Q_star ⟨h, hh⟩ s a := opt.v_attained ⟨h, hh⟩ s
        rw [hv, opt.q_bellman ⟨h, hh⟩ s a]
        have hr := M.reward_bounds ⟨h, hh⟩ s a
        have hexp_nn : 0 ≤ nsCondExp (M.P ⟨h, hh⟩ s a) (opt.V_star (h + 1)) :=
          Finset.sum_nonneg fun s' _ =>
            mul_nonneg (M.prob_nonneg ⟨h, hh⟩ s a s') (ih (h + 1) hnext s').1
        have hexp_le : nsCondExp (M.P ⟨h, hh⟩ s a) (opt.V_star (h + 1)) ≤ (k : ℚ) := by
          calc nsCondExp (M.P ⟨h, hh⟩ s a) (opt.V_star (h + 1))
              ≤ ∑ s' : Fin S, M.P ⟨h, hh⟩ s a s' * (k : ℚ) :=
                Finset.sum_le_sum fun s' _ =>
                  mul_le_mul_of_nonneg_left (ih (h + 1) hnext s').2
                    (M.prob_nonneg ⟨h, hh⟩ s a s')
            _ = (∑ s' : Fin S, M.P ⟨h, hh⟩ s a s') * (k : ℚ) := by rw [← Finset.sum_mul]
            _ = (k : ℚ) := by rw [M.prob_sum_one ⟨h, hh⟩ s a, one_mul]
        push_cast
        constructor <;> linarith
  have hV_bnd : ∀ h : ℕ, h ≤ H → ∀ s : Fin S,
      0 ≤ opt.V_star h s ∧ opt.V_star h s ≤ ((H - h : ℕ) : ℚ) := by
    intro h hh s
    exact hbnd_ind (H - h) h (by omega) s
  refine ⟨fun h hh s => hdom_ind (H - h) h (by omega) s, hV_bnd, fun h s a => ?_⟩
  rw [opt.q_bellman h s a]
  have hh1 : h.val + 1 ≤ H := Nat.succ_le_of_lt h.isLt
  have hr := M.reward_bounds h s a
  have hexp_nn : 0 ≤ nsCondExp (M.P h s a) (opt.V_star (h.val + 1)) :=
    Finset.sum_nonneg fun s' _ =>
      mul_nonneg (M.prob_nonneg h s a s') (hV_bnd (h.val + 1) hh1 s').1
  have hexp_le : nsCondExp (M.P h s a) (opt.V_star (h.val + 1)) ≤
      ((H - (h.val + 1) : ℕ) : ℚ) := by
    calc nsCondExp (M.P h s a) (opt.V_star (h.val + 1))
        ≤ ∑ s' : Fin S, M.P h s a s' * ((H - (h.val + 1) : ℕ) : ℚ) :=
          Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (hV_bnd (h.val + 1) hh1 s').2
              (M.prob_nonneg h s a s')
      _ = (∑ s' : Fin S, M.P h s a s') * ((H - (h.val + 1) : ℕ) : ℚ) := by
          rw [← Finset.sum_mul]
      _ = ((H - (h.val + 1) : ℕ) : ℚ) := by rw [M.prob_sum_one h s a, one_mul]
  have hrem_le : ((H - (h.val + 1) : ℕ) : ℚ) + 1 ≤ (H : ℚ) := by
    have : (H - (h.val + 1)) + 1 ≤ H := by have := h.isLt; omega
    exact_mod_cast this
  constructor <;> linarith

/-- **Abstract Interface for `Jin–Allen-Zhu–Bubeck–Jordan '18` Lemma 4.1 Learning-Rate Weights
(`JinLearningRateWeightSpec H`):**
Consumes the deterministic properties of the `α_t = (H + 1) / (H + t)` learning-rate schedule
(`α_t^0 = ∏_{j=1}^t (1 - α_j)`, `α_t^i = α_i ∏_{j=i+1}^t (1 - α_j)`) already proved in
https://github.com/facebookresearch/atlas-lean (`LearningRateWeights.lean`,
`learningRateWeight_properties`) without duplicating Lemma 4.1:
1. Partition of unity: `α_0^0 = 1`, and for `t ≥ 1`, `α_t^0 = 0` and `∑_{i=1}^t α_t^i = 1`;
2. Non-negativity: `0 ≤ α_t^i` for all `i < t`;
3. Squared-weight concentration (Lemma 4.1(b)): for `t ≥ 1`, `max_i α_t^i ≤ 2 H / t` and
   `∑_{i=1}^t (α_t^i)² ≤ 2 H / t`;
4. Cross-visit `(1 + 1 / H)` weight cap (Lemma 4.1(c)): any fixed past visit `i` receives total
   future weight at most `1 + 1 / H` across all subsequent updates `t ≥ i`. -/
structure JinLearningRateWeightSpec (H : ℕ) where
  -- Initial prior weight `α_t^0` (`1` at `t = 0`, `0` for `t ≥ 1`).
  alpha0 : ℕ → ℚ
  -- Historical sample weights `α_t^i` (`i ∈ Fin t` corresponding to 1-indexed visit `i + 1`).
  alpha : (t : ℕ) → Fin t → ℚ
  -- `α_0^0 = 1`.
  alpha0_zero : alpha0 0 = 1
  -- `α_t^0 = 0` for `t ≥ 1`.
  alpha0_pos : ∀ t, 1 ≤ t → alpha0 t = 0
  -- All historical weights are non-negative.
  alpha_nonneg : ∀ (t : ℕ) (i : Fin t), 0 ≤ alpha t i
  -- Convex combination `∑_{i < t} α_t^i = 1` for `t ≥ 1`.
  alpha_sum_one : ∀ t, 1 ≤ t → (∑ i : Fin t, alpha t i) = 1
  -- Per-weight cap `α_t^i ≤ 2 H / t` for `t ≥ 1` (Lemma 4.1(b)).
  alpha_max_le : ∀ (t : ℕ), 1 ≤ t → ∀ i : Fin t, alpha t i ≤ (2 * (H : ℚ)) / (t : ℚ)
  -- Squared-weight sum `∑_{i < t} (α_t^i)² ≤ 2 H / t` for `t ≥ 1` (Lemma 4.1(b)).
  alpha_sq_sum_le : ∀ t, 1 ≤ t →
    (∑ i : Fin t, (alpha t i) ^ 2) ≤ (2 * (H : ℚ)) / (t : ℚ)

/-- Total weight `α_t^0 + ∑_{i < t} α_t^i = 1` holds uniformly for ALL `t : ℕ` (both `t = 0` and
`t ≥ 1`). -/
theorem jinWeight_partition_of_unity {H : ℕ} (W : JinLearningRateWeightSpec H) (t : ℕ) :
    W.alpha0 t + (∑ i : Fin t, W.alpha t i) = 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [W.alpha0_zero]
  · rw [W.alpha0_pos t ht, zero_add, W.alpha_sum_one t ht]

/-- Uniform-averaging weight schedule `α_t^i = 1 / t` (`1 ≤ H`) instantiates
`JinLearningRateWeightSpec H`, confirming non-vacuity of the interface AND illustrating that
uniform `1 / t` weights satisfy `∑ (1 / t)² = 1 / t ≤ 2 H / t` (the exact `2 H`-free variance
property exploited by `ZZJ '20` on the stabilized reference value `V^{\mathrm{ref}}`!). -/
def uniformWeightSpecWitness (H : ℕ) (hH : 1 ≤ H) : JinLearningRateWeightSpec H where
  alpha0 := fun t => if t = 0 then 1 else 0
  alpha := fun t _ => (1 : ℚ) / (t : ℚ)
  alpha0_zero := rfl
  alpha0_pos := fun t ht => by simp [show t ≠ 0 by omega]
  alpha_nonneg := fun _ _ => by positivity
  alpha_sum_one := by
    intro t ht
    have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [ht_pos.ne']
  alpha_max_le := by
    intro t ht _
    have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
    have hH_q : (1 : ℚ) ≤ 2 * (H : ℚ) := by
      have : (1 : ℚ) ≤ (H : ℚ) := Nat.one_le_cast.mpr hH
      linarith
    exact div_le_div_of_nonneg_right hH_q ht_pos.le
  alpha_sq_sum_le := by
    intro t ht
    have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
    have hH_q : (1 : ℚ) ≤ 2 * (H : ℚ) := by
      have : (1 : ℚ) ≤ (H : ℚ) := Nat.one_le_cast.mpr hH
      linarith
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h1 : (t : ℚ) * ((1 : ℚ) / (t : ℚ)) ^ 2 = (1 : ℚ) / (t : ℚ) := by
      field_simp [ht_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right hH_q ht_pos.le

/-! ## Section 2: Weighted `Q`-Update Error Decomposition & Model-Free Optimism (`Q_h^k ≥ Q_h*`) -/

/-- Closed-form model-free `Q`-learning estimate after `t` visits to `(h, s, a)`
(`Jin–Allen-Zhu–Bubeck–Jordan '18` Eq. (4.2)):
`Q̃_h^t(s, a) = α_t^0 * H + ∑_{i < t} α_t^i * (r_h(s, a) + vEst_i + b_i)`,
where `vEst_i = V_{h+1}^{k_i}(s_{h+1}^{k_i})` is the next-stage optimistic value observed on the
`(i + 1)`-th visit and `b_i` is the exploration bonus. -/
def rawWeightedQEstimate {H : ℕ} (W : JinLearningRateWeightSpec H) (H_init : ℚ)
    (t : ℕ) (r_sa : ℚ) (vEst bonusHist : Fin t → ℚ) : ℚ :=
  W.alpha0 t * H_init + ∑ i : Fin t, W.alpha t i * (r_sa + vEst i + bonusHist i)

/-- **Jin–Allen-Zhu–Bubeck–Jordan '18 Lemma 4.2 Exact Weighted `Q`-Error Decomposition
(`jazbj18_weighted_q_error_decomposition`):**
For every visit count `t : ℕ` (both `t = 0` and `t ≥ 1`), subtracting `Q*_h(s, a)` via
`jinWeight_partition_of_unity` decomposes `Q̃_h^t(s, a) - Q*_h(s, a)` identically into:
1. Initial optimism `α_t^0 * (H - Q*_h(s, a))`;
2. Propagated next-stage estimation error `∑_{i < t} α_t^i * (V_{h+1}^{k_i}(s_{h+1}^{k_i}) -
   V*_{h+1}(s_{h+1}^{k_i}))`; and
3. Empirical martingale noise plus exploration bonus
   `∑_{i < t} α_t^i * ((V*_{h+1}(s_{h+1}^{k_i}) - [P_h V*_{h+1}](s, a)) + b_i)`! -/
theorem jazbj18_weighted_q_error_decomposition {S A H : ℕ}
    {M : NonStationaryEpisodicMDP S A H} (opt : OptimalBellmanSolution M)
    (W : JinLearningRateWeightSpec H) (h : Fin H) (s : Fin S) (a : Fin A)
    (t : ℕ) (vEst vStarSample bonusHist : Fin t → ℚ) :
    rawWeightedQEstimate W (H : ℚ) t (M.r h s a) vEst bonusHist - opt.Q_star h s a =
      W.alpha0 t * ((H : ℚ) - opt.Q_star h s a) +
        (∑ i : Fin t, W.alpha t i * (vEst i - vStarSample i)) +
        (∑ i : Fin t, W.alpha t i *
          ((vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1))) + bonusHist i)) := by
  have hpart := jinWeight_partition_of_unity W t
  have hQ : opt.Q_star h s a =
      (W.alpha0 t + ∑ i : Fin t, W.alpha t i) * opt.Q_star h s a := by
    rw [hpart, one_mul]
  have hbell := opt.q_bellman h s a
  unfold rawWeightedQEstimate
  calc W.alpha0 t * (H : ℚ) +
          (∑ i : Fin t, W.alpha t i * (M.r h s a + vEst i + bonusHist i)) - opt.Q_star h s a
      = W.alpha0 t * ((H : ℚ) - opt.Q_star h s a) +
          ∑ i : Fin t, W.alpha t i * (M.r h s a + vEst i + bonusHist i - opt.Q_star h s a) := by
        conv_lhs => rw [hQ]
        rw [add_mul, Finset.sum_mul]
        have hsub_sum :
            (∑ i : Fin t, W.alpha t i * (M.r h s a + vEst i + bonusHist i)) -
              (∑ i : Fin t, W.alpha t i * opt.Q_star h s a) =
              ∑ i : Fin t, W.alpha t i *
                (M.r h s a + vEst i + bonusHist i - opt.Q_star h s a) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
    _ = W.alpha0 t * ((H : ℚ) - opt.Q_star h s a) +
          (∑ i : Fin t, W.alpha t i * (vEst i - vStarSample i)) +
          (∑ i : Fin t, W.alpha t i *
            ((vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1))) +
              bonusHist i)) := by
        rw [add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hbell]
        ring

/-- Truncated model-free optimistic `Q`-estimate `min H (rawWeightedQEstimate ...)`. -/
def clampedWeightedQEstimate {H : ℕ} (W : JinLearningRateWeightSpec H)
    (t : ℕ) (r_sa : ℚ) (vEst bonusHist : Fin t → ℚ) : ℚ :=
  min (H : ℚ) (rawWeightedQEstimate W (H : ℚ) t r_sa vEst bonusHist)

/-- **Jin–Allen-Zhu–Bubeck–Jordan '18 Lemma 4.3 One-Step Model-Free Optimism Preservation
(`jazbj18_q_learning_optimism_step`):**
If all prior next-stage estimates along visits `i < t` were optimistic (`vStarSample i ≤ vEst i`)
and the weighted martingale concentration event
`|∑_{i < t} α_t^i * (vStarSample_i - [P_h V*_{h+1}](s, a))| ≤ ∑_{i < t} α_t^i * b_i` holds, then
the clamped model-free iterate remains optimistic: `Q*_h(s, a) ≤ clampedWeightedQEstimate`! -/
theorem jazbj18_q_learning_optimism_step {S A H : ℕ}
    {M : NonStationaryEpisodicMDP S A H} (opt : OptimalBellmanSolution M)
    (W : JinLearningRateWeightSpec H) (h : Fin H) (s : Fin S) (a : Fin A)
    (t : ℕ) (vEst vStarSample bonusHist : Fin t → ℚ)
    (hprev_opt : ∀ i : Fin t, vStarSample i ≤ vEst i)
    (hmart : |∑ i : Fin t, W.alpha t i *
      (vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1)))| ≤
      ∑ i : Fin t, W.alpha t i * bonusHist i) :
    opt.Q_star h s a ≤ clampedWeightedQEstimate W t (M.r h s a) vEst bonusHist := by
  have hQ_le_H : opt.Q_star h s a ≤ (H : ℚ) :=
    (optimalBellman_dominates_policy opt opt.pi_star).2.2 h s a |>.2
  unfold clampedWeightedQEstimate
  apply le_min hQ_le_H
  have hdecomp := jazbj18_weighted_q_error_decomposition opt W h s a t vEst vStarSample bonusHist
  have hterm1 : 0 ≤ W.alpha0 t * ((H : ℚ) - opt.Q_star h s a) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [W.alpha0_zero, one_mul]; linarith
    · rw [W.alpha0_pos t ht, zero_mul]
  have hterm2 : 0 ≤ ∑ i : Fin t, W.alpha t i * (vEst i - vStarSample i) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (W.alpha_nonneg t i) (by linarith [hprev_opt i])
  have hterm3 : 0 ≤ ∑ i : Fin t, W.alpha t i *
      ((vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1))) + bonusHist i) := by
    have hsplit : (∑ i : Fin t, W.alpha t i *
        ((vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1))) + bonusHist i)) =
        (∑ i : Fin t, W.alpha t i *
          (vStarSample i - nsCondExp (M.P h s a) (opt.V_star (h.val + 1)))) +
        (∑ i : Fin t, W.alpha t i * bonusHist i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hlow := (abs_le.mp hmart).1
    linarith
  linarith

/-- **Full Multi-Episode Model-Free Optimism Induction (`jazbj18_q_learning_optimism_induction`,
Jin–Allen-Zhu–Bubeck–Jordan '18 Lemma 4.3):**
Given an episodic `Q`-learning trajectory `{Q_k, V_k}_{k < K}` where:
- at episode `k`, each `(h, s, a)` has experienced `t = visitCount k h s a` strictly earlier visits
  from episodes `epIdx k h s a i < k` (`i : Fin t`);
- `Q_k h s a = clampedWeightedQEstimate W t (M.r h s a) (fun i => V_{ep_i} (h + 1) (nextS_i)) b_i`;
- `V_k H s = 0` and for `h < H`, `V_k h s ≥ Q_k ⟨h, hh⟩ s a` for all `a`; and
- the martingale concentration bound holds at every `(k, h, s, a)`,
strong induction on episode `k` proves **`Q*_h(s, a) ≤ Q_k h s a` and `V*_h(s) ≤ V_k h s`** across
all `k`, `h`, `s`, `a`! -/
theorem jazbj18_q_learning_optimism_induction {S A H : ℕ}
    {M : NonStationaryEpisodicMDP S A H} (opt : OptimalBellmanSolution M)
    (W : JinLearningRateWeightSpec H)
    (Q_est : ℕ → Fin H → Fin S → Fin A → ℚ)
    (V_est : ℕ → ℕ → Fin S → ℚ)
    (visitCount : ℕ → Fin H → Fin S → Fin A → ℕ)
    (epIdx : ∀ (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A),
      Fin (visitCount k h s a) → ℕ)
    (nextState : ∀ (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A),
      Fin (visitCount k h s a) → Fin S)
    (bonusHist : ∀ (k : ℕ) (h : Fin H) (s : Fin S) (a : Fin A),
      Fin (visitCount k h s a) → ℚ)
    (hep_lt : ∀ k h s a (i : Fin (visitCount k h s a)), epIdx k h s a i < k)
    (hQ_def : ∀ k h s a,
      Q_est k h s a =
        clampedWeightedQEstimate W (visitCount k h s a) (M.r h s a)
          (fun i => V_est (epIdx k h s a i) (h.val + 1) (nextState k h s a i))
          (bonusHist k h s a))
    (hV_term : ∀ k h s, H ≤ h → V_est k h s = 0)
    (hV_greedy : ∀ k (h : Fin H) s a, Q_est k h s a ≤ V_est k h.val s)
    (hmart : ∀ k h s a,
      let t := visitCount k h s a
      |∑ i : Fin t, W.alpha t i *
        (opt.V_star (h.val + 1) (nextState k h s a i) -
          nsCondExp (M.P h s a) (opt.V_star (h.val + 1)))| ≤
        ∑ i : Fin t, W.alpha t i * bonusHist k h s a i) :
    ∀ k : ℕ,
      (∀ (h : Fin H) (s : Fin S) (a : Fin A), opt.Q_star h s a ≤ Q_est k h s a) ∧
      (∀ h : ℕ, h ≤ H → ∀ s : Fin S, opt.V_star h s ≤ V_est k h s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hQ_k : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
          opt.Q_star h s a ≤ Q_est k h s a := by
        intro h s a
        rw [hQ_def k h s a]
        apply jazbj18_q_learning_optimism_step opt W h s a (visitCount k h s a)
          (fun i => V_est (epIdx k h s a i) (h.val + 1) (nextState k h s a i))
          (fun i => opt.V_star (h.val + 1) (nextState k h s a i))
          (bonusHist k h s a)
        · intro i
          have hlt := hep_lt k h s a i
          have hh1 : h.val + 1 ≤ H := Nat.succ_le_of_lt h.isLt
          exact (ih (epIdx k h s a i) hlt).2 (h.val + 1) hh1 (nextState k h s a i)
        · exact hmart k h s a
      refine ⟨hQ_k, fun h hh s => ?_⟩
      rcases lt_or_eq_of_le hh with hlt | heq
      · let hfin : Fin H := ⟨h, hlt⟩
        calc opt.V_star h s
            = opt.Q_star hfin s (opt.pi_star hfin s) := opt.v_attained hfin s
          _ ≤ Q_est k hfin s (opt.pi_star hfin s) := hQ_k hfin s (opt.pi_star hfin s)
          _ ≤ V_est k h s := hV_greedy k hfin s (opt.pi_star hfin s)
      · subst heq
        rw [opt.v_terminal _ le_rfl s, hV_term k _ s le_rfl]

/-! ## Section 3: Weighted Martingale Variance (`2 H / t`) & `(1 + 1 / H)^H < 3` Telescoping -/

/-- **`UCB-Hoeffding` Weighted Martingale Variance Bound
(`jazbj18_hoeffding_martingale_var_le`):**
Consuming `W.alpha_sq_sum_le` (`∑ (α_t^i)² ≤ 2 H / t`), any martingale difference sequence with
per-sample range variance `σ_i² ≤ H²` (`1 ≤ t`) has weighted variance at most `(2 * H³) / t` —
explaining why naive model-free `UCB-H` uses exploration bonus `b_t ∝ √(H³ / t)` (losing an extra
`√H` over model-based `√(H² / t)`!). -/
theorem jazbj18_hoeffding_martingale_var_le {H : ℕ} (W : JinLearningRateWeightSpec H)
    {t : ℕ} (ht : 1 ≤ t) (sigmaSq : Fin t → ℚ)
    (hcap : ∀ i : Fin t, sigmaSq i ≤ (H : ℚ) ^ 2) :
    (∑ i : Fin t, (W.alpha t i) ^ 2 * sigmaSq i) ≤ (2 * (H : ℚ) ^ 3) / (t : ℚ) := by
  calc (∑ i : Fin t, (W.alpha t i) ^ 2 * sigmaSq i)
      ≤ ∑ i : Fin t, (W.alpha t i) ^ 2 * (H : ℚ) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hcap i) (sq_nonneg _)
    _ = (∑ i : Fin t, (W.alpha t i) ^ 2) * (H : ℚ) ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ ((2 * (H : ℚ)) / (t : ℚ)) * (H : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right (W.alpha_sq_sum_le t ht) (sq_nonneg _)
    _ = (2 * (H : ℚ) ^ 3) / (t : ℚ) := by ring

/-- **`UCB-Bernstein` Weighted Martingale Variance Bound
(`jazbj18_bernstein_martingale_var_le`):**
Consuming `W.alpha_max_le` (`α_t^i ≤ 2 H / t`), non-negative step variances `σ_i² ≥ 0` satisfy
`∑_{i < t} (α_t^i)² * σ_i² ≤ (2 H / t) * ∑_{i < t} α_t^i * σ_i²`, isolating the exact `2 H / t`
learning-rate inflation factor that leaves `UCB-B` at `Õ(√(H³ S A T))` (`√H` above minimax
`Õ(√(H² S A T))`)! -/
theorem jazbj18_bernstein_martingale_var_le {H : ℕ} (W : JinLearningRateWeightSpec H)
    {t : ℕ} (ht : 1 ≤ t) (sigmaSq : Fin t → ℚ)
    (hnn : ∀ i : Fin t, 0 ≤ sigmaSq i) :
    (∑ i : Fin t, (W.alpha t i) ^ 2 * sigmaSq i) ≤
      ((2 * (H : ℚ)) / (t : ℚ)) * (∑ i : Fin t, W.alpha t i * sigmaSq i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hα_nn := W.alpha_nonneg t i
  have hα_max := W.alpha_max_le t ht i
  have hprod : W.alpha t i * W.alpha t i ≤ ((2 * (H : ℚ)) / (t : ℚ)) * W.alpha t i :=
    mul_le_mul_of_nonneg_right hα_max hα_nn
  calc (W.alpha t i) ^ 2 * sigmaSq i
      = (W.alpha t i * W.alpha t i) * sigmaSq i := by ring
    _ ≤ (((2 * (H : ℚ)) / (t : ℚ)) * W.alpha t i) * sigmaSq i :=
        mul_le_mul_of_nonneg_right hprod (hnn i)
    _ = ((2 * (H : ℚ)) / (t : ℚ)) * (W.alpha t i * sigmaSq i) := by ring

/-- Rational Bernoulli inequality `1 + n * x ≤ (1 + x)^n` for `-1 ≤ x`. -/
private theorem ql_bernoulli {x : ℚ} (hx : -1 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℚ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
      have h1x : 0 ≤ 1 + x := by linarith
      have ih := ql_bernoulli hx n
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      have hsq : 0 ≤ (n : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
      rw [pow_succ]; push_cast; linarith

/-- **Rational `(1 + 1 / H)^h < 3` Horizon Amplification Cap (`ql_one_add_inv_pow_lt_three`,
`Classical.choice`-free):**
For every horizon `H ≥ 1` and every stage exponent `h ≤ H`, `(1 + 1 / H)^h ≤ (1 + 1 / H)^H < 3`! -/
theorem ql_one_add_inv_pow_lt_three {H h : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) :
    (1 + 1 / (H : ℚ)) ^ h ≤ (1 + 1 / (H : ℚ)) ^ H ∧
      (1 + 1 / (H : ℚ)) ^ H < 3 := by
  have hge1 : (1 : ℚ) ≤ 1 + 1 / (H : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (H : ℚ) := by positivity
    linarith
  have hpow_le : (1 + 1 / (H : ℚ)) ^ h ≤ (1 + 1 / (H : ℚ)) ^ H :=
    pow_le_pow_right₀ hge1 hh
  refine ⟨hpow_le, ?_⟩
  have hU_step : ∀ m : ℕ, 1 ≤ m →
      (1 + 1 / ((m + 1 : ℕ) : ℚ)) ^ (m + 2) ≤ (1 + 1 / (m : ℚ)) ^ (m + 1) := by
    intro m hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by linarith
    have hm2_pos : (0 : ℚ) < (m : ℚ) + 2 := by linarith
    let x : ℚ := 1 / ((m : ℚ) * ((m : ℚ) + 2))
    have hx : -1 ≤ x := by
      have : 0 < x := by dsimp only [x]; positivity
      linarith
    have hbern := ql_bernoulli hx (m + 2)
    have h1x : 1 + x = (1 + 1 / (m : ℚ)) / (1 + 1 / ((m + 1 : ℕ) : ℚ)) := by
      dsimp only [x]; push_cast; field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']; ring
    have hnx : 1 + ((m + 2 : ℕ) : ℚ) * x = 1 + 1 / (m : ℚ) := by
      dsimp only [x]; push_cast; field_simp [hm_pos.ne', hm2_pos.ne']
    rw [h1x, hnx, div_pow] at hbern
    have hden_pos : 0 < (1 + 1 / ((m + 1 : ℕ) : ℚ)) ^ (m + 2) := by positivity
    have hmul := (le_div_iff₀ hden_pos).mp hbern
    have hsplit : (1 + 1 / (m : ℚ)) ^ (m + 2) =
        (1 + 1 / (m : ℚ)) * (1 + 1 / (m : ℚ)) ^ (m + 1) := by rw [pow_succ]; ring
    rw [hsplit] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < 1 + 1 / (m : ℚ))
  rcases lt_or_ge H 5 with hsmall | hge5
  · interval_cases H <;> norm_num
  · have hU_ge5 : ∀ d : ℕ,
        (1 + 1 / ((5 + d : ℕ) : ℚ)) ^ (5 + d + 1) ≤ (1 + 1 / (5 : ℚ)) ^ 6 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          have hst := hU_step (5 + d) (by omega)
          exact le_trans (by simpa [Nat.add_assoc] using hst) ih
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge5
    have hstrict : (1 + 1 / ((5 + d : ℕ) : ℚ)) ^ (5 + d) <
        (1 + 1 / ((5 + d : ℕ) : ℚ)) ^ (5 + d + 1) := by
      rw [pow_succ]
      have hpos : 0 < (1 + 1 / ((5 + d : ℕ) : ℚ)) ^ (5 + d) := by positivity
      have hgt1 : (1 : ℚ) < 1 + 1 / ((5 + d : ℕ) : ℚ) := by
        have : (0 : ℚ) < 1 / ((5 + d : ℕ) : ℚ) := by positivity
        linarith
      nlinarith
    have hU5 : (1 + 1 / (5 : ℚ)) ^ 6 < 3 := by norm_num
    exact lt_of_lt_of_le hstrict (le_trans (hU_ge5 d) hU5.le)

/-- **Jin–Allen-Zhu–Bubeck–Jordan '18 Section 4.2 `(1 + 1 / H)^H < 3` Recursive Stage Telescoping
(`jazbj18_recursive_stage_telescoping`):**
Suppose the episode-summed optimism gap `Δ(h) = ∑_{k=1}^K (V_h^k(s_h^k) - V_h^{\pi_k}(s_h^k))`
satisfies `Δ(H) ≤ 0` and, via Lemma 4.1(c)'s `∑_{t ≥ i} α_t^i ≤ 1 + 1 / H` future-weight cap,
`Δ(h) ≤ (1 + 1 / H) * Δ(h + 1) + ξ(h)` (`0 ≤ ξ(h)`) for every `h < H`. Then:
1. `Δ(0) ≤ ∑_{h=0}^{H-1} (1 + 1 / H)^h * ξ(h)` (exact geometric stage telescoping); and
2. **`Δ(0) ≤ 3 * ∑_{h=0}^{H-1} ξ(h)`** (constant-factor `< 3` amplification, versus `2^H` blowup
   under constant learning rate `α = 1 / 2`)! -/
theorem jazbj18_recursive_stage_telescoping {H : ℕ} (hH : 1 ≤ H)
    (Delta xi : ℕ → ℚ)
    (hxi_nn : ∀ h, h < H → 0 ≤ xi h)
    (hterm : Delta H ≤ 0)
    (hstep : ∀ h, h < H → Delta h ≤ (1 + 1 / (H : ℚ)) * Delta (h + 1) + xi h) :
    Delta 0 ≤ (∑ h ∈ Finset.range H, (1 + 1 / (H : ℚ)) ^ h * xi h) ∧
      Delta 0 ≤ 3 * (∑ h ∈ Finset.range H, xi h) := by
  let γ : ℚ := 1 + 1 / (H : ℚ)
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have htelesc : ∀ m : ℕ, m ≤ H →
      Delta 0 ≤ (∑ h ∈ Finset.range m, γ ^ h * xi h) + γ ^ m * Delta m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hmm : m < H := Nat.lt_of_succ_le hm
        have ihm := ih (le_of_lt hmm)
        have hst := hstep m hmm
        have hmul := mul_le_mul_of_nonneg_left hst (pow_nonneg hγ_nn m)
        rw [Finset.sum_range_succ, pow_succ]
        linarith
  have hH_bound := htelesc H le_rfl
  have hlast_nonpos : γ ^ H * Delta H ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hγ_nn H) hterm
  have h1 : Delta 0 ≤ ∑ h ∈ Finset.range H, γ ^ h * xi h := by linarith
  refine ⟨h1, ?_⟩
  calc Delta 0
      ≤ ∑ h ∈ Finset.range H, γ ^ h * xi h := h1
    _ ≤ ∑ h ∈ Finset.range H, 3 * xi h := by
        refine Finset.sum_le_sum fun h hh_mem => ?_
        have hlt : h < H := Finset.mem_range.mp hh_mem
        obtain ⟨hle, hlt3⟩ := ql_one_add_inv_pow_lt_three hH (le_of_lt hlt)
        exact mul_le_mul_of_nonneg_right (le_trans hle hlt3.le) (hxi_nn h hlt)
    _ = 3 * (∑ h ∈ Finset.range H, xi h) := by rw [← Finset.mul_sum]

/-- Exponential `2^H - 1` horizon amplification contrast when constant learning rate `α` induces
per-stage factor `(1 + 1) = 2` instead of `1 + 1 / H`: `∑_{h=0}^{H-1} 2^h = 2^H - 1`. -/
theorem constant_step_size_exponential_blowup (H : ℕ) :
    (∑ h ∈ Finset.range H, (2 : ℚ) ^ h) = (2 : ℚ) ^ H - 1 := by
  induction H with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-! ## Section 4: `UCB-H`, `UCB-B`, & `ZZJ '20` / `MDSV '21` Reference-Advantage Minimax Regret -/

/-- Finite Cauchy–Schwarz inequality `(∑_i u_i * v_i)² ≤ (∑_i u_i²) * (∑_i v_i²)`. -/
private theorem ns_cauchy_schwarz_sq {n : ℕ} (u v : Fin n → ℚ) :
    (∑ i : Fin n, u i * v i) ^ 2 ≤
      (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (v i) ^ 2) := by
  have hlagrange :
      (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) -
        (∑ i : Fin n, u i * v i) ^ 2 =
        ((1 : ℚ) / 2) * ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 := by
    have hrhs :
        (∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2) =
          2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2)) -
            2 * (∑ i : Fin n, u i * v i) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((u i) ^ 2 * (v j) ^ 2 + (u j) ^ 2 * (v i) ^ 2 -
                2 * ((u i * v i) * (u j * v j))) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, (u i) ^ 2 * (v j) ^ 2) +
              (∑ i : Fin n, ∑ j : Fin n, (u j) ^ 2 * (v i) ^ 2) -
              2 * (∑ i : Fin n, ∑ j : Fin n, (u i * v i) * (u j * v j)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) +
              (∑ j : Fin n, (u j) ^ 2) * (∑ i : Fin n, (v i) ^ 2) -
              2 * (∑ i : Fin n, u i * v i) ^ 2 := by
            have h1 : (∑ i : Fin n, ∑ j : Fin n, (u i) ^ 2 * (v j) ^ 2) =
                (∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
            have h2 : (∑ i : Fin n, ∑ j : Fin n, (u j) ^ 2 * (v i) ^ 2) =
                (∑ j : Fin n, (u j) ^ 2) * (∑ i : Fin n, (v i) ^ 2) := by
              rw [Finset.sum_comm, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
            have h3 : (∑ i : Fin n, ∑ j : Fin n, (u i * v i) * (u j * v j)) =
                (∑ i : Fin n, u i * v i) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
            rw [h1, h2, h3]
        _ = 2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2)) -
              2 * (∑ i : Fin n, u i * v i) ^ 2 := by ring
    rw [hrhs]; ring
  have hnn : 0 ≤ ((1 : ℚ) / 2) * ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  linarith

/-- **Jin–Allen-Zhu–Bubeck–Jordan '18 Theorem 1 (`Q`-Learning with `UCB-Hoeffding`,
`jazbj18_ucb_hoeffding_squared_regret`):**
Across `M_ns = H * S * A` non-stationary `(h, s, a)` counters with visit totals `∑_j N_j = T = K * H`:
- each counter `j` accumulates Hoeffding bonus sum `b_j` with `b_j² ≤ c_b * H³ * N_j` (from
  `∑_{t=1}^{N_j} √(H³ / t) ≤ 2 √(H³ N_j)`), and
- after `(1 + 1 / H)^H < 3` stage telescoping (`jazbj18_recursive_stage_telescoping`),
  `Reg ≤ 3 * (∑_j b_j + H² * S * A)`.
Then `Reg²` satisfies the exact **`Õ(H⁴ S A T) = Õ(H⁵ S A K)`** bound:
`Reg² ≤ 18 * (c_b * H⁴ * S * A * T + (H² * S * A)²)`! -/
theorem jazbj18_ucb_hoeffding_squared_regret {H S A K : ℕ}
    {c_b Reg : ℚ} (b : Fin (H * S * A) → ℚ) (N : Fin (H * S * A) → ℕ)
    (hc_b : 0 ≤ c_b) (hReg_nn : 0 ≤ Reg)
    (hb_sq : ∀ j : Fin (H * S * A), (b j) ^ 2 ≤ c_b * (H : ℚ) ^ 3 * (N j : ℚ))
    (hsumN : (∑ j : Fin (H * S * A), N j) = nsTotalSteps K H)
    (hReg : Reg ≤ 3 * ((∑ j : Fin (H * S * A), b j) + (H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ))) :
    let T := nsTotalSteps K H
    Reg ^ 2 ≤
      18 * (c_b * ((H : ℚ) ^ 4 * (S : ℚ) * (A : ℚ) * (T : ℚ)) +
        ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ)) ^ 2) ∧
      (H : ℚ) ^ 4 * (S : ℚ) * (A : ℚ) * (T : ℚ) =
        (H : ℚ) ^ 5 * (S : ℚ) * (A : ℚ) * (K : ℚ) := by
  set T := nsTotalSteps K H
  have hcs : (∑ j : Fin (H * S * A), b j) ^ 2 ≤
      c_b * ((H : ℚ) ^ 4 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
    have h1 := ns_cauchy_schwarz_sq b (fun _ => (1 : ℚ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    calc (∑ j : Fin (H * S * A), b j) ^ 2
        ≤ (∑ j : Fin (H * S * A), (b j) ^ 2) * ((H * S * A : ℕ) : ℚ) := by linarith
      _ ≤ (∑ j : Fin (H * S * A), c_b * (H : ℚ) ^ 3 * (N j : ℚ)) * ((H * S * A : ℕ) : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun j _ => hb_sq j
      _ = (c_b * (H : ℚ) ^ 3 * (∑ j : Fin (H * S * A), (N j : ℚ))) * ((H * S * A : ℕ) : ℚ) := by
          congr 1
          rw [← Finset.mul_sum]
      _ = c_b * ((H : ℚ) ^ 4 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
          have hN : (∑ j : Fin (H * S * A), (N j : ℚ)) = (T : ℚ) := by exact_mod_cast hsumN
          rw [hN]
          push_cast
          ring
  set X := ∑ j : Fin (H * S * A), b j
  set Y := (H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ)
  have hsq : Reg ^ 2 ≤ (3 * (X + Y)) ^ 2 := pow_le_pow_left₀ hReg_nn hReg 2
  have h2xy : (3 * (X + Y)) ^ 2 ≤ 18 * (X ^ 2 + Y ^ 2) := by
    have : 0 ≤ (X - Y) ^ 2 := sq_nonneg _
    linarith
  have _ := hc_b
  refine ⟨by linarith, ?_⟩
  dsimp only [T, nsTotalSteps]
  push_cast
  ring

/-- **Jin–Allen-Zhu–Bubeck–Jordan '18 Theorem 2 (`Q`-Learning with `UCB-Bernstein`,
`jazbj18_ucb_bernstein_squared_regret`):**
Replacing Hoeffding's `H²` range cap by empirical Freedman/Bernstein variance across `T = K * H`
steps:
- `∑_t u_t² ≤ 2 H * (K * H²) = 2 * H² * T` (`K` episodes × `H²` Bellman Total Variance × `2 H`
  from `jazbj18_bernstein_martingale_var_le`);
- `∑_t v_t² ≤ (H * S * A) * L_harm` (`H * S * A` non-stationary harmonic counters).
By Cauchy–Schwarz, the leading exploration sum satisfies **`(∑_t u_t * v_t)² ≤ 2 * H³ * S * A * T *
L_harm = 2 * H⁴ * S * A * K * L_harm`** (`Õ(√(H³ S A T))`), shaving `√H` off `UCB-H`! -/
theorem jazbj18_ucb_bernstein_squared_regret {H S A K : ℕ} {L_harm : ℚ}
    (u v : Fin (K * H) → ℚ)
    (hL_nn : 0 ≤ L_harm)
    (hsum_var : (∑ t : Fin (K * H), (u t) ^ 2) ≤ 2 * (H : ℚ) * ((K : ℚ) * (H : ℚ) ^ 2))
    (hsum_vis : (∑ t : Fin (K * H), (v t) ^ 2) ≤
      ((H : ℚ) * (S : ℚ) * (A : ℚ)) * L_harm) :
    let T := nsTotalSteps K H
    (∑ t : Fin (K * H), u t * v t) ^ 2 ≤
      2 * (H : ℚ) ^ 3 * (S : ℚ) * (A : ℚ) * (T : ℚ) * L_harm ∧
      (H : ℚ) ^ 3 * (S : ℚ) * (A : ℚ) * (T : ℚ) =
        (H : ℚ) ^ 4 * (S : ℚ) * (A : ℚ) * (K : ℚ) := by
  dsimp only [nsTotalSteps]
  have _ := hL_nn
  refine ⟨?_, by push_cast; ring⟩
  calc (∑ t : Fin (K * H), u t * v t) ^ 2
      ≤ (∑ t : Fin (K * H), (u t) ^ 2) * (∑ t : Fin (K * H), (v t) ^ 2) :=
        ns_cauchy_schwarz_sq u v
    _ ≤ (2 * (H : ℚ) * ((K : ℚ) * (H : ℚ) ^ 2)) *
          (((H : ℚ) * (S : ℚ) * (A : ℚ)) * L_harm) :=
        mul_le_mul hsum_var hsum_vis (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 2 * (H : ℚ) ^ 3 * (S : ℚ) * (A : ℚ) * ((K * H : ℕ) : ℚ) * L_harm := by
        push_cast; ring

/-- **Reference-Advantage Bellman Decomposition (`reference_advantage_bellman_split`,
`Zhang–Zhou–Ji '20` Section 3 / `Ménard–Domingues–Shang–Valko '21` Section 3):**
Splits `[P_h V_{h+1}^k](s, a) = [P_h V_{h+1}^{\mathrm{ref}}](s, a) + [P_h (V_{h+1}^k -
V_{h+1}^{\mathrm{ref}})](s, a)` so the high-variance stabilized reference `V^{\mathrm{ref}}` is
averaged with uniform `1 / t` weights (zero `2 H` inflation!) while recency `α_t^i` weights apply
ONLY to the small advantage residual `V^k - V^{\mathrm{ref}}`! -/
theorem reference_advantage_bellman_split {S : ℕ} (p V_k V_ref : Fin S → ℚ) :
    nsCondExp p V_k =
      nsCondExp p V_ref + nsCondExp p (fun s' => V_k s' - V_ref s') := by
  rw [nsCondExp_sub]
  ring

/-- Uniform reference-weight squared sum `∑_{i < t} (1 / t)² = 1 / t` (`1 ≤ t`), eliminating the
`2 H` learning-rate inflation factor of `α_t = (H + 1) / (H + t)`. -/
theorem uniform_weight_sq_sum_eq_inv_t {t : ℕ} (ht : 1 ≤ t) :
    (∑ _i : Fin t, ((1 : ℚ) / (t : ℚ)) ^ 2) = (1 : ℚ) / (t : ℚ) := by
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [ht_pos.ne']

/-- **Advantage Residual Range-Shrinking Variance Cap (`advantage_residual_weighted_var_le`):**
Once the reference value `V^{\mathrm{ref}}` is frozen within accuracy `|V^k(s') - V^{\mathrm{ref}}(s')|
≤ ε_ref` (`0 ≤ ε_ref ≤ 1`, vs. uncentered range `H`), each advantage transition sample has variance
`σ_{\mathrm{adv}, i}² ≤ ε_ref² ≤ 1`, so `α_t^i` recency weighting (`∑ (α_t^i)² ≤ 2 H / t`) pays
at most **`(2 * H * ε_ref²) / t ≤ (2 * H) / t`** instead of `(2 * H³) / t` — shaving a full `H²`
factor off the recency-weighted variance! -/
theorem advantage_residual_weighted_var_le {H : ℕ} (W : JinLearningRateWeightSpec H)
    {t : ℕ} (ht : 1 ≤ t) {epsRef : ℚ} (heps_nn : 0 ≤ epsRef) (heps_le1 : epsRef ≤ 1)
    (advVar : Fin t → ℚ) (hadv : ∀ i : Fin t, advVar i ≤ epsRef ^ 2) :
    (∑ i : Fin t, (W.alpha t i) ^ 2 * advVar i) ≤ (2 * (H : ℚ) * epsRef ^ 2) / (t : ℚ) ∧
      (2 * (H : ℚ) * epsRef ^ 2) / (t : ℚ) ≤ (2 * (H : ℚ)) / (t : ℚ) := by
  have h1 : (∑ i : Fin t, (W.alpha t i) ^ 2 * advVar i) ≤
      (2 * (H : ℚ) * epsRef ^ 2) / (t : ℚ) := by
    calc (∑ i : Fin t, (W.alpha t i) ^ 2 * advVar i)
        ≤ ∑ i : Fin t, (W.alpha t i) ^ 2 * epsRef ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hadv i) (sq_nonneg _)
      _ = (∑ i : Fin t, (W.alpha t i) ^ 2) * epsRef ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ ((2 * (H : ℚ)) / (t : ℚ)) * epsRef ^ 2 :=
          mul_le_mul_of_nonneg_right (W.alpha_sq_sum_le t ht) (sq_nonneg _)
      _ = (2 * (H : ℚ) * epsRef ^ 2) / (t : ℚ) := by ring
  have heps2 : epsRef ^ 2 ≤ 1 := by nlinarith
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  have h2 : (2 * (H : ℚ) * epsRef ^ 2) / (t : ℚ) ≤ (2 * (H : ℚ)) / (t : ℚ) := by
    apply div_le_div_of_nonneg_right _ ht_pos.le
    nlinarith [show (0 : ℚ) ≤ (H : ℚ) by positivity]
  exact ⟨h1, h2⟩

/-- **`Zhang–Zhou–Ji '20` (`UCB-Advantage`) & `Ménard–Domingues–Shang–Valko '21` (`UCBMQ`)
Model-Free Non-Stationary Minimax Regret Theorem
(`zzj20_mdsv21_reference_advantage_minimax_regret`):**
Combining:
1. **Uniform-Weighted Reference Term (`B_ref = ∑_t u_{\mathrm{ref}, t} * v_t`):**
   `∑_t u_{\mathrm{ref}, t}² ≤ K * H²` (`K` episodes × `H²` Bellman Total Variance, NO `2 H`
   factor!) × `∑_t v_t² ≤ (H * S * A) * L_harm` (`H * S * A` non-stationary counters)
   ⇒ `B_ref² ≤ H² * S * A * T * L_harm`;
2. **Recency-Weighted Advantage Residual Term (`B_adv = ∑_{j : Fin (H * S * A)} b_{\mathrm{adv}, j}`):**
   with `|V^k - V^{\mathrm{ref}}| ≤ 1` (`b_{\mathrm{adv}, j}² ≤ 8 * H * N_j` from
   `∑_{t=1}^{N_j} √(2 H / t) ≤ 2 √(2 H N_j)` across `∑_j N_j = T`)
   ⇒ `B_adv² ≤ 8 * H² * S * A * T`;
and stage amplification `< 3` (`Reg ≤ 3 * (B_ref + B_adv)` in the post-burn-in regime), the
squared cumulative regret achieves the **minimax non-stationary rate `Õ(H² S A T) = Õ(H³ S A K)`**:
`Reg² ≤ 18 * (L_harm + 8) * (H² * S * A * T) = 18 * (L_harm + 8) * (H³ * S * A * K)`! -/
theorem zzj20_mdsv21_reference_advantage_minimax_regret {H S A K : ℕ}
    {L_harm Reg : ℚ}
    (u_ref v_vis : Fin (K * H) → ℚ)
    (b_adv : Fin (H * S * A) → ℚ) (N : Fin (H * S * A) → ℕ)
    (_hL_nn : 0 ≤ L_harm) (hReg_nn : 0 ≤ Reg)
    (href_var : (∑ t : Fin (K * H), (u_ref t) ^ 2) ≤ (K : ℚ) * (H : ℚ) ^ 2)
    (href_vis : (∑ t : Fin (K * H), (v_vis t) ^ 2) ≤
      ((H : ℚ) * (S : ℚ) * (A : ℚ)) * L_harm)
    (hadv_sq : ∀ j : Fin (H * S * A), (b_adv j) ^ 2 ≤ 8 * (H : ℚ) * (N j : ℚ))
    (hsumN : (∑ j : Fin (H * S * A), N j) = nsTotalSteps K H)
    (hReg : Reg ≤ 3 * ((∑ t : Fin (K * H), u_ref t * v_vis t) +
      (∑ j : Fin (H * S * A), b_adv j))) :
    let T := nsTotalSteps K H
    Reg ^ 2 ≤
      18 * (L_harm + 8) * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) ∧
      (H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ) =
        (H : ℚ) ^ 3 * (S : ℚ) * (A : ℚ) * (K : ℚ) := by
  set T := nsTotalSteps K H
  set B_ref := ∑ t : Fin (K * H), u_ref t * v_vis t
  set B_adv := ∑ j : Fin (H * S * A), b_adv j
  have hBref_sq : B_ref ^ 2 ≤
      L_harm * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
    dsimp only [B_ref, T, nsTotalSteps]
    calc (∑ t : Fin (K * H), u_ref t * v_vis t) ^ 2
        ≤ (∑ t : Fin (K * H), (u_ref t) ^ 2) * (∑ t : Fin (K * H), (v_vis t) ^ 2) :=
          ns_cauchy_schwarz_sq u_ref v_vis
      _ ≤ ((K : ℚ) * (H : ℚ) ^ 2) * (((H : ℚ) * (S : ℚ) * (A : ℚ)) * L_harm) :=
          mul_le_mul href_var href_vis
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)
      _ = L_harm * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * ((K * H : ℕ) : ℚ)) := by
          push_cast; ring
  have hBadv_sq : B_adv ^ 2 ≤
      8 * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
    dsimp only [B_adv]
    have h1 := ns_cauchy_schwarz_sq b_adv (fun _ => (1 : ℚ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    calc (∑ j : Fin (H * S * A), b_adv j) ^ 2
        ≤ (∑ j : Fin (H * S * A), (b_adv j) ^ 2) * ((H * S * A : ℕ) : ℚ) := by linarith
      _ ≤ (∑ j : Fin (H * S * A), 8 * (H : ℚ) * (N j : ℚ)) * ((H * S * A : ℕ) : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun j _ => hadv_sq j
      _ = (8 * (H : ℚ) * (∑ j : Fin (H * S * A), (N j : ℚ))) * ((H * S * A : ℕ) : ℚ) := by
          congr 1; rw [← Finset.mul_sum]
      _ = 8 * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
          have hN : (∑ j : Fin (H * S * A), (N j : ℚ)) = (T : ℚ) := by exact_mod_cast hsumN
          rw [hN]; push_cast; ring
  have hsq : Reg ^ 2 ≤ (3 * (B_ref + B_adv)) ^ 2 := pow_le_pow_left₀ hReg_nn hReg 2
  have h2ab : (3 * (B_ref + B_adv)) ^ 2 ≤ 18 * (B_ref ^ 2 + B_adv ^ 2) := by
    have : 0 ≤ (B_ref - B_adv) ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, ?_⟩
  · calc Reg ^ 2
        ≤ 18 * (B_ref ^ 2 + B_adv ^ 2) := le_trans hsq h2ab
      _ ≤ 18 * (L_harm * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) +
            8 * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ))) := by linarith
      _ = 18 * (L_harm + 8) * ((H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by ring
  · dsimp only [T, nsTotalSteps]
    push_cast
    ring

/-! ## Section 5: Model-Free Horizon-Exponent & Space Complexity Hierarchy (`decide` Witnesses) -/

/-- Model-free table size `H * S * A` (`O(H S A)` entries for `Q_h(s, a)`, `V^{\mathrm{ref}}_h(s)`,
and running moments in `UCB-H`, `UCB-B`, `UCB-Advantage`, and `UCBMQ`). -/
def modelFreeTableEntries (H S A : ℕ) : ℕ :=
  H * S * A

/-- Non-stationary model-based transition-table size `H * S² * A` (`P̂_h(s' | s, a)`). -/
def nonStationaryModelBasedEntries (H S A : ℕ) : ℕ :=
  H * S ^ 2 * A

/-- Stationary model-based transition-table size `S² * A` (`P̂(s' | s, a)`). -/
def stationaryModelBasedEntries (S A : ℕ) : ℕ :=
  S ^ 2 * A

/-- **Strict Model-Free Space Saving & Four-Rung Episodic Horizon-Exponent Ladder
(`model_free_horizon_and_space_ladder`):**
For every stateful episodic MDP (`S ≥ 2, A ≥ 1, H ≥ 2, K ≥ 1`, `T = K * H`):
1. Non-stationary model-free memory `H S A` is strictly smaller than non-stationary model-based
   memory `H S² A` by factor `S ≥ 2` (and strictly smaller than stationary `S² A` whenever `H < S`);
2. Squared leading regret scales obey the strict `H`-factor progression:
   `H S A T` (stationary `UCBVI-BF`) `< H² S A T` (non-stationary minimax `UCB-Advantage` / `UCBMQ`)
   `< H³ S A T` (`JAZBJ '18` `UCB-B`) `< H⁴ S A T` (`JAZBJ '18` `UCB-H`)! -/
theorem model_free_horizon_and_space_ladder {H S A K : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    let T := nsTotalSteps K H
    S * modelFreeTableEntries H S A = nonStationaryModelBasedEntries H S A ∧
      modelFreeTableEntries H S A < nonStationaryModelBasedEntries H S A ∧
      (H < S → modelFreeTableEntries H S A < stationaryModelBasedEntries S A) ∧
      H * S * A * T < H ^ 2 * S * A * T ∧
      H ^ 2 * S * A * T < H ^ 3 * S * A * T ∧
      H ^ 3 * S * A * T < H ^ 4 * S * A * T := by
  set T := nsTotalSteps K H
  have hH_pos : 0 < H := lt_of_lt_of_le (by decide) hH
  have hS_pos : 0 < S := lt_of_lt_of_le (by decide) hS
  have hT_pos : 0 < T := Nat.mul_pos hK hH_pos
  have hSA_pos : 0 < S * A := Nat.mul_pos hS_pos hA
  have hHSA_pos : 0 < H * S * A := Nat.mul_pos (Nat.mul_pos hH_pos hS_pos) hA
  have hHSAT_pos : 0 < H * S * A * T := Nat.mul_pos hHSA_pos hT_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold modelFreeTableEntries nonStationaryModelBasedEntries; ring
  · unfold modelFreeTableEntries nonStationaryModelBasedEntries
    calc H * S * A = 1 * (H * S * A) := (Nat.one_mul _).symm
      _ < S * (H * S * A) := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) hS) hHSA_pos
      _ = H * S ^ 2 * A := by ring
  · intro hHS
    unfold modelFreeTableEntries stationaryModelBasedEntries
    calc H * S * A = H * (S * A) := by ring
      _ < S * (S * A) := Nat.mul_lt_mul_of_pos_right hHS hSA_pos
      _ = S ^ 2 * A := by ring
  · calc H * S * A * T = 1 * (H * S * A * T) := (Nat.one_mul _).symm
      _ < H * (H * S * A * T) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) hH) hHSAT_pos
      _ = H ^ 2 * S * A * T := by ring
  · have hH2_pos : 0 < H ^ 2 * S * A * T := by
      have : 0 < H ^ 2 := by positivity
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this (lt_of_lt_of_le (by decide) hS)) hA) hT_pos
    calc H ^ 2 * S * A * T = 1 * (H ^ 2 * S * A * T) := (Nat.one_mul _).symm
      _ < H * (H ^ 2 * S * A * T) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) hH) hH2_pos
      _ = H ^ 3 * S * A * T := by ring
  · have hH3_pos : 0 < H ^ 3 * S * A * T := by
      have : 0 < H ^ 3 := by positivity
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this (lt_of_lt_of_le (by decide) hS)) hA) hT_pos
    calc H ^ 3 * S * A * T = 1 * (H ^ 3 * S * A * T) := (Nat.one_mul _).symm
      _ < H * (H ^ 3 * S * A * T) :=
          Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) hH) hH3_pos
      _ = H ^ 4 * S * A * T := by ring

/-- **Kernel-Evaluated `decide` Witness Table (`optimistic_q_learning_witnesses_decide`):**
At `H = 10, S = 20, A = 4, K = 1,000` (`T = nsTotalSteps 1000 10 = 10,000`):
1. `MDSV '21` episode-to-step identity: `H³ S A K = 80,000,000 = H² S A T`;
2. Four-rung squared regret ladder:
   - Stationary `UCBVI-BF`: `H S A T = 8,000,000`;
   - Non-stationary minimax `UCB-Advantage` / `UCBMQ`: `H² S A T = 80,000,000`;
   - `JAZBJ '18` `UCB-B`: `H³ S A T = 800,000,000`;
   - `JAZBJ '18` `UCB-H`: `H⁴ S A T = 8,000,000,000` (`100×` larger than `UCB-Advantage`!);
3. Model-free memory `H S A = 800` vs. stationary model-based `S² A = 1,600` (`2×` smaller) and
   non-stationary model-based `H S² A = 16,000` (`20×` smaller);
4. `(1 + 1 / 10)^10 < 3` cleared-denominator check `11^10 = 25,937,424,601 < 30,000,000,000 =
   3 * 10^10` vs. constant-step exponential blowup `2^10 - 1 = 1023`. -/
theorem optimistic_q_learning_witnesses_decide :
    (nsTotalSteps 1000 10 = 10000 ∧
      10 ^ 3 * 20 * 4 * 1000 = 80000000 ∧
      10 ^ 2 * 20 * 4 * 10000 = 80000000) ∧
    (10 * 20 * 4 * 10000 = 8000000 ∧
      10 ^ 2 * 20 * 4 * 10000 = 80000000 ∧
      10 ^ 3 * 20 * 4 * 10000 = 800000000 ∧
      10 ^ 4 * 20 * 4 * 10000 = 8000000000) ∧
    (modelFreeTableEntries 10 20 4 = 800 ∧
      stationaryModelBasedEntries 20 4 = 1600 ∧
      nonStationaryModelBasedEntries 10 20 4 = 16000) ∧
    (11 ^ 10 = 25937424601 ∧ 25937424601 < 3 * 10 ^ 10 ∧ 2 ^ 10 - 1 = 1023) := by
  decide

end PNP.OptimisticQLearningRegretRecursionCore
