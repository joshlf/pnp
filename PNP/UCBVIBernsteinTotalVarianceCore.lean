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
# `UCBVI-BF` Empirical Bernstein Regret, Bellman Law of Total Variance, & Burn-In Regime

This module formalizes the stationary episodic reinforcement learning theory of
**Upper Confidence Bound Value Iteration with Bernstein-Freedman bonuses (`UCBVI-BF`)** due to
Mohammad Gheshlaghi Azar, Ian Osband, and Rémi Munos (*Minimax Regret Bounds for Reinforcement
Learning*, *Proceedings of the 34th International Conference on Machine Learning (ICML 2017)*,
PMLR 70:263–272, 2017, https://proceedings.mlr.press/v70/azar17a.html ), alongside its horizon
and transition-sharing comparisons with Thomas Jaksch, Ronald Ortner, and Peter Auer (*Journal of
Machine Learning Research* 11:1563–1600, 2010, https://jmlr.org/papers/v11/jaksch10a.html ) and
Omar Darwiche Domingues, Pierre Ménard, Emilie Kaufmann, and Michal Valko (*Proceedings of the
32nd International Conference on Algorithmic Learning Theory (ALT 2021)*, PMLR 132:378–394, 2021,
https://proceedings.mlr.press/v132/domingues21a.html ):

1. **Standardized `T = K * H` Horizon Accounting, Stateful Stationary Episodic MDPs (`S ≥ 2`,
   `H ≥ 2`), & Next-State Variance (`Section 1`):**
   - Standardizes total interaction steps `T = K * H` across `K` episodes of horizon `H`
     (`totalEpisodicSteps`, `episodic_step_vs_episode_identities`).
   - Defines stateful (`S ≥ 2`, `A ≥ 1`, `H ≥ 2`) stationary-transition episodic MDPs
     (`StationaryEpisodicMDP S A H`), non-stationary Markov policies (`EpisodicPolicy S A H`),
     backward-induction policy evaluation (`policyVal`), conditional expectation (`condExp`), and
     conditional next-state variance (`condVar`).
   - Proves the exact bias-variance decomposition (`condVar_le_centered_second_moment`),
     second-moment identity (`condVar_eq_secondMoment_sub_sq`), shift invariance
     (`condVar_add_const`), and **Popoviciu's sharp `B² / 4` range-variance cap**
     (`condVar_le_quarter_sq_of_bounds`).

2. **Exact Bellman Law of Total Variance (`∑_{h=0}^{H-1} E_π[Var_P(V^π_{h+1})] ≤ H²`,
   `Section 2`):**
   - Defines recursive tail-return second moments (`tailSecondMoment`), conditional tail-return
     variance (`tailReturnVar`), and forward stage occupancy distributions (`stageDist`).
   - Proves the **Bellman Variance Equation** (`bellman_variance_equation_step`): at every stage
     `h < H` and state `s`,
     `tailReturnVar M π h s = condVar (P(·|s, π_h(s))) V^π_{h+1} + E_{P}[tailReturnVar_{h+1}]`.
   - Telescopes stage expectations across `h = 0, …, H - 1` to obtain the **Azar–Osband–Munos '17
     Bellman Law of Total Variance** (`azar_osband_munos17_law_of_total_variance` and
     `aom17_unconditional_law_of_total_variance`), and proves via `M2_0(s) ≤ H * V_0(s)`
     (`tailSecondMoment_le_rem_mul_policyVal`) that total stage-summed Bellman variance satisfies
     the sharp Popoviciu cap **`≤ H² / 4 ≤ H²`** (`aom17_total_bellman_variance_le_H_sq`),
     shaving a full `Θ(H)` factor off naive stage-wise Hoeffding variance sums
     `∑_{h=0}^{H-1} (H - 1 - h)² = (H - 1) H (2 H - 1) / 6` (`naiveHoeffdingStageVarSum_mul_six`).

3. **`UCBVI` Optimism Induction, `(1 + 1/H)` Variance Transfer, & Rational Euler Sandwich
   (`Section 3`):**
   - Formalizes truncated backward-induction `UCBVI` value iterates (`ucbviVal`, `ucbviQVal`) and
     proves **optimism by backward induction** (`ucbvi_optimism_induction`: `V_h^k ≥ V_h^π` and
     `Q_h^k ≥ Q_h^π` for every policy `π` under valid empirical confidence bonuses).
   - Proves Young's `(1 + 1 / H)` variance perturbation bound (`condVar_perturbation_one_plus_inv_H`)
     and a `Classical.choice`-free rational Bernoulli sandwich proving `(1 + 1 / H)^H` increases,
     `(1 + 1 / H)^(H + 1)` decreases, and **`(1 + 1 / H)^H < 3`** for all `H ≥ 1`
     (`one_add_inv_pow_lt_three`).

4. **`UCBVI-CH` vs. `UCBVI-BF` Regret Bounds & Mandatory Burn-In Guard (`T ≥ H³ S³ A` and
   `S A ≥ H`, `Section 4`):**
   - Proves Cauchy–Schwarz total-variance visitation aggregation (`ucbvi_bf_variance_cauchy_schwarz`):
     combining `K` episodes of total Bellman variance `≤ K * H² = H * T` with `S * A` stationary
     harmonic visitation sums `≤ S * A * L_harm` yields leading squared exploration sum
     `≤ H * S * A * T * L_harm` (`Õ(√(H S A T))`), improving `UCBVI-CH`'s `H² * S * A * T * L_harm`
     (`Õ(H √(S A T))`) by `√H`.
   - Formalizes the full three-term `UCBVI-BF` bound `Õ(√(H S A T) + H² S² A + H √T)`
     (`ucbvi_bf_full_three_term_squared_regret`) and proves the **exact necessary and sufficient
     burn-in equivalence** (`aom17_burn_in_iff_subleading_dominated`) and **collapsed minimax theorem**
     (`aom17_burn_in_minimax_collapse`): under **`T ≥ H³ S³ A` and `S A ≥ H`**, both `(H² S² A)²`
     and `(H √T)²` are dominated by `H S A T`, collapsing `UCBVI-BF` to minimax **`Õ(√(H S A T))`**,
     paired with two-way necessity counterexamples when either `T < H³ S³ A` or `S A < H`
     (`aom17_burn_in_two_way_necessity`).

5. **Concrete `2`-State Absorbing Chain Witnesses & Kernel `decide` Certificates (`Section 5`):**
   - Evaluates the exact rational Bellman Law of Total Variance on `absorbing2StateEpisodicMDP`
     (`S = 2, A = 2, H = 4`) and provides kernel-checked `decide` certificates for the `Θ(H)`
     variance reduction and both halves of the `T ≥ H³ S³ A ∧ S A ≥ H` burn-in guard.

## Prior-Art Credit & Strict Deductions

- Credits and strictly avoids duplicating:
  * https://github.com/facebookresearch/atlas-lean (`TabularEpisodicMDP.lean`,
    `SimulationLemma.lean`, `TransitionConcentration.lean`, and `GenerativeModel.lean`, which
    formalize finite-horizon Bellman optimality and naive `L₁` plug-in simulation bounds without
    `UCBVI-BF`, the Bellman Law of Total Variance, or `Õ(√(H S A T))` minimax regret);
  * https://github.com/google-deepmind/formal-papers (`FiniteHorizonMDP/Episodic.lean` and
    `MarkovDecisionProcess/EpisodicFiniteHorizon.lean`, simulation lemma only);
  * https://github.com/nikhgarg/EconCSLib (`Preference/OptimisticModel.lean` and
    `Preference/StageIndexedFiniteMDP.lean`);
  * https://github.com/TauCetiProject/TauCeti (`TauCeti/Probability/MDP/FiniteHorizon.lean`);
  * https://github.com/gabrielhrs/markovgames (`Mdp/*`).
-/

set_option autoImplicit false

namespace PNP.UCBVIBernsteinTotalVarianceCore

open scoped BigOperators

/-! ## Section 1: Standardized `T = K * H` Accounting, Stationary Episodic MDPs, & Variance -/

/-- Total episodic interaction steps `T = K * H` across `K` episodes of fixed horizon `H`. -/
def totalEpisodicSteps (K H : ℕ) : ℕ :=
  K * H

/-- **Standardized Step-vs-Episode Scaling Identities (`episodic_step_vs_episode_identities`):**
Explicit algebraic conversions between total steps `T = totalEpisodicSteps K H = K * H` and episode
count `K`:
- Stationary minimax squared scale: `H * S * A * T = H² * S * A * K`;
- Non-stationary minimax / `UCBVI-CH` squared scale: `H² * S * A * T = H³ * S * A * K`;
- Model-free `UCB-B` squared scale: `H³ * S * A * T = H⁴ * S * A * K`;
- Model-free `UCB-H` squared scale: `H⁴ * S * A * T = H⁵ * S * A * K`. -/
theorem episodic_step_vs_episode_identities (S A K H : ℕ) :
    let T := totalEpisodicSteps K H
    H * S * A * T = H ^ 2 * S * A * K ∧
      H ^ 2 * S * A * T = H ^ 3 * S * A * K ∧
      H ^ 3 * S * A * T = H ^ 4 * S * A * K ∧
      H ^ 4 * S * A * T = H ^ 5 * S * A * K := by
  dsimp only [totalEpisodicSteps]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- A finite stateful **stationary-transition** episodic Markov decision process (`Azar–Osband–Munos
'17` model) with `S ≥ 2` states, `A ≥ 1` actions, episode horizon `H ≥ 2`, stage-shared rational
transition kernel `P : Fin S → Fin A → Fin S → ℚ`, and bounded deterministic stage rewards
`r_h(s, a) ∈ [0, 1]`. -/
structure StationaryEpisodicMDP (S A H : ℕ) where
  -- Strictly stateful regime (`S ≥ 2`), separating tabular MDPs from stateless bandits.
  two_le_states : 2 ≤ S
  -- Non-empty action space (`A ≥ 1`).
  one_le_actions : 1 ≤ A
  -- Multi-step episodic horizon (`H ≥ 2`).
  two_le_horizon : 2 ≤ H
  -- Stationary transition kernel `P(s, a, s')` shared across all `H` stages.
  P : Fin S → Fin A → Fin S → ℚ
  -- Bounded deterministic mean stage reward `r_h(s, a)`.
  r : Fin H → Fin S → Fin A → ℚ
  -- Non-negativity of transition probabilities.
  prob_nonneg : ∀ s a s', 0 ≤ P s a s'
  -- Row normalization `∑_{s'} P(s, a, s') = 1`.
  prob_sum_one : ∀ s a, (∑ s' : Fin S, P s a s') = 1
  -- Per-step reward boundedness `r_h(s, a) ∈ [0, 1]`.
  reward_bounds : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1

/-- A non-stationary deterministic Markov policy `π = (π_0, …, π_{H-1})` for horizon `H`. -/
abbrev EpisodicPolicy (S A H : ℕ) := Fin H → Fin S → Fin A

/-- Expected value `E_{s' ~ p}[V(s')] = ∑_{s'} p(s') * V(s')` of `V` under distribution `p`. -/
def condExp {S : ℕ} (p V : Fin S → ℚ) : ℚ :=
  ∑ s' : Fin S, p s' * V s'

/-- Expectation of a constant vector `c` under a normalized distribution `p` (`∑ p = 1`) is `c`. -/
theorem condExp_const {S : ℕ} (p : Fin S → ℚ) (c : ℚ) (hp_sum : (∑ s : Fin S, p s) = 1) :
    condExp p (fun _ => c) = c := by
  unfold condExp
  rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Linearity of `condExp` over pointwise addition. -/
theorem condExp_add {S : ℕ} (p U V : Fin S → ℚ) :
    condExp p (fun s => U s + V s) = condExp p U + condExp p V := by
  unfold condExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Linearity of `condExp` over pointwise subtraction. -/
theorem condExp_sub {S : ℕ} (p U V : Fin S → ℚ) :
    condExp p (fun s => U s - V s) = condExp p U - condExp p V := by
  unfold condExp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Scalar homogeneity `E_p[c * V] = c * E_p[V]`. -/
theorem condExp_mul_const {S : ℕ} (p V : Fin S → ℚ) (c : ℚ) :
    condExp p (fun s => c * V s) = c * condExp p V := by
  unfold condExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Monotonicity of `condExp` under non-negative weights `p ≥ 0`. -/
theorem condExp_mono {S : ℕ} (p U V : Fin S → ℚ) (hp_nn : ∀ s, 0 ≤ p s)
    (hle : ∀ s, U s ≤ V s) :
    condExp p U ≤ condExp p V := by
  unfold condExp
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle s) (hp_nn s)

/-- Interval preservation: if `lo ≤ V(s) ≤ hi` for all `s`, `p ≥ 0`, and `∑ p = 1`, then
`lo ≤ condExp p V ≤ hi`. -/
theorem condExp_bounds {S : ℕ} (p V : Fin S → ℚ) (lo hi : ℚ)
    (hp_nn : ∀ s, 0 ≤ p s) (hp_sum : (∑ s : Fin S, p s) = 1)
    (hb : ∀ s, lo ≤ V s ∧ V s ≤ hi) :
    lo ≤ condExp p V ∧ condExp p V ≤ hi := by
  refine ⟨?_, ?_⟩
  · calc lo = condExp p (fun _ => lo) := (condExp_const p lo hp_sum).symm
      _ ≤ condExp p V := condExp_mono p _ V hp_nn fun s => (hb s).1
  · calc condExp p V ≤ condExp p (fun _ => hi) := condExp_mono p V _ hp_nn fun s => (hb s).2
      _ = hi := condExp_const p hi hp_sum

/-- Conditional next-state variance `Var_p(V) = ∑_{s'} p(s') * (V(s') - E_p[V])²`. -/
def condVar {S : ℕ} (p V : Fin S → ℚ) : ℚ :=
  ∑ s' : Fin S, p s' * (V s' - condExp p V) ^ 2

/-- Conditional variance is non-negative whenever weights `p` are non-negative. -/
theorem condVar_nonneg {S : ℕ} (p V : Fin S → ℚ) (hp_nn : ∀ s, 0 ≤ p s) :
    0 ≤ condVar p V :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hp_nn s) (sq_nonneg _)

/-- Any constant vector has conditional variance `0`. -/
theorem condVar_const_zero {S : ℕ} (p : Fin S → ℚ) (c : ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) :
    condVar p (fun _ => c) = 0 := by
  unfold condVar
  rw [condExp_const p c hp_sum]
  simp

/-- **Exact Bias–Variance Centered Second-Moment Identity (`condVar_add_sq_bias`):**
For any probability distribution `p` (`∑ p = 1`), any vector `V`, and any reference scalar `c : ℚ`,
`∑_{s'} p(s') * (V(s') - c)² = Var_p(V) + (E_p[V] - c)²`. -/
theorem condVar_add_sq_bias {S : ℕ} (p V : Fin S → ℚ) (c : ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) :
    (∑ s : Fin S, p s * (V s - c) ^ 2) = condVar p V + (condExp p V - c) ^ 2 := by
  set μ := condExp p V
  have hcross : (∑ s : Fin S, p s * (V s - μ)) = 0 := by
    calc (∑ s : Fin S, p s * (V s - μ))
        = (∑ s : Fin S, p s * V s) - (∑ s : Fin S, p s) * μ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = μ - 1 * μ := by rw [hp_sum]; rfl
      _ = 0 := by ring
  calc (∑ s : Fin S, p s * (V s - c) ^ 2)
      = ∑ s : Fin S,
          (p s * (V s - μ) ^ 2 + 2 * (μ - c) * (p s * (V s - μ)) + p s * (μ - c) ^ 2) := by
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = (∑ s : Fin S, p s * (V s - μ) ^ 2) +
          2 * (μ - c) * (∑ s : Fin S, p s * (V s - μ)) +
          (∑ s : Fin S, p s) * (μ - c) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = condVar p V + (μ - c) ^ 2 := by
        rw [hcross, hp_sum]
        unfold condVar
        ring

/-- Variational optimality of the mean (`condVar_le_centered_second_moment`): for every reference
scalar `c`, `Var_p(V) ≤ ∑_s p(s) * (V(s) - c)²`. -/
theorem condVar_le_centered_second_moment {S : ℕ} (p V : Fin S → ℚ) (c : ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) :
    condVar p V ≤ ∑ s : Fin S, p s * (V s - c) ^ 2 := by
  rw [condVar_add_sq_bias p V c hp_sum]
  linarith [sq_nonneg (condExp p V - c)]

/-- **Second-Moment Decomposition (`condVar_eq_secondMoment_sub_sq`):**
At `c = 0`, `Var_p(V) = E_p[V²] - (E_p[V])²`. -/
theorem condVar_eq_secondMoment_sub_sq {S : ℕ} (p V : Fin S → ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) :
    condVar p V = (∑ s : Fin S, p s * (V s) ^ 2) - (condExp p V) ^ 2 := by
  have h0 := condVar_add_sq_bias p V 0 hp_sum
  simp only [sub_zero] at h0
  linarith

/-- Shift invariance of conditional variance (`Var_p(V + c) = Var_p(V)`). -/
theorem condVar_add_const {S : ℕ} (p V : Fin S → ℚ) (c : ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) :
    condVar p (fun s => V s + c) = condVar p V := by
  unfold condVar
  have hexp : condExp p (fun s => V s + c) = condExp p V + c := by
    rw [condExp_add, condExp_const p c hp_sum]
  rw [hexp]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- **Popoviciu's Sharp `B² / 4` Range-Variance Inequality (`condVar_le_quarter_sq_of_bounds`):**
Whenever `m ≤ V(s) ≤ m + B` for all `s ∈ Fin S` (`p ≥ 0`, `∑ p = 1`), centering at `c = m + B / 2`
yields `Var_p(V) ≤ B² / 4` (and hence `Var_p(V) ≤ B²`). -/
theorem condVar_le_quarter_sq_of_bounds {S : ℕ} (p V : Fin S → ℚ) (m B : ℚ)
    (hp_nn : ∀ s, 0 ≤ p s) (hp_sum : (∑ s : Fin S, p s) = 1)
    (_hB : 0 ≤ B) (hb : ∀ s, m ≤ V s ∧ V s ≤ m + B) :
    condVar p V ≤ B ^ 2 / 4 ∧ condVar p V ≤ B ^ 2 := by
  let c : ℚ := m + B / 2
  have hpt : ∀ s : Fin S, (V s - c) ^ 2 ≤ B ^ 2 / 4 := by
    intro s
    have hs := hb s
    have h1 : -(B / 2) ≤ V s - c := by dsimp only [c]; linarith
    have h2 : V s - c ≤ B / 2 := by dsimp only [c]; linarith
    have hdiff : (B / 2 - (V s - c)) * (V s - c + B / 2) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hquarter : condVar p V ≤ B ^ 2 / 4 := by
    calc condVar p V
        ≤ ∑ s : Fin S, p s * (V s - c) ^ 2 := condVar_le_centered_second_moment p V c hp_sum
      _ ≤ ∑ s : Fin S, p s * (B ^ 2 / 4) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (hp_nn s)
      _ = (∑ s : Fin S, p s) * (B ^ 2 / 4) := by rw [← Finset.sum_mul]
      _ = B ^ 2 / 4 := by rw [hp_sum, one_mul]
  have hfull : B ^ 2 / 4 ≤ B ^ 2 := by nlinarith [sq_nonneg B]
  exact ⟨hquarter, le_trans hquarter hfull⟩

/-! ## Section 2: Exact Bellman Law of Total Variance (`Azar–Osband–Munos '17` Lemma 8) -/

/-- Backward-induction policy value function `V_h^π(s)` at stage `h : ℕ` (`0` for `h ≥ H`, and
`r_h(s, π_h(s)) + E_{s' ~ P(·|s, π_h(s))}[V_{h+1}^π(s')]` for `h < H`). -/
def policyVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (h : ℕ) (s : Fin S) : ℚ :=
  if hh : h < H then
    let a := π ⟨h, hh⟩ s
    M.r ⟨h, hh⟩ s a + condExp (M.P s a) (policyVal M π (h + 1))
  else 0
termination_by H - h

/-- Terminal boundary `V_h^π(s) = 0` for `H ≤ h`. -/
theorem policyVal_of_ge {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    policyVal M π h s = 0 := by
  unfold policyVal
  simp [not_lt.mpr hh]

/-- One-step Bellman evaluation equation `V_h^π(s) = r_h(s, π_h(s)) + E_P[V_{h+1}^π]` for `h < H`. -/
theorem policyVal_of_lt {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : h < H) (s : Fin S) :
    policyVal M π h s =
      M.r ⟨h, hh⟩ s (π ⟨h, hh⟩ s) +
        condExp (M.P s (π ⟨h, hh⟩ s)) (policyVal M π (h + 1)) := by
  conv_lhs => unfold policyVal
  simp [hh]

/-- Action-value function `Q_h^π(s, a) = r_h(s, a) + E_{s' ~ P(·|s, a)}[V_{h+1}^π(s')]`. -/
def policyQVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (h : Fin H) (s : Fin S) (a : Fin A) : ℚ :=
  M.r h s a + condExp (M.P s a) (policyVal M π (h.val + 1))

/-- Consistency `V_h^π(s) = Q_h^π(s, π_h(s))` at every stage `h : Fin H`. -/
theorem policyVal_eq_policyQVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (h : Fin H) (s : Fin S) :
    policyVal M π h.val s = policyQVal M π h s (π h s) :=
  policyVal_of_lt M π h.isLt s

/-- **Stage-Remaining Value Range Bound (`policyVal_bounds`):**
Whenever `h + k = H`, `0 ≤ V_h^π(s) ≤ k` for every state `s ∈ Fin S`. In particular,
`0 ≤ V_0^π(s) ≤ H`. -/
theorem policyVal_bounds {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) :
    ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S,
      0 ≤ policyVal M π h s ∧ policyVal M π h s ≤ (k : ℚ)
  | 0, h, hhk, s => by
      have hh : H ≤ h := by omega
      rw [policyVal_of_ge M π hh s]
      simp
  | k + 1, h, hhk, s => by
      have hh : h < H := by omega
      have hnext : (h + 1) + k = H := by omega
      rw [policyVal_of_lt M π hh s]
      let a := π ⟨h, hh⟩ s
      have hr := M.reward_bounds ⟨h, hh⟩ s a
      have hexp := condExp_bounds (M.P s a) (policyVal M π (h + 1)) 0 (k : ℚ)
        (M.prob_nonneg s a) (M.prob_sum_one s a) (policyVal_bounds M π k (h + 1) hnext)
      push_cast
      constructor <;> linarith

/-- Conditional second moment `M2_h^π(s) = E_π[(∑_{t=h}^{H-1} r_t)² | s_h = s]` of the cumulative
tail return starting from `(h, s)`. Since step reward `r_h(s, π_h(s))` is deterministic given
`(s_h, a_h)` and conditionally independent of future noise given `s_{h+1}`, expanding
`(r_h + G_{h+1})² = r_h² + 2 r_h G_{h+1} + G_{h+1}²` yields the exact backward recursion
`M2_h(s) = r_h² + 2 r_h E_P[V_{h+1}] + E_P[M2_{h+1}]`. -/
def tailSecondMoment {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (h : ℕ) (s : Fin S) : ℚ :=
  if hh : h < H then
    let a := π ⟨h, hh⟩ s
    let rh := M.r ⟨h, hh⟩ s a
    rh ^ 2 + 2 * rh * condExp (M.P s a) (policyVal M π (h + 1)) +
      condExp (M.P s a) (tailSecondMoment M π (h + 1))
  else 0
termination_by H - h

/-- Terminal boundary `M2_h^π(s) = 0` for `H ≤ h`. -/
theorem tailSecondMoment_of_ge {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    tailSecondMoment M π h s = 0 := by
  unfold tailSecondMoment
  simp [not_lt.mpr hh]

/-- One-step tail second-moment recursion for `h < H`. -/
theorem tailSecondMoment_of_lt {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : h < H) (s : Fin S) :
    tailSecondMoment M π h s =
      let a := π ⟨h, hh⟩ s
      let rh := M.r ⟨h, hh⟩ s a
      rh ^ 2 + 2 * rh * condExp (M.P s a) (policyVal M π (h + 1)) +
        condExp (M.P s a) (tailSecondMoment M π (h + 1)) := by
  conv_lhs => unfold tailSecondMoment
  simp [hh]

/-- Conditional variance `Var_π(∑_{t=h}^{H-1} r_t | s_h = s) = M2_h^π(s) - (V_h^π(s))²` of the
tail return from `(h, s)`. -/
def tailReturnVar {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (h : ℕ) (s : Fin S) : ℚ :=
  tailSecondMoment M π h s - (policyVal M π h s) ^ 2

/-- Terminal tail-return variance vanishes (`tailReturnVar M π h s = 0` for `H ≤ h`). -/
theorem tailReturnVar_of_ge {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    tailReturnVar M π h s = 0 := by
  unfold tailReturnVar
  rw [tailSecondMoment_of_ge M π hh s, policyVal_of_ge M π hh s]
  ring

/-- **One-Step Bellman Variance Equation (`bellman_variance_equation_step`):**
At every stage `h < H` and state `s ∈ Fin S`, subtracting `(V_h^π(s))² = (r_h + E_P[V_{h+1}^π])²`
from `M2_h^π(s)` cancels `r_h² + 2 r_h E_P[V_{h+1}^π]` identically, leaving:
`tailReturnVar M π h s = Var_{P(·|s, π_h(s))}(V_{h+1}^π) + E_{P(·|s, π_h(s))}[tailReturnVar_{h+1}]`! -/
theorem bellman_variance_equation_step {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) {h : ℕ} (hh : h < H) (s : Fin S) :
    tailReturnVar M π h s =
      condVar (M.P s (π ⟨h, hh⟩ s)) (policyVal M π (h + 1)) +
        condExp (M.P s (π ⟨h, hh⟩ s)) (tailReturnVar M π (h + 1)) := by
  let a := π ⟨h, hh⟩ s
  have hp_sum := M.prob_sum_one s a
  unfold tailReturnVar
  rw [tailSecondMoment_of_lt M π hh s, policyVal_of_lt M π hh s]
  rw [condVar_eq_secondMoment_sub_sq (M.P s a) (policyVal M π (h + 1)) hp_sum]
  have hsub : condExp (M.P s a) (fun s' =>
      tailSecondMoment M π (h + 1) s' - (policyVal M π (h + 1) s') ^ 2) =
      condExp (M.P s a) (tailSecondMoment M π (h + 1)) -
        (∑ s' : Fin S, M.P s a s' * (policyVal M π (h + 1) s') ^ 2) := by
    exact condExp_sub (M.P s a) (tailSecondMoment M π (h + 1))
      (fun s' => (policyVal M π (h + 1) s') ^ 2)
  rw [hsub]
  ring

/-- Non-negativity of `tailReturnVar` at every stage `h` and state `s`, proved by backward
induction from `bellman_variance_equation_step`. -/
theorem tailReturnVar_nonneg {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) :
    ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S, 0 ≤ tailReturnVar M π h s
  | 0, h, hhk, s => by
      have hh : H ≤ h := by omega
      rw [tailReturnVar_of_ge M π hh s]
  | k + 1, h, hhk, s => by
      have hh : h < H := by omega
      have hnext : (h + 1) + k = H := by omega
      rw [bellman_variance_equation_step M π hh s]
      have h1 := condVar_nonneg (M.P s (π ⟨h, hh⟩ s)) (policyVal M π (h + 1))
        (M.prob_nonneg s (π ⟨h, hh⟩ s))
      have h2 : 0 ≤ condExp (M.P s (π ⟨h, hh⟩ s)) (tailReturnVar M π (h + 1)) :=
        Finset.sum_nonneg fun s' _ =>
          mul_nonneg (M.prob_nonneg s (π ⟨h, hh⟩ s) s')
            (tailReturnVar_nonneg M π k (h + 1) hnext s')
      linarith

/-- **Sharp Tail Second-Moment Linear Dominance (`tailSecondMoment_le_rem_mul_policyVal`):**
Because cumulative tail return `G_h ∈ [0, k]` pointwise when `h + k = H` (`G_h * (k - G_h) ≥ 0`),
`M2_h^π(s) ≤ k * V_h^π(s)` holds identically at every `(h, s)` by exact four-term algebraic
decomposition `(k + 1)(r + E[V]) - (r² + 2 r E[V] + E[M2]) = r(1 - r) + r(k - E[V]) + (1 - r)E[V]
+ (k E[V] - E[M2]) ≥ 0`! -/
theorem tailSecondMoment_le_rem_mul_policyVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) :
    ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S,
      tailSecondMoment M π h s ≤ (k : ℚ) * policyVal M π h s
  | 0, h, hhk, s => by
      have hh : H ≤ h := by omega
      rw [tailSecondMoment_of_ge M π hh s, policyVal_of_ge M π hh s]
      simp
  | k + 1, h, hhk, s => by
      have hh : h < H := by omega
      have hnext : (h + 1) + k = H := by omega
      rw [tailSecondMoment_of_lt M π hh s, policyVal_of_lt M π hh s]
      let a := π ⟨h, hh⟩ s
      set r := M.r ⟨h, hh⟩ s a
      set EV := condExp (M.P s a) (policyVal M π (h + 1))
      set EM := condExp (M.P s a) (tailSecondMoment M π (h + 1))
      have hr := M.reward_bounds ⟨h, hh⟩ s a
      have hEV := condExp_bounds (M.P s a) (policyVal M π (h + 1)) 0 (k : ℚ)
        (M.prob_nonneg s a) (M.prob_sum_one s a) (policyVal_bounds M π k (h + 1) hnext)
      have hEM_le : EM ≤ (k : ℚ) * EV := by
        calc EM ≤ condExp (M.P s a) (fun s' => (k : ℚ) * policyVal M π (h + 1) s') :=
            condExp_mono (M.P s a) _ _ (M.prob_nonneg s a)
              (tailSecondMoment_le_rem_mul_policyVal M π k (h + 1) hnext)
          _ = (k : ℚ) * EV := condExp_mul_const (M.P s a) (policyVal M π (h + 1)) (k : ℚ)
      have h1 : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (by linarith [hr.2])
      have h2 : 0 ≤ r * ((k : ℚ) - EV) := mul_nonneg hr.1 (by linarith [hEV.2])
      have h3 : 0 ≤ (1 - r) * EV := mul_nonneg (by linarith [hr.2]) hEV.1
      have h4 : 0 ≤ (k : ℚ) * EV - EM := by linarith
      have hid : (((k + 1 : ℕ) : ℚ) * (r + EV)) - (r ^ 2 + 2 * r * EV + EM) =
          r * (1 - r) + r * ((k : ℚ) - EV) + (1 - r) * EV + ((k : ℚ) * EV - EM) := by
        push_cast; ring
      linarith

/-- Forward stage occupancy distribution `stageDist M π μ₀ h s = Pr_π(s_h = s)` starting from
initial state distribution `μ₀` at `h = 0`. -/
def stageDist {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) : ℕ → Fin S → ℚ
  | 0, s => μ₀ s
  | h + 1, s' =>
      if hh : h < H then
        ∑ s : Fin S, stageDist M π μ₀ h s * M.P s (π ⟨h, hh⟩ s) s'
      else stageDist M π μ₀ h s'

/-- Forward stage occupancy weights remain non-negative at every stage `h`. -/
theorem stageDist_nonneg {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) (hμ_nn : ∀ s, 0 ≤ μ₀ s) :
    ∀ h s, 0 ≤ stageDist M π μ₀ h s
  | 0, s => hμ_nn s
  | h + 1, s' => by
      unfold stageDist
      split_ifs with hh
      · exact Finset.sum_nonneg fun s _ =>
          mul_nonneg (stageDist_nonneg M π μ₀ hμ_nn h s)
            (M.prob_nonneg s (π ⟨h, hh⟩ s) s')
      · exact stageDist_nonneg M π μ₀ hμ_nn h s'

/-- Forward stage occupancy weights sum to `1` at every stage `h` whenever `∑ μ₀ = 1`. -/
theorem stageDist_sum_one {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) (hμ_sum : (∑ s : Fin S, μ₀ s) = 1) :
    ∀ h, (∑ s : Fin S, stageDist M π μ₀ h s) = 1
  | 0 => hμ_sum
  | h + 1 => by
      unfold stageDist
      split_ifs with hh
      · rw [Finset.sum_comm]
        calc (∑ s : Fin S, ∑ s' : Fin S, stageDist M π μ₀ h s * M.P s (π ⟨h, hh⟩ s) s')
            = ∑ s : Fin S, stageDist M π μ₀ h s * (∑ s' : Fin S, M.P s (π ⟨h, hh⟩ s) s') := by
              refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
          _ = ∑ s : Fin S, stageDist M π μ₀ h s := by
              refine Finset.sum_congr rfl fun s _ => by
                rw [M.prob_sum_one s (π ⟨h, hh⟩ s), mul_one]
          _ = 1 := stageDist_sum_one M π μ₀ hμ_sum h
      · exact stageDist_sum_one M π μ₀ hμ_sum h

/-- Adjoint Markov pushforward identity (`stageDist_succ_condExp`): for `h < H`, expectation of `g`
under `stageDist (h + 1)` equals expectation of `s ↦ E_{P(·|s, π_h(s))}[g]` under `stageDist h`. -/
theorem stageDist_succ_condExp {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) {h : ℕ} (hh : h < H) (g : Fin S → ℚ) :
    condExp (stageDist M π μ₀ (h + 1)) g =
      condExp (stageDist M π μ₀ h) (fun s => condExp (M.P s (π ⟨h, hh⟩ s)) g) := by
  unfold condExp
  have hstep : stageDist M π μ₀ (h + 1) =
      fun s' => ∑ s : Fin S, stageDist M π μ₀ h s * M.P s (π ⟨h, hh⟩ s) s' := by
    funext s'
    simp only [stageDist, hh, ↓reduceDIte]
  rw [hstep]
  calc (∑ s' : Fin S, (∑ s : Fin S, stageDist M π μ₀ h s * M.P s (π ⟨h, hh⟩ s) s') * g s')
      = ∑ s' : Fin S, ∑ s : Fin S, stageDist M π μ₀ h s * (M.P s (π ⟨h, hh⟩ s) s' * g s') := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : Fin S, ∑ s' : Fin S, stageDist M π μ₀ h s * (M.P s (π ⟨h, hh⟩ s) s' * g s') :=
        Finset.sum_comm
    _ = ∑ s : Fin S, stageDist M π μ₀ h s * (∑ s' : Fin S, M.P s (π ⟨h, hh⟩ s) s' * g s') := by
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]

/-- Stage-expected next-state Bellman variance at stage `h : Fin H`:
`E_{s_h ~ stageDist h}[Var_{P(·|s_h, π_h(s_h))}(V_{h+1}^π)]`. -/
def stageExpectedBellmanVar {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) (h : Fin H) : ℚ :=
  ∑ s : Fin S, stageDist M π μ₀ h.val s *
    condVar (M.P s (π h s)) (policyVal M π (h.val + 1))

/-- Sum of stage-expected next-state Bellman variances across the entire episode `h = 0, …, H - 1`:
`∑_{h=0}^{H-1} E_π[Var_P(V_{h+1}^π(s_{h+1}) | s_h, a_h)]`. -/
def totalEpisodeBellmanVar {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) : ℚ :=
  ∑ h : Fin H, stageExpectedBellmanVar M π μ₀ h

/-- Unconditional total-return variance `Var_π(∑_{h=0}^{H-1} r_h)` under initial distribution `μ₀`:
`E_{s_0 ~ μ₀}[M2_0^π(s_0)] - (E_{s_0 ~ μ₀}[V_0^π(s_0)])²`. -/
def fullTrajectoryReturnVar {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) : ℚ :=
  condExp μ₀ (tailSecondMoment M π 0) - (condExp μ₀ (policyVal M π 0)) ^ 2

/-- **Azar–Osband–Munos '17 Bellman Law of Total Variance (Initial-State Conditional Form,
`azar_osband_munos17_law_of_total_variance`, `Classical.choice`-free):**
For ANY stationary episodic MDP `M`, ANY non-stationary policy `π`, and ANY initial state
distribution `μ₀`, the sum of expected next-state Bellman variances across all `H` stages equals
the `μ₀`-expected conditional return variance:
`∑_{h=0}^{H-1} E_π[Var_P(V_{h+1}^π(s_{h+1}) | s_h, a_h)] = E_{s_0 ~ μ₀}[Var_π(∑_{h=0}^{H-1} r_h | s_0)]`! -/
theorem azar_osband_munos17_law_of_total_variance {S A H : ℕ}
    (M : StationaryEpisodicMDP S A H) (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ) :
    totalEpisodeBellmanVar M π μ₀ = condExp μ₀ (tailReturnVar M π 0) := by
  have htelesc : ∀ m : ℕ, (hm : m ≤ H) →
      (∑ h ∈ Finset.range m,
        (if hh : h < H then
          ∑ s : Fin S, stageDist M π μ₀ h s *
            condVar (M.P s (π ⟨h, hh⟩ s)) (policyVal M π (h + 1))
         else 0)) +
        condExp (stageDist M π μ₀ m) (tailReturnVar M π m) =
        condExp μ₀ (tailReturnVar M π 0) := by
    intro m hm
    induction m with
    | zero =>
        simp [stageDist]
    | succ m ih =>
        have hmm : m < H := Nat.lt_of_succ_le hm
        have ihm := ih (le_of_lt hmm)
        rw [Finset.sum_range_succ]
        simp only [hmm, ↓reduceDIte]
        have hstep : condExp (stageDist M π μ₀ m) (tailReturnVar M π m) =
            (∑ s : Fin S, stageDist M π μ₀ m s *
              condVar (M.P s (π ⟨m, hmm⟩ s)) (policyVal M π (m + 1))) +
            condExp (stageDist M π μ₀ (m + 1)) (tailReturnVar M π (m + 1)) := by
          rw [stageDist_succ_condExp M π μ₀ hmm (tailReturnVar M π (m + 1))]
          unfold condExp
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [bellman_variance_equation_step M π hmm s]
          unfold condExp
          ring
        linarith
  have hH := htelesc H le_rfl
  have hterm : condExp (stageDist M π μ₀ H) (tailReturnVar M π H) = 0 := by
    unfold condExp
    simp [tailReturnVar_of_ge M π le_rfl]
  rw [hterm, add_zero] at hH
  unfold totalEpisodeBellmanVar stageExpectedBellmanVar
  rw [← hH]
  refine Finset.sum_bij (fun (h : Fin H) _ => h.val) ?_ ?_ ?_ ?_
  · intro h _; exact Finset.mem_range.mpr h.isLt
  · intro h₁ _ h₂ _ heq; exact Fin.ext heq
  · intro h hh_mem; exact ⟨⟨h, Finset.mem_range.mp hh_mem⟩, Finset.mem_univ _, rfl⟩
  · intro h _; simp [h.isLt]

/-- **Unconditional Bellman Law of Total Variance (`aom17_unconditional_law_of_total_variance`):**
For any normalized initial state distribution `μ₀` (`∑ μ₀ = 1`), adding the initial-state value
variance `Var_{μ₀}(V_0^π(s_0))` to `totalEpisodeBellmanVar M π μ₀` yields the exact unconditional
total-return variance `Var_π(∑_{h=0}^{H-1} r_h)`:
`∑_{h=0}^{H-1} E_π[Var_P(V_{h+1}^π | s_h, a_h)] + Var_{μ₀}(V_0^π(s_0)) = Var_π(∑_{h=0}^{H-1} r_h)`! -/
theorem aom17_unconditional_law_of_total_variance {S A H : ℕ}
    (M : StationaryEpisodicMDP S A H) (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ)
    (hμ_sum : (∑ s : Fin S, μ₀ s) = 1) :
    totalEpisodeBellmanVar M π μ₀ + condVar μ₀ (policyVal M π 0) =
      fullTrajectoryReturnVar M π μ₀ := by
  rw [azar_osband_munos17_law_of_total_variance M π μ₀]
  rw [condVar_eq_secondMoment_sub_sq μ₀ (policyVal M π 0) hμ_sum]
  unfold fullTrajectoryReturnVar tailReturnVar
  rw [condExp_sub μ₀ (tailSecondMoment M π 0) (fun s => (policyVal M π 0 s) ^ 2)]
  unfold condExp
  ring

/-- **Sharp `H² / 4 ≤ H²` Total Bellman Variance Bound (`aom17_total_bellman_variance_le_H_sq`,
Azar–Osband–Munos '17 Lemma 8):**
For EVERY stationary episodic MDP `M`, EVERY policy `π`, and EVERY initial distribution `μ₀`
(`μ₀ ≥ 0`, `∑ μ₀ = 1`):
1. `0 ≤ totalEpisodeBellmanVar M π μ₀`;
2. `totalEpisodeBellmanVar M π μ₀ ≤ fullTrajectoryReturnVar M π μ₀`;
3. `fullTrajectoryReturnVar M π μ₀ ≤ H² / 4`; and
4. `totalEpisodeBellmanVar M π μ₀ ≤ H²`! -/
theorem aom17_total_bellman_variance_le_H_sq {S A H : ℕ}
    (M : StationaryEpisodicMDP S A H) (π : EpisodicPolicy S A H) (μ₀ : Fin S → ℚ)
    (hμ_nn : ∀ s, 0 ≤ μ₀ s) (hμ_sum : (∑ s : Fin S, μ₀ s) = 1) :
    0 ≤ totalEpisodeBellmanVar M π μ₀ ∧
      totalEpisodeBellmanVar M π μ₀ ≤ fullTrajectoryReturnVar M π μ₀ ∧
      fullTrajectoryReturnVar M π μ₀ ≤ (H : ℚ) ^ 2 / 4 ∧
      totalEpisodeBellmanVar M π μ₀ ≤ (H : ℚ) ^ 2 := by
  have hbv_nn : 0 ≤ totalEpisodeBellmanVar M π μ₀ := by
    rw [azar_osband_munos17_law_of_total_variance]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hμ_nn s) (tailReturnVar_nonneg M π H 0 (Nat.zero_add H) s)
  have hv0_nn : 0 ≤ condVar μ₀ (policyVal M π 0) :=
    condVar_nonneg μ₀ (policyVal M π 0) hμ_nn
  have hlaw := aom17_unconditional_law_of_total_variance M π μ₀ hμ_sum
  have hbv_le_full : totalEpisodeBellmanVar M π μ₀ ≤ fullTrajectoryReturnVar M π μ₀ := by
    linarith
  have hM2_le : condExp μ₀ (tailSecondMoment M π 0) ≤
      (H : ℚ) * condExp μ₀ (policyVal M π 0) := by
    calc condExp μ₀ (tailSecondMoment M π 0)
        ≤ condExp μ₀ (fun s => (H : ℚ) * policyVal M π 0 s) :=
          condExp_mono μ₀ _ _ hμ_nn
            (tailSecondMoment_le_rem_mul_policyVal M π H 0 (Nat.zero_add H))
      _ = (H : ℚ) * condExp μ₀ (policyVal M π 0) :=
          condExp_mul_const μ₀ (policyVal M π 0) (H : ℚ)
  set μG := condExp μ₀ (policyVal M π 0)
  have hfull_quarter : fullTrajectoryReturnVar M π μ₀ ≤ (H : ℚ) ^ 2 / 4 := by
    unfold fullTrajectoryReturnVar
    have hsq : 0 ≤ (μG - (H : ℚ) / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hquarter_le : (H : ℚ) ^ 2 / 4 ≤ (H : ℚ) ^ 2 := by
    nlinarith [sq_nonneg (H : ℚ)]
  exact ⟨hbv_nn, hbv_le_full, hfull_quarter, le_trans (le_trans hbv_le_full hfull_quarter) hquarter_le⟩

/-- Naive stage-wise Hoeffding range-squared variance proxy `∑_{h=0}^{H-1} (H - 1 - h)²`, where
`V_{h+1}^π ∈ [0, H - 1 - h]` is bounded stage-by-stage without the Bellman Law of Total Variance. -/
def naiveHoeffdingStageVarSum (H : ℕ) : ℕ :=
  ∑ h ∈ Finset.range H, (H - 1 - h) ^ 2

/-- **Closed-Form `Θ(H³)` Identity for Naive Hoeffding Variance Sum
(`naiveHoeffdingStageVarSum_mul_six`):**
`6 * ∑_{h=0}^{H-1} (H - 1 - h)² = (H - 1) * H * (2 * H - 1)` for every `H ≥ 1`, proving that
stage-wise range bounds pay `Θ(H³)` total variance proxy whereas the Bellman Law of Total Variance
collapses the sum to `≤ H² / 4 ≤ H²` (a `Θ(H)` factor saving!). -/
theorem naiveHoeffdingStageVarSum_mul_six :
    ∀ H : ℕ, 1 ≤ H →
      6 * naiveHoeffdingStageVarSum H = (H - 1) * H * (2 * H - 1) := by
  have hind : ∀ k : ℕ,
      6 * naiveHoeffdingStageVarSum (k + 1) = k * (k + 1) * (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp [naiveHoeffdingStageVarSum]
    | succ k ih =>
        have hstep : naiveHoeffdingStageVarSum (k + 2) =
            naiveHoeffdingStageVarSum (k + 1) + (k + 1) ^ 2 := by
          unfold naiveHoeffdingStageVarSum
          rw [Finset.sum_range_succ']
          simp only [Nat.add_sub_cancel, Nat.sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          omega
        rw [hstep, Nat.mul_add, ih]
        ring
  intro H hH
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hH
  rw [Nat.add_comm 1 k, hind k]
  have h1 : k + 1 - 1 = k := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h1, h2]

/-! ## Section 3: `UCBVI` Optimism Induction, `(1 + 1/H)` Perturbation, & Rational Euler Bound -/

/-- Truncated optimistic `UCBVI` value recursion (`Azar–Osband–Munos '17` Algorithm 1):
given empirical transition estimates `P_hat`, true rewards `r` (or optimistic `r_hat ≥ r`), and
exploration bonuses `bonus h s a ≥ 0`, defines `V_h^k(s)` backward from `V_H^k(s) = 0` via
`V_h^k(s) = min (H - h) (max_a (r_h(s, a) + E_{P_hat}[V_{h+1}^k] + bonus_h(s, a)))` along an
optimistic greedy action selector `π_k`. -/
def ucbviVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (P_hat : Fin S → Fin A → Fin S → ℚ)
    (bonus : Fin H → Fin S → Fin A → ℚ)
    (π_k : EpisodicPolicy S A H) (h : ℕ) (s : Fin S) : ℚ :=
  if hh : h < H then
    let a := π_k ⟨h, hh⟩ s
    min ((H - h : ℕ) : ℚ)
      (M.r ⟨h, hh⟩ s a + condExp (P_hat s a) (ucbviVal M P_hat bonus π_k (h + 1)) +
        bonus ⟨h, hh⟩ s a)
  else 0
termination_by H - h

/-- Terminal `UCBVI` boundary `ucbviVal = 0` for `H ≤ h`. -/
theorem ucbviVal_of_ge {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (P_hat : Fin S → Fin A → Fin S → ℚ) (bonus : Fin H → Fin S → Fin A → ℚ)
    (π_k : EpisodicPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : Fin S) :
    ucbviVal M P_hat bonus π_k h s = 0 := by
  unfold ucbviVal
  simp [not_lt.mpr hh]

/-- One-step `UCBVI` equation for `h < H`. -/
theorem ucbviVal_of_lt {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (P_hat : Fin S → Fin A → Fin S → ℚ) (bonus : Fin H → Fin S → Fin A → ℚ)
    (π_k : EpisodicPolicy S A H) {h : ℕ} (hh : h < H) (s : Fin S) :
    ucbviVal M P_hat bonus π_k h s =
      let a := π_k ⟨h, hh⟩ s
      min ((H - h : ℕ) : ℚ)
        (M.r ⟨h, hh⟩ s a + condExp (P_hat s a) (ucbviVal M P_hat bonus π_k (h + 1)) +
          bonus ⟨h, hh⟩ s a) := by
  conv_lhs => unfold ucbviVal
  simp [hh]

/-- Truncated optimistic `UCBVI` Q-function `Q_h^k(s, a)`. -/
def ucbviQVal {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (P_hat : Fin S → Fin A → Fin S → ℚ) (bonus : Fin H → Fin S → Fin A → ℚ)
    (π_k : EpisodicPolicy S A H) (h : Fin H) (s : Fin S) (a : Fin A) : ℚ :=
  min ((H - h.val : ℕ) : ℚ)
    (M.r h s a + condExp (P_hat s a) (ucbviVal M P_hat bonus π_k (h.val + 1)) +
      bonus h s a)

/-- **Backward-Induction Optimism of `UCBVI` (`ucbvi_optimism_induction`,
Azar–Osband–Munos '17 Lemma 2 / Appendix B):**
Suppose for a reference optimal (or comparator) policy `π_star`:
1. `P_hat` is row-wise non-negative (`P_hat s a s' ≥ 0`);
2. `π_k` selects a greedy action maximizing `ucbviQVal` at every `(h, s)`; and
3. On the good concentration event, `|(P_hat(·|s, a) - P(·|s, a)) · V_{h+1}^{π_star}| ≤ bonus_h(s, a)`
   for every `(h, s, a)`.
Then `V_h^{π_star}(s) ≤ V_h^k(s)` and `Q_h^{π_star}(s, a) ≤ Q_h^k(s, a)` for ALL stages, states,
and actions! -/
theorem ucbvi_optimism_induction {S A H : ℕ} (M : StationaryEpisodicMDP S A H)
    (P_hat : Fin S → Fin A → Fin S → ℚ) (bonus : Fin H → Fin S → Fin A → ℚ)
    (π_k π_star : EpisodicPolicy S A H)
    (hPhat_nn : ∀ s a s', 0 ≤ P_hat s a s')
    (hgreedy : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
      ucbviQVal M P_hat bonus π_k h s a ≤ ucbviQVal M P_hat bonus π_k h s (π_k h s))
    (hconf : ∀ (h : Fin H) (s : Fin S) (a : Fin A),
      |condExp (P_hat s a) (policyVal M π_star (h.val + 1)) -
        condExp (M.P s a) (policyVal M π_star (h.val + 1))| ≤ bonus h s a) :
    (∀ h : ℕ, h ≤ H → ∀ s : Fin S,
      policyVal M π_star h s ≤ ucbviVal M P_hat bonus π_k h s) ∧
    (∀ (h : Fin H) (s : Fin S) (a : Fin A),
      policyQVal M π_star h s a ≤ ucbviQVal M P_hat bonus π_k h s a) := by
  have hV_ind : ∀ k : ℕ, ∀ h : ℕ, h + k = H → ∀ s : Fin S,
      policyVal M π_star h s ≤ ucbviVal M P_hat bonus π_k h s := by
    intro k
    induction k with
    | zero =>
        intro h hhk s
        have hh : H ≤ h := by omega
        rw [policyVal_of_ge M π_star hh s, ucbviVal_of_ge M P_hat bonus π_k hh s]
    | succ k ih =>
        intro h hhk s
        have hh : h < H := by omega
        have hnext : (h + 1) + k = H := by omega
        have hQ_step : ∀ a : Fin A,
            policyQVal M π_star ⟨h, hh⟩ s a ≤ ucbviQVal M P_hat bonus π_k ⟨h, hh⟩ s a := by
          intro a
          unfold policyQVal ucbviQVal
          apply le_min
          · have hcap := (policyVal_bounds M π_star k (h + 1) hnext)
            have hexp := (condExp_bounds (M.P s a) (policyVal M π_star (h + 1)) 0 (k : ℚ)
              (M.prob_nonneg s a) (M.prob_sum_one s a) hcap).2
            have hr := (M.reward_bounds ⟨h, hh⟩ s a).2
            have hrem : H - h = k + 1 := by omega
            rw [hrem]
            push_cast
            linarith
          · have hmono : condExp (P_hat s a) (policyVal M π_star (h + 1)) ≤
                condExp (P_hat s a) (ucbviVal M P_hat bonus π_k (h + 1)) :=
              condExp_mono (P_hat s a) _ _ (hPhat_nn s a) (ih (h + 1) hnext)
            have hc := (abs_le.mp (hconf ⟨h, hh⟩ s a)).1
            linarith
        rw [policyVal_of_lt M π_star hh s, ucbviVal_of_lt M P_hat bonus π_k hh s]
        exact le_trans (hQ_step (π_star ⟨h, hh⟩ s)) (hgreedy ⟨h, hh⟩ s (π_star ⟨h, hh⟩ s))
  have hV : ∀ h : ℕ, h ≤ H → ∀ s : Fin S,
      policyVal M π_star h s ≤ ucbviVal M P_hat bonus π_k h s := by
    intro h hh s
    exact hV_ind (H - h) h (by omega) s
  refine ⟨hV, fun h s a => ?_⟩
  unfold policyQVal ucbviQVal
  apply le_min
  · have hnext : (h.val + 1) + (H - 1 - h.val) = H := by have := h.isLt; omega
    have hexp := (condExp_bounds (M.P s a) (policyVal M π_star (h.val + 1))
      0 ((H - 1 - h.val : ℕ) : ℚ) (M.prob_nonneg s a) (M.prob_sum_one s a)
      (policyVal_bounds M π_star (H - 1 - h.val) (h.val + 1) hnext)).2
    have hr := (M.reward_bounds h s a).2
    have hrem : H - h.val = (H - 1 - h.val) + 1 := by have := h.isLt; omega
    rw [hrem]
    push_cast
    linarith
  · have hh1 : h.val + 1 ≤ H := Nat.succ_le_of_lt h.isLt
    have hmono := condExp_mono (P_hat s a) _ _ (hPhat_nn s a) (hV (h.val + 1) hh1)
    have hc := (abs_le.mp (hconf h s a)).1
    linarith

/-- **Young's `(1 + 1 / H)` Conditional Variance Perturbation Inequality
(`condVar_perturbation_one_plus_inv_H`, Azar–Osband–Munos '17 Appendix B):**
For any probability distribution `p` (`p ≥ 0`, `∑ p = 1`), any optimistic estimate `V_hat` and
true value `V_star`, and any horizon parameter `H_q > 0`,
`Var_p(V_hat) ≤ (1 + 1 / H_q) * Var_p(V_star) + (1 + H_q) * Var_p(V_hat - V_star)`! -/
theorem condVar_perturbation_one_plus_inv_H {S : ℕ} (p V_hat V_star : Fin S → ℚ)
    {H_q : ℚ} (hH : 0 < H_q) (hp_nn : ∀ s, 0 ≤ p s) :
    condVar p V_hat ≤
      (1 + 1 / H_q) * condVar p V_star +
        (1 + H_q) * condVar p (fun s => V_hat s - V_star s) := by
  have hH_ne : H_q ≠ 0 := hH.ne'
  have hyoung : ∀ a b : ℚ,
      (a + b) ^ 2 ≤ (1 + 1 / H_q) * a ^ 2 + (1 + H_q) * b ^ 2 := by
    intro a b
    have hsq : 0 ≤ (a - H_q * b) ^ 2 := sq_nonneg _
    have hid : (1 + 1 / H_q) * a ^ 2 + (1 + H_q) * b ^ 2 - (a + b) ^ 2 =
        (a - H_q * b) ^ 2 / H_q := by
      field_simp [hH_ne]; ring
    have hdiv_nn : 0 ≤ (a - H_q * b) ^ 2 / H_q := div_nonneg hsq hH.le
    linarith
  unfold condVar
  have hexp : condExp p V_hat =
      condExp p V_star + condExp p (fun s => V_hat s - V_star s) := by
    rw [condExp_sub]; ring
  calc (∑ s : Fin S, p s * (V_hat s - condExp p V_hat) ^ 2)
      = ∑ s : Fin S, p s *
          ((V_star s - condExp p V_star) +
            ((V_hat s - V_star s) - condExp p (fun s' => V_hat s' - V_star s'))) ^ 2 := by
        rw [hexp]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s : Fin S, p s *
          ((1 + 1 / H_q) * (V_star s - condExp p V_star) ^ 2 +
            (1 + H_q) *
              ((V_hat s - V_star s) - condExp p (fun s' => V_hat s' - V_star s')) ^ 2) := by
        refine Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hyoung _ _) (hp_nn s)
    _ = (1 + 1 / H_q) * (∑ s : Fin S, p s * (V_star s - condExp p V_star) ^ 2) +
          (1 + H_q) *
            (∑ s : Fin S, p s *
              ((V_hat s - V_star s) - condExp p (fun s' => V_hat s' - V_star s')) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring

/-- Rational Bernoulli inequality `(1 + n * x) ≤ (1 + x)^n` for `1 + x ≥ 0`. -/
theorem bernoulli_one_add_mul_le_pow {x : ℚ} (hx : -1 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℚ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | n + 1 => by
      have h1x_nn : 0 ≤ 1 + x := by linarith
      have ih := bernoulli_one_add_mul_le_pow hx n
      have hmul : (1 + (n : ℚ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
        mul_le_mul_of_nonneg_right ih h1x_nn
      have hsq : 0 ≤ (n : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
      rw [pow_succ]
      push_cast
      linarith

/-- **Rational Euler Monotone Sandwich & `(1 + 1 / H)^H < 3` Theorem
(`one_add_inv_pow_lt_three`, `Classical.choice`-free):**
For every integer horizon `H ≥ 1`:
1. Lower sequence `L(H) = (1 + 1 / H)^H` is monotonically non-decreasing (`L(H) ≤ L(H + 1)`);
2. Upper sequence `U(H) = (1 + 1 / H)^(H + 1)` is monotonically non-increasing
   (`U(H + 1) ≤ U(H)`); and
3. `(1 + 1 / H)^H < 3` (proving `∏_{h=1}^H (1 + 1 / H) = (1 + 1 / H)^H ≤ e < 3` in pure `ℚ` via
   `U(5) = (6 / 5)^6 = 46656 / 15625 < 3`)! -/
theorem one_add_inv_pow_lt_three (H : ℕ) (hH : 1 ≤ H) :
    (1 + 1 / (H : ℚ)) ^ H ≤ (1 + 1 / ((H + 1 : ℕ) : ℚ)) ^ (H + 1) ∧
      (1 + 1 / ((H + 1 : ℕ) : ℚ)) ^ (H + 2) ≤ (1 + 1 / (H : ℚ)) ^ (H + 1) ∧
      (1 + 1 / (H : ℚ)) ^ H < 3 := by
  have hL_step : ∀ m : ℕ, 1 ≤ m →
      (1 + 1 / (m : ℚ)) ^ m ≤ (1 + 1 / ((m + 1 : ℕ) : ℚ)) ^ (m + 1) := by
    intro m hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by linarith
    let x : ℚ := -1 / ((m : ℚ) + 1) ^ 2
    have hx : -1 ≤ x := by
      dsimp only [x]
      have hsq_ge : (1 : ℚ) ≤ ((m : ℚ) + 1) ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < ((m : ℚ) + 1) ^ 2)]
      nlinarith
    have hbern := bernoulli_one_add_mul_le_pow hx (m + 1)
    have h1x : 1 + x = ((m : ℚ) * ((m : ℚ) + 2)) / ((m : ℚ) + 1) ^ 2 := by
      dsimp only [x]; field_simp [hm1_pos.ne']; ring
    have hnx : 1 + ((m + 1 : ℕ) : ℚ) * x = (m : ℚ) / ((m : ℚ) + 1) := by
      dsimp only [x]; push_cast; field_simp [hm1_pos.ne']; ring
    rw [h1x, hnx] at hbern
    have hratio : ((m : ℚ) * ((m : ℚ) + 2)) / ((m : ℚ) + 1) ^ 2 =
        (1 + 1 / ((m + 1 : ℕ) : ℚ)) / (1 + 1 / (m : ℚ)) := by
      push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [hratio, div_pow] at hbern
    have hbase_pos : 0 < (1 + 1 / (m : ℚ)) ^ (m + 1) := by positivity
    have hmul := (le_div_iff₀ hbase_pos).mp hbern
    have hprod : ((m : ℚ) / ((m : ℚ) + 1)) * (1 + 1 / (m : ℚ)) ^ (m + 1) =
        (1 + 1 / (m : ℚ)) ^ m := by
      rw [pow_succ]
      have hcancel : ((m : ℚ) / ((m : ℚ) + 1)) * (1 + 1 / (m : ℚ)) = 1 := by
        field_simp [hm_pos.ne', hm1_pos.ne']
      calc ((m : ℚ) / ((m : ℚ) + 1)) * ((1 + 1 / (m : ℚ)) ^ m * (1 + 1 / (m : ℚ)))
          = (((m : ℚ) / ((m : ℚ) + 1)) * (1 + 1 / (m : ℚ))) * (1 + 1 / (m : ℚ)) ^ m := by ring
        _ = (1 + 1 / (m : ℚ)) ^ m := by rw [hcancel, one_mul]
    linarith
  have hU_step : ∀ m : ℕ, 1 ≤ m →
      (1 + 1 / ((m + 1 : ℕ) : ℚ)) ^ (m + 2) ≤ (1 + 1 / (m : ℚ)) ^ (m + 1) := by
    intro m hm
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by linarith
    have hm2_pos : (0 : ℚ) < (m : ℚ) + 2 := by linarith
    let x : ℚ := 1 / ((m : ℚ) * ((m : ℚ) + 2))
    have hx : -1 ≤ x := by
      have hx_pos : 0 < x := by dsimp only [x]; positivity
      linarith
    have hbern := bernoulli_one_add_mul_le_pow hx (m + 2)
    have h1x : 1 + x = (1 + 1 / (m : ℚ)) / (1 + 1 / ((m + 1 : ℕ) : ℚ)) := by
      dsimp only [x]; push_cast; field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']; ring
    have hnx : 1 + ((m + 2 : ℕ) : ℚ) * x = 1 + 1 / (m : ℚ) := by
      dsimp only [x]; push_cast; field_simp [hm_pos.ne', hm2_pos.ne']
    rw [h1x, hnx, div_pow] at hbern
    have hden_pos : 0 < (1 + 1 / ((m + 1 : ℕ) : ℚ)) ^ (m + 2) := by positivity
    have hmul := (le_div_iff₀ hden_pos).mp hbern
    have hsplit : (1 + 1 / (m : ℚ)) ^ (m + 2) =
        (1 + 1 / (m : ℚ)) * (1 + 1 / (m : ℚ)) ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [hsplit] at hmul
    have hfac_pos : 0 < 1 + 1 / (m : ℚ) := by positivity
    exact le_of_mul_le_mul_left hmul hfac_pos
  refine ⟨hL_step H hH, hU_step H hH, ?_⟩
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

/-! ## Section 4: `UCBVI-BF` `Õ(√(H S A T) + H² S² A + H √T)` & Mandatory Burn-In Guard -/

/-- **General Finite Cauchy–Schwarz Inequality (`fin_cauchy_schwarz_sq`):**
For any rational vectors `u, v : Fin n → ℚ`, `(∑_i u_i * v_i)² ≤ (∑_i u_i²) * (∑_i v_i²)`. -/
theorem fin_cauchy_schwarz_sq {n : ℕ} (u v : Fin n → ℚ) :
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

/-- **`UCBVI-BF` Total-Variance Cauchy–Schwarz Visitation Aggregation
(`ucbvi_bf_variance_cauchy_schwarz`, Azar–Osband–Munos '17 Section 3.1):**
Across `T = K * H` interaction steps (`Fin (K * H)`), suppose at step `t`:
- `u_t` represents the Bellman standard-deviation factor (`u_t² ≤ Var_t`), whose episode-stage sum
  across all `K` episodes satisfies `∑_t u_t² ≤ K * H²` by the Bellman Law of Total Variance; and
- `v_t` represents the inverse-sqrt stationary visit factor (`v_t² ≤ 1 / N_t`), whose sum across
  the `S * A` stationary `(s, a)` counters satisfies `∑_t v_t² ≤ S * A * L_harm`.
Then the cumulative Bernstein exploration sum `B_lead = ∑_t u_t * v_t` satisfies:
`B_lead² ≤ H * S * A * T * L_harm` (`= H² * S * A * K * L_harm`), shaving a full factor of `H` off
`UCBVI-CH`'s `H² * S * A * T * L_harm`! -/
theorem ucbvi_bf_variance_cauchy_schwarz {S A K H : ℕ} {L_harm : ℚ}
    (u v : Fin (K * H) → ℚ)
    (hL_nn : 0 ≤ L_harm)
    (hsum_var : (∑ t : Fin (K * H), (u t) ^ 2) ≤ (K : ℚ) * (H : ℚ) ^ 2)
    (hsum_vis : (∑ t : Fin (K * H), (v t) ^ 2) ≤ (S : ℚ) * (A : ℚ) * L_harm) :
    let T := totalEpisodicSteps K H
    (∑ t : Fin (K * H), u t * v t) ^ 2 ≤
      (H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ) * L_harm := by
  dsimp only [totalEpisodicSteps]
  have hu_nn : 0 ≤ ∑ t : Fin (K * H), (u t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ (S : ℚ) * (A : ℚ) * L_harm := by positivity
  calc (∑ t : Fin (K * H), u t * v t) ^ 2
      ≤ (∑ t : Fin (K * H), (u t) ^ 2) * (∑ t : Fin (K * H), (v t) ^ 2) :=
        fin_cauchy_schwarz_sq u v
    _ ≤ ((K : ℚ) * (H : ℚ) ^ 2) * ((S : ℚ) * (A : ℚ) * L_harm) :=
        mul_le_mul hsum_var hsum_vis (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (H : ℚ) * (S : ℚ) * (A : ℚ) * ((K * H : ℕ) : ℚ) * L_harm := by
        push_cast; ring

/-- Leading squared regret scale `H² S A T` of Chernoff–Hoeffding `UCBVI-CH` (`AOM '17` Prop. 1)
over `T` total steps. -/
def ucbviCHSquaredLeading (H S A T : ℕ) : ℕ :=
  H ^ 2 * S * A * T

/-- Leading squared regret scale `H S A T` of Bernstein–Freedman `UCBVI-BF` (`AOM '17` Thm. 2) over
`T` total steps. -/
def ucbviBFSquaredLeading (H S A T : ℕ) : ℕ :=
  H * S * A * T

/-- Exact factor-`H` squared-regret saving (`√H` regret saving) of `UCBVI-BF` over `UCBVI-CH` on
stationary episodic MDPs (`H ≥ 2`). -/
theorem ucbvi_bf_shaves_H_over_ch (H S A T : ℕ) :
    ucbviCHSquaredLeading H S A T = H * ucbviBFSquaredLeading H S A T := by
  unfold ucbviCHSquaredLeading ucbviBFSquaredLeading
  ring

/-- Rational harmonic number `H_N = ∑_{j=1}^N 1 / j` (`0` when `N = 0`), governing cumulative `1 / N`
confidence-variance sums across visit counts `1, 2, …, N`. -/
def harmonicRat (N : ℕ) : ℚ :=
  ∑ j ∈ Finset.range N, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)

/-- Monotonicity of `harmonicRat` (`N₁ ≤ N₂ → H_{N₁} ≤ H_{N₂}`). -/
theorem harmonicRat_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    harmonicRat N₁ ≤ harmonicRat N₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
      unfold harmonicRat at ih ⊢
      rw [Finset.sum_range_succ]
      have hterm : (0 : ℚ) ≤ (1 : ℚ) / ((m + 1 : ℕ) : ℚ) := by positivity
      linarith

/-- **Cauchy Dyadic Condensation Bound on Harmonic Sums (`harmonicRat_le_one_add_log2`,
`Classical.choice`-free):**
For every dyadic exponent `L : ℕ` and visit count `N ≤ 2 ^ L`,
`harmonicRat N ≤ 1 + (L : ℚ)` (`0` when `N = 0`). -/
theorem harmonicRat_le_one_add_log2 :
    ∀ (L N : ℕ), N ≤ 2 ^ L → harmonicRat N ≤ 1 + (L : ℚ)
  | 0, N, hN => by
      have hle1 : N ≤ 1 := by simpa using hN
      interval_cases N <;> norm_num [harmonicRat]
  | L + 1, N, hN => by
      have ih_cap := harmonicRat_le_one_add_log2 L (2 ^ L) le_rfl
      rcases le_or_gt N (2 ^ L) with hsmall | hlarge
      · have h1 := le_trans (harmonicRat_mono hsmall) ih_cap
        push_cast
        linarith
      · have htail : ∀ d : ℕ, d ≤ 2 ^ L →
            harmonicRat (2 ^ L + d) ≤ harmonicRat (2 ^ L) + (d : ℚ) / ((2 ^ L : ℕ) : ℚ) := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ihd =>
              have hd_le : d ≤ 2 ^ L := le_of_lt (Nat.lt_of_succ_le hd)
              have hprev := ihd hd_le
              unfold harmonicRat at hprev ⊢
              rw [Nat.add_succ, Finset.sum_range_succ]
              have h2L_pos : (0 : ℚ) < ((2 ^ L : ℕ) : ℚ) := by positivity
              have hden_ge : ((2 ^ L : ℕ) : ℚ) ≤ ((2 ^ L + d + 1 : ℕ) : ℚ) := by
                exact_mod_cast (by omega : 2 ^ L ≤ 2 ^ L + d + 1)
              have hterm_le : (1 : ℚ) / ((2 ^ L + d + 1 : ℕ) : ℚ) ≤
                  (1 : ℚ) / ((2 ^ L : ℕ) : ℚ) :=
                one_div_le_one_div_of_le h2L_pos hden_ge
              have hstep_frac : (d : ℚ) / ((2 ^ L : ℕ) : ℚ) + (1 : ℚ) / ((2 ^ L : ℕ) : ℚ) =
                  ((d + 1 : ℕ) : ℚ) / ((2 ^ L : ℕ) : ℚ) := by
                push_cast; ring
              linarith
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hlarge)
        have hd_le : d ≤ 2 ^ L := by
          have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
          omega
        have ht := htail d hd_le
        have hfrac_le1 : (d : ℚ) / ((2 ^ L : ℕ) : ℚ) ≤ 1 := by
          rw [div_le_iff₀ (by positivity : (0 : ℚ) < ((2 ^ L : ℕ) : ℚ)), one_mul]
          exact_mod_cast hd_le
        push_cast
        linarith

/-- **Stationary `S * A` vs. Non-Stationary `H * S * A` Harmonic Visitation Sum Bound
(`stationary_harmonic_visitation_sum_le`):**
In a stationary-transition episodic MDP (`Azar–Osband–Munos '17`), transitions are pooled across
stages into `S * A` state-action counters `N : Fin (S * A) → ℕ` with `∑_i N_i = T ≤ 2 ^ L`, so
`∑_{i : Fin (S * A)} harmonicRat (N i) ≤ (S * A) * (1 + L)` — whereas non-stationary stage-indexed
estimation uses `H * S * A` separate counters `(h, s, a)`, paying an extra factor of `H`! -/
theorem stationary_harmonic_visitation_sum_le {S A T L : ℕ}
    (N : Fin (S * A) → ℕ)
    (hsum : (∑ i : Fin (S * A), N i) = T)
    (hcap : T ≤ 2 ^ L) :
    (∑ i : Fin (S * A), harmonicRat (N i)) ≤
      (S : ℚ) * (A : ℚ) * (1 + (L : ℚ)) := by
  have hle_T : ∀ i : Fin (S * A), N i ≤ 2 ^ L := by
    intro i
    have hi : N i ≤ ∑ j : Fin (S * A), N j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  calc (∑ i : Fin (S * A), harmonicRat (N i))
      ≤ ∑ _i : Fin (S * A), (1 + (L : ℚ)) :=
        Finset.sum_le_sum fun i _ => harmonicRat_le_one_add_log2 L (N i) (hle_T i)
    _ = ((S * A : ℕ) : ℚ) * (1 + (L : ℚ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (S : ℚ) * (A : ℚ) * (1 + (L : ℚ)) := by push_cast; ring

/-- **Full Three-Term `UCBVI-BF` Regret Envelope (`ucbvi_bf_full_three_term_squared_regret`,
Azar–Osband–Munos '17 Theorem 2):**
Prior to any burn-in simplification, `UCBVI-BF` cumulative regret `Reg ≥ 0` over `T = K * H` steps
decomposes into three contributions (`Reg ≤ c₁ * r_lead + c₂ * (H² S² A) + c₃ * r_mart` with
`r_lead² ≤ H S A T` from Bellman Total Variance, `H² S² A` from empirical-variance and lower-order
`1 / N` corrections, and `r_mart² ≤ H² T` from episode-return martingale concentration), yielding:
`Reg² ≤ 3 * (c₁² * H S A T + c₂² * (H² S² A)² + c₃² * H² T)`
(`Reg = Õ(√(H S A T) + H² S² A + H √T)`). -/
theorem ucbvi_bf_full_three_term_squared_regret {H S A T : ℕ}
    {c₁ c₂ c₃ r_lead r_mart Reg : ℚ}
    (_hc₁ : 0 ≤ c₁) (_hc₃ : 0 ≤ c₃) (hReg_nn : 0 ≤ Reg)
    (hlead : r_lead ^ 2 ≤ (H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ))
    (hmart : r_mart ^ 2 ≤ (H : ℚ) ^ 2 * (T : ℚ))
    (hdecomp : Reg ≤ c₁ * r_lead + c₂ * ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)) + c₃ * r_mart) :
    Reg ^ 2 ≤
      3 * (c₁ ^ 2 * ((H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ)) +
        c₂ ^ 2 * ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)) ^ 2 +
        c₃ ^ 2 * ((H : ℚ) ^ 2 * (T : ℚ))) := by
  set X := c₁ * r_lead
  set Y := c₂ * ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ))
  set Z := c₃ * r_mart
  have hsq : Reg ^ 2 ≤ (X + Y + Z) ^ 2 := pow_le_pow_left₀ hReg_nn hdecomp 2
  have h3 : (X + Y + Z) ^ 2 ≤ 3 * (X ^ 2 + Y ^ 2 + Z ^ 2) := by
    have hxy : 0 ≤ (X - Y) ^ 2 := sq_nonneg _
    have hyz : 0 ≤ (Y - Z) ^ 2 := sq_nonneg _
    have hzx : 0 ≤ (Z - X) ^ 2 := sq_nonneg _
    linarith
  have hX2 : X ^ 2 ≤ c₁ ^ 2 * ((H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ)) := by
    dsimp only [X]
    calc (c₁ * r_lead) ^ 2 = c₁ ^ 2 * r_lead ^ 2 := by ring
      _ ≤ c₁ ^ 2 * ((H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hlead (sq_nonneg c₁)
  have hZ2 : Z ^ 2 ≤ c₃ ^ 2 * ((H : ℚ) ^ 2 * (T : ℚ)) := by
    dsimp only [Z]
    calc (c₃ * r_mart) ^ 2 = c₃ ^ 2 * r_mart ^ 2 := by ring
      _ ≤ c₃ ^ 2 * ((H : ℚ) ^ 2 * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hmart (sq_nonneg c₃)
  have hY2 : Y ^ 2 = c₂ ^ 2 * ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)) ^ 2 := by
    dsimp only [Y]; ring
  linarith

/-- Predicate encoding **Azar–Osband–Munos '17's explicit burn-in and state-action regime guard**
(`T ≥ H³ S³ A` and `S A ≥ H`, where `T = K * H` is total steps across `K` episodes). -/
def AOM17BurnInRegime (H S A T : ℕ) : Prop :=
  H ^ 3 * S ^ 3 * A ≤ T ∧ H ≤ S * A

/-- **Exact Burn-In Dominance Equivalence (`aom17_burn_in_iff_subleading_dominated`):**
For all `H, S, A, T ≥ 1`:
1. The empirical-variance burn-in term `(H² S² A)²` is dominated by `H S A T` **if and only if**
   `T ≥ H³ S³ A`; and
2. The episode-return martingale term `(H √T)² = H² T` is dominated by `H S A T` **if and only if**
   `S A ≥ H`!
Consequently, **both** subleading terms of `Õ(√(H S A T) + H² S² A + H √T)` are dominated by
`√(H S A T)` **if and only if** `AOM17BurnInRegime H S A T` holds! -/
theorem aom17_burn_in_iff_subleading_dominated {H S A T : ℕ}
    (hH : 1 ≤ H) (hS : 1 ≤ S) (hA : 1 ≤ A) (hT : 1 ≤ T) :
    ((H ^ 2 * S ^ 2 * A) ^ 2 ≤ H * S * A * T ∧ H ^ 2 * T ≤ H * S * A * T) ↔
      AOM17BurnInRegime H S A T := by
  unfold AOM17BurnInRegime
  have hHSA_pos : 0 < H * S * A := Nat.mul_pos (Nat.mul_pos hH hS) hA
  have hHT_pos : 0 < H * T := Nat.mul_pos hH hT
  have hid1 : (H ^ 2 * S ^ 2 * A) ^ 2 = (H * S * A) * (H ^ 3 * S ^ 3 * A) := by ring
  have hid2 : H ^ 2 * T = (H * T) * H := by ring
  have hid3 : H * S * A * T = (H * T) * (S * A) := by ring
  constructor
  · rintro ⟨h1, h2⟩
    rw [hid1] at h1
    rw [hid2, hid3] at h2
    exact ⟨Nat.le_of_mul_le_mul_left h1 hHSA_pos, Nat.le_of_mul_le_mul_left h2 hHT_pos⟩
  · rintro ⟨hT_ge, hSA_ge⟩
    refine ⟨?_, ?_⟩
    · rw [hid1]
      exact Nat.mul_le_mul_left (H * S * A) hT_ge
    · rw [hid2, hid3]
      exact Nat.mul_le_mul_left (H * T) hSA_ge

/-- **Azar–Osband–Munos '17 Burn-In Minimax Collapse Theorem (`aom17_burn_in_minimax_collapse`):**
Under the explicit regime guard **`AOM17BurnInRegime H S A T` (`T ≥ H³ S³ A` and `S A ≥ H`)** over
`T = K * H` total steps, every non-negative three-term `UCBVI-BF` regret decomposition
`Reg ≤ c₁ * r_lead + c₂ * (H² S² A) + c₃ * r_mart` (`0 ≤ r_lead, r_mart`, `r_lead² ≤ H S A T`,
`r_mart² ≤ H² T`) collapses directly to the minimax-optimal stationary rate **`Õ(√(H S A T))`**:
`Reg² ≤ (c₁ + c₂ + c₃)² * (H * S * A * T)` (`= (c₁ + c₂ + c₃)² * (H² * S * A * K)`)! -/
theorem aom17_burn_in_minimax_collapse {H S A K : ℕ}
    {c₁ c₂ c₃ r_lead r_mart Reg : ℚ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (_hr_lead_nn : 0 ≤ r_lead) (_hr_mart_nn : 0 ≤ r_mart) (hReg_nn : 0 ≤ Reg)
    (hguard : AOM17BurnInRegime H S A (totalEpisodicSteps K H))
    (hlead : r_lead ^ 2 ≤ (H : ℚ) * (S : ℚ) * (A : ℚ) * (totalEpisodicSteps K H : ℚ))
    (hmart : r_mart ^ 2 ≤ (H : ℚ) ^ 2 * (totalEpisodicSteps K H : ℚ))
    (hdecomp : Reg ≤
      c₁ * r_lead + c₂ * ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)) + c₃ * r_mart) :
    let T := totalEpisodicSteps K H
    Reg ^ 2 ≤ (c₁ + c₂ + c₃) ^ 2 * ((H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ)) ∧
      (H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ) =
        (H : ℚ) ^ 2 * (S : ℚ) * (A : ℚ) * (K : ℚ) := by
  set T := totalEpisodicSteps K H
  obtain ⟨hT_ge, hSA_ge⟩ := hguard
  set M_lead : ℚ := (H : ℚ) * (S : ℚ) * (A : ℚ) * (T : ℚ)
  have hM_nn : 0 ≤ M_lead := by dsimp only [M_lead]; positivity
  have hburn_sq : ((H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)) ^ 2 ≤ M_lead := by
    have hnat : (H ^ 2 * S ^ 2 * A) ^ 2 ≤ H * S * A * T := by
      calc (H ^ 2 * S ^ 2 * A) ^ 2
          = (H * S * A) * (H ^ 3 * S ^ 3 * A) := by ring
        _ ≤ (H * S * A) * T := Nat.mul_le_mul_left (H * S * A) hT_ge
        _ = H * S * A * T := by ring
    have hq : (((H ^ 2 * S ^ 2 * A) ^ 2 : ℕ) : ℚ) ≤ ((H * S * A * T : ℕ) : ℚ) := by
      exact_mod_cast hnat
    dsimp only [M_lead]
    push_cast at hq
    exact hq
  have hmart_sq : r_mart ^ 2 ≤ M_lead := by
    have hnat : H ^ 2 * T ≤ H * S * A * T := by
      calc H ^ 2 * T = (H * T) * H := by ring
        _ ≤ (H * T) * (S * A) := Nat.mul_le_mul_left (H * T) hSA_ge
        _ = H * S * A * T := by ring
    have hq : ((H ^ 2 * T : ℕ) : ℚ) ≤ ((H * S * A * T : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    exact le_trans hmart hq
  -- Bound `(c₁ * r_lead + c₂ * B + c₃ * r_mart)²` via weighted Cauchy–Schwarz against `c₁ + c₂ + c₃`
  set B : ℚ := (H : ℚ) ^ 2 * (S : ℚ) ^ 2 * (A : ℚ)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hcross_12 : 2 * (c₁ * r_lead) * (c₂ * B) ≤ 2 * c₁ * c₂ * M_lead := by
    have hprod_sq : (r_lead * B) ^ 2 ≤ M_lead ^ 2 := by
      calc (r_lead * B) ^ 2 = r_lead ^ 2 * B ^ 2 := by ring
        _ ≤ M_lead * M_lead := mul_le_mul hlead hburn_sq (sq_nonneg B) hM_nn
        _ = M_lead ^ 2 := by ring
    have hprod : r_lead * B ≤ M_lead := by
      nlinarith [mul_nonneg _hr_lead_nn hB_nn, hM_nn]
    have hcc : 0 ≤ 2 * c₁ * c₂ := by positivity
    nlinarith
  have hcross_13 : 2 * (c₁ * r_lead) * (c₃ * r_mart) ≤ 2 * c₁ * c₃ * M_lead := by
    have hprod_sq : (r_lead * r_mart) ^ 2 ≤ M_lead ^ 2 := by
      calc (r_lead * r_mart) ^ 2 = r_lead ^ 2 * r_mart ^ 2 := by ring
        _ ≤ M_lead * M_lead := mul_le_mul hlead hmart_sq (sq_nonneg r_mart) hM_nn
        _ = M_lead ^ 2 := by ring
    have hprod : r_lead * r_mart ≤ M_lead := by
      nlinarith [mul_nonneg _hr_lead_nn _hr_mart_nn, hM_nn]
    have hcc : 0 ≤ 2 * c₁ * c₃ := by positivity
    nlinarith
  have hcross_23 : 2 * (c₂ * B) * (c₃ * r_mart) ≤ 2 * c₂ * c₃ * M_lead := by
    have hprod_sq : (B * r_mart) ^ 2 ≤ M_lead ^ 2 := by
      calc (B * r_mart) ^ 2 = B ^ 2 * r_mart ^ 2 := by ring
        _ ≤ M_lead * M_lead := mul_le_mul hburn_sq hmart_sq (sq_nonneg r_mart) hM_nn
        _ = M_lead ^ 2 := by ring
    have hprod : B * r_mart ≤ M_lead := by
      nlinarith [mul_nonneg hB_nn _hr_mart_nn, hM_nn]
    have hcc : 0 ≤ 2 * c₂ * c₃ := by positivity
    nlinarith
  have hdiag1 : (c₁ * r_lead) ^ 2 ≤ c₁ ^ 2 * M_lead := by
    calc (c₁ * r_lead) ^ 2 = c₁ ^ 2 * r_lead ^ 2 := by ring
      _ ≤ c₁ ^ 2 * M_lead := mul_le_mul_of_nonneg_left hlead (sq_nonneg c₁)
  have hdiag2 : (c₂ * B) ^ 2 ≤ c₂ ^ 2 * M_lead := by
    calc (c₂ * B) ^ 2 = c₂ ^ 2 * B ^ 2 := by ring
      _ ≤ c₂ ^ 2 * M_lead := mul_le_mul_of_nonneg_left hburn_sq (sq_nonneg c₂)
  have hdiag3 : (c₃ * r_mart) ^ 2 ≤ c₃ ^ 2 * M_lead := by
    calc (c₃ * r_mart) ^ 2 = c₃ ^ 2 * r_mart ^ 2 := by ring
      _ ≤ c₃ ^ 2 * M_lead := mul_le_mul_of_nonneg_left hmart_sq (sq_nonneg c₃)
  have hReg_sq : Reg ^ 2 ≤ (c₁ * r_lead + c₂ * B + c₃ * r_mart) ^ 2 :=
    pow_le_pow_left₀ hReg_nn hdecomp 2
  refine ⟨?_, ?_⟩
  · calc Reg ^ 2
        ≤ (c₁ * r_lead + c₂ * B + c₃ * r_mart) ^ 2 := hReg_sq
      _ = (c₁ * r_lead) ^ 2 + (c₂ * B) ^ 2 + (c₃ * r_mart) ^ 2 +
            2 * (c₁ * r_lead) * (c₂ * B) + 2 * (c₁ * r_lead) * (c₃ * r_mart) +
            2 * (c₂ * B) * (c₃ * r_mart) := by ring
      _ ≤ c₁ ^ 2 * M_lead + c₂ ^ 2 * M_lead + c₃ ^ 2 * M_lead +
            2 * c₁ * c₂ * M_lead + 2 * c₁ * c₃ * M_lead + 2 * c₂ * c₃ * M_lead := by linarith
      _ = (c₁ + c₂ + c₃) ^ 2 * M_lead := by ring
  · dsimp only [T, totalEpisodicSteps]
    push_cast
    ring

/-- **Two-Way Necessity of Both Halves of `AOM17BurnInRegime` (`aom17_burn_in_two_way_necessity`):**
For `H, S, A, T ≥ 1`:
1. If `T < H³ S³ A` (pre-burn-in regime), then `H S A T < (H² S² A)²`, so the `H² S² A` burn-in
   term strictly exceeds `√(H S A T)`;
2. If `S A < H` (long-horizon small-alphabet regime, EVEN when `T ≥ H³ S³ A`!), then
   `H S A T < H² T`, so the `H √T` episode-return fluctuation term strictly exceeds `√(H S A T)`. -/
theorem aom17_burn_in_two_way_necessity {H S A T : ℕ}
    (hH : 1 ≤ H) (hS : 1 ≤ S) (hA : 1 ≤ A) (hT : 1 ≤ T) :
    (T < H ^ 3 * S ^ 3 * A → H * S * A * T < (H ^ 2 * S ^ 2 * A) ^ 2) ∧
      (S * A < H → H * S * A * T < H ^ 2 * T) := by
  have hHSA_pos : 0 < H * S * A := Nat.mul_pos (Nat.mul_pos hH hS) hA
  have hHT_pos : 0 < H * T := Nat.mul_pos hH hT
  refine ⟨fun hlt1 => ?_, fun hlt2 => ?_⟩
  · calc H * S * A * T
        = (H * S * A) * T := by ring
      _ < (H * S * A) * (H ^ 3 * S ^ 3 * A) := Nat.mul_lt_mul_of_pos_left hlt1 hHSA_pos
      _ = (H ^ 2 * S ^ 2 * A) ^ 2 := by ring
  · calc H * S * A * T
        = (H * T) * (S * A) := by ring
      _ < (H * T) * H := Nat.mul_lt_mul_of_pos_left hlt2 hHT_pos
      _ = H ^ 2 * T := by ring

/-! ## Section 5: Concrete `2`-State Absorbing Chain Witnesses & Kernel `decide` Certificates -/

/-- Concrete `2`-state, `2`-action stationary episodic MDP (`absorbing2StateEpisodicMDP H p`):
- State `0` (reward `0`): action `0` transitions to absorbing reward-`1` state `1` with probability
  `p` (`0 ≤ p ≤ 1`), while action `1` stays at state `0`;
- State `1` (reward `1`): absorbing (`P(1, a, 1) = 1`, zero next-state variance!). -/
def absorbing2StateEpisodicMDP {H : ℕ} (hH : 2 ≤ H) (p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StationaryEpisodicMDP 2 2 H where
  two_le_states := le_rfl
  one_le_actions := by decide
  two_le_horizon := hH
  P := fun s a s' =>
    if s.val = 0 then
      if a.val = 0 then (if s'.val = 1 then p else 1 - p)
      else (if s'.val = 0 then 1 else 0)
    else
      if s'.val = 1 then 1 else 0
  r := fun _ s _ => if s.val = 1 then 1 else 0
  prob_nonneg := by
    intro s a s'
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> dsimp <;> linarith
  prob_sum_one := by
    intro s a
    rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases a <;> dsimp <;> ring
  reward_bounds := by
    intro _ s _
    fin_cases s <;> dsimp <;> constructor <;> norm_num

/-- **Exact Rational Bellman Law of Total Variance Witness on `absorbing2StateEpisodicMDP` at
`H = 4, p = 1 / 2` (`witness_absorbing2State_H4_half`):**
Starting from `s_0 = 0` (`μ₀ = (1, 0)`) under `π ≡ 0`:
- `V_0^π(0) = 17 / 8` (`2.125 ≤ 4`), `V_0^π(1) = 4`;
- Total stage-summed Bellman variance equals **`71 / 64`** (`≈ 1.109375`), strictly matching
  `tailReturnVar` (`71 / 64 ≤ H² / 4 = 4 ≤ H² = 16`) and shaving a `> 12.6×` factor off
  `naiveHoeffdingStageVarSum 4 = 14` (`896 / 71 > 12`)! -/
theorem witness_absorbing2State_H4_half :
    let M := absorbing2StateEpisodicMDP (H := 4) (by decide) (1 / 2) (by norm_num) (by norm_num)
    let π : EpisodicPolicy 2 2 4 := fun _ _ => 0
    let μ₀ : Fin 2 → ℚ := fun s => if s.val = 0 then 1 else 0
    policyVal M π 0 0 = 17 / 8 ∧
      policyVal M π 0 1 = 4 ∧
      totalEpisodeBellmanVar M π μ₀ = 71 / 64 ∧
      fullTrajectoryReturnVar M π μ₀ = 71 / 64 ∧
      totalEpisodeBellmanVar M π μ₀ < (naiveHoeffdingStageVarSum 4 : ℚ) / 12 := by
  set M := absorbing2StateEpisodicMDP (H := 4) (by decide) (1 / 2) (by norm_num) (by norm_num)
  set π : EpisodicPolicy 2 2 4 := fun _ _ => 0
  set μ₀ : Fin 2 → ℚ := fun s => if s.val = 0 then 1 else 0
  have h3 : ∀ s : Fin 2, policyVal M π 3 s = if s.val = 1 then 1 else 0 := by
    intro s
    rw [policyVal_of_lt M π (by decide : 3 < 4) s]
    unfold condExp
    rw [Fin.sum_univ_two, policyVal_of_ge M π (le_rfl : 4 ≤ 4),
      policyVal_of_ge M π (le_rfl : 4 ≤ 4)]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have h2 : ∀ s : Fin 2, policyVal M π 2 s = if s.val = 1 then 2 else 1 / 2 := by
    intro s
    rw [policyVal_of_lt M π (by decide : 2 < 4) s]
    unfold condExp
    rw [Fin.sum_univ_two, h3 0, h3 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have h1 : ∀ s : Fin 2, policyVal M π 1 s = if s.val = 1 then 3 else 5 / 4 := by
    intro s
    rw [policyVal_of_lt M π (by decide : 1 < 4) s]
    unfold condExp
    rw [Fin.sum_univ_two, h2 0, h2 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have h0 : ∀ s : Fin 2, policyVal M π 0 s = if s.val = 1 then 4 else 17 / 8 := by
    intro s
    rw [policyVal_of_lt M π (by decide : 0 < 4) s]
    unfold condExp
    rw [Fin.sum_univ_two, h1 0, h1 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have hm3 : ∀ s : Fin 2, tailSecondMoment M π 3 s = if s.val = 1 then 1 else 0 := by
    intro s
    rw [tailSecondMoment_of_lt M π (by decide : 3 < 4) s]
    dsimp only
    unfold condExp
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      policyVal_of_ge M π le_rfl, policyVal_of_ge M π le_rfl,
      tailSecondMoment_of_ge M π le_rfl, tailSecondMoment_of_ge M π le_rfl]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have hm2 : ∀ s : Fin 2, tailSecondMoment M π 2 s = if s.val = 1 then 4 else 1 / 2 := by
    intro s
    rw [tailSecondMoment_of_lt M π (by decide : 2 < 4) s]
    dsimp only
    unfold condExp
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h3 0, h3 1, hm3 0, hm3 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have hm1 : ∀ s : Fin 2, tailSecondMoment M π 1 s = if s.val = 1 then 9 else 9 / 4 := by
    intro s
    rw [tailSecondMoment_of_lt M π (by decide : 1 < 4) s]
    dsimp only
    unfold condExp
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h2 0, h2 1, hm2 0, hm2 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have hm0 : ∀ s : Fin 2, tailSecondMoment M π 0 s = if s.val = 1 then 16 else 45 / 8 := by
    intro s
    rw [tailSecondMoment_of_lt M π (by decide : 0 < 4) s]
    dsimp only
    unfold condExp
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h1 0, h1 1, hm1 0, hm1 1]
    fin_cases s <;> norm_num [M, π, absorbing2StateEpisodicMDP]
  have hbv : totalEpisodeBellmanVar M π μ₀ = 71 / 64 := by
    rw [azar_osband_munos17_law_of_total_variance M π μ₀]
    unfold condExp tailReturnVar
    rw [Fin.sum_univ_two, hm0 0, hm0 1, h0 0, h0 1]
    norm_num [μ₀]
  have hfull : fullTrajectoryReturnVar M π μ₀ = 71 / 64 := by
    unfold fullTrajectoryReturnVar condExp
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hm0 0, hm0 1, h0 0, h0 1]
    norm_num [μ₀]
  have hnaive : (naiveHoeffdingStageVarSum 4 : ℚ) = 14 := by
    unfold naiveHoeffdingStageVarSum
    norm_num [Finset.sum_range_succ]
  refine ⟨by simpa using h0 0, by simpa using h0 1, hbv, hfull, ?_⟩
  rw [hbv, hnaive]
  norm_num

/-- **Kernel-Evaluated `decide` Certificates for `Θ(H³)` vs. `H²` Variance Collapse & Both Halves
of the `AOM '17` Burn-In Regime Guard (`ucbvi_bf_burn_in_and_variance_decide`):**
1. At `H = 100`, `naiveHoeffdingStageVarSum 100 = 328,350` vs. `100² = 10,000` (and Popoviciu cap
   `100² / 4 = 2,500`, `131×` smaller across all distributions!);
2. **Valid Burn-In Regime (`H = 4, S = 3, A = 2, K = 1000`, `T = 4000`):**
   `T = 4000 ≥ H³ S³ A = 3456` AND `S A = 6 ≥ H = 4`, so both `(H² S² A)² = 82,944 ≤ 96,000 =
   H S A T` and `H² T = 64,000 ≤ 96,000 = H S A T` hold (`UCBVI-BF` `24 * 4000 = 96,000 <
   384,000 = UCBVI-CH`);
3. **Failure Mode A (`T < H³ S³ A`, `H = 4, S = 3, A = 2, T = 1000 < 3456`):**
   `S A ≥ H` holds (`16,000 ≤ 24,000`), yet `(H² S² A)² = 82,944 > 24,000 = H S A T`;
4. **Failure Mode B (`S A < H` with `T ≥ H³ S³ A`, `H = 10, S = 2, A = 2, T = 100,000 ≥ 16,000`):**
   `H² S² A = 800`, `(H² S² A)² = 640,000 < 4,000,000 = H S A T`, yet `S A = 4 < 10 = H` forces
   `H² T = 10,000,000 > 4,000,000 = H S A T`! -/
theorem ucbvi_bf_burn_in_and_variance_decide :
    (naiveHoeffdingStageVarSum 100 = 328350 ∧ 100 ^ 2 = 10000 ∧ 131 * 2500 < 328350) ∧
    (totalEpisodicSteps 1000 4 = 4000 ∧
      4 ^ 3 * 3 ^ 3 * 2 ≤ 4000 ∧ 4 ≤ 3 * 2 ∧
      (4 ^ 2 * 3 ^ 2 * 2) ^ 2 ≤ 4 * 3 * 2 * 4000 ∧
      4 ^ 2 * 4000 ≤ 4 * 3 * 2 * 4000 ∧
      ucbviBFSquaredLeading 4 3 2 4000 * 4 = ucbviCHSquaredLeading 4 3 2 4000) ∧
    (1000 < 4 ^ 3 * 3 ^ 3 * 2 ∧ 4 * 3 * 2 * 1000 < (4 ^ 2 * 3 ^ 2 * 2) ^ 2) ∧
    (10 ^ 3 * 2 ^ 3 * 2 ≤ 100000 ∧ 2 * 2 < 10 ∧
      (10 ^ 2 * 2 ^ 2 * 2) ^ 2 < 10 * 2 * 2 * 100000 ∧
      10 * 2 * 2 * 100000 < 10 ^ 2 * 100000) := by
  decide

end PNP.UCBVIBernsteinTotalVarianceCore
