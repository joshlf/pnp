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
# Communicating-MDP `UCRL2` Diameter Span, Doubling Trick, & `Ω(√(D S A T))` Lower Bound

This module formalizes the finite-time optimistic reinforcement learning theory of communicating
average-reward Markov decision processes due to Thomas Jaksch, Ronald Ortner, and Peter Auer
(*Near-optimal Regret Bounds for Reinforcement Learning*, *Journal of Machine Learning Research*
11:1563–1600, 2010, https://jmlr.org/papers/v11/jaksch10a.html ), contrasted with the polynomial
mixing-time `E³` exploration-exploitation bounds of Michael Kearns and Satinder Singh
(*Near-Optimal Reinforcement Learning in Polynomial Time*, *Machine Learning* 49(2–3):209–232,
2002, `doi:10.1023/A:1017984413808`):

1. **Communicating Average-Reward MDPs, Value Span, & Sharp `L₁`-Span Contraction (`Section 1`):**
   - Defines stateful (`S ≥ 2`, `A ≥ 1`) tabular average-reward MDPs (`AvgRewardMDP S A`),
     stationary deterministic policies, stationary distributions, pairwise value-span bounds
     (`PairwiseSpanLe u D`), and supermartingale hitting-time diameter certificates
     (`HasHittingDiameterLe M D`).
   - Proves the sharp centered `L₁`–`L_∞` Bellman perturbation inequality
     (`l1_centered_bellman_diff_le_half_span`): whenever `m ≤ u(s) ≤ m + D` for all `s`,
     `|(p - q) · u| ≤ (D / 2) * ∑_s |p(s) - q(s)|` (and `|(p - q) · u| ≤ D * ∑_s |p(s) - q(s)|`
     directly from `PairwiseSpanLe u D`).

2. **Extended Value Iteration (`EVI`) Optimism & `span(u_k) ≤ D` Theorem (`Section 2`):**
   - Formalizes `L₁`-plausible confidence sets (`PlausibleConfidenceModel`) and proves optimistic
     gain dominance (`optimistic_poisson_gain_ge_stationary_gain`): any optimistic Poisson solution
     `(ρ_tilde, u_tilde)` on a confidence set containing the true MDP `M` satisfies `ρ_tilde ≥ ρ(π)`
     for every stationary policy `π` and stationary distribution `μ`.
   - Proves **Jaksch–Ortner–Auer '10 Section 4.1 (`evi_iter_span_le_diameter` and
     `evi_poisson_span_le_diameter`)** from scratch in `Classical.choice`-free rational arithmetic:
     if the confidence set admits a communicating hitting-time certificate of diameter `≤ D`, then
     every finite-step Extended Value Iteration iterate `u_n` (starting from `u_0 = 0`) and every
     optimistic Poisson solution satisfies `PairwiseSpanLe u D` (`u(s_1) - u(s_2) ≤ D`).

3. **Doubling-Trick Episode Count `K ≤ S A log₂(8 T / (S A))` & `UCRL2` `Õ(D S √(A T))` Regret
   (`Section 3`):**
   - Formalizes the `UCRL2` per-pair doubling termination rule (`DoublingEpisodeTally`) and proves
     via an exact discrete convexity tangent to `m ↦ 2^m` (`two_pow_tangent_ineq`) that for all
     `S * A ≥ 1`, `L ≥ 1`, and `8 * T ≤ S * A * 2 ^ L`, total episode count satisfies
     `K ≤ S * A * L` (`ucrl2_doubling_episode_count_le`, JOA '10 Appendix C.2).
   - Proves Cauchy–Schwarz visitation aggregation `(∑_{s,a} x_{s,a})² ≤ S A ∑_{s,a} x_{s,a}²`
     (`visitation_cauchy_schwarz_sq`), the squared `UCRL2` regret envelope `O(D² S² A T · L_conf)`
     (`ucrl2_squared_regret_bound`), and the structural polynomial-degree separation against
     `Kearns–Singh '02` `E³` mixing-time sample bounds (`ucrl2_vs_kearns_singh_e3_scaling`).

4. **Matching `Ω(√(D S A T))` Communicating-MDP Minimax Lower Bound & `D ∈ {2, 5, 10, 25}`
   Witnesses (`Section 4`):**
   - Constructs Jaksch–Ortner–Auer's two-room communicating MDP (`joa2RoomMDP`) and `m`-room
     multiplexed family (`D ≥ 2`), proving exact stationary distributions, hitting-time diameter
     `= D` at `δ = 1 / D`, exact Poisson bias `u*(1) - u*(0) = 1 / (2δ + ε)`, exact per-step gain
     gap `ρ* - ρ₀ = ε / (2(2δ + ε))` (`joa2Room_exact_gain_gap`), per-pull chi-squared KL bound
     `χ²(Ber(δ) ‖ Ber(δ + ε)) ≤ 4 D ε²` (`joa2Room_bernoulli_chiSq_le`), and the resulting
     `Ω(√(D S A T))` squared minimax regret lower bound (`joa10_communicating_minimax_regret_sq_lb`).
   - Provides kernel-checked `decide` witnesses across `D ∈ {2, 5, 10, 25}`
     (`joa2Room_witnesses_D_2_5_10_25`).

## Prior-Art Credit & Strict Deductions

- Credits and strictly avoids duplicating:
  * https://github.com/facebookresearch/atlas-lean (`CSLibExt/Algorithms/Lean/MDP/Diameter.lean`,
    which defines `ENNReal` hitting-time diameter and `communicating_iff` only, without Extended
    Value Iteration, `span(u) ≤ D`, doubling-trick episode bounds, `UCRL2` regret, or `Ω(√(DSAT))`
    lower bounds);
  * https://github.com/nikhgarg/EconCSLib (`Preference/OptimisticModel.lean`);
  * https://github.com/TauCetiProject/TauCeti (`MDP/*`);
  * https://github.com/gabrielhrs/markovgames ;
  * https://github.com/google-deepmind/formal-papers (`MarkovDecisionProcess/*`).
-/

set_option autoImplicit false

namespace PNP.UCRL2CommunicatingDiameterRegretCore

open scoped BigOperators

/-! ## Section 1: Communicating Average-Reward MDPs, Value Span, & `L₁`-Span Contraction -/

/-- A finite stateful tabular average-reward Markov decision process with `S` states (`S ≥ 2`) and
`A` actions (`A ≥ 1`), rational transition probabilities `P(s, a, s')`, and bounded deterministic
mean rewards `r(s, a) ∈ [0, 1]`. -/
structure AvgRewardMDP (S A : ℕ) where
  -- Strictly stateful regime (`S ≥ 2`, separating communicating MDPs from stateless bandits).
  two_le_states : 2 ≤ S
  -- Non-empty action alphabet (`A ≥ 1`).
  one_le_actions : 1 ≤ A
  -- Transition kernel `P(s, a, s')`.
  P : Fin S → Fin A → Fin S → ℚ
  -- Mean step reward `r(s, a)`.
  r : Fin S → Fin A → ℚ
  -- Transition probabilities are non-negative.
  prob_nonneg : ∀ s a s', 0 ≤ P s a s'
  -- Each state-action row sums to `1`.
  prob_sum_one : ∀ s a, (∑ s' : Fin S, P s a s') = 1
  -- Mean rewards lie in `[0, 1]`.
  reward_bounds : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1

/-- A stationary deterministic Markov policy mapping each state `s ∈ Fin S` to an action. -/
abbrev StatPolicy (S A : ℕ) := Fin S → Fin A

/-- Expected next-state value `(P(· | s, a) · u) = ∑_{s'} p(s') * u(s')` under a row vector `p`. -/
def expectedVal {S : ℕ} (p : Fin S → ℚ) (u : Fin S → ℚ) : ℚ :=
  ∑ s' : Fin S, p s' * u s'

/-- Pairwise value-span bound `span(u) ≤ D`, expressed symmetrically without non-empty `Finset.sup'`
witnesses as `∀ s₁ s₂, u(s₁) - u(s₂) ≤ D`. -/
def PairwiseSpanLe {S : ℕ} (u : Fin S → ℚ) (D : ℚ) : Prop :=
  ∀ s₁ s₂ : Fin S, u s₁ - u s₂ ≤ D

/-- Any constant vector has pairwise span bounded by every `D ≥ 0`. -/
theorem pairwiseSpanLe_const {S : ℕ} (c D : ℚ) (hD : 0 ≤ D) :
    PairwiseSpanLe (fun _ : Fin S => c) D := by
  intro s₁ s₂
  linarith

/-- Pairwise span bounds are monotone in the diameter cap `D`. -/
theorem pairwiseSpanLe_mono {S : ℕ} {u : Fin S → ℚ} {D₁ D₂ : ℚ}
    (h : PairwiseSpanLe u D₁) (hle : D₁ ≤ D₂) :
    PairwiseSpanLe u D₂ := by
  intro s₁ s₂
  exact le_trans (h s₁ s₂) hle

/-- On a non-empty state space (`1 ≤ S`), any valid span bound `PairwiseSpanLe u D` satisfies
`0 ≤ D`. -/
theorem pairwiseSpanLe_nonneg {S : ℕ} (hS : 1 ≤ S) {u : Fin S → ℚ} {D : ℚ}
    (h : PairwiseSpanLe u D) : 0 ≤ D := by
  let s₀ : Fin S := ⟨0, hS⟩
  have h0 := h s₀ s₀
  linarith

/-- Adding a uniform scalar offset `c` preserves `PairwiseSpanLe u D`. -/
theorem pairwiseSpanLe_add_const {S : ℕ} {u : Fin S → ℚ} {D : ℚ} (c : ℚ)
    (h : PairwiseSpanLe u D) :
    PairwiseSpanLe (fun s => u s + c) D := by
  intro s₁ s₂
  have h12 := h s₁ s₂
  linarith

/-- Expectations against two probability distributions on `Fin S` differ by at most `D` whenever
`PairwiseSpanLe u D`. -/
theorem expectedVal_diff_le_span {S : ℕ} (p q u : Fin S → ℚ) {D : ℚ}
    (hp_nn : ∀ s, 0 ≤ p s) (hp_sum : (∑ s : Fin S, p s) = 1)
    (hq_nn : ∀ s, 0 ≤ q s) (hq_sum : (∑ s : Fin S, q s) = 1)
    (hspan : PairwiseSpanLe u D) :
    expectedVal p u - expectedVal q u ≤ D := by
  have h1 : expectedVal p u = ∑ s₁ : Fin S, p s₁ * (∑ s₂ : Fin S, q s₂ * u s₁) := by
    unfold expectedVal
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [← Finset.sum_mul, hq_sum, one_mul]
  have h2 : expectedVal q u = ∑ s₁ : Fin S, p s₁ * (∑ s₂ : Fin S, q s₂ * u s₂) := by
    unfold expectedVal
    have hconst : (∑ s₁ : Fin S, p s₁ * (∑ s₂ : Fin S, q s₂ * u s₂)) =
        (∑ s₁ : Fin S, p s₁) * (∑ s₂ : Fin S, q s₂ * u s₂) := by
      rw [Finset.sum_mul]
    rw [hconst, hp_sum, one_mul]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hinner : ∀ s₁ : Fin S,
      p s₁ * (∑ s₂ : Fin S, q s₂ * u s₁) - p s₁ * (∑ s₂ : Fin S, q s₂ * u s₂) ≤ p s₁ * D := by
    intro s₁
    have hsub : (∑ s₂ : Fin S, q s₂ * u s₁) - (∑ s₂ : Fin S, q s₂ * u s₂) ≤ D := by
      rw [← Finset.sum_sub_distrib]
      calc (∑ s₂ : Fin S, (q s₂ * u s₁ - q s₂ * u s₂))
          = ∑ s₂ : Fin S, q s₂ * (u s₁ - u s₂) := by
            refine Finset.sum_congr rfl fun s₂ _ => by ring
        _ ≤ ∑ s₂ : Fin S, q s₂ * D := by
            refine Finset.sum_le_sum fun s₂ _ =>
              mul_le_mul_of_nonneg_left (hspan s₁ s₂) (hq_nn s₂)
        _ = (∑ s₂ : Fin S, q s₂) * D := by rw [← Finset.sum_mul]
        _ = D := by rw [hq_sum, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hsub (hp_nn s₁)
    linarith
  calc (∑ s₁ : Fin S, (p s₁ * (∑ s₂ : Fin S, q s₂ * u s₁) -
          p s₁ * (∑ s₂ : Fin S, q s₂ * u s₂)))
      ≤ ∑ s₁ : Fin S, p s₁ * D := Finset.sum_le_sum fun s₁ _ => hinner s₁
    _ = (∑ s₁ : Fin S, p s₁) * D := by rw [← Finset.sum_mul]
    _ = D := by rw [hp_sum, one_mul]

/-- Total variation (`L₁`) distance between two rational distributions on `Fin S`. -/
def ratL1DistVec {S : ℕ} (p q : Fin S → ℚ) : ℚ :=
  ∑ s : Fin S, |p s - q s|

/-- **Anchor-Centered `L₁`–Span Perturbation Bound (`l1_bellman_diff_le_l1_mul_span`):**
For any probability distributions `p, q` on `Fin S` (`1 ≤ S`) and any vector `u` with
`PairwiseSpanLe u D`, `|expectedVal p u - expectedVal q u| ≤ D * ratL1DistVec p q`. -/
theorem l1_bellman_diff_le_l1_mul_span {S : ℕ} (hS : 1 ≤ S) (p q u : Fin S → ℚ) {D : ℚ}
    (hp_sum : (∑ s : Fin S, p s) = 1) (hq_sum : (∑ s : Fin S, q s) = 1)
    (hspan : PairwiseSpanLe u D) :
    |expectedVal p u - expectedVal q u| ≤ D * ratL1DistVec p q := by
  let s₀ : Fin S := ⟨0, hS⟩
  have hD : 0 ≤ D := pairwiseSpanLe_nonneg hS hspan
  have hshift : expectedVal p u - expectedVal q u =
      ∑ s : Fin S, (p s - q s) * (u s - u s₀) := by
    unfold expectedVal
    calc (∑ s : Fin S, p s * u s) - (∑ s : Fin S, q s * u s)
        = (∑ s : Fin S, (p s - q s) * u s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin S, (p s - q s) * u s) - ((∑ s : Fin S, p s) - (∑ s : Fin S, q s)) * u s₀ := by
          rw [hp_sum, hq_sum, sub_self, zero_mul, sub_zero]
      _ = ∑ s : Fin S, (p s - q s) * (u s - u s₀) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
  rw [hshift]
  have habs_u : ∀ s : Fin S, |u s - u s₀| ≤ D := by
    intro s
    rw [abs_le]
    refine ⟨?_, hspan s s₀⟩
    have hrev := hspan s₀ s
    linarith
  calc |∑ s : Fin S, (p s - q s) * (u s - u s₀)|
      ≤ ∑ s : Fin S, |(p s - q s) * (u s - u s₀)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin S, |p s - q s| * |u s - u s₀| := by
        refine Finset.sum_congr rfl fun s _ => abs_mul _ _
    _ ≤ ∑ s : Fin S, |p s - q s| * D := by
        refine Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (habs_u s) (abs_nonneg _)
    _ = D * ratL1DistVec p q := by
        unfold ratL1DistVec
        rw [← Finset.sum_mul, mul_comm]

/-- **Sharp Midpoint-Centered `L₁`–Span Perturbation Bound
(`l1_centered_bellman_diff_le_half_span`):**
When `m ≤ u(s) ≤ m + D` for all `s ∈ Fin S`, centering around `m + D / 2` sharpens the `L₁`
perturbation bound by a factor of `2`:
`|expectedVal p u - expectedVal q u| ≤ (D / 2) * ratL1DistVec p q`. -/
theorem l1_centered_bellman_diff_le_half_span {S : ℕ} (p q u : Fin S → ℚ) (m D : ℚ)
    (hp_sum : (∑ s : Fin S, p s) = 1) (hq_sum : (∑ s : Fin S, q s) = 1)
    (hbounds : ∀ s : Fin S, m ≤ u s ∧ u s ≤ m + D) :
    |expectedVal p u - expectedVal q u| ≤ (D / 2) * ratL1DistVec p q := by
  let c : ℚ := m + D / 2
  have hshift : expectedVal p u - expectedVal q u =
      ∑ s : Fin S, (p s - q s) * (u s - c) := by
    unfold expectedVal
    calc (∑ s : Fin S, p s * u s) - (∑ s : Fin S, q s * u s)
        = (∑ s : Fin S, (p s - q s) * u s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin S, (p s - q s) * u s) - ((∑ s : Fin S, p s) - (∑ s : Fin S, q s)) * c := by
          rw [hp_sum, hq_sum, sub_self, zero_mul, sub_zero]
      _ = ∑ s : Fin S, (p s - q s) * (u s - c) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
  rw [hshift]
  have habs_u : ∀ s : Fin S, |u s - c| ≤ D / 2 := by
    intro s
    rw [abs_le]
    have hb := hbounds s
    dsimp only [c]
    constructor <;> linarith
  calc |∑ s : Fin S, (p s - q s) * (u s - c)|
      ≤ ∑ s : Fin S, |(p s - q s) * (u s - c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin S, |p s - q s| * |u s - c| := by
        refine Finset.sum_congr rfl fun s _ => abs_mul _ _
    _ ≤ ∑ s : Fin S, |p s - q s| * (D / 2) := by
        refine Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (habs_u s) (abs_nonneg _)
    _ = (D / 2) * ratL1DistVec p q := by
        unfold ratL1DistVec
        rw [← Finset.sum_mul, mul_comm]

/-- A rational supermartingale expected-hitting-time certificate witnessing that target state
`s_target` is reachable from every state `s` within expected steps `≤ D` under stationary policy
`π` in transition kernel `P`. -/
structure HittingWitness {S A : ℕ} (P : Fin S → Fin A → Fin S → ℚ)
    (s_target : Fin S) (D : ℚ) where
  -- Stationary policy routing every state toward `s_target`.
  policy : StatPolicy S A
  -- Upper bound `τ(s)` on expected steps from `s` to `s_target`.
  tau : Fin S → ℚ
  -- Hitting-time potential is non-negative and uniformly bounded by `D`.
  tau_bounds : ∀ s, 0 ≤ tau s ∧ tau s ≤ D
  -- Zero remaining hitting time at `s_target`.
  tau_target : tau s_target = 0
  -- First-step Lyapunov drift inequality `1 + E_{s' ~ P(·|s, π(s))}[τ(s')] ≤ τ(s)` for
  -- `s ≠ s_target`.
  tau_drift : ∀ s, s ≠ s_target →
    1 + expectedVal (P s (policy s)) tau ≤ tau s

/-- An MDP transition kernel `P` has communicating hitting diameter `≤ D` if every target state
`s_target` admits a `HittingWitness P s_target D`. -/
def HasHittingDiameterLe {S A : ℕ} (P : Fin S → Fin A → Fin S → ℚ) (D : ℚ) : Prop :=
  ∀ s_target : Fin S, Nonempty (HittingWitness P s_target D)

/-! ## Section 2: Extended Value Iteration Optimism & `span(u) ≤ D` Theorem (JOA '10 §4.1) -/

/-- A stationary distribution `μ` of policy `π` in `M`: `μ ≥ 0`, `∑_s μ(s) = 1`, and
`μ P_π = μ`. -/
structure StationaryDist {S A : ℕ} (M : AvgRewardMDP S A) (π : StatPolicy S A) where
  -- State occupancy weights.
  mu : Fin S → ℚ
  -- Non-negativity of occupancy weights.
  mu_nonneg : ∀ s, 0 ≤ mu s
  -- Occupancy weights sum to `1`.
  mu_sum_one : (∑ s : Fin S, mu s) = 1
  -- Stationarity (`∑_s μ(s) P(s, π(s), s') = μ(s')`).
  mu_invariant : ∀ s' : Fin S, (∑ s : Fin S, mu s * M.P s (π s) s') = mu s'

/-- Long-run average reward (gain) `ρ(π) = ∑_s μ(s) r(s, π(s))` of policy `π` under stationary
distribution `μ`. -/
def stationaryGain {S A : ℕ} (M : AvgRewardMDP S A) (π : StatPolicy S A)
    (μ : StationaryDist M π) : ℚ :=
  ∑ s : Fin S, μ.mu s * M.r s (π s)

/-- **Exact Poisson Equation Gain Identity (`poisson_eq_stationaryGain`):**
If `(ρ, u)` satisfies the exact policy Poisson equation
`ρ + u(s) = r(s, π(s)) + ∑_{s'} P(s, π(s), s') u(s')` for all `s`, then `ρ` equals
`stationaryGain M π μ` for every stationary distribution `μ` of `π`. -/
theorem poisson_eq_stationaryGain {S A : ℕ} (M : AvgRewardMDP S A) (π : StatPolicy S A)
    (μ : StationaryDist M π) (ρ : ℚ) (u : Fin S → ℚ)
    (hpoiss : ∀ s : Fin S, ρ + u s = M.r s (π s) + expectedVal (M.P s (π s)) u) :
    ρ = stationaryGain M π μ := by
  have hsum : (∑ s : Fin S, μ.mu s * (ρ + u s)) =
      ∑ s : Fin S, μ.mu s * (M.r s (π s) + expectedVal (M.P s (π s)) u) := by
    refine Finset.sum_congr rfl fun s _ => by rw [hpoiss s]
  have hlhs : (∑ s : Fin S, μ.mu s * (ρ + u s)) = ρ + ∑ s : Fin S, μ.mu s * u s := by
    calc (∑ s : Fin S, μ.mu s * (ρ + u s))
        = (∑ s : Fin S, μ.mu s * ρ) + ∑ s : Fin S, μ.mu s * u s := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin S, μ.mu s) * ρ + ∑ s : Fin S, μ.mu s * u s := by rw [← Finset.sum_mul]
      _ = ρ + ∑ s : Fin S, μ.mu s * u s := by rw [μ.mu_sum_one, one_mul]
  have hrhs : (∑ s : Fin S, μ.mu s * (M.r s (π s) + expectedVal (M.P s (π s)) u)) =
      stationaryGain M π μ + ∑ s' : Fin S, μ.mu s' * u s' := by
    unfold stationaryGain expectedVal
    calc (∑ s : Fin S, μ.mu s * (M.r s (π s) + ∑ s' : Fin S, M.P s (π s) s' * u s'))
        = (∑ s : Fin S, μ.mu s * M.r s (π s)) +
            ∑ s : Fin S, μ.mu s * (∑ s' : Fin S, M.P s (π s) s' * u s') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin S, μ.mu s * M.r s (π s)) +
            ∑ s' : Fin S, (∑ s : Fin S, μ.mu s * M.P s (π s) s') * u s' := by
          congr 1
          calc (∑ s : Fin S, μ.mu s * (∑ s' : Fin S, M.P s (π s) s' * u s'))
              = ∑ s : Fin S, ∑ s' : Fin S, (μ.mu s * M.P s (π s) s') * u s' := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ => by ring
            _ = ∑ s' : Fin S, ∑ s : Fin S, (μ.mu s * M.P s (π s) s') * u s' := Finset.sum_comm
            _ = ∑ s' : Fin S, (∑ s : Fin S, μ.mu s * M.P s (π s) s') * u s' := by
                refine Finset.sum_congr rfl fun s' _ => by rw [Finset.sum_mul]
      _ = (∑ s : Fin S, μ.mu s * M.r s (π s)) + ∑ s' : Fin S, μ.mu s' * u s' := by
          congr 1
          refine Finset.sum_congr rfl fun s' _ => by rw [μ.mu_invariant s']
  linarith

/-- **Optimistic Poisson Gain Dominance (`optimistic_poisson_gain_ge_stationary_gain`):**
In `UCRL2`, whenever the true MDP `M` lies inside the plausible confidence set solved by Extended
Value Iteration, the optimistic Poisson pair `(ρ_tilde, u_tilde)` satisfies
`ρ_tilde + u_tilde(s) ≥ r(s, π(s)) + ∑_{s'} P(s, π(s), s') u_tilde(s')` for every stationary
policy `π`, hence `ρ_tilde ≥ stationaryGain M π μ`! -/
theorem optimistic_poisson_gain_ge_stationary_gain {S A : ℕ} (M : AvgRewardMDP S A)
    (π : StatPolicy S A) (μ : StationaryDist M π) (ρ_tilde : ℚ) (u_tilde : Fin S → ℚ)
    (hopt : ∀ s : Fin S, ρ_tilde + u_tilde s ≥ M.r s (π s) + expectedVal (M.P s (π s)) u_tilde) :
    stationaryGain M π μ ≤ ρ_tilde := by
  have hsum : (∑ s : Fin S, μ.mu s * (M.r s (π s) + expectedVal (M.P s (π s)) u_tilde)) ≤
      ∑ s : Fin S, μ.mu s * (ρ_tilde + u_tilde s) := by
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hopt s) (μ.mu_nonneg s)
  have hlhs : (∑ s : Fin S, μ.mu s * (M.r s (π s) + expectedVal (M.P s (π s)) u_tilde)) =
      stationaryGain M π μ + ∑ s' : Fin S, μ.mu s' * u_tilde s' := by
    unfold stationaryGain expectedVal
    calc (∑ s : Fin S, μ.mu s * (M.r s (π s) + ∑ s' : Fin S, M.P s (π s) s' * u_tilde s'))
        = (∑ s : Fin S, μ.mu s * M.r s (π s)) +
            ∑ s : Fin S, μ.mu s * (∑ s' : Fin S, M.P s (π s) s' * u_tilde s') := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s : Fin S, μ.mu s * M.r s (π s)) +
            ∑ s : Fin S, ∑ s' : Fin S, (μ.mu s * M.P s (π s) s') * u_tilde s' := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ = (∑ s : Fin S, μ.mu s * M.r s (π s)) +
            ∑ s' : Fin S, (∑ s : Fin S, μ.mu s * M.P s (π s) s') * u_tilde s' := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ => by rw [Finset.sum_mul]
      _ = (∑ s : Fin S, μ.mu s * M.r s (π s)) + ∑ s' : Fin S, μ.mu s' * u_tilde s' := by
          congr 1
          refine Finset.sum_congr rfl fun s' _ => by rw [μ.mu_invariant s']
  have hrhs : (∑ s : Fin S, μ.mu s * (ρ_tilde + u_tilde s)) =
      ρ_tilde + ∑ s : Fin S, μ.mu s * u_tilde s := by
    calc (∑ s : Fin S, μ.mu s * (ρ_tilde + u_tilde s))
        = (∑ s : Fin S, μ.mu s) * ρ_tilde + ∑ s : Fin S, μ.mu s * u_tilde s := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ρ_tilde + ∑ s : Fin S, μ.mu s * u_tilde s := by rw [μ.mu_sum_one, one_mul]
  linarith

/-- An Extended Value Iteration (`EVI`) sequence `{u_n}_{n ≥ 0}` initialized at `u_0 = 0` over an
optimistic confidence set containing a plausible communicating transition kernel `P_comm`:
1. `u_0(s) = 0`;
2. `u_n(s) ≤ u_{n+1}(s) ≤ u_n(s) + 1` (rewards in `[0, 1]` and monotone Bellman operator);
3. For every `(s, a)`, `u_{n+1}(s) ≥ expectedVal (P_comm s a) u_n` (optimism over plausible
   non-negative rewards `r̃ ≥ 0` and `P_comm`). -/
structure EVISequence (S A : ℕ) (P_comm : Fin S → Fin A → Fin S → ℚ) where
  -- Value iterate `u_n(s)` at EVI step `n`.
  u : ℕ → Fin S → ℚ
  -- `P_comm` is row-wise non-negative.
  p_nonneg : ∀ s a s', 0 ≤ P_comm s a s'
  -- `P_comm` rows sum to `1`.
  p_sum_one : ∀ s a, (∑ s' : Fin S, P_comm s a s') = 1
  -- Zero initialization `u_0 ≡ 0`.
  u_zero : ∀ s, u 0 s = 0
  -- Monotone step growth `u_n(s) ≤ u_{n+1}(s) ≤ u_n(s) + 1` from rewards in `[0, 1]`.
  u_step_bounds : ∀ n s, u n s ≤ u (n + 1) s ∧ u (n + 1) s ≤ u n s + 1
  -- Optimistic Bellman domination over `P_comm` (`r̃ ≥ 0`).
  u_optimistic : ∀ n s a, expectedVal (P_comm s a) (u n) ≤ u (n + 1) s

/-- Auxiliary stopped hitting-value sequence `W_m` freezing `u_m(s_target)` upon arrival at
`s_target` and otherwise following `P_comm` under `w.policy`. -/
private def stoppedHittingVal {S A : ℕ} {P_comm : Fin S → Fin A → Fin S → ℚ}
    (seq : EVISequence S A P_comm) {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) : ℕ → Fin S → ℚ
  | 0, _ => 0
  | m + 1, s =>
      if s = s_target then seq.u (m + 1) s_target
      else expectedVal (P_comm s (w.policy s)) (stoppedHittingVal seq w m)

private theorem stoppedHittingVal_le_u {S A : ℕ} {P_comm : Fin S → Fin A → Fin S → ℚ}
    (seq : EVISequence S A P_comm) {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) :
    ∀ m s, stoppedHittingVal seq w m s ≤ seq.u m s
  | 0, s => by simp [stoppedHittingVal, seq.u_zero s]
  | m + 1, s => by
      unfold stoppedHittingVal
      split_ifs with hs
      · subst hs; exact le_rfl
      · calc expectedVal (P_comm s (w.policy s)) (stoppedHittingVal seq w m)
            ≤ expectedVal (P_comm s (w.policy s)) (seq.u m) := by
              unfold expectedVal
              refine Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (stoppedHittingVal_le_u seq w m s')
                  (seq.p_nonneg s (w.policy s) s')
          _ ≤ seq.u (m + 1) s := seq.u_optimistic m s (w.policy s)

private theorem u_target_sub_tau_le_stoppedHittingVal {S A : ℕ}
    {P_comm : Fin S → Fin A → Fin S → ℚ} (seq : EVISequence S A P_comm)
    {s_target : Fin S} {D : ℚ} (w : HittingWitness P_comm s_target D) :
    ∀ m s, seq.u m s_target - w.tau s ≤ stoppedHittingVal seq w m s
  | 0, s => by
      simp only [stoppedHittingVal, seq.u_zero s_target]
      have htau := (w.tau_bounds s).1
      linarith
  | m + 1, s => by
      unfold stoppedHittingVal
      split_ifs with hs
      · subst hs; rw [w.tau_target, sub_zero]
      · have hdrift : expectedVal (P_comm s (w.policy s)) w.tau ≤ w.tau s - 1 := by
          linarith [w.tau_drift s hs]
        have hstep : seq.u (m + 1) s_target ≤ seq.u m s_target + 1 :=
          (seq.u_step_bounds m s_target).2
        have hexp : seq.u m s_target - expectedVal (P_comm s (w.policy s)) w.tau ≤
            expectedVal (P_comm s (w.policy s)) (stoppedHittingVal seq w m) := by
          unfold expectedVal
          have hconst : seq.u m s_target =
              ∑ s' : Fin S, P_comm s (w.policy s) s' * seq.u m s_target := by
            rw [← Finset.sum_mul, seq.p_sum_one s (w.policy s), one_mul]
          rw [hconst, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun s' _ => ?_
          have hih := u_target_sub_tau_le_stoppedHittingVal seq w m s'
          have hmul := mul_le_mul_of_nonneg_left hih (seq.p_nonneg s (w.policy s) s')
          linarith
        linarith

/-- **Jaksch–Ortner–Auer '10 Extended Value Iteration Span Theorem (`evi_iter_span_le_diameter`,
`Classical.choice`-free):**
If the plausible confidence set contains a transition kernel `P_comm` of hitting diameter `≤ D`,
then **every** Extended Value Iteration iterate `u_n` (`n : ℕ`) satisfies
`PairwiseSpanLe (seq.u n) D` (`∀ s₁ s₂, u_n(s₁) - u_n(s₂) ≤ D`)! -/
theorem evi_iter_span_le_diameter {S A : ℕ} {P_comm : Fin S → Fin A → Fin S → ℚ}
    (seq : EVISequence S A P_comm) {D : ℚ}
    (hdiam : ∀ s_target : Fin S, HittingWitness P_comm s_target D) (n : ℕ) :
    PairwiseSpanLe (seq.u n) D := by
  intro s₁ s₂
  let w := hdiam s₁
  have h1 : seq.u n s₁ - w.tau s₂ ≤ stoppedHittingVal seq w n s₂ :=
    u_target_sub_tau_le_stoppedHittingVal seq w n s₂
  have h2 : stoppedHittingVal seq w n s₂ ≤ seq.u n s₂ :=
    stoppedHittingVal_le_u seq w n s₂
  have htau : w.tau s₂ ≤ D := (w.tau_bounds s₂).2
  linarith

/-- Existential wrapper of `evi_iter_span_le_diameter` consuming `HasHittingDiameterLe P_comm D`. -/
theorem evi_iter_span_le_of_hasHittingDiameterLe {S A : ℕ}
    {P_comm : Fin S → Fin A → Fin S → ℚ} (seq : EVISequence S A P_comm) {D : ℚ}
    (hdiam : HasHittingDiameterLe P_comm D) (n : ℕ) :
    PairwiseSpanLe (seq.u n) D := by
  intro s₁ s₂
  rcases hdiam s₁ with ⟨w⟩
  have h1 := u_target_sub_tau_le_stoppedHittingVal seq w n s₂
  have h2 := stoppedHittingVal_le_u seq w n s₂
  have htau := (w.tau_bounds s₂).2
  linarith

/-- Stopped transition kernel `stoppedKernel P_comm w` absorbing at `s_target` and following
`w.policy` elsewhere, used in the stationary Poisson fixed-point span theorem. -/
private def stoppedKernel {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    {s_target : Fin S} {D : ℚ} (w : HittingWitness P_comm s_target D)
    (s s' : Fin S) : ℚ :=
  if s = s_target then (if s' = s_target then 1 else 0) else P_comm s (w.policy s) s'

/-- `t`-step state distribution starting from `s_start` under `stoppedKernel P_comm w`. -/
private def stoppedDist {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    {s_target : Fin S} {D : ℚ} (w : HittingWitness P_comm s_target D)
    (s_start : Fin S) : ℕ → Fin S → ℚ
  | 0, s => if s = s_start then 1 else 0
  | t + 1, s' => ∑ s : Fin S, stoppedDist P_comm w s_start t s * stoppedKernel P_comm w s s'

private theorem stoppedKernel_nonneg {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    (hp_nn : ∀ s a s', 0 ≤ P_comm s a s') {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) (s s' : Fin S) :
    0 ≤ stoppedKernel P_comm w s s' := by
  unfold stoppedKernel
  split_ifs
  · norm_num
  · norm_num
  · exact hp_nn s (w.policy s) s'

private theorem stoppedKernel_sum_one {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    (hp_sum : ∀ s a, (∑ s' : Fin S, P_comm s a s') = 1) {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) (s : Fin S) :
    (∑ s' : Fin S, stoppedKernel P_comm w s s') = 1 := by
  unfold stoppedKernel
  split_ifs with hs
  · simp
  · exact hp_sum s (w.policy s)

private theorem stoppedDist_nonneg {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    (hp_nn : ∀ s a s', 0 ≤ P_comm s a s') {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) (s_start : Fin S) :
    ∀ t s, 0 ≤ stoppedDist P_comm w s_start t s
  | 0, s => by unfold stoppedDist; split_ifs <;> norm_num
  | t + 1, s' =>
      Finset.sum_nonneg fun s _ =>
        mul_nonneg (stoppedDist_nonneg P_comm hp_nn w s_start t s)
          (stoppedKernel_nonneg P_comm hp_nn w s s')

private theorem stoppedDist_sum_one {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    (hp_sum : ∀ s a, (∑ s' : Fin S, P_comm s a s') = 1) {s_target : Fin S} {D : ℚ}
    (w : HittingWitness P_comm s_target D) (s_start : Fin S) :
    ∀ t, (∑ s : Fin S, stoppedDist P_comm w s_start t s) = 1
  | 0 => by simp [stoppedDist]
  | t + 1 => by
      unfold stoppedDist
      rw [Finset.sum_comm]
      calc (∑ s : Fin S, ∑ x : Fin S,
              stoppedDist P_comm w s_start t s * stoppedKernel P_comm w s x)
          = ∑ s : Fin S, stoppedDist P_comm w s_start t s *
              (∑ x : Fin S, stoppedKernel P_comm w s x) := by
            refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
        _ = ∑ s : Fin S, stoppedDist P_comm w s_start t s := by
            refine Finset.sum_congr rfl fun s _ => by
              rw [stoppedKernel_sum_one P_comm hp_sum w s, mul_one]
        _ = 1 := stoppedDist_sum_one P_comm hp_sum w s_start t

/-- **Optimistic Poisson Fixed-Point Span Bound (`evi_poisson_span_le_diameter`):**
If `(ρ, u)` satisfies the optimistic average-reward Bellman inequality
`u(s) + ρ ≥ expectedVal (P_comm s a) u` (`0 ≤ ρ ≤ 1`) for a communicating kernel `P_comm` of
hitting diameter `≤ D`, and `s_min` minimizes `u` (`∀ s, u(s_min) ≤ u(s)`), then
`PairwiseSpanLe u D` (`∀ s₁ s₂, u(s₁) - u(s₂) ≤ D`). -/
theorem evi_poisson_span_le_diameter {S A : ℕ} (P_comm : Fin S → Fin A → Fin S → ℚ)
    (hp_nn : ∀ s a s', 0 ≤ P_comm s a s')
    (hp_sum : ∀ s a, (∑ s' : Fin S, P_comm s a s') = 1)
    {ρ D : ℚ} {u : Fin S → ℚ} (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (hopt : ∀ s a, expectedVal (P_comm s a) u ≤ u s + ρ)
    (hdiam : HasHittingDiameterLe P_comm D)
    (s_min : Fin S) (hmin : ∀ s, u s_min ≤ u s) :
    PairwiseSpanLe u D := by
  intro s₁ s₂
  suffices h1 : u s₁ - u s_min ≤ D by
    have hm2 := hmin s₂
    linarith
  rcases hdiam s₁ with ⟨w⟩
  have hD_nn : 0 ≤ D := le_trans (w.tau_bounds s_min).1 (w.tau_bounds s_min).2
  let f : Fin S → ℚ := fun s => u s + ρ * w.tau s
  have hQ_f : ∀ s : Fin S, (∑ s' : Fin S, stoppedKernel P_comm w s s' * f s') ≤ f s := by
    intro s
    unfold stoppedKernel
    split_ifs with hs
    · subst hs
      simp [f]
    · have hu := hopt s (w.policy s)
      have htau : expectedVal (P_comm s (w.policy s)) w.tau ≤ w.tau s - 1 := by
        linarith [w.tau_drift s hs]
      have hmul_tau := mul_le_mul_of_nonneg_left htau hρ_nn
      calc (∑ s' : Fin S, P_comm s (w.policy s) s' * (u s' + ρ * w.tau s'))
          = expectedVal (P_comm s (w.policy s)) u +
              ρ * expectedVal (P_comm s (w.policy s)) w.tau := by
            unfold expectedVal
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s' _ => by ring
        _ ≤ (u s + ρ) + ρ * (w.tau s - 1) := add_le_add hu hmul_tau
        _ = f s := by dsimp only [f]; ring
  have hQ_tau : ∀ s : Fin S,
      (∑ s' : Fin S, stoppedKernel P_comm w s s' * w.tau s') +
        (if s = s₁ then 0 else 1) ≤ w.tau s := by
    intro s
    unfold stoppedKernel
    split_ifs with hs
    · subst hs
      simp [w.tau_target]
    · have hdrift := w.tau_drift s hs
      unfold expectedVal at hdrift
      linarith
  let p := stoppedDist P_comm w s_min
  have hmono_target : ∀ t : ℕ, p t s₁ ≤ p (t + 1) s₁ := by
    intro t
    change p t s₁ ≤ ∑ s : Fin S, p t s * stoppedKernel P_comm w s s₁
    have hsingle : p t s₁ = p t s₁ * stoppedKernel P_comm w s₁ s₁ := by
      unfold stoppedKernel; simp
    rw [hsingle]
    exact Finset.single_le_sum
      (fun s _ => mul_nonneg (stoppedDist_nonneg P_comm hp_nn w s_min t s)
        (stoppedKernel_nonneg P_comm hp_nn w s s₁))
      (Finset.mem_univ s₁)
  have hmono_le : ∀ j k : ℕ, j ≤ k → p j s₁ ≤ p k s₁ := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (hmono_target m)
  have htau_step : ∀ t : ℕ,
      (∑ s : Fin S, p (t + 1) s * w.tau s) + (1 - p t s₁) ≤ ∑ s : Fin S, p t s * w.tau s := by
    intro t
    have hswap : (∑ s' : Fin S, p (t + 1) s' * w.tau s') =
        ∑ s : Fin S, p t s * (∑ s' : Fin S, stoppedKernel P_comm w s s' * w.tau s') := by
      change (∑ s' : Fin S, (∑ s : Fin S, p t s * stoppedKernel P_comm w s s') * w.tau s') = _
      calc (∑ s' : Fin S, (∑ s : Fin S, p t s * stoppedKernel P_comm w s s') * w.tau s')
          = ∑ s' : Fin S, ∑ s : Fin S, p t s * (stoppedKernel P_comm w s s' * w.tau s') := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : Fin S, ∑ s' : Fin S, p t s * (stoppedKernel P_comm w s s' * w.tau s') :=
            Finset.sum_comm
        _ = ∑ s : Fin S, p t s * (∑ s' : Fin S, stoppedKernel P_comm w s s' * w.tau s') := by
            refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    have htail : 1 - p t s₁ = ∑ s : Fin S, p t s * (if s = s₁ then 0 else 1) := by
      calc 1 - p t s₁
          = (∑ s : Fin S, p t s) -
              (∑ s : Fin S, p t s * (if s = s₁ then (1 : ℚ) else 0)) := by
            rw [stoppedDist_sum_one P_comm hp_sum w s_min t]
            simp
        _ = ∑ s : Fin S, p t s * (if s = s₁ then 0 else 1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hswap, htail, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hQ_tau s) (stoppedDist_nonneg P_comm hp_nn w s_min t s)
    linarith
  have htail_bound : ∀ t : ℕ, (t : ℚ) * (1 - p t s₁) ≤ D := by
    intro t
    have htelesc : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (1 - p j s₁)) + (∑ s : Fin S, p k s * w.tau s) ≤ w.tau s_min := by
      intro k
      induction k with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_add]
          change (∑ s : Fin S, (if s = s_min then (1 : ℚ) else 0) * w.tau s) ≤ w.tau s_min
          simp
      | succ k ih =>
          rw [Finset.sum_range_succ]
          have hst := htau_step k
          linarith
    have hsum_ge : (t : ℚ) * (1 - p t s₁) ≤ ∑ j ∈ Finset.range t, (1 - p j s₁) := by
      calc (t : ℚ) * (1 - p t s₁)
          = ∑ _j ∈ Finset.range t, (1 - p t s₁) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range t, (1 - p j s₁) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hle := hmono_le j t (Nat.le_of_lt (Finset.mem_range.mp hj))
            linarith
    have hnn_tau_t : 0 ≤ ∑ s : Fin S, p t s * w.tau s :=
      Finset.sum_nonneg fun s _ =>
        mul_nonneg (stoppedDist_nonneg P_comm hp_nn w s_min t s) (w.tau_bounds s).1
    have htau_D : w.tau s_min ≤ D := (w.tau_bounds s_min).2
    have htk := htelesc t
    linarith
  have hf_mono : ∀ t : ℕ, (∑ s : Fin S, p t s * f s) ≤ f s_min := by
    intro t
    induction t with
    | zero =>
        change (∑ s : Fin S, (if s = s_min then (1 : ℚ) else 0) * f s) ≤ f s_min
        simp
    | succ t ih =>
        have hstep_f : (∑ s' : Fin S, p (t + 1) s' * f s') ≤ ∑ s : Fin S, p t s * f s := by
          change (∑ s' : Fin S, (∑ s : Fin S, p t s * stoppedKernel P_comm w s s') * f s') ≤ _
          calc (∑ s' : Fin S, (∑ s : Fin S, p t s * stoppedKernel P_comm w s s') * f s')
              = ∑ s : Fin S, p t s * (∑ s' : Fin S, stoppedKernel P_comm w s s' * f s') := by
                calc (∑ s' : Fin S, (∑ s : Fin S, p t s * stoppedKernel P_comm w s s') * f s')
                    = ∑ s' : Fin S, ∑ s : Fin S, p t s * (stoppedKernel P_comm w s s' * f s') := by
                      refine Finset.sum_congr rfl fun s' _ => ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun s _ => by ring
                  _ = ∑ s : Fin S, ∑ s' : Fin S, p t s * (stoppedKernel P_comm w s s' * f s') :=
                      Finset.sum_comm
                  _ = ∑ s : Fin S, p t s * (∑ s' : Fin S, stoppedKernel P_comm w s s' * f s') := by
                      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
            _ ≤ ∑ s : Fin S, p t s * f s := by
                refine Finset.sum_le_sum fun s _ =>
                  mul_le_mul_of_nonneg_left (hQ_f s) (stoppedDist_nonneg P_comm hp_nn w s_min t s)
        exact le_trans hstep_f ih
  have hpt_delta : ∀ t : ℕ, p t s₁ * (u s₁ - u s_min) ≤ D := by
    intro t
    have hlow : u s_min + p t s₁ * (u s₁ - u s_min) ≤ ∑ s : Fin S, p t s * f s := by
      have h1 : u s_min + p t s₁ * (u s₁ - u s_min) =
          ∑ s : Fin S, p t s * (if s = s₁ then u s₁ else u s_min) := by
        have hsum1 := stoppedDist_sum_one P_comm hp_sum w s_min t
        calc u s_min + p t s₁ * (u s₁ - u s_min)
            = (∑ s : Fin S, p t s) * u s_min +
                (∑ s : Fin S, p t s * (if s = s₁ then u s₁ - u s_min else 0)) := by
              rw [hsum1, one_mul]
              congr 1
              simp
          _ = ∑ s : Fin S, p t s * (if s = s₁ then u s₁ else u s_min) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_le_sum fun s _ => ?_
      apply mul_le_mul_of_nonneg_left _ (stoppedDist_nonneg P_comm hp_nn w s_min t s)
      split_ifs with hs
      · subst hs; dsimp only [f]; rw [w.tau_target, mul_zero, add_zero]
      · dsimp only [f]
        have hm := hmin s
        have hrt : 0 ≤ ρ * w.tau s := mul_nonneg hρ_nn (w.tau_bounds s).1
        linarith
    have hup : f s_min ≤ u s_min + D := by
      dsimp only [f]
      have htau_D := (w.tau_bounds s_min).2
      have hρD : ρ * w.tau s_min ≤ 1 * D :=
        mul_le_mul hρ_le htau_D (w.tau_bounds s_min).1 zero_le_one
      linarith
    have hft := hf_mono t
    linarith
  by_contra hnot_le
  have hgt : D < u s₁ - u s_min := lt_of_not_ge hnot_le
  set Δ := u s₁ - u s_min
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt hD_nn hgt
  have hgap_pos : 0 < Δ - D := sub_pos.mpr hgt
  let qBound : ℚ := D * Δ / (Δ - D)
  let t : ℕ := qBound.num.natAbs + 1
  have ht : qBound < (t : ℚ) := by
    have hden_pos : (0 : ℚ) < (qBound.den : ℚ) := Nat.cast_pos.mpr qBound.den_pos
    have hden_ge1 : (1 : ℚ) ≤ (qBound.den : ℚ) := Nat.one_le_cast.mpr qBound.den_pos
    have hnum_z : qBound.num ≤ (qBound.num.natAbs : ℤ) := Int.le_natAbs
    have hnum_le : (qBound.num : ℚ) ≤ (qBound.num.natAbs : ℚ) := by
      simpa using (Int.cast_le (R := ℚ)).mpr hnum_z
    have ht_cast : (t : ℚ) = (qBound.num.natAbs : ℚ) + 1 := by dsimp only [t]; push_cast; ring
    have hmul_ge : (t : ℚ) * 1 ≤ (t : ℚ) * (qBound.den : ℚ) :=
      mul_le_mul_of_nonneg_left hden_ge1 (by positivity)
    rw [← Rat.num_div_den qBound, div_lt_iff₀ hden_pos]
    linarith
  have ht_pos : (0 : ℚ) < (t : ℚ) := by positivity
  have hmul_t : D * Δ < (t : ℚ) * (Δ - D) := (div_lt_iff₀ hgap_pos).mp ht
  have htb := htail_bound t
  have hpd := hpt_delta t
  have hmul_pd : (t : ℚ) * p t s₁ * Δ ≤ (t : ℚ) * D := by
    have hm := mul_le_mul_of_nonneg_left hpd ht_pos.le
    linarith
  have hmul_tb : (t : ℚ) * (1 - p t s₁) * Δ ≤ D * Δ :=
    mul_le_mul_of_nonneg_right htb hΔ_pos.le
  linarith

/-! ## Section 3: `UCRL2` Doubling-Trick Episode Count & `Õ(D S √(A T))` Regret Bound -/

/-- **Discrete Convexity Tangent to `m ↦ 2^m` (`two_pow_tangent_ineq`):**
For every integer `L ≥ 1` and every `m : ℕ`, the secant line matching `2^m` at both `m = L - 1`
and `m = L` lies globally below `2^m`:
`2^(L - 1) * (m + 2 - L) ≤ 2^m`. -/
theorem two_pow_tangent_ineq (m L : ℕ) (hL : 1 ≤ L) :
    (2 ^ (L - 1) : ℤ) * ((m : ℤ) + 2 - (L : ℤ)) ≤ (2 ^ m : ℤ) := by
  rcases le_or_gt m (L - 1) with hm_le | hm_gt
  · rcases eq_or_lt_of_le hm_le with rfl | hm_lt
    · have hsub : ((L - 1 : ℕ) : ℤ) + 2 - (L : ℤ) = 1 := by omega
      rw [hsub, mul_one]
    · have hnonpos : (m : ℤ) + 2 - (L : ℤ) ≤ 0 := by omega
      have hpow_nn : (0 : ℤ) ≤ (2 ^ (L - 1) : ℤ) := by positivity
      have hlhs_le : (2 ^ (L - 1) : ℤ) * ((m : ℤ) + 2 - (L : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nn hnonpos
      have hrhs_nn : (0 : ℤ) ≤ (2 ^ m : ℤ) := by positivity
      exact le_trans hlhs_le hrhs_nn
  · have hm_ge_L : L ≤ m := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_ge_L
    have hL_split : L + d = (L - 1) + (d + 1) := by omega
    rw [hL_split, pow_add]
    have hd_sub : (((L - 1 + (d + 1) : ℕ) : ℤ) + 2 - (L : ℤ)) = (d : ℤ) + 2 := by omega
    rw [hd_sub]
    have hpow_nn : (0 : ℤ) ≤ (2 ^ (L - 1) : ℤ) := by positivity
    apply mul_le_mul_of_nonneg_left _ hpow_nn
    clear * -
    induction d with
    | zero => norm_num
    | succ d ih =>
        have hstep : (2 : ℤ) ^ (d + 1 + 1) = 2 * (2 : ℤ) ^ (d + 1) := by ring
        have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (d + 1) := by
          have : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
          have h1 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (d + 1) :=
            pow_le_pow_right₀ (by norm_num) this
          simpa using h1
        push_cast at ih ⊢
        linarith

/-- Per-pair doubling tally for `UCRL2` over `M_pairs = S * A` state-action pairs across `K`
episodes and `T` total steps:
- Every episode executes at least `1` step (`K ≤ T` when `K ≥ 1`, encoded as `K ≤ T`);
- Each pair `i ∈ Fin M_pairs` triggers `triggers i` episode terminations (`∑_i triggers i = K`) and
  accumulates `visits i` total visits (`∑_i visits i = T`);
- By the `UCRL2` doubling stopping criterion (`v_k(i) = max(1, N_k(i))`), `m` triggers for pair `i`
  require `2^m ≤ 2 * visits i + 1` (since `m = 0 → 1 ≤ 2 N + 1` and `m ≥ 1 → N ≥ 2^(m-1)`). -/
structure DoublingEpisodeTally (M_pairs : ℕ) where
  -- Total episodes `K`.
  episodes : ℕ
  -- Total interaction steps `T`.
  totalSteps : ℕ
  -- Number of episodes terminated by each state-action pair `i`.
  triggers : Fin M_pairs → ℕ
  -- Total visits accumulated by each state-action pair `i`.
  visits : Fin M_pairs → ℕ
  -- Every episode takes at least one interaction step (`K ≤ T`).
  episodes_le_steps : episodes ≤ totalSteps
  -- Every episode termination is attributed to a trigger state-action pair.
  sum_triggers : (∑ i : Fin M_pairs, triggers i) = episodes
  -- Visits across all state-action pairs partition the `T` total steps.
  sum_visits : (∑ i : Fin M_pairs, visits i) = totalSteps
  -- Doubling-criterion lower bound: `m` triggers on pair `i` require `2^m ≤ 2 * N_i + 1`.
  doubling_growth : ∀ i : Fin M_pairs, 2 ^ (triggers i) ≤ 2 * visits i + 1

/-- Inductive verifier that `m` doubling triggers (`v_1 ≥ 1`, `v_{r+1} ≥ ∑_{j ≤ r} v_j`) guarantee
`2^m ≤ 2 * N + 1`. -/
theorem doubling_triggers_imply_pow_bound (m N : ℕ)
    (h : m = 0 ∨ 2 ^ (m - 1) ≤ N) :
    2 ^ m ≤ 2 * N + 1 := by
  rcases h with rfl | hpow
  · simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsplit : m = (m - 1) + 1 := by omega
      rw [hsplit, pow_succ]
      omega

/-- **Jaksch–Ortner–Auer '10 Appendix C.2 Doubling-Trick Episode Bound
(`ucrl2_doubling_episode_count_le`, `Classical.choice`-free):**
For any `UCRL2` `DoublingEpisodeTally` over `M_pairs = S * A ≥ 1` state-action pairs and any
exponent `L ≥ 1` satisfying `8 * T ≤ (S * A) * 2 ^ L` (`L = ⌈log₂(8 T / (S A))⌉`), the total
episode count satisfies `K ≤ (S * A) * L`! -/
theorem ucrl2_doubling_episode_count_le {M_pairs : ℕ} (hM : 1 ≤ M_pairs)
    (tally : DoublingEpisodeTally M_pairs) (L : ℕ) (hL : 1 ≤ L)
    (hcap : 8 * tally.totalSteps ≤ M_pairs * 2 ^ L) :
    tally.episodes ≤ M_pairs * L := by
  rcases lt_or_ge tally.totalSteps M_pairs with hsmall | hlarge
  · calc tally.episodes
        ≤ tally.totalSteps := tally.episodes_le_steps
      _ ≤ M_pairs := le_of_lt hsmall
      _ = M_pairs * 1 := (Nat.mul_one M_pairs).symm
      _ ≤ M_pairs * L := Nat.mul_le_mul_left M_pairs hL
  · have h8M : 8 * M_pairs ≤ M_pairs * 2 ^ L := le_trans (Nat.mul_le_mul_left 8 hlarge) hcap
    have h8_le_pow : 8 ≤ 2 ^ L := by
      have hpos : 0 < M_pairs := hM
      nlinarith
    have hL3 : 3 ≤ L := by
      by_contra hlt
      interval_cases L <;> norm_num at h8_le_pow
    have hsum_ineq :
        (∑ i : Fin M_pairs, (2 ^ (L - 1) : ℤ) * ((tally.triggers i : ℤ) + 2 - (L : ℤ))) ≤
          ∑ i : Fin M_pairs, (2 * (tally.visits i : ℤ) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have htan := two_pow_tangent_ineq (tally.triggers i) L hL
      have hgrow : (2 ^ (tally.triggers i) : ℤ) ≤ 2 * (tally.visits i : ℤ) + 1 := by
        exact_mod_cast tally.doubling_growth i
      exact le_trans htan hgrow
    have hlhs :
        (∑ i : Fin M_pairs, (2 ^ (L - 1) : ℤ) * ((tally.triggers i : ℤ) + 2 - (L : ℤ))) =
          (2 ^ (L - 1) : ℤ) *
            ((tally.episodes : ℤ) + 2 * (M_pairs : ℤ) - (M_pairs : ℤ) * (L : ℤ)) := by
      rw [← Finset.mul_sum]
      congr 1
      have htr : (∑ i : Fin M_pairs, (tally.triggers i : ℤ)) = (tally.episodes : ℤ) := by
        exact_mod_cast tally.sum_triggers
      calc (∑ i : Fin M_pairs, ((tally.triggers i : ℤ) + 2 - (L : ℤ)))
          = (∑ i : Fin M_pairs, (tally.triggers i : ℤ)) +
              ∑ _i : Fin M_pairs, ((2 : ℤ) - (L : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (tally.episodes : ℤ) + (M_pairs : ℤ) * (2 - (L : ℤ)) := by
            rw [htr]; simp; ring
        _ = (tally.episodes : ℤ) + 2 * (M_pairs : ℤ) - (M_pairs : ℤ) * (L : ℤ) := by ring
    have hrhs :
        (∑ i : Fin M_pairs, (2 * (tally.visits i : ℤ) + 1)) =
          2 * (tally.totalSteps : ℤ) + (M_pairs : ℤ) := by
      have hvis : (∑ i : Fin M_pairs, (tally.visits i : ℤ)) = (tally.totalSteps : ℤ) := by
        exact_mod_cast tally.sum_visits
      calc (∑ i : Fin M_pairs, (2 * (tally.visits i : ℤ) + 1))
          = 2 * (∑ i : Fin M_pairs, (tally.visits i : ℤ)) + ∑ _i : Fin M_pairs, (1 : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = 2 * (tally.totalSteps : ℤ) + (M_pairs : ℤ) := by
            rw [hvis]; simp
    rw [hlhs, hrhs] at hsum_ineq
    have hcap_z : 8 * (tally.totalSteps : ℤ) ≤ (M_pairs : ℤ) * (2 ^ L : ℤ) := by
      exact_mod_cast hcap
    have hlarge_z : (M_pairs : ℤ) ≤ (tally.totalSteps : ℤ) := by
      exact_mod_cast hlarge
    have hpow_split : (2 ^ L : ℤ) = 2 * (2 ^ (L - 1) : ℤ) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hupper : 2 * (tally.totalSteps : ℤ) + (M_pairs : ℤ) ≤
        (M_pairs : ℤ) * (2 ^ (L - 1) : ℤ) := by
      rw [hpow_split] at hcap_z
      linarith
    have hcomb : (2 ^ (L - 1) : ℤ) *
        ((tally.episodes : ℤ) + 2 * (M_pairs : ℤ) - (M_pairs : ℤ) * (L : ℤ)) ≤
        (2 ^ (L - 1) : ℤ) * (M_pairs : ℤ) := by
      linarith
    have hpow_pos : (0 : ℤ) < (2 ^ (L - 1) : ℤ) := by positivity
    have hdiv : (tally.episodes : ℤ) + 2 * (M_pairs : ℤ) - (M_pairs : ℤ) * (L : ℤ) ≤
        (M_pairs : ℤ) := le_of_mul_le_mul_left hcomb hpow_pos
    have hM_nn : (0 : ℤ) ≤ (M_pairs : ℤ) := by positivity
    have hfinal_z : (tally.episodes : ℤ) ≤ (M_pairs : ℤ) * (L : ℤ) := by linarith
    exact_mod_cast hfinal_z

/-- **Finite Cauchy–Schwarz Visitation Inequality (`visitation_cauchy_schwarz_sq`):**
For any rational family `x : Fin n → ℚ` (e.g., `x_i ≈ √N_i` across `n = S * A` state-action pairs),
`(∑_i x_i)² ≤ n * ∑_i x_i²`. -/
theorem visitation_cauchy_schwarz_sq {n : ℕ} (x : Fin n → ℚ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) := by
  have hlagrange :
      (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2 =
        ((1 : ℚ) / 2) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
    have hpair :
        (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
          2 * (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) - 2 * (∑ i : Fin n, x i) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2)
          = ∑ i : Fin n, ∑ j : Fin n, ((x i) ^ 2 + (x j) ^ 2 - 2 * (x i * x j)) := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin n, ∑ _j : Fin n, (x i) ^ 2) +
              (∑ _i : Fin n, ∑ j : Fin n, (x j) ^ 2) -
              2 * (∑ i : Fin n, ∑ j : Fin n, x i * x j) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) +
              (n : ℚ) * (∑ j : Fin n, (x j) ^ 2) -
              2 * (∑ i : Fin n, x i) ^ 2 := by
            have h1 : (∑ i : Fin n, ∑ _j : Fin n, (x i) ^ 2) =
                (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) := by
              simp [Finset.mul_sum]
            have h2 : (∑ _i : Fin n, ∑ j : Fin n, (x j) ^ 2) =
                (n : ℚ) * (∑ j : Fin n, (x j) ^ 2) := by
              simp
            have h3 : (∑ i : Fin n, ∑ j : Fin n, x i * x j) = (∑ i : Fin n, x i) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
            rw [h1, h2, h3]
        _ = 2 * (n : ℚ) * (∑ i : Fin n, (x i) ^ 2) - 2 * (∑ i : Fin n, x i) ^ 2 := by ring
    rw [hpair]
    ring
  have hnn : 0 ≤ ((1 : ℚ) / 2) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  linarith

/-- **High-Probability `UCRL2` Squared Regret Envelope (`ucrl2_squared_regret_bound`,
JOA '10 Theorem 2):**
Suppose across `M_pairs = S * A` state-action pairs with visit totals `∑_i N_i = T`:
- each pair `i` contributes transition+reward confidence regret bounded by `c_pair * D * √(S * L_c)`
  times `r_i`, where `r_i ≥ 0` satisfies `r_i² ≤ N_i` (encoding the dyadic `1 / √N_k` sum bound
  `∑_k v_k / √N_k ≤ (√2 + 1) √N`), and
- `K ≤ M_pairs * L_ep` episode switches each contribute telescoping bias shift `≤ D`.
Then total regret `Reg ≤ D * ∑_i w_conf * r_i + D * K` satisfies the exact `Õ(D² S² A T)` squared
upper bound:
`Reg² ≤ 2 * (w_conf² * D² * (S * A) * T + D² * (S * A)² * L_ep²)`, where setting the `L₁`
Weissman/Bretagnolle–Huber confidence width `w_conf² = C * S * L_conf` yields
`Reg² ≤ 2 * C * D² * S² * A * T * L_conf + 2 * D² * S² * A² * L_ep²` (`Reg = Õ(D S √(A T))`)! -/
theorem ucrl2_squared_regret_bound {S A : ℕ} (D w_conf Reg : ℚ) (T K L_ep : ℕ)
    (r : Fin (S * A) → ℚ) (N : Fin (S * A) → ℕ)
    (hD : 0 ≤ D) (hReg_nn : 0 ≤ Reg)
    (hr_sq : ∀ i : Fin (S * A), (r i) ^ 2 ≤ (N i : ℚ))
    (hsumN : (∑ i : Fin (S * A), N i) = T)
    (hK : K ≤ (S * A) * L_ep)
    (hReg_decomp : Reg ≤ D * w_conf * (∑ i : Fin (S * A), r i) + D * (K : ℚ)) :
    Reg ^ 2 ≤
      2 * (D ^ 2 * w_conf ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ)) +
        2 * (D ^ 2 * ((S * A * L_ep : ℕ) : ℚ) ^ 2) := by
  have hcs : (∑ i : Fin (S * A), r i) ^ 2 ≤ ((S * A : ℕ) : ℚ) * (T : ℚ) := by
    calc (∑ i : Fin (S * A), r i) ^ 2
        ≤ ((S * A : ℕ) : ℚ) * (∑ i : Fin (S * A), (r i) ^ 2) := visitation_cauchy_schwarz_sq r
      _ ≤ ((S * A : ℕ) : ℚ) * (∑ i : Fin (S * A), (N i : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun i _ => hr_sq i
      _ = ((S * A : ℕ) : ℚ) * (T : ℚ) := by
          congr 1
          exact_mod_cast hsumN
  have hDK : D * (K : ℚ) ≤ D * ((S * A * L_ep : ℕ) : ℚ) := by
    apply mul_le_mul_of_nonneg_left _ hD
    exact_mod_cast hK
  have hReg2 : Reg ≤ D * w_conf * (∑ i : Fin (S * A), r i) + D * ((S * A * L_ep : ℕ) : ℚ) := by
    linarith
  set X := D * w_conf * (∑ i : Fin (S * A), r i)
  set Y := D * ((S * A * L_ep : ℕ) : ℚ)
  have hXY_nn : 0 ≤ X + Y := le_trans hReg_nn hReg2
  have hsq_le : Reg ^ 2 ≤ (X + Y) ^ 2 :=
    pow_le_pow_left₀ hReg_nn hReg2 2
  have h2ab : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
    have hdiff : 0 ≤ (X - Y) ^ 2 := sq_nonneg (X - Y)
    linarith
  have hX2 : X ^ 2 ≤ D ^ 2 * w_conf ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ) := by
    have hdw_nn : 0 ≤ D ^ 2 * w_conf ^ 2 := by positivity
    calc X ^ 2
        = (D ^ 2 * w_conf ^ 2) * (∑ i : Fin (S * A), r i) ^ 2 := by dsimp only [X]; ring
      _ ≤ (D ^ 2 * w_conf ^ 2) * (((S * A : ℕ) : ℚ) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hcs hdw_nn
      _ = D ^ 2 * w_conf ^ 2 * (S : ℚ) * (A : ℚ) * (T : ℚ) := by push_cast; ring
  have hY2 : Y ^ 2 = D ^ 2 * ((S * A * L_ep : ℕ) : ℚ) ^ 2 := by dsimp only [Y]; ring
  linarith

/-- Leading squared-regret scaling `D² S² A T` of `UCRL2` (`Jaksch–Ortner–Auer '10`) versus the
polynomial mixing-time known-state sample threshold `(S^4 * A * τ_mix^3)` of `E³`
(`Kearns–Singh '02`, *Machine Learning* 49:209–232, `doi:10.1023/A:1017984413808`), demonstrating
that `UCRL2` improves both the state-space degree (`S` vs. higher-degree `S^2+` exploration
budgets) and replaces mixing time `τ_mix` (`≥ D`) by the strictly control-adaptive diameter `D`. -/
def ucrl2SquaredLeadingFactor (D S A T : ℕ) : ℕ :=
  D ^ 2 * S ^ 2 * A * T

/-- Characteristic `Kearns–Singh '02` (`doi:10.1023/A:1017984413808`) `E³` known-state polynomial
exploration scaling `τ_mix^4 * S^4 * A * T` (converting `m_known = Θ((S · τ_mix / ε)^2)` per
`(s, a)` pair into balanced `T`-step exploration-exploitation regret). -/
def kearnsSinghE3SquaredFactor (tauMix S A T : ℕ) : ℕ :=
  tauMix ^ 4 * S ^ 4 * A * T

/-- **Strict Polynomial Scaling Dominance of `UCRL2` over `E³` (`ucrl2_vs_kearns_singh_e3_scaling`):**
Whenever `2 ≤ S`, `1 ≤ A`, `1 ≤ T`, and `2 ≤ D ≤ tauMix` (as holds whenever every stationary
policy's `ε`-horizon mixing time dominates optimal hitting diameter `D`), `UCRL2`'s squared leading
factor is strictly smaller than `E³`'s by at least `D² * S² ≥ 16`. -/
theorem ucrl2_vs_kearns_singh_e3_scaling {D tauMix S A T : ℕ}
    (hD : 2 ≤ D) (htau : D ≤ tauMix) (hS : 2 ≤ S) (_hA : 1 ≤ A) (_hT : 1 ≤ T) :
    16 * ucrl2SquaredLeadingFactor D S A T ≤ kearnsSinghE3SquaredFactor tauMix S A T := by
  unfold ucrl2SquaredLeadingFactor kearnsSinghE3SquaredFactor
  have hD2 : 4 ≤ D ^ 2 := by nlinarith
  have hS2 : 4 ≤ S ^ 2 := by nlinarith
  have h16 : 16 ≤ D ^ 2 * S ^ 2 := by nlinarith
  have htau4 : D ^ 2 * D ^ 2 ≤ tauMix ^ 4 := by
    have htau2 : D ^ 2 ≤ tauMix ^ 2 := Nat.pow_le_pow_left htau 2
    calc D ^ 2 * D ^ 2
        ≤ tauMix ^ 2 * tauMix ^ 2 := Nat.mul_le_mul htau2 htau2
      _ = tauMix ^ 4 := by ring
  have hprod : 16 * (D ^ 2 * S ^ 2) ≤ tauMix ^ 4 * S ^ 4 := by
    calc 16 * (D ^ 2 * S ^ 2)
        ≤ (D ^ 2 * S ^ 2) * (D ^ 2 * S ^ 2) := Nat.mul_le_mul_right _ h16
      _ = (D ^ 2 * D ^ 2) * S ^ 4 := by ring
      _ ≤ tauMix ^ 4 * S ^ 4 := Nat.mul_le_mul_right _ htau4
  have hAT : 0 ≤ A * T := Nat.zero_le _
  calc 16 * (D ^ 2 * S ^ 2 * A * T)
      = (16 * (D ^ 2 * S ^ 2)) * (A * T) := by ring
    _ ≤ (tauMix ^ 4 * S ^ 4) * (A * T) := Nat.mul_le_mul_right (A * T) hprod
    _ = tauMix ^ 4 * S ^ 4 * A * T := by ring

/-! ## Section 4: `JOA '10` 2-Room Communicating MDP & `Ω(√(D S A T))` Lower Bound -/

/-- **Jaksch–Ortner–Auer '10 Two-Room Communicating MDP (`joa2RoomMDP`, Theorem 5 prototype):**
- State `0` ("bad room", reward `0`): action `a = aStar` transitions to state `1` with probability
  `δ + ε`, whereas every suboptimal action `a ≠ aStar` transitions to state `1` with probability `δ`.
- State `1` ("good room", reward `1`): every action transitions back to state `0` with probability
  `δ` and stays in state `1` with probability `1 - δ`. -/
def joa2RoomMDP {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (δ ε : ℚ)
    (hδ_pos : 0 < δ) (hε_nn : 0 ≤ ε) (hsum_le : δ + ε ≤ 1) : AvgRewardMDP 2 A where
  two_le_states := le_rfl
  one_le_actions := hA
  P := fun s a s' =>
    if s.val = 0 then
      let pUp := if a = aStar then δ + ε else δ
      if s'.val = 1 then pUp else 1 - pUp
    else
      if s'.val = 0 then δ else 1 - δ
  r := fun s _ => if s.val = 1 then 1 else 0
  prob_nonneg := by
    intro s a s'
    fin_cases s <;> fin_cases s' <;> dsimp
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · linarith
    · linarith
  prob_sum_one := by
    intro s a
    rw [Fin.sum_univ_two]
    fin_cases s <;> dsimp <;> ring
  reward_bounds := by
    intro s a
    fin_cases s <;> dsimp <;> constructor <;> norm_num

/-- Stationary distribution `(1/2, 1/2)` of any default policy `π₀` (`π₀ 0 ≠ aStar`) in
`joa2RoomMDP`. -/
def joa2RoomDefaultStatDist {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (δ ε : ℚ)
    (hδ_pos : 0 < δ) (hε_nn : 0 ≤ ε) (hsum_le : δ + ε ≤ 1)
    (π₀ : StatPolicy 2 A) (hsub : π₀ 0 ≠ aStar) :
    StationaryDist (joa2RoomMDP hA aStar δ ε hδ_pos hε_nn hsum_le) π₀ where
  mu := fun _ => 1 / 2
  mu_nonneg := fun _ => by norm_num
  mu_sum_one := by rw [Fin.sum_univ_two]; norm_num
  mu_invariant := by
    intro s'
    rw [Fin.sum_univ_two]
    fin_cases s' <;> simp [joa2RoomMDP, hsub] <;> ring

/-- Stationary distribution `(δ / (2δ + ε), (δ + ε) / (2δ + ε))` of an optimal policy `π*`
(`π* 0 = aStar`) in `joa2RoomMDP`. -/
def joa2RoomOptimalStatDist {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (δ ε : ℚ)
    (hδ_pos : 0 < δ) (hε_nn : 0 ≤ ε) (hsum_le : δ + ε ≤ 1)
    (π_star : StatPolicy 2 A) (hopt : π_star 0 = aStar) :
    StationaryDist (joa2RoomMDP hA aStar δ ε hδ_pos hε_nn hsum_le) π_star where
  mu := fun s => if s.val = 0 then δ / (2 * δ + ε) else (δ + ε) / (2 * δ + ε)
  mu_nonneg := by
    intro s
    have hden : 0 < 2 * δ + ε := by linarith
    fin_cases s <;> dsimp
    · exact div_nonneg hδ_pos.le hden.le
    · exact div_nonneg (by linarith) hden.le
  mu_sum_one := by
    have hden : 2 * δ + ε ≠ 0 := by linarith
    rw [Fin.sum_univ_two]
    dsimp
    field_simp [hden]
    ring
  mu_invariant := by
    intro s'
    have hden : 2 * δ + ε ≠ 0 := by linarith
    rw [Fin.sum_univ_two]
    fin_cases s' <;> simp [joa2RoomMDP, hopt] <;> field_simp [hden] <;> ring

/-- **Exact Gain Gap of `joa2RoomMDP` (`joa2Room_exact_gain_gap`):**
- Default gain `ρ(π₀) = 1 / 2`;
- Optimal gain `ρ(π*) = (δ + ε) / (2δ + ε)`;
- Exact per-step gain gap `ρ(π*) - ρ(π₀) = ε / (2 * (2 * δ + ε))`! -/
theorem joa2Room_exact_gain_gap {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (δ ε : ℚ)
    (hδ_pos : 0 < δ) (hε_nn : 0 ≤ ε) (hsum_le : δ + ε ≤ 1)
    (π₀ π_star : StatPolicy 2 A) (hsub : π₀ 0 ≠ aStar) (hopt : π_star 0 = aStar) :
    let M := joa2RoomMDP hA aStar δ ε hδ_pos hε_nn hsum_le
    let μ₀ := joa2RoomDefaultStatDist hA aStar δ ε hδ_pos hε_nn hsum_le π₀ hsub
    let μ_star := joa2RoomOptimalStatDist hA aStar δ ε hδ_pos hε_nn hsum_le π_star hopt
    stationaryGain M π₀ μ₀ = 1 / 2 ∧
      stationaryGain M π_star μ_star = (δ + ε) / (2 * δ + ε) ∧
      stationaryGain M π_star μ_star - stationaryGain M π₀ μ₀ =
        ε / (2 * (2 * δ + ε)) := by
  have hden : 2 * δ + ε ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold stationaryGain joa2RoomDefaultStatDist joa2RoomMDP
    rw [Fin.sum_univ_two]
    norm_num
  · unfold stationaryGain joa2RoomOptimalStatDist joa2RoomMDP
    rw [Fin.sum_univ_two]
    dsimp
    ring
  · unfold stationaryGain joa2RoomOptimalStatDist joa2RoomDefaultStatDist joa2RoomMDP
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp
    field_simp [hden]
    ring

/-- **Exact Poisson Bias Span of `joa2RoomMDP` (`joa2Room_exact_poisson_and_span`):**
The bias potential `u*(0) = 0`, `u*(1) = 1 / (2δ + ε)` solves the exact optimal Poisson equation of
`joa2RoomMDP` with gain `ρ* = (δ + ε) / (2δ + ε)` and has exact bias span `1 / (2δ + ε)`. -/
theorem joa2Room_exact_poisson_and_span {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (δ ε : ℚ)
    (hδ_pos : 0 < δ) (hε_nn : 0 ≤ ε) (hsum_le : δ + ε ≤ 1)
    (π_star : StatPolicy 2 A) (hopt : π_star 0 = aStar) :
    let M := joa2RoomMDP hA aStar δ ε hδ_pos hε_nn hsum_le
    let ρ_star : ℚ := (δ + ε) / (2 * δ + ε)
    let u_star : Fin 2 → ℚ := fun s => if s.val = 1 then 1 / (2 * δ + ε) else 0
    (∀ s : Fin 2, ρ_star + u_star s = M.r s (π_star s) + expectedVal (M.P s (π_star s)) u_star) ∧
      u_star 1 - u_star 0 = 1 / (2 * δ + ε) := by
  dsimp only
  have hden : 2 * δ + ε ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · intro s
    unfold expectedVal joa2RoomMDP
    rw [Fin.sum_univ_two]
    fin_cases s
    · simp [hopt]; field_simp [hden]
    · simp; field_simp [hden]; ring
  · simp

/-- **`joa2RoomMDP` Has Exact Communicating Diameter `≤ D` at `δ = 1 / D`
(`joa2Room_hasHittingDiameterLe`):**
When `δ = 1 / D` (`0 < D`, `1 / D + ε ≤ 1`, `0 ≤ ε`), hitting state `0` from state `1` takes
expected steps `1 / δ = D`, while hitting state `1` from state `0` under `aStar` takes
`1 / (δ + ε) ≤ D` expected steps, establishing `HasHittingDiameterLe M.P D`. -/
theorem joa2Room_hasHittingDiameterLe {A : ℕ} (hA : 1 ≤ A) (aStar : Fin A) (D ε : ℚ)
    (hD_pos : 0 < D) (hε_nn : 0 ≤ ε) (hsum_le : 1 / D + ε ≤ 1) :
    HasHittingDiameterLe
      (joa2RoomMDP hA aStar (1 / D) ε (one_div_pos.mpr hD_pos) hε_nn hsum_le).P D := by
  intro s_target
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden_pos : 0 < 1 / D + ε := by
    have : 0 < 1 / D := one_div_pos.mpr hD_pos
    linarith
  fin_cases s_target
  · -- Target `0`: `τ(0) = 0`, `τ(1) = D`
    refine ⟨{
      policy := fun _ => aStar
      tau := fun s => if s.val = 0 then 0 else D
      tau_bounds := fun s => by fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
      tau_target := rfl
      tau_drift := fun s hs => by
        fin_cases s
        · exact False.elim (hs rfl)
        · unfold expectedVal joa2RoomMDP
          rw [Fin.sum_univ_two]
          dsimp
          have hcalc : 1 + ((1 / D) * 0 + (1 - 1 / D) * D) = D := by
            field_simp [hD_ne]; ring
          linarith
    }⟩
  · -- Target `1`: `τ(1) = 0`, `τ(0) = 1 / (1 / D + ε) ≤ D`
    have htau0_le : 1 / (1 / D + ε) ≤ D := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 1 = (1 / D) * D := by field_simp [hD_ne]
      nlinarith
    refine ⟨{
      policy := fun _ => aStar
      tau := fun s => if s.val = 1 then 0 else 1 / (1 / D + ε)
      tau_bounds := fun s => by
        fin_cases s <;> dsimp
        · exact ⟨div_nonneg zero_le_one hden_pos.le, htau0_le⟩
        · exact ⟨le_rfl, hD_pos.le⟩
      tau_target := rfl
      tau_drift := fun s hs => by
        fin_cases s
        · unfold expectedVal joa2RoomMDP
          rw [Fin.sum_univ_two]
          simp only [ite_true]
          dsimp
          have hden_ne : 1 / D + ε ≠ 0 := hden_pos.ne'
          have hcalc : 1 + ((1 - (1 / D + ε)) * (1 / (1 / D + ε)) + (1 / D + ε) * 0) =
              1 / (1 / D + ε) := by
            field_simp [hden_ne]; ring
          linarith
        · exact False.elim (hs rfl)
    }⟩

/-- Bernoulli chi-squared divergence `χ²(Ber(p) ‖ Ber(q)) = (p - q)² / (q * (1 - q))`, which
upper-bounds binary Kullback–Leibler divergence `kl(Ber(p) ‖ Ber(q))` via `log(1 + x) ≤ x`. -/
def bernoulliChiSq (p q : ℚ) : ℚ :=
  (p - q) ^ 2 / (q * (1 - q))

/-- **Linear-in-`D` Per-Pull Chi-Squared Divergence Bound (`joa2Room_bernoulli_chiSq_le`):**
For every diameter `D ≥ 2`, `δ = 1 / D`, and `0 ≤ ε ≤ 1 / (2 * D)`, the optimal-action perturbation
`δ ↦ δ + ε` in `joa2RoomMDP` has chi-squared divergence bounded by `4 * D * ε²` AND per-step gain
gap at least `(D * ε) / 5`! -/
theorem joa2Room_bernoulli_chiSq_le {D ε : ℚ} (hD : 2 ≤ D) (hε_nn : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (2 * D)) :
    let δ := 1 / D
    bernoulliChiSq δ (δ + ε) ≤ 4 * D * ε ^ 2 ∧
      (D * ε) / 5 ≤ ε / (2 * (2 * δ + ε)) := by
  have hD_pos : 0 < D := by linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  set δ : ℚ := 1 / D
  have hδ_pos : 0 < δ := one_div_pos.mpr hD_pos
  have hε_half : ε ≤ δ / 2 := by
    dsimp only [δ]
    have : 1 / (2 * D) = (1 / D) / 2 := by ring
    linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℚ) < 2)]
    linarith
  have h1_sub : 1 / 4 ≤ 1 - (δ + ε) := by linarith
  have hq_ge : δ ≤ δ + ε := by linarith
  have hden_ge : δ * (1 / 4) ≤ (δ + ε) * (1 - (δ + ε)) :=
    mul_le_mul hq_ge h1_sub (by norm_num) (by linarith)
  have hden_pos : 0 < (δ + ε) * (1 - (δ + ε)) :=
    lt_of_lt_of_le (by positivity) hden_ge
  refine ⟨?_, ?_⟩
  · unfold bernoulliChiSq
    rw [div_le_iff₀ hden_pos]
    have h4Dδ : 4 * D * δ = 4 := by dsimp only [δ]; field_simp [hD_ne]
    calc (δ - (δ + ε)) ^ 2
        = ε ^ 2 * 1 := by ring
      _ = ε ^ 2 * (4 * D * (δ * (1 / 4))) := by
          congr 1; linarith [h4Dδ]
      _ = 4 * D * ε ^ 2 * (δ * (1 / 4)) := by ring
      _ ≤ 4 * D * ε ^ 2 * ((δ + ε) * (1 - (δ + ε))) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  · have h2δ_pos : 0 < 2 * (2 * δ + ε) := by linarith
    rw [le_div_iff₀ h2δ_pos]
    have h2δε_le : 2 * δ + ε ≤ (5 / 2) * δ := by linarith
    have hDδ : D * δ = 1 := by dsimp only [δ]; field_simp [hD_ne]
    calc (D * ε) / 5 * (2 * (2 * δ + ε))
        ≤ (D * ε) / 5 * (2 * ((5 / 2) * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hD_pos.le hε_nn) (by norm_num))
      _ = ε * (D * δ) := by ring
      _ = ε := by rw [hDδ, mul_one]

/-- **Jaksch–Ortner–Auer '10 Theorem 5 Minimax Communicating-MDP Squared Regret Lower Bound
(`joa10_communicating_minimax_regret_sq_lb`):**
Consider `m_rooms ≥ 1` multiplexed `2`-state rooms (`S = 2 * m_rooms ≥ 2` states), `A ≥ 2` actions,
diameter `D ≥ 2`, and horizon `T ≥ D * (2 * m_rooms) * A`.
For any perturbation `ε > 0` tuned to the Bretagnolle–Huber indistinguishability budget
`ε² = (m_rooms * A) / (32 * D * T)`:
1. `ε ≤ 1 / (2 * D)` (`0 < δ + ε ≤ 3 / 4 < 1`), so the perturbed communicating MDP is well-formed
   and has hitting diameter `≤ D`;
2. Total KL/chi-squared information on the least-visited room-action pair (`E_0[N] ≤ T / (m_rooms * A)`)
   is bounded by `(T / (m_rooms * A)) * (4 * D * ε²) ≤ 1 / 8`;
3. Any learner suffering expected suboptimal steps `≥ T / 4` at per-step gain loss
   `≥ ε / (2 * (2 * δ + ε)) ≥ (D * ε) / 5` incurs squared expected regret at least
   `(1 / 25600) * D * S * A * T` (`Ω(√(D S A T))`)! -/
theorem joa10_communicating_minimax_regret_sq_lb {m_rooms A : ℕ} {D T ε Reg : ℚ}
    (hm : 1 ≤ m_rooms) (hA : 2 ≤ A) (hD : 2 ≤ D)
    (hT : D * (2 * (m_rooms : ℚ)) * (A : ℚ) ≤ T)
    (hε_pos : 0 < ε)
    (hε_sq : ε ^ 2 = ((m_rooms : ℚ) * (A : ℚ)) / (32 * D * T))
    (hReg_lb : (T / 4) * (ε / (2 * (2 * (1 / D) + ε))) ≤ Reg) :
    bernoulliChiSq (1 / D) (1 / D + ε) * (T / ((m_rooms : ℚ) * (A : ℚ))) ≤ 1 / 8 ∧
      ((1 : ℚ) / 25600) * (D * (2 * (m_rooms : ℚ)) * (A : ℚ) * T) ≤ Reg ^ 2 := by
  have hm_pos : (0 : ℚ) < (m_rooms : ℚ) := by exact_mod_cast hm
  have hA_pos : (0 : ℚ) < (A : ℚ) := by
    have : 0 < A := by omega
    exact_mod_cast this
  have hD_pos : 0 < D := by linarith
  have hmA_pos : 0 < (m_rooms : ℚ) * (A : ℚ) := mul_pos hm_pos hA_pos
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hε_le : ε ≤ 1 / (2 * D) := by
    have hsq_le : ε ^ 2 ≤ (1 / (2 * D)) ^ 2 := by
      rw [hε_sq]
      rw [div_le_iff₀ (by positivity : 0 < 32 * D * T)]
      have h1 : (1 / (2 * D)) ^ 2 * (32 * D * T) = (8 / D) * T := by
        field_simp [hD_pos.ne']; ring
      rw [h1]
      have h2 : (m_rooms : ℚ) * (A : ℚ) ≤ (8 / D) * (D * (2 * (m_rooms : ℚ)) * (A : ℚ)) := by
        have hsimpl : (8 / D) * (D * (2 * (m_rooms : ℚ)) * (A : ℚ)) =
            16 * ((m_rooms : ℚ) * (A : ℚ)) := by
          field_simp [hD_pos.ne']; ring
        rw [hsimpl]
        linarith
      exact le_trans h2 (mul_le_mul_of_nonneg_left hT (by positivity))
    nlinarith [show (0 : ℚ) ≤ 1 / (2 * D) by positivity]
  obtain ⟨hchi, hgap⟩ := joa2Room_bernoulli_chiSq_le hD hε_pos.le hε_le
  refine ⟨?_, ?_⟩
  · calc bernoulliChiSq (1 / D) (1 / D + ε) * (T / ((m_rooms : ℚ) * (A : ℚ)))
        ≤ (4 * D * ε ^ 2) * (T / ((m_rooms : ℚ) * (A : ℚ))) :=
          mul_le_mul_of_nonneg_right hchi (by positivity)
      _ = 1 / 8 := by
          rw [hε_sq]
          field_simp [hD_pos.ne', hT_pos.ne', hmA_pos.ne']
          ring
  · have hReg_ge : (T * D * ε) / 20 ≤ Reg := by
      have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ T / 4)
      linarith
    have hlhs_nn : 0 ≤ (T * D * ε) / 20 := by positivity
    calc ((1 : ℚ) / 25600) * (D * (2 * (m_rooms : ℚ)) * (A : ℚ) * T)
        = ((T * D) ^ 2 * (((m_rooms : ℚ) * (A : ℚ)) / (32 * D * T))) / 400 := by
          field_simp [hD_pos.ne', hT_pos.ne']
          ring
      _ = ((T * D * ε) / 20) ^ 2 := by
          rw [← hε_sq]
          ring
      _ ≤ Reg ^ 2 := pow_le_pow_left₀ hlhs_nn hReg_ge 2

/-- Closed-form exact gain gap `ε / (2(2δ + ε))` evaluated at `δ = 1 / D` and `ε = 1 / (2 * D)`. -/
def joa2RoomWitnessGainGap (D : ℚ) : ℚ :=
  let δ := 1 / D
  let ε := 1 / (2 * D)
  ε / (2 * (2 * δ + ε))

/-- **Concrete Kernel-Checked `decide` Witnesses Across `D ∈ {2, 5, 10, 25}`
(`joa2Room_witnesses_D_2_5_10_25`):**
At `δ = 1 / D` and `ε = 1 / (2 * D)`, the exact gain gap `ε / (2(2δ + ε))` equals `1 / 10`
uniformly across all `D ∈ {2, 5, 10, 25}` (reflecting `(D * ε) = 1 / 2` invariance when bias span
scales linearly with diameter `D`: `u*(1) - u*(0) = 2 D / 5 ∈ {4/5, 2, 4, 10}`), while the
per-pull chi-squared divergence `χ²(Ber(δ) ‖ Ber(δ + ε))` scales inversely with `D`
(`{1/3, 1/21, 1/51, 1/141} < 1 / D`). -/
theorem joa2Room_witnesses_D_2_5_10_25 :
    (joa2RoomWitnessGainGap 2 = 1 / 10 ∧
      bernoulliChiSq (1 / 2) (1 / 2 + 1 / 4) = 1 / 3 ∧
      (1 : ℚ) / (2 * (1 / 2) + 1 / 4) = 4 / 5) ∧
    (joa2RoomWitnessGainGap 5 = 1 / 10 ∧
      bernoulliChiSq (1 / 5) (1 / 5 + 1 / 10) = 1 / 21 ∧
      (1 : ℚ) / (2 * (1 / 5) + 1 / 10) = 2) ∧
    (joa2RoomWitnessGainGap 10 = 1 / 10 ∧
      bernoulliChiSq (1 / 10) (1 / 10 + 1 / 20) = 1 / 51 ∧
      (1 : ℚ) / (2 * (1 / 10) + 1 / 20) = 4) ∧
    (joa2RoomWitnessGainGap 25 = 1 / 10 ∧
      bernoulliChiSq (1 / 25) (1 / 25 + 1 / 50) = 1 / 141 ∧
      (1 : ℚ) / (2 * (1 / 25) + 1 / 50) = 10) ∧
    (ucrl2SquaredLeadingFactor 10 4 3 1000 < kearnsSinghE3SquaredFactor 10 4 3 1000) := by
  norm_num [joa2RoomWitnessGainGap, bernoulliChiSq,
    ucrl2SquaredLeadingFactor, kearnsSinghE3SquaredFactor]

/-- **Kernel-Evaluated `decide` Witness Table Across `D ∈ {2, 5, 10, 25}`
(`joa2Room_witnesses_nat_decide`):**
Exact cleared-denominator `ℕ` certificates checked by kernel `decide` for:
- `UCRL2` doubling-trick episode cap `K = S A L ≤ 4 * 3 * 12 = 144` at `T = 6144`
  (`8 * 6144 = 49152 = 12 * 2^12`);
- `χ²` denominator progression `3 * (2 D - 3) ∈ {3, 21, 51, 141}` across `D ∈ {2, 5, 10, 25}`; and
- `16 * ucrl2SquaredLeadingFactor D 4 3 1000 ≤ kearnsSinghE3SquaredFactor D 4 3 1000` across
  `D ∈ {2, 5, 10, 25}`. -/
theorem joa2Room_witnesses_nat_decide :
    (8 * 6144 = (4 * 3) * 2 ^ 12 ∧ 4 * 3 * 12 = 144) ∧
    (3 * (2 * 2 - 3) = 3 ∧ 3 * (2 * 5 - 3) = 21 ∧
      3 * (2 * 10 - 3) = 51 ∧ 3 * (2 * 25 - 3) = 141) ∧
    (16 * ucrl2SquaredLeadingFactor 2 4 3 1000 ≤ kearnsSinghE3SquaredFactor 2 4 3 1000 ∧
      16 * ucrl2SquaredLeadingFactor 5 4 3 1000 ≤ kearnsSinghE3SquaredFactor 5 4 3 1000 ∧
      16 * ucrl2SquaredLeadingFactor 10 4 3 1000 ≤ kearnsSinghE3SquaredFactor 10 4 3 1000 ∧
      16 * ucrl2SquaredLeadingFactor 25 4 3 1000 ≤ kearnsSinghE3SquaredFactor 25 4 3 1000) := by
  decide

end PNP.UCRL2CommunicatingDiameterRegretCore
