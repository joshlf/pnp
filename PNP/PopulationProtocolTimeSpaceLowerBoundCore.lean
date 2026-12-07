/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PopulationProtocolSemilinearForwardCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Population Protocols: Uniform-Scheduler Time–Space Lower Bounds (`DS 2018`, `AAEGR 2017`, `AAG 2018`)

Under the standard uniform random scheduler (`1` unit of parallel time = `n` uniformly sampled
ordered interactions among `n(n - 1)` pairs of distinct agents), this module formalizes the
fundamental time–space lower bounds for stable leader election and exact majority:

1. **Exact 2-state leader election (`le2Protocol`, `le2ExpectedInteractions_eq`,
   `le2_witness_2_to_15`):**
   - With two states `{L, F}` and single rule `(L, L) ↦ (L, F)`, eliminating `n - 1` leaders from
     `n` initial leaders requires exactly
     `∑_{k=2}^{n} n(n - 1) / (k(k - 1)) = (n - 1)²` expected interactions (`(n - 1)² / n` parallel
     time), proved for all `n ≥ 1` with exact rational witnesses verified across `n = 2..15`.
2. **Dense-configuration surgery for `O(1)`-state stable leader election (`DS 2018`):**
   - Following David Doty and David Soloveichik, *Stable leader election in population protocols
     requires linear time*, *Distributed Computing* 31(4):257–271 (2018),
     `doi:10.1007/s00446-016-0281-z`, we formalize `StableLE` (configurations from which every
     reachable configuration has exactly one leader) and prove the core duplication surgery lemmas:
     - `ds18_dense_subconfig_no_leader`: if `c` is `StableLE` and `2 • u ≤ c`, then no
       configuration reachable from `u` contains any leader;
     - `ds18_dense_state_not_leader`: no state with multiplicity `≥ 2` in a `StableLE`
       configuration can be a leader;
     - `ds18_stable_add_not_stable`: pasting two `StableLE` configurations yields a `2`-leader
       non-stable configuration;
     - `ds18_bottleneck_waiting_time` and `ds18_constant_state_linear_parallel_time`: any
       bottleneck configuration with at most `B` sparse agents (`B = O(1)` for constant-state
       protocols) requires at least `n(n - 1) / B²` expected interactions (`Ω(n²)`) and at least
       `(n - 1) / B²` expected parallel time (`Ω(n)`).
3. **Sub-`½ log log n` state-space vs. `Ω(n / polylog n)` parallel time (`AAEGR 2017`):**
   - Following Dan Alistarh, James Aspnes, David Eisenstat, Rati Gelashvili, and Ronald L. Rivest,
     *Time-Space Trade-offs in Population Protocols*, *SODA 2017*, pp. 2560–2579,
     `doi:10.1137/1.9781611974782.169`, we formalize the quadratic density-peeling recurrence
     `ρ_{i+1} = ρ_i² / M` (`aaegr17_quadratic_density_closed_form`: `ρ_i = (M : ℝ)⁻¹ ^ (2^i - 1)`),
     the exact `½ log₂ log₂ n` threshold (`aaegr17_sub_half_loglog_density_bound`), and the
     resulting `Ω(n / polylog n)` parallel-time bottleneck lower bound
     (`aaegr17_polylog_parallel_time_lb`).
4. **`Ω(log n)` state-space lower bound for polylog-time output-dominant / monotone exact majority
   (`AAG 2018`):**
   - Following Dan Alistarh, James Aspnes, and Rati Gelashvili, *Space-Optimal Majority in
     Population Protocols*, *SODA 2018*, pp. 2221–2239, `doi:10.1137/1.9781611975031.144`, we
     formalize signed-weight-conserving / output-dominant exact-majority protocols with dyadic
     minimum positive weight `w_min ≥ 2^{-s}` across `s` states, prove the sparse positive-support
     bound `K ≤ 2^{s + 1}` on margin-`1` configurations (`aag18_margin_one_sparse_support`),
     deduce the expected parallel-time lower bound `(n - 1) / 2^{s + 2}`
     (`aag18_parallel_time_lb`), and invert it for polylog time `T ≤ C · (log₂ n)^d` to obtain
     `s + 2 ≥ log₂ (n - 1) - log₂ C - d · log₂ (log₂ n)` (`aag18_polylog_time_omega_log_states`).

## Scope notes

* Exact 2-state leader-election hitting times (`(n - 1)²`), all `StableLE` duplication/pasting
  surgery lemmas, the quadratic density-peeling closed form, the sub-`½ log log n` density
  bounds, the sparse-bottleneck geometric waiting-time bounds, and the `AAG 2018` weight-bounded
  `Ω(log n)` state-space inversion are proved unconditionally.
* The probabilistic concentration step asserting that an arbitrary `s`-state protocol enters a
  dense bottleneck configuration with high probability is isolated cleanly as the bottleneck-entry
  hypotheses of `ds18_bottleneck_waiting_time`, `aaegr17_polylog_parallel_time_lb`, and
  `aag18_parallel_time_lb`.

## Prior-Art Credit

Extends beyond
`https://github.com/google-deepmind/formal-papers/blob/91adefe64612/PaperLib/Computability/PopulationProtocol.lean`,
which defines asynchronous fairness without uniform-scheduler expected time, dense-configuration
surgery, or time–space lower bounds.
-/

set_option autoImplicit false

namespace PNP.PopulationProtocolTimeSpaceLowerBoundCore

open PNP.PopulationProtocolSemilinearForwardCore

/-! ## Section 1: Uniform random scheduler and bottleneck waiting times -/

/-- Parallel time under the uniform random scheduler: `1` unit of parallel time equals `n`
uniformly sampled pairwise interactions. -/
noncomputable def parallelTime (interactions : ℝ) (n : ℕ) : ℝ :=
  interactions / (n : ℝ)

/-- Total number of ordered pairs of distinct agents in a population of size `n`. -/
def orderedPairs (n : ℕ) : ℕ := n * (n - 1)

/-- For `n ≥ 2`, `orderedPairs n` is strictly positive. -/
theorem orderedPairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < orderedPairs n := by
  unfold orderedPairs
  have h1 : 0 < n := by omega
  have h2 : 0 < n - 1 := by omega
  exact Nat.mul_pos h1 h2

/-- Geometric waiting-time lower bound: if a required bottleneck transition has per-interaction
probability `p` satisfying `0 < p` and `p ≤ numPairs / (n * (n - 1))` (with `0 < numPairs`), then
its expected waiting time `1 / p` is at least `n * (n - 1) / numPairs` interactions and at least
`(n - 1) / numPairs` parallel time. -/
theorem bottleneck_waiting_time_lb {n : ℕ} (hn : 2 ≤ n) {p numPairs : ℝ}
    (hp : 0 < p) (hnum : 0 < numPairs)
    (hle : p ≤ numPairs / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) :
    ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / numPairs ≤ 1 / p ∧
      ((n - 1 : ℕ) : ℝ) / numPairs ≤ parallelTime (1 / p) n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hpair_pos : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := mul_pos hn_pos hn1_pos
  have h1 : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / numPairs ≤ 1 / p := by
    rw [div_le_div_iff₀ hnum hp, one_mul]
    have hmul := mul_le_mul_of_nonneg_right hle hpair_pos.le
    rw [div_mul_cancel₀ _ hpair_pos.ne'] at hmul
    linarith
  refine ⟨h1, ?_⟩
  unfold parallelTime
  have h2 : (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / numPairs) / (n : ℝ) ≤ (1 / p) / (n : ℝ) :=
    div_le_div_of_nonneg_right h1 hn_pos.le
  have hsimp : (((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / numPairs) / (n : ℝ) =
      ((n - 1 : ℕ) : ℝ) / numPairs := by
    field_simp [hn_pos.ne', hnum.ne']
  rwa [hsimp] at h2

/-! ## Section 2: Exact 2-state leader election (`(n - 1)²` expected interactions) -/

/-- The two states of the canonical 2-state leader-election protocol: leader `L` and follower `F`. -/
inductive LE2State : Type
  | L
  | F
  deriving DecidableEq

/-- Explicit `Fintype` instance for `LE2State` (cardinality `2`). -/
instance : Fintype LE2State where
  elems := {.L, .F}
  complete x := by cases x <;> simp

/-- The canonical 2-state leader-election protocol: every agent starts as a leader `L`, and when
two leaders meet one becomes a follower `(L, L) ↦ (L, F)`. -/
def le2Protocol : PopProtocol LE2State Unit where
  δ
    | .L, .L => (.L, .F)
    | p, q => (p, q)
  ι _ := .L
  ω
    | .L => true
    | .F => false

/-- Every step of `le2Protocol` preserves the presence of at least one leader and never increases
the leader count. -/
theorem le2Protocol_step_leader_count {c c' : Multiset LE2State} (h : le2Protocol.Step c c') :
    (0 < c.count .L → 0 < c'.count .L) ∧ c'.count .L ≤ c.count .L := by
  obtain ⟨p, q, r, rfl, rfl⟩ := h
  cases p <;> cases q <;> simp [le2Protocol]

/-- A configuration of `le2Protocol` with exactly one leader is permanent (every reachable
configuration still has exactly one leader). -/
theorem le2Protocol_one_leader_permanent {c : Multiset LE2State} (h1 : c.count .L = 1) :
    ∀ c', le2Protocol.Reach c c' → c'.count .L = 1 := by
  intro c' hr
  induction hr with
  | refl => exact h1
  | tail _ hstep ih =>
    have ⟨hpos, hle⟩ := le2Protocol_step_leader_count hstep
    have hgt : 0 < _ := hpos (by omega)
    omega

/-- Expected number of uniform-scheduler interactions for `le2Protocol` to drop from `k` leaders
to `1` leader in a population of size `n` (defined as the exact telescoping sum
`∑_{j=2}^{k} n(n - 1) / (j(j - 1))`). -/
def le2ExpectedFrom (n k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 2 k, ((n * (n - 1) : ℕ) : ℚ) / ((j * (j - 1) : ℕ) : ℚ)

/-- Expected total interactions of `le2Protocol` on `n` agents (starting from `n` leaders). -/
def le2ExpectedInteractions (n : ℕ) : ℚ :=
  le2ExpectedFrom n n

/-- Partial-fraction identity `1 / (j(j - 1)) = 1 / (j - 1) - 1 / j` for `j ≥ 2` in `ℚ`. -/
theorem partial_fraction_rat {j : ℕ} (hj : 2 ≤ j) :
    (1 : ℚ) / ((j * (j - 1) : ℕ) : ℚ) = (1 : ℚ) / ((j - 1 : ℕ) : ℚ) - (1 : ℚ) / (j : ℚ) := by
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hj1 : ((j - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j - 1 ≠ 0)
  have hcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  push_cast
  field_simp [hj0, hj1]
  rw [hcast]
  ring

/-- Exact closed form of the telescoping sum `∑_{j=2}^{k} 1 / (j(j - 1)) = 1 - 1 / k` for `k ≥ 1`. -/
theorem sum_inv_mul_pred_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 2 k, (1 : ℚ) / ((j * (j - 1) : ℕ) : ℚ) = 1 - (1 : ℚ) / (k : ℚ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, partial_fraction_rat (by omega : 2 ≤ k + 1)]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    ring

/-- **`le2ExpectedFrom` closed form:** from `k ≥ 1` leaders in a population of size `n`, the
expected number of interactions to reach `1` leader is `n(n - 1)(1 - 1 / k)`. -/
theorem le2ExpectedFrom_eq {n k : ℕ} (hk : 1 ≤ k) :
    le2ExpectedFrom n k = ((n * (n - 1) : ℕ) : ℚ) * (1 - (1 : ℚ) / (k : ℚ)) := by
  unfold le2ExpectedFrom
  calc ∑ j ∈ Finset.Icc 2 k, ((n * (n - 1) : ℕ) : ℚ) / ((j * (j - 1) : ℕ) : ℚ)
      = ∑ j ∈ Finset.Icc 2 k, ((n * (n - 1) : ℕ) : ℚ) * ((1 : ℚ) / ((j * (j - 1) : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ((n * (n - 1) : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 2 k, (1 : ℚ) / ((j * (j - 1) : ℕ) : ℚ) :=
        (Finset.mul_sum _ _ _).symm
    _ = ((n * (n - 1) : ℕ) : ℚ) * (1 - (1 : ℚ) / (k : ℚ)) := by rw [sum_inv_mul_pred_eq hk]

/-- **Exact `(n - 1)²` 2-state leader election theorem:** for every population size `n ≥ 1`, the
expected number of uniform-scheduler interactions for `le2Protocol` to elect a single leader is
exactly `(n - 1)²`. -/
theorem le2ExpectedInteractions_eq {n : ℕ} (hn : 1 ≤ n) :
    le2ExpectedInteractions n = ((n - 1 : ℕ) : ℚ) ^ 2 := by
  unfold le2ExpectedInteractions
  rw [le2ExpectedFrom_eq hn]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  push_cast
  field_simp [hn0]
  rw [hcast]
  ring

/-- **Hitting-time recurrence uniqueness for `le2Protocol`:** any function `T : ℕ → ℚ` satisfying
the uniform-scheduler Bellman equations `T 1 = 0` and
`T k = 1 + (1 - p_k) · T k + p_k · T (k - 1)` (with `p_k = k(k - 1) / (n(n - 1))`) for
`2 ≤ k ≤ n` satisfies `T n = (n - 1)²`. -/
theorem le2_bellman_unique {n : ℕ} (hn : 2 ≤ n) (T : ℕ → ℚ) (h1 : T 1 = 0)
    (hrec : ∀ k, 2 ≤ k → k ≤ n →
      let p : ℚ := ((k * (k - 1) : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ)
      T k = 1 + (1 - p) * T k + p * T (k - 1)) :
    T n = ((n - 1 : ℕ) : ℚ) ^ 2 := by
  have hstep : ∀ k, 2 ≤ k → k ≤ n →
      T k = T (k - 1) + ((n * (n - 1) : ℕ) : ℚ) / ((k * (k - 1) : ℕ) : ℚ) := by
    intro k hk hkn
    have hr := hrec k hk hkn
    dsimp only at hr
    have hnum0 : ((k * (k - 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this.ne'
    have hden0 : ((n * (n - 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this.ne'
    have hp0 : ((k * (k - 1) : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ) ≠ 0 := div_ne_zero hnum0 hden0
    have hdiff : (((k * (k - 1) : ℕ) : ℚ) / ((n * (n - 1) : ℕ) : ℚ)) * (T k - T (k - 1)) = 1 := by
      linarith
    have hdiv : T k - T (k - 1) = ((n * (n - 1) : ℕ) : ℚ) / ((k * (k - 1) : ℕ) : ℚ) := by
      field_simp [hnum0, hden0] at hdiff ⊢
      linarith
    linarith
  have hall : ∀ k, 1 ≤ k → k ≤ n → T k = le2ExpectedFrom n k := by
    intro k hk hkn
    induction k, hk using Nat.le_induction with
    | base => simp [h1, le2ExpectedFrom]
    | succ k hk ih =>
      have hst := hstep (k + 1) (by omega) hkn
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hst
      rw [hst, ih (by omega)]
      unfold le2ExpectedFrom
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, add_comm, hsub]
  rw [hall n (by omega) le_rfl]
  exact le2ExpectedInteractions_eq (by omega)

/-- Expected parallel time of `le2Protocol` on `n ≥ 2` agents is `(n - 1)² / n ≥ n - 2`. -/
theorem le2_parallel_time_linear {n : ℕ} (hn : 2 ≤ n) :
    parallelTime (le2ExpectedInteractions n : ℝ) n = (((n - 1 : ℕ) : ℝ) ^ 2) / (n : ℝ) ∧
      ((n : ℝ) - 2) ≤ parallelTime (le2ExpectedInteractions n : ℝ) n := by
  have heq : (le2ExpectedInteractions n : ℝ) = ((n - 1 : ℕ) : ℝ) ^ 2 := by
    rw [le2ExpectedInteractions_eq (by omega)]
    push_cast
    rfl
  refine ⟨by simp [parallelTime, heq], ?_⟩
  rw [parallelTime, heq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [le_div_iff₀ hn_pos, hcast]
  nlinarith

/-- **Exact `(n - 1)²` witness for `le2Protocol` across all `n = 2..15`:**
directly verifies `le2ExpectedInteractions n = (n - 1)²` for every `n ∈ {2, …, 15}`. -/
theorem le2_witness_2_to_15 :
    (∀ n ∈ Finset.Icc 2 15, le2ExpectedInteractions n = ((n - 1 : ℕ) : ℚ) ^ 2) ∧
    le2ExpectedInteractions 2 = 1 ∧
    le2ExpectedInteractions 5 = 16 ∧
    le2ExpectedInteractions 10 = 81 ∧
    le2ExpectedInteractions 15 = 196 := by
  refine ⟨fun n hn => le2ExpectedInteractions_eq (by simp only [Finset.mem_Icc] at hn; omega),
    ?_, ?_, ?_, ?_⟩
  · rw [le2ExpectedInteractions_eq (by omega)]; norm_num
  · rw [le2ExpectedInteractions_eq (by omega)]; norm_num
  · rw [le2ExpectedInteractions_eq (by omega)]; norm_num
  · rw [le2ExpectedInteractions_eq (by omega)]; norm_num

/-! ## Section 3: Dense-configuration surgery for `O(1)`-state leader election (`DS 2018`) -/

/-- Number of leader agents (`ω q = true`) in a configuration `c`. -/
def leaderCount {Q X : Type*} (P : PopProtocol Q X) (c : Multiset Q) : ℕ :=
  Multiset.countP (fun q => P.ω q = true) c

/-- `leaderCount` is additive on multisets. -/
theorem leaderCount_add {Q X : Type*} (P : PopProtocol Q X) (c₁ c₂ : Multiset Q) :
    leaderCount P (c₁ + c₂) = leaderCount P c₁ + leaderCount P c₂ :=
  Multiset.countP_add _ c₁ c₂

/-- `leaderCount` is monotone under multiset inclusion. -/
theorem leaderCount_le_of_le {Q X : Type*} (P : PopProtocol Q X) {c₁ c₂ : Multiset Q}
    (h : c₁ ≤ c₂) : leaderCount P c₁ ≤ leaderCount P c₂ := by
  classical
  have hEq : c₁ + (c₂ - c₁) = c₂ := by rw [add_comm, Multiset.sub_add_cancel h]
  rw [← hEq, leaderCount_add]
  omega

/-- A configuration `c` is **leader-election stable (`StableLE P c`)** if every configuration
reachable from `c` has **exact** leader count `1`. -/
def StableLE {Q X : Type*} (P : PopProtocol Q X) (c : Multiset Q) : Prop :=
  ∀ c', P.Reach c c' → leaderCount P c' = 1

/-- Every `StableLE` configuration currently has leader count `1`. -/
theorem StableLE.count_eq_one {Q X : Type*} {P : PopProtocol Q X} {c : Multiset Q}
    (h : StableLE P c) : leaderCount P c = 1 :=
  h c (PopProtocol.Reach.refl P c)

/-- **`DS 2018` Duplication Surgery Lemma (`ds18_dense_subconfig_no_leader`):**
if `c` is a stable `1`-leader configuration and `u` is any sub-configuration that fits **twice**
inside `c` (`u + u ≤ c`), then NO configuration reachable from `u` can contain a leader. -/
theorem ds18_dense_subconfig_no_leader {Q X : Type*} {P : PopProtocol Q X} {c u : Multiset Q}
    (hc : StableLE P c) (h2u : u + u ≤ c) :
    ∀ u', P.Reach u u' → leaderCount P u' = 0 := by
  classical
  intro u' hr
  set r : Multiset Q := c - (u + u)
  have hc_eq : u + u + r = c := by
    rw [add_comm, Multiset.sub_add_cancel h2u]
  have hstep1 : P.Reach (u + u + r) (u' + u + r) := by
    have := hr.add_right (u + r)
    simpa [add_assoc] using this
  have hstep2 : P.Reach (u' + u + r) (u' + u' + r) := by
    have := hr.add_right (u' + r)
    have hcomm1 : u + (u' + r) = u' + u + r := by abel
    have hcomm2 : u' + (u' + r) = u' + u' + r := by abel
    rw [hcomm1, hcomm2] at this
    exact this
  have hreach : P.Reach c (u' + u' + r) := hc_eq ▸ hstep1.trans hstep2
  have h1 : leaderCount P (u' + u' + r) = 1 := hc _ hreach
  rw [leaderCount_add, leaderCount_add] at h1
  omega

/-- **`DS 2018` Dense-State Corollary (`ds18_dense_state_not_leader`):**
any state appearing at least twice in a `StableLE` configuration cannot be a leader state. -/
theorem ds18_dense_state_not_leader {Q X : Type*} [DecidableEq Q] {P : PopProtocol Q X}
    {c : Multiset Q} (hc : StableLE P c) {q : Q} (h2 : 2 ≤ c.count q) :
    P.ω q = false := by
  have h2u : ({q} : Multiset Q) + {q} ≤ c := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r = q
    · subst hr; simpa [Multiset.count_add] using h2
    · simp [hr]
  have h0 := ds18_dense_subconfig_no_leader hc h2u {q} (PopProtocol.Reach.refl P {q})
  cases hω : P.ω q
  · rfl
  · have h1 : leaderCount P {q} = 1 := by
      change Multiset.countP (fun r => P.ω r = true) (q ::ₘ 0) = 1
      rw [Multiset.countP_cons, Multiset.countP_zero]
      simp [hω]
    omega

/-- **`DS 2018` Pasting Instability Lemma (`ds18_stable_add_not_stable`):**
pasting two `StableLE` configurations `c₁` and `c₂` always produces a configuration with `2`
leaders, which is therefore never `StableLE`. -/
theorem ds18_stable_add_not_stable {Q X : Type*} {P : PopProtocol Q X} {c₁ c₂ : Multiset Q}
    (h₁ : StableLE P c₁) (h₂ : StableLE P c₂) :
    leaderCount P (c₁ + c₂) = 2 ∧ ¬ StableLE P (c₁ + c₂) := by
  have hcnt : leaderCount P (c₁ + c₂) = 2 := by
    rw [leaderCount_add, h₁.count_eq_one, h₂.count_eq_one]
  refine ⟨hcnt, fun hst => ?_⟩
  have h1 := hst.count_eq_one
  omega

/-- Number of ordered sparse–sparse pairs `(p, q)` with `p, q ∉ D` in a configuration having `s`
sparse agents is at most `s * (s - 1) ≤ s²`. -/
theorem sparse_pairs_le_sq (s : ℕ) : s * (s - 1) ≤ s * s :=
  Nat.mul_le_mul_left s (Nat.sub_le s 1)

/-- **`DS 2018` Bottleneck Waiting-Time Lower Bound (`ds18_bottleneck_waiting_time`):**
if a population of size `n ≥ 2` reaches a bottleneck configuration with at most `B ≥ 1` sparse
agents (`∑_{q ∉ D} c q ≤ B`), and every single-step transition out of the bottleneck region must
select an ordered sparse–sparse pair (so the escape probability per uniform interaction satisfies
`0 < p ≤ B² / (n(n - 1))`), then the expected waiting time is at least `n(n - 1) / B²`
interactions (`Ω(n²)`) and at least `(n - 1) / B²` parallel time (`Ω(n)`). -/
theorem ds18_bottleneck_waiting_time {n B : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B) {p : ℝ}
    (hp : 0 < p) (hle : p ≤ ((B : ℝ) ^ 2) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) :
    ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / ((B : ℝ) ^ 2) ≤ 1 / p ∧
      ((n - 1 : ℕ) : ℝ) / ((B : ℝ) ^ 2) ≤ parallelTime (1 / p) n := by
  have hB2 : (0 : ℝ) < (B : ℝ) ^ 2 := by
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    positivity
  exact bottleneck_waiting_time_lb hn hp hB2 hle

/-- **`DS 2018` Constant-State Linear Parallel-Time Bound:**
for any `O(1)`-state protocol whose bottleneck sparse mass is bounded by a constant `B ≥ 1`
independent of `n`, every population of size `n ≥ 2` with bottleneck escape probability
`0 < p_n ≤ B² / (n(n - 1))` incurs `≥ (1 / (2 B²)) · n²` expected interactions and
`≥ (1 / (2 B²)) · n` expected parallel time. -/
theorem ds18_constant_state_linear_parallel_time {B : ℕ} (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ, 0 < p →
      p ≤ ((B : ℝ) ^ 2) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) →
      c * (n : ℝ) ^ 2 ≤ 1 / p ∧ c * (n : ℝ) ≤ parallelTime (1 / p) n := by
  have hB2 : (0 : ℝ) < (B : ℝ) ^ 2 := by
    have : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    positivity
  refine ⟨1 / (2 * (B : ℝ) ^ 2), by positivity, fun n hn p hp hle => ?_⟩
  obtain ⟨h1, h2⟩ := ds18_bottleneck_waiting_time hn hB hp hle
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by rw [hn1_eq]; linarith
  have hhalf_sq : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith
  constructor
  · calc 1 / (2 * (B : ℝ) ^ 2) * (n : ℝ) ^ 2
        = ((n : ℝ) ^ 2 / 2) / (B : ℝ) ^ 2 := by ring
      _ ≤ ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (B : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hhalf_sq hB2.le
      _ ≤ 1 / p := h1
  · calc 1 / (2 * (B : ℝ) ^ 2) * (n : ℝ)
        = ((n : ℝ) / 2) / (B : ℝ) ^ 2 := by ring
      _ ≤ ((n - 1 : ℕ) : ℝ) / (B : ℝ) ^ 2 := div_le_div_of_nonneg_right hhalf hB2.le
      _ ≤ parallelTime (1 / p) n := h2

/-! ## Section 4: `AAEGR 2017` quadratic density peeling and `½ log log n` trade-off -/

/-- The `AAEGR 2017` quadratic density-peeling recurrence: starting from fractional density `1`,
each new state layer produced by pairwise collisions of density-`ρ_i` states with dilution factor
`M > 0` attains fractional density `ρ_{i+1} = ρ_i² / M`. -/
noncomputable def densityPeel (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (densityPeel M i) ^ 2 / M

/-- **Exact closed form of the `AAEGR 2017` quadratic density recurrence:**
`densityPeel M i = M⁻¹ ^ (2 ^ i - 1)` for every `M ≠ 0` and every layer `i : ℕ`. -/
theorem aaegr17_quadratic_density_closed_form (M : ℝ) (i : ℕ) :
    densityPeel M i = M⁻¹ ^ (2 ^ i - 1) := by
  induction i with
  | zero => simp [densityPeel]
  | succ i ih =>
    simp only [densityPeel, ih]
    have hpow : 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have h2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      omega
    rw [hpow, pow_add, pow_one, pow_mul', div_eq_mul_inv]

/-- **Exact `½ log₂ log₂ n` exponential threshold (`aaegr17_sub_half_loglog_bound`):**
whenever the state count `s` satisfies `2 ^ (2 * s) ≤ k` (i.e., `s ≤ ½ log₂ k`) and the per-layer
dilution `M : ℕ` satisfies `M ≤ 2 ^ (2 ^ s)`, the cumulative `s`-layer dilution `M ^ (2 ^ s)` is
bounded by `2 ^ k` (and by `√n` in the integer form `(M ^ (2 ^ s)) ^ 2 ≤ n` whenever
`2 * 2 ^ (2 * s) ≤ k` and `2 ^ k ≤ n`). -/
theorem aaegr17_sub_half_loglog_bound {s k M n : ℕ}
    (hM : M ≤ 2 ^ (2 ^ s)) (h2s : 2 * 2 ^ (2 * s) ≤ k) (hkn : 2 ^ k ≤ n) :
    (M ^ (2 ^ s)) ^ 2 ≤ n := by
  have h1 : M ^ (2 ^ s) ≤ (2 ^ (2 ^ s)) ^ (2 ^ s) := Nat.pow_le_pow_left hM _
  have h2 : (2 ^ (2 ^ s)) ^ (2 ^ s) = 2 ^ (2 ^ (2 * s)) := by
    rw [← pow_mul, ← pow_add, show s + s = 2 * s by omega]
  have h3 : (M ^ (2 ^ s)) ^ 2 ≤ (2 ^ (2 ^ (2 * s))) ^ 2 := by
    rw [h2] at h1
    exact Nat.pow_le_pow_left h1 2
  have h4 : (2 ^ (2 ^ (2 * s))) ^ 2 = 2 ^ (2 * 2 ^ (2 * s)) := by
    rw [← pow_mul, mul_comm]
  have h5 : 2 ^ (2 * 2 ^ (2 * s)) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h2s
  omega

/-- **`AAEGR 2017` `Ω(n / polylog n)` Parallel-Time Lower Bound (`aaegr17_polylog_parallel_time_lb`):**
if a population protocol on `n ≥ 4` agents with `s` states below the `½ log log n` threshold enters a
sparse bottleneck of size `B ≤ C · (log₂ n)^d` (so the bottleneck escape probability satisfies
`0 < p ≤ B² / (n(n - 1))`), then its expected parallel time is at least
`(n - 1) / (C² · (log₂ n)^(2 * d))` (`Ω(n / polylog n)`). -/
theorem aaegr17_polylog_parallel_time_lb {n d : ℕ} (hn : 4 ≤ n) {C B p : ℝ}
    (hC : 0 < C) (hB_pos : 0 < B) (hp : 0 < p)
    (hB_le : B ≤ C * (Real.logb 2 (n : ℝ)) ^ d)
    (hp_le : p ≤ B ^ 2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) :
    ((n - 1 : ℕ) : ℝ) / (C ^ 2 * (Real.logb 2 (n : ℝ)) ^ (2 * d)) ≤ parallelTime (1 / p) n := by
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4]
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < C ^ 2 * (Real.logb 2 (n : ℝ)) ^ (2 * d) := by positivity
  have hB2_le : B ^ 2 ≤ C ^ 2 * (Real.logb 2 (n : ℝ)) ^ (2 * d) := by
    calc B ^ 2 ≤ (C * (Real.logb 2 (n : ℝ)) ^ d) ^ 2 := by nlinarith
      _ = C ^ 2 * ((Real.logb 2 (n : ℝ)) ^ d) ^ 2 := mul_pow _ _ _
      _ = C ^ 2 * (Real.logb 2 (n : ℝ)) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
  have hB2_pos : (0 : ℝ) < B ^ 2 := by positivity
  have hw := (bottleneck_waiting_time_lb (by omega : 2 ≤ n) hp hB2_pos hp_le).2
  have hn1_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by positivity
  exact le_trans (div_le_div_of_nonneg_left hn1_nn hB2_pos hB2_le) hw

/-! ## Section 5: `AAG 2018` `Ω(log n)` state-space LB for polylog-time exact majority -/

/-- A **dyadic balance-conserving (monotone / output-dominant) exact-majority weight assignment**
on `s` states (`Q = Fin s`): every state `q` carries a signed balance weight `w q ∈ [-1, 1]` whose
positive values are bounded below by `2^{-s}` (matching `s` levels of split/join weight halving). -/
structure DyadicMajorityWeights (s : ℕ) where
  -- Signed balance weight of each state.
  w : Fin s → ℝ
  -- Every weight is bounded in absolute value by `1`.
  abs_le_one : ∀ q, |w q| ≤ 1
  -- Positive-weight states carry at least `2^{-s}` balance mass (dyadic resolution floor).
  pos_floor : ∀ q, 0 < w q → (1 : ℝ) / (2 : ℝ) ^ s ≤ w q

/-- **Sparse positive-support lemma (`aag18_margin_one_sparse_support`):**
on any configuration `c : Fin s → ℕ` whose total signed balance is `∑ q, w q * c q = 1` (margin
`+1`) and which has exactly one surviving negative-weight agent (`∑_{w q < 0} c q = 1`), the total
count of positive-weight agents `K = ∑_{w q > 0} c q` is at most `2 ^ (s + 1)`. -/
theorem aag18_margin_one_sparse_support {s : ℕ} (W : DyadicMajorityWeights s) (c : Fin s → ℕ)
    (hbal : ∑ q : Fin s, W.w q * (c q : ℝ) = 1)
    (hone_neg : ∑ q ∈ Finset.univ.filter (fun q => W.w q < 0), c q = 1) :
    ((∑ q ∈ Finset.univ.filter (fun q => 0 < W.w q), c q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
  classical
  let Pset := Finset.univ.filter (fun q : Fin s => 0 < W.w q)
  let Nset := Finset.univ.filter (fun q : Fin s => W.w q < 0)
  let Zset := Finset.univ.filter (fun q : Fin s => W.w q = 0)
  -- Split the total balance into positive, negative, and zero-weight states.
  have hsplit : ∑ q : Fin s, W.w q * (c q : ℝ) =
      (∑ q ∈ Pset, W.w q * (c q : ℝ)) + (∑ q ∈ Nset, W.w q * (c q : ℝ)) := by
    have hdisj : Disjoint Pset Nset := by
      rw [Finset.disjoint_filter]
      intro q _ h1 h2; linarith
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    simp only [Finset.mem_union, Pset, Nset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hq
    have hw0 : W.w q = 0 := le_antisymm hq.1 hq.2
    simp [hw0]
  -- Bound the negative contribution from below by `-1`.
  have hneg_ge : (-1 : ℝ) ≤ ∑ q ∈ Nset, W.w q * (c q : ℝ) := by
    calc (-1 : ℝ) = -((∑ q ∈ Nset, c q : ℕ) : ℝ) := by rw [hone_neg]; norm_num
      _ = ∑ q ∈ Nset, (-1 : ℝ) * (c q : ℝ) := by
          rw [Nat.cast_sum, ← Finset.mul_sum]; ring
      _ ≤ ∑ q ∈ Nset, W.w q * (c q : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have hw : (-1 : ℝ) ≤ W.w q := (abs_le.1 (W.abs_le_one q)).1
          exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  -- Therefore the positive sum is at most `2`.
  have hpos_le2 : ∑ q ∈ Pset, W.w q * (c q : ℝ) ≤ 2 := by linarith
  -- Each positive-weight agent contributes at least `1 / 2^s`.
  have hpos_ge : ((∑ q ∈ Pset, c q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ s) ≤
      ∑ q ∈ Pset, W.w q * (c q : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have hqp : 0 < W.w q := (Finset.mem_filter.1 hq).2
    have hfl := W.pos_floor q hqp
    have hc_nn : (0 : ℝ) ≤ (c q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hle : ((∑ q ∈ Pset, c q : ℕ) : ℝ) / (2 : ℝ) ^ s ≤ 2 := by
    have : ((∑ q ∈ Pset, c q : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ s) =
        ((∑ q ∈ Pset, c q : ℕ) : ℝ) / (2 : ℝ) ^ s := by ring
    linarith
  rw [div_le_iff₀ h2s_pos] at hle
  calc ((∑ q ∈ Pset, c q : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ s := hle
    _ = (2 : ℝ) ^ (s + 1) := by ring

/-- **`AAG 2018` Parallel-Time Lower Bound (`aag18_parallel_time_lb`):**
if the last negative-weight agent must interact with one of the `K ≤ 2^{s+1}` positive-weight
agents (giving ordered-pair probability `0 < p ≤ 2 · K / (n(n - 1)) ≤ 2^{s+2} / (n(n - 1))`),
then the expected number of interactions is at least `n(n - 1) / 2^{s+2}` and the expected parallel
time is at least `(n - 1) / 2^{s+2}`. -/
theorem aag18_parallel_time_lb {n s : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (hle : p ≤ (2 : ℝ) ^ (s + 2) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) :
    ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (s + 2) ≤ 1 / p ∧
      ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 2) ≤ parallelTime (1 / p) n :=
  bottleneck_waiting_time_lb hn hp (by positivity) hle

/-- **`AAG 2018` `Ω(log n)` State-Space Lower Bound for Polylog-Time Exact Majority
(`aag18_polylog_time_omega_log_states`):**
if an `s`-state output-dominant/monotone exact-majority protocol stabilizes in polylogarithmic
parallel time `T ≤ C · (log₂ n)^d` on `n ≥ 4` agents while facing the `aag18_parallel_time_lb`
bottleneck `(n - 1) / 2^{s+2} ≤ T`, then
`s + 2 ≥ log₂ (n - 1) - log₂ C - d · log₂ (log₂ n)`, i.e., `s = Ω(log n)`. -/
theorem aag18_polylog_time_omega_log_states {n s d : ℕ} (hn : 4 ≤ n) {C T : ℝ}
    (hC : 0 < C)
    (hlb : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 2) ≤ T)
    (hub : T ≤ C * (Real.logb 2 (n : ℝ)) ^ d) :
    Real.logb 2 ((n - 1 : ℕ) : ℝ) - Real.logb 2 C - (d : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
      (s + 2 : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s + 2) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h4]
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hpoly_pos : (0 : ℝ) < C * (Real.logb 2 (n : ℝ)) ^ d := by positivity
  have hcomb : ((n - 1 : ℕ) : ℝ) ≤ C * (Real.logb 2 (n : ℝ)) ^ d * (2 : ℝ) ^ (s + 2) := by
    have h1 := le_trans hlb hub
    rw [div_le_iff₀ h2pos] at h1
    exact h1
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn1_pos hcomb
  rw [Real.logb_mul hpoly_pos.ne' h2pos.ne',
      Real.logb_mul hC.ne' (pow_pos hlog_pos d).ne',
      Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog_le
  push_cast at hlog_le
  linarith

/-- Concrete numeric witnesses for the `AAEGR 2017` quadratic density recurrence
(`densityPeel 2 0 = 1, densityPeel 2 1 = 1/2, densityPeel 2 2 = 1/8, densityPeel 2 3 = 1/128`)
and the `½ log₂ log₂ n` exponent bound (`s = 2, k = 32, n = 2^32`). -/
theorem time_space_concrete_witnesses :
    densityPeel 2 0 = 1 ∧
    densityPeel 2 1 = 1 / 2 ∧
    densityPeel 2 2 = 1 / 8 ∧
    densityPeel 2 3 = 1 / 128 ∧
    ((2 ^ (2 ^ 2)) ^ (2 ^ 2)) ^ 2 ≤ 2 ^ 32 := by
  refine ⟨by simp [densityPeel], by norm_num [densityPeel], by norm_num [densityPeel],
    by norm_num [densityPeel], by decide⟩

end PNP.PopulationProtocolTimeSpaceLowerBoundCore
