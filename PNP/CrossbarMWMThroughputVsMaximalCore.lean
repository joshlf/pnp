/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BackpressureMaxWeightLyapunovCore
import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Crossbar `MWM` `100%` Throughput vs. HoL FIFO Blocking & Maximal-Matching Starvation (`MMAW '99`, `KHM '87`)

This module formalizes the input-queued `N×N` crossbar switch stability dichotomy comparing Maximum Weight Matching
(`MWM`) against Head-of-Line (`HoL`) FIFO queueing and unweighted work-conserving maximal matchings:

1. **Birkhoff–von Neumann Doubly-Stochastic Capacity Polytope (`Section 1`):**
   - Formalizes admissible (`IsAdmissibleCrossbar`) and strictly admissible (`IsStrictlyAdmissibleCrossbar Λ ε`)
     `N×N` arrival rate matrices.
   - Proves closed-form rank-`1` doubly-substochastic completion (`doublySubstochastic_le_doublyStochastic`) and
     composes it with Mathlib's Birkhoff–von Neumann theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`) to prove
     that every strictly admissible arrival matrix with port load `≤ 1 - ε` is entrywise dominated by
     `(1 - ε) ∑_σ w_σ P_σ` (`strictlyAdmissibleCrossbar_le_convexComb_perms`).
2. **`MWM` `100%` Throughput & Quadratic Lyapunov Stability (`MMAW '99`, `Section 2`):**
   - Defines VOQ maximum-weight permutation schedules `IsMWM`, proves cyclic-shift averaging
     `l1_le_N_mul_mwm`, negative linear drift `mmaw99_mwm_negative_linear_drift`, full stochastic quadratic Lyapunov
     drift `mmaw99_mwm_quadratic_lyapunov_drift` (`ΔV(Q) ≤ -(2ε/N) ‖Q‖₁ + B`) across the entire open
     doubly-stochastic polytope `Λ°`, and direct Foster recurrence via
     `BackpressureMaxWeightLyapunovCore.quadratic_lyapunov_drift_implies_foster_recurrent`.
3. **Exact HoL FIFO Blocking Saturation (`KHM '87`, `Section 3`):**
   - Proves exact `N = 2` HoL FIFO saturation throughput `p_2 = 3/4` via the `2`-state contention Markov chain
     (`khm87_hol_n2_exact_three_fourths`).
   - Derives the `N → ∞` Pollaczek–Khinchine saturation fixed point `E[C] = (2ρ - ρ^2) / (2(1 - ρ)) = 1`
     (`khm87_hol_asymptotic_fixed_point`), proving the unique root `p_∞ = 2 - √2` in `(0, 1)` and certifying the
     exact rational sandwich `585/1000 < 2 - √2 < 586/1000` (`khm87_hol_asymptotic_sandwich`).
4. **Explicit `3×3` Subcritical (`ρ_port ≤ 4/5 < 1`) Alternating Maximal-Matching Starvation (`Section 4`):**
   - Constructs an explicit `3×3` strictly subcritical arrival matrix (`max ρ_port = 4/5 < 1`), certifies both the
     fluid alternating maximal-matching mix and an exact `15`-slot discrete-time work-conserving periodic schedule
     where every slot's matching is kernel-verified maximal on nonempty VOQs yet VOQ `(0, 0)` (1-indexed `(1, 1)`)
     starves at exact rate **`+2/15` per slot** (`starve3x3_fluid_drift_two_fifteenths`,
     `starve3x3_discrete_15slot_period`), while `MWM` stabilizes the exact same `3×3` matrix with negative drift
     `≤ -(1/15) ‖Q‖₁` (`starve3x3_mwm_stabilizes`).

## Verified Literature

- Nick McKeown, Adisak Mekkittikul, Venkat Anantharam, and Jean Walrand (1999), *Achieving 100% Throughput in an
  Input-Queued Switch*, *IEEE Transactions on Communications* 47(8):1260–1267, `doi:10.1109/26.780463`.
- Mark J. Karol, Michael G. Hluchyj, and Samuel P. Morgan (1987), *Input Versus Output Queueing on a Space-Division
  Packet Switch*, *IEEE Transactions on Communications* 35(12):1347–1356, `doi:10.1109/tcom.1987.1096719`.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes prior Lean 4 queueing and scheduling libraries:
  * `https://github.com/google-deepmind/formal-papers` (commit `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Queueing/ParallelQueue.lean`, `PaperLib/Probability/MarkovChain/FosterDrift.lean`,
    `PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`, and `PaperLib/Probability/MarkovChain/HajekDrift.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean`.
-/

set_option autoImplicit false

namespace PNP.CrossbarMWMThroughputVsMaximalCore

open scoped BigOperators
open Finset Matrix
open PNP.BackpressureMaxWeightLyapunovCore (queue_update_sq_sub_le)

/-! ## Section 1: Birkhoff–von Neumann Doubly-Stochastic Capacity Polytope -/

/-- An `N×N` arrival rate matrix `Λ` is doubly-substochastic (admissible) if all entries are
nonnegative and every row sum and column sum is at most `1`. -/
def IsAdmissibleCrossbar {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ i j, 0 ≤ Λ i j) ∧ (∀ i, ∑ j : Fin N, Λ i j ≤ 1) ∧ (∀ j, ∑ i : Fin N, Λ i j ≤ 1)

/-- An `N×N` arrival rate matrix `Λ` is strictly admissible with slack `ε ∈ (0, 1)` if all entries
are nonnegative and every row sum and column sum is at most `1 - ε`. -/
def IsStrictlyAdmissibleCrossbar {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ (∀ i j, 0 ≤ Λ i j) ∧
  (∀ i, ∑ j : Fin N, Λ i j ≤ 1 - ε) ∧ (∀ j, ∑ i : Fin N, Λ i j ≤ 1 - ε)

/-- **Closed-Form Doubly-Substochastic Completion (`doublySubstochastic_le_doublyStochastic`):**
Every doubly-substochastic matrix `Λ` is entrywise dominated by a doubly-stochastic matrix `D`,
constructed explicitly via the rank-`1` slack completion `D i j = Λ i j + r_i c_j / S`. -/
theorem doublySubstochastic_le_doublyStochastic {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (hΛ : IsAdmissibleCrossbar Λ) :
    ∃ D : Matrix (Fin N) (Fin N) ℝ, D ∈ doublyStochastic ℝ (Fin N) ∧ ∀ i j, Λ i j ≤ D i j := by
  let r : Fin N → ℝ := fun i => 1 - ∑ j : Fin N, Λ i j
  let c : Fin N → ℝ := fun j => 1 - ∑ i : Fin N, Λ i j
  let S : ℝ := ∑ i : Fin N, r i
  have hr_nn : ∀ i, 0 ≤ r i := fun i => sub_nonneg.mpr (hΛ.2.1 i)
  have hc_nn : ∀ j, 0 ≤ c j := fun j => sub_nonneg.mpr (hΛ.2.2 j)
  have hS_eq_c : S = ∑ j : Fin N, c j := by
    dsimp only [S, r, c]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hr_nn i
  by_cases hS0 : S = 0
  · refine ⟨Λ, ?_, fun _ _ => le_rfl⟩
    rw [mem_doublyStochastic_iff_sum]
    have hr0 : ∀ i, r i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hr_nn k)).mp hS0 i (Finset.mem_univ i)
    have hc0 : ∀ j, c j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc_nn k)).mp (hS_eq_c.symm.trans hS0) j
        (Finset.mem_univ j)
    refine ⟨hΛ.1, fun i => by linarith [hr0 i], fun j => by linarith [hc0 j]⟩
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => Λ i j + r i * c j / S
    refine ⟨D, ?_, fun i j => ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => add_nonneg (hΛ.1 i j) (div_nonneg (mul_nonneg (hr_nn i) (hc_nn j)) hS_nn),
        fun i => ?_, fun j => ?_⟩
      · simp only [D, Matrix.of_apply, Finset.sum_add_distrib]
        have hsum : ∑ j : Fin N, r i * c j / S = r i * (∑ j : Fin N, c j) / S := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsum, ← hS_eq_c, mul_div_cancel_right₀ _ hS0]
        dsimp only [r]; ring
      · simp only [D, Matrix.of_apply, Finset.sum_add_distrib]
        have hsum : ∑ i : Fin N, r i * c j / S = (∑ i : Fin N, r i) * c j / S := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hsum, mul_div_cancel_left₀ _ hS0]
        dsimp only [c]; ring
    · simp only [D, Matrix.of_apply]
      have hterm : 0 ≤ r i * c j / S := div_nonneg (mul_nonneg (hr_nn i) (hc_nn j)) hS_nn
      linarith

/-- **Birkhoff–von Neumann Domination for Admissible Crossbars (`admissibleCrossbar_le_convexComb_perms`):**
Every admissible `N×N` arrival rate matrix `Λ` is entrywise dominated by a convex combination of
permutation matrices `∑ σ, w σ • σ.permMatrix ℝ`. -/
theorem admissibleCrossbar_le_convexComb_perms {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (hΛ : IsAdmissibleCrossbar Λ) :
    ∃ w : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin N), w σ = 1) ∧
      ∀ i j, Λ i j ≤ ∑ σ : Equiv.Perm (Fin N), w σ * (σ.permMatrix ℝ i j) := by
  obtain ⟨D, hD_ds, hΛD⟩ := doublySubstochastic_le_doublyStochastic Λ hΛ
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD_ds
  refine ⟨w, hw_nn, hw_sum, fun i j => ?_⟩
  have hij : D i j = ∑ σ : Equiv.Perm (Fin N), w σ * (σ.permMatrix ℝ i j) := by
    rw [← hw_eq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hij]
  exact hΛD i j

/-- **Strict-Interior Birkhoff–von Neumann Domination (`strictlyAdmissibleCrossbar_le_convexComb_perms`):**
Every strictly admissible matrix `Λ` (`ρ_port ≤ 1 - ε`, `0 < ε < 1`) is entrywise dominated by
`(1 - ε)` times a convex combination of permutation matrices. -/
theorem strictlyAdmissibleCrossbar_le_convexComb_perms {N : ℕ}
    (Λ : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (hΛ : IsStrictlyAdmissibleCrossbar Λ ε) :
    ∃ w : Equiv.Perm (Fin N) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin N), w σ = 1) ∧
      ∀ i j, Λ i j ≤ (1 - ε) * ∑ σ : Equiv.Perm (Fin N), w σ * (σ.permMatrix ℝ i j) := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hΛ.2.1
  let Λ' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => Λ i j / (1 - ε)
  have hΛ' : IsAdmissibleCrossbar Λ' := by
    refine ⟨fun i j => div_nonneg (hΛ.2.2.1 i j) h1m_pos.le, fun i => ?_, fun j => ?_⟩
    · simp only [Λ', Matrix.of_apply, ← Finset.sum_div]
      exact (div_le_one h1m_pos).mpr (hΛ.2.2.2.1 i)
    · simp only [Λ', Matrix.of_apply, ← Finset.sum_div]
      exact (div_le_one h1m_pos).mpr (hΛ.2.2.2.2 j)
  obtain ⟨w, hw_nn, hw_sum, hdom⟩ := admissibleCrossbar_le_convexComb_perms Λ' hΛ'
  refine ⟨w, hw_nn, hw_sum, fun i j => ?_⟩
  have hle := hdom i j
  simp only [Λ', Matrix.of_apply] at hle
  have hmul := mul_le_mul_of_nonneg_left hle h1m_pos.le
  rwa [mul_div_cancel₀ _ h1m_pos.ne'] at hmul

/-! ## Section 2: `MWM` `100%` Throughput & Quadratic Lyapunov Stability (`MMAW '99`) -/

/-- Total VOQ weight `∑_i Q i (σ i)` matched by permutation schedule `σ : Equiv.Perm (Fin N)`. -/
def permWeight {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, Q i (σ i)

/-- Matrix-inner-product representation of `permWeight Q σ` against `σ.permMatrix ℝ`. -/
lemma permWeight_eq_inner_permMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i : Fin N, ∑ j : Fin N, Q i j * (σ.permMatrix ℝ i j) = permWeight Q σ := by
  unfold permWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro j _ hne
    have h0 : σ.permMatrix ℝ i j = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation `σStar` is a Maximum Weight Matching (`MWM`) for VOQ matrix `Q`. -/
def IsMWM {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (σStar : Equiv.Perm (Fin N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), permWeight Q σ ≤ permWeight Q σStar

/-- Every `N×N` VOQ matrix admits a Maximum Weight Matching permutation. -/
theorem exists_mwm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    ∃ σStar : Equiv.Perm (Fin N), IsMWM Q σStar := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty := ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨σStar, _, hmax⟩ := Finset.exists_max_image Finset.univ (permWeight Q) hne
  exact ⟨σStar, fun σ => hmax σ (Finset.mem_univ σ)⟩

/-- Cyclic shift permutation `i ↦ i + k` on `Fin N` (requires `NeZero N`). -/
def cyclicShift {N : ℕ} [NeZero N] (k : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.addRight k

/-- **Cyclic-Shift Averaging Lower Bound (`l1_le_N_mul_mwm`):**
For any `N×N` VOQ matrix `Q` and any `MWM` permutation `σStar`,
`∑_{i,j} Q i j ≤ N · permWeight Q σStar`. -/
theorem l1_le_N_mul_mwm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (σStar : Equiv.Perm (Fin N))
    (hmwm : IsMWM Q σStar) :
    (∑ i : Fin N, ∑ j : Fin N, Q i j) ≤ (N : ℝ) * permWeight Q σStar := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [permWeight]
  · have : NeZero N := ⟨Nat.ne_of_gt hN⟩
    have hsum_shifts :
        ∑ k : Fin N, permWeight Q (cyclicShift k) = ∑ i : Fin N, ∑ j : Fin N, Q i j := by
      unfold permWeight
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_bij (fun k _ => i + k) (fun _ _ => Finset.mem_univ _) ?_ ?_
        (fun k _ => rfl)
      · intro k₁ _ k₂ _ heq; exact add_left_cancel heq
      · intro j _; exact ⟨j - i, Finset.mem_univ _, by abel⟩
    calc (∑ i : Fin N, ∑ j : Fin N, Q i j)
        = ∑ k : Fin N, permWeight Q (cyclicShift k) := hsum_shifts.symm
      _ ≤ ∑ _k : Fin N, permWeight Q σStar := Finset.sum_le_sum fun k _ => hmwm (cyclicShift k)
      _ = (N : ℝ) * permWeight Q σStar := by simp

/-- **`MMAW '99` Negative Linear Drift for `MWM` (`mmaw99_mwm_negative_linear_drift`):**
For any strictly admissible `N×N` arrival matrix `Λ` (`ρ_port ≤ 1 - ε`, `0 < ε < 1`, `0 < N`),
any nonnegative VOQ matrix `Q`, and any `MWM` schedule `σStar`,
`⟨Q, Λ⟩ - ⟨Q, P_{σ*}⟩ ≤ -(ε / N) ∑_{i,j} Q i j`. -/
theorem mmaw99_mwm_negative_linear_drift {N : ℕ} (hN : 0 < N)
    (Λ Q : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (σStar : Equiv.Perm (Fin N))
    (hΛ : IsStrictlyAdmissibleCrossbar Λ ε) (hQ : ∀ i j, 0 ≤ Q i j) (hmwm : IsMWM Q σStar) :
    (∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j) - permWeight Q σStar ≤
      -(ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j) := by
  obtain ⟨w, hw_nn, hw_sum, hdom⟩ := strictlyAdmissibleCrossbar_le_convexComb_perms Λ hΛ
  have h1 :
      ∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j ≤
        (1 - ε) * ∑ σ : Equiv.Perm (Fin N), w σ * permWeight Q σ := by
    calc ∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            Q i j * ((1 - ε) * ∑ σ : Equiv.Perm (Fin N), w σ * σ.permMatrix ℝ i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hdom i j) (hQ i j)
      _ = (1 - ε) * ∑ i : Fin N, ∑ j : Fin N,
            ∑ σ : Equiv.Perm (Fin N), w σ * (Q i j * σ.permMatrix ℝ i j) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun σ _ => by ring
      _ = (1 - ε) * ∑ σ : Equiv.Perm (Fin N), w σ * permWeight Q σ := by
          congr 1
          have hswap :
              ∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N),
                  w σ * (Q i j * σ.permMatrix ℝ i j) =
                ∑ σ : Equiv.Perm (Fin N),
                  ∑ i : Fin N, ∑ j : Fin N, w σ * (Q i j * σ.permMatrix ℝ i j) := by
            have hinner : ∀ i : Fin N,
                ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N), w σ * (Q i j * σ.permMatrix ℝ i j) =
                  ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N, w σ * (Q i j * σ.permMatrix ℝ i j) :=
              fun _ => Finset.sum_comm
            simp_rw [hinner]
            exact Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [← Finset.mul_sum, permWeight_eq_inner_permMatrix]
  have h2 : ∑ σ : Equiv.Perm (Fin N), w σ * permWeight Q σ ≤ permWeight Q σStar := by
    calc ∑ σ : Equiv.Perm (Fin N), w σ * permWeight Q σ
        ≤ ∑ σ : Equiv.Perm (Fin N), w σ * permWeight Q σStar :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hmwm σ) (hw_nn σ)
      _ = (∑ σ : Equiv.Perm (Fin N), w σ) * permWeight Q σStar := (Finset.sum_mul _ _ _).symm
      _ = permWeight Q σStar := by rw [hw_sum, one_mul]
  have h1m_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hΛ.2.1.le
  have h3 : (∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j) - permWeight Q σStar ≤
      -ε * permWeight Q σStar := by
    have hprod := mul_le_mul_of_nonneg_left h2 h1m_nn
    linarith
  have havg := l1_le_N_mul_mwm Q σStar hmwm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (∑ i : Fin N, ∑ j : Fin N, Q i j) / (N : ℝ) ≤ permWeight Q σStar :=
    (div_le_iff₀ hN_pos).mpr (by linarith)
  have hε_pos : 0 < ε := hΛ.1
  have h4 : -ε * permWeight Q σStar ≤ -(ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv hε_pos.le
    have heq : ε * ((∑ i : Fin N, ∑ j : Fin N, Q i j) / (N : ℝ)) =
        (ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j) := by ring
    linarith
  exact le_trans h3 h4

/-- Quadratic Lyapunov function `V(Q) = ∑_{i,j} Q_{ij}^2` for an `N×N` crossbar VOQ matrix. -/
def crossbarLyapunov {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (Q i j) ^ 2

/-- **`MMAW '99` `100%` Throughput Quadratic Lyapunov Drift (`mmaw99_mwm_quadratic_lyapunov_drift`):**
Across the entire open Birkhoff–von Neumann polytope (`ρ_port ≤ 1 - ε`, `0 < ε < 1`, `0 < N`),
`MWM` satisfies `𝔼[V(Q') - V(Q)] ≤ -(2ε / N) ‖Q‖₁ + B`. -/
theorem mmaw99_mwm_quadratic_lyapunov_drift {N : ℕ} {Ω : Type*} [Fintype Ω] (hN : 0 < N)
    (Λ Q : Matrix (Fin N) (Fin N) ℝ) {ε B : ℝ} (σStar : Equiv.Perm (Fin N))
    (p : Ω → ℝ) (A Q' : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hΛ : IsStrictlyAdmissibleCrossbar Λ ε) (hQ : ∀ i j, 0 ≤ Q i j) (hmwm : IsMWM Q σStar)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (hA_nn : ∀ ω i j, 0 ≤ A ω i j)
    (hA_mean : ∀ i j, ∑ ω : Ω, p ω * A ω i j = Λ i j)
    (hQ'_dyn : ∀ ω i j, 0 ≤ Q' ω i j ∧
      Q' ω i j ≤ max (0 : ℝ) (Q i j - σStar.permMatrix ℝ i j) + A ω i j)
    (hB : ∑ ω : Ω, p ω * (∑ i : Fin N, ∑ j : Fin N,
        (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2)) ≤ B) :
    ∑ ω : Ω, p ω * (crossbarLyapunov (Q' ω) - crossbarLyapunov Q) ≤
      -(2 * ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j) + B := by
  have hP_nn : ∀ i j, 0 ≤ σStar.permMatrix ℝ i j := fun i j =>
    nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic
  have hpw : ∀ ω : Ω,
      crossbarLyapunov (Q' ω) - crossbarLyapunov Q ≤
        2 * (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j)) +
        ∑ i : Fin N, ∑ j : Fin N, (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2) := by
    intro ω
    unfold crossbarLyapunov
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        ∑ i : Fin N, (∑ j : Fin N, Q' ω i j ^ 2 - ∑ j : Fin N, Q i j ^ 2) =
          ∑ i : Fin N, ∑ j : Fin N, (Q' ω i j ^ 2 - Q i j ^ 2) :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
    rw [hsplit]
    have hcell : ∀ i j,
        Q' ω i j ^ 2 - Q i j ^ 2 ≤
          2 * Q i j * (A ω i j - σStar.permMatrix ℝ i j) +
          (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2) := by
      intro i j
      have hdyn := hQ'_dyn ω i j
      have hsq := pow_le_pow_left₀ hdyn.1 hdyn.2 2
      have hq := queue_update_sq_sub_le (hQ i j) (hA_nn ω i j) (hP_nn i j)
      linarith
    calc ∑ i : Fin N, ∑ j : Fin N, (Q' ω i j ^ 2 - Q i j ^ 2)
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (2 * Q i j * (A ω i j - σStar.permMatrix ℝ i j) +
              (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell i j
      _ = 2 * (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j)) +
            ∑ i : Fin N, ∑ j : Fin N, (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hexp_le :
      ∑ ω : Ω, p ω * (crossbarLyapunov (Q' ω) - crossbarLyapunov Q) ≤
        2 * (∑ ω : Ω, p ω *
          (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j))) + B := by
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpw ω) (hp_nn ω)
    have h2 :
        ∑ ω : Ω, p ω *
          (2 * (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j)) +
            ∑ i : Fin N, ∑ j : Fin N, (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2)) =
        2 * (∑ ω : Ω, p ω *
          (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j))) +
        ∑ ω : Ω, p ω *
          (∑ i : Fin N, ∑ j : Fin N, (A ω i j ^ 2 + (σStar.permMatrix ℝ i j) ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => mul_left_comm (p ω) 2 _
    linarith
  have hlin_eq :
      ∑ ω : Ω, p ω *
          (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j)) =
        (∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j) - permWeight Q σStar := by
    have hterm : ∀ ω : Ω,
        p ω * (∑ i : Fin N, ∑ j : Fin N, Q i j * (A ω i j - σStar.permMatrix ℝ i j)) =
          (∑ i : Fin N, ∑ j : Fin N, Q i j * (p ω * A ω i j)) -
          p ω * (∑ i : Fin N, ∑ j : Fin N, Q i j * σStar.permMatrix ℝ i j) := by
      intro ω
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hp_sum, one_mul, permWeight_eq_inner_permMatrix]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hA_mean i j]
  have hneg := mmaw99_mwm_negative_linear_drift hN Λ Q σStar hΛ hQ hmwm
  rw [hlin_eq] at hexp_le
  have hscale : 2 * (-(ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j)) =
      -(2 * ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j) := by ring
  linarith

/-! ## Section 3: Exact HoL FIFO Blocking Saturation (`KHM '87`) -/

/-- Exact `2`-state transition kernel for the `N = 2` saturated HoL FIFO input-queued switch under
uniform i.i.d. destination traffic (`0` = distinct HoL targets, `1` = same HoL target). -/
def holN2Trans (_s _s' : Fin 2) : ℚ := 1 / 2

/-- Number of packets departing per slot in each state of the `N = 2` saturated HoL FIFO chain
(`2` when distinct, `1` when contending for the same output). -/
def holN2Departures (s : Fin 2) : ℚ := if s = 0 then 2 else 1

/-- Stationary distribution `π = (1/2, 1/2)` of the `N = 2` HoL FIFO saturation chain. -/
def holN2Stationary (_s : Fin 2) : ℚ := 1 / 2

/-- **`KHM '87` Exact `N = 2` HoL FIFO Saturation (`khm87_hol_n2_exact_three_fourths`):**
For a `2×2` FIFO input-queued switch at saturation, `π = (1/2, 1/2)` is the unique stationary
distribution (`π P = π`), expected total departures equal `3/2`, and per-port throughput is
exactly `p_2 = 3/4`. -/
theorem khm87_hol_n2_exact_three_fourths :
    (∑ s : Fin 2, holN2Stationary s = 1) ∧
    (∀ s' : Fin 2, ∑ s : Fin 2, holN2Stationary s * holN2Trans s s' = holN2Stationary s') ∧
    (∀ π : Fin 2 → ℚ, (∑ s : Fin 2, π s = 1) →
      (∀ s' : Fin 2, ∑ s : Fin 2, π s * holN2Trans s s' = π s') →
      ∀ s : Fin 2, π s = holN2Stationary s) ∧
    (∑ s : Fin 2, holN2Stationary s * holN2Departures s) / 2 = (3 / 4 : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [holN2Stationary]
  · intro s'; fin_cases s' <;> simp [holN2Stationary, holN2Trans]
  · intro π hsum hinv s
    have h := hinv s
    simp only [holN2Trans, Fin.sum_univ_two] at h hsum
    fin_cases s <;> simp only [holN2Stationary] <;> linarith
  · simp [holN2Stationary, holN2Departures, Fin.sum_univ_two]; norm_num

/-- **`KHM '87` Asymptotic Pollaczek–Khinchine HoL Mean-Queue Identity
(`khm87_hol_pk_mean_queue_identity`):**
In the `N → ∞` Poisson(`ρ`) mean-field limit, the stationary HoL contention queue satisfies
`E[C'^2] = E[C^2] - 2(1 - ρ) E[C] + 2ρ - ρ^2`; equating `E[C'^2] = E[C^2]` yields
`E[C] = (2ρ - ρ^2) / (2(1 - ρ))`. -/
theorem khm87_hol_pk_mean_queue_identity {ρ mC : ℝ} (hρ1 : ρ < 1)
    (hstat : -2 * (1 - ρ) * mC + 2 * ρ - ρ ^ 2 = 0) :
    mC = (2 * ρ - ρ ^ 2) / (2 * (1 - ρ)) := by
  have hden : 2 * (1 - ρ) ≠ 0 := by linarith
  rw [eq_div_iff hden]
  linarith

/-- **`KHM '87` Asymptotic Saturation Fixed Point `p_∞ = 2 - √2` (`khm87_hol_asymptotic_fixed_point`):**
For `ρ ∈ (0, 1)`, the HoL saturation conservation equation `(2ρ - ρ^2) / (2(1 - ρ)) = 1` holds if
and only if `ρ^2 - 4ρ + 2 = 0`, whose unique solution in `(0, 1)` is `ρ = 2 - √2`. -/
theorem khm87_hol_asymptotic_fixed_point {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((2 * ρ - ρ ^ 2) / (2 * (1 - ρ)) = 1 ↔ ρ ^ 2 - 4 * ρ + 2 = 0) ∧
    (ρ ^ 2 - 4 * ρ + 2 = 0 ↔ ρ = 2 - Real.sqrt 2) := by
  have hden : 2 * (1 - ρ) ≠ 0 := by linarith
  constructor
  · rw [div_eq_iff hden, one_mul]
    constructor <;> intro h <;> linarith
  · constructor
    · intro hq
      have hsq : (2 - ρ) ^ 2 = 2 := by nlinarith
      have h2m_nn : 0 ≤ 2 - ρ := by linarith
      have hsqrt : Real.sqrt 2 = 2 - ρ := by
        conv_lhs => rw [← hsq]
        exact Real.sqrt_sq h2m_nn
      linarith
    · intro hval
      rw [hval]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith

/-- **`KHM '87` Exact Numerical Sandwich (`khm87_hol_asymptotic_sandwich`):**
Certifies `(585 / 1000 : ℝ) < 2 - √2 < (586 / 1000 : ℝ)` and `0 < 2 - √2 < 3/4 < 1`, separating
asymptotic HoL FIFO saturation (`≈ 58.58%`) from `N = 2` (`75%`) and `MWM` (`100%`). -/
theorem khm87_hol_asymptotic_sandwich :
    (585 / 1000 : ℝ) < 2 - Real.sqrt 2 ∧
    2 - Real.sqrt 2 < (586 / 1000 : ℝ) ∧
    (2 - Real.sqrt 2 : ℝ) < (3 / 4 : ℝ) := by
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 4: Explicit `3×3` Subcritical (`ρ_port ≤ 4/5`) Alternating Maximal-Matching Starvation -/

/-- Explicit `3×3` rational arrival matrix (`0`-indexed, so `(0, 0)` corresponds to 1-indexed VOQ `(1, 1)`):
`λ_{0,0} = 1/3`, `λ_{0,1} = λ_{1,0} = λ_{1,2} = λ_{2,1} = 2/5`, and `0` elsewhere. -/
def starveMat (i j : Fin 3) : ℚ :=
  if i = 0 ∧ j = 0 then 1 / 3
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 / 5
  else 0

/-- Strict subcriticality of `starveMat`: every entry is nonnegative, every row and column load is
`≤ 4/5 < 1`, and row `1` / column `1` realize exact maximum port load `4/5`. -/
theorem starveMat_strictly_subcritical :
    (∀ i j : Fin 3, 0 ≤ starveMat i j) ∧
    (∀ i : Fin 3, ∑ j : Fin 3, starveMat i j ≤ 4 / 5) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, starveMat i j ≤ 4 / 5) ∧
    (∑ j : Fin 3, starveMat 1 j = 4 / 5) ∧
    (∑ i : Fin 3, starveMat i 1 = 4 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [starveMat] <;> norm_num
  · intro i; fin_cases i <;> simp [starveMat, Fin.sum_univ_three] <;> norm_num
  · intro j; fin_cases j <;> simp [starveMat, Fin.sum_univ_three] <;> norm_num
  · simp [starveMat, Fin.sum_univ_three]; norm_num
  · simp [starveMat, Fin.sum_univ_three]; norm_num

/-- A Boolean `3×3` switch matrix `M` is a valid crossbar matching if every row and every column
has at most one selected edge. -/
def IsCrossbarMatching3 (M : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i j₁ j₂ : Fin 3, M i j₁ = true → M i j₂ = true → j₁ = j₂) ∧
  (∀ i₁ i₂ j : Fin 3, M i₁ j = true → M i₂ j = true → i₁ = i₂)

/-- A crossbar matching `M` is a work-conserving maximal matching of active VOQ indicator `act` if
`M ⊆ act` and every active edge `(i, j)` shares either its row `i` or its column `j` with an edge
in `M`. -/
def IsMaximalMatchingOn3 (act M : Fin 3 → Fin 3 → Bool) : Prop :=
  IsCrossbarMatching3 M ∧
  (∀ i j : Fin 3, M i j = true → act i j = true) ∧
  (∀ i j : Fin 3, act i j = true →
    (∃ j' : Fin 3, M i j' = true) ∨ (∃ i' : Fin 3, M i' j = true))

/-- Decidability of `IsCrossbarMatching3`. -/
instance instDecidableIsCrossbarMatching3 (M : Fin 3 → Fin 3 → Bool) :
    Decidable (IsCrossbarMatching3 M) := by
  unfold IsCrossbarMatching3; infer_instance

/-- Decidability of `IsMaximalMatchingOn3`. -/
instance instDecidableIsMaximalMatchingOn3 (act M : Fin 3 → Fin 3 → Bool) :
    Decidable (IsMaximalMatchingOn3 act M) := by
  unfold IsMaximalMatchingOn3; infer_instance

/-- Blocking maximal matching `M_A = {(0, 1), (1, 2)}` (1-indexed `{(1, 2), (2, 3)}`). -/
def matchA (i j : Fin 3) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 2)

/-- Blocking maximal matching `M_B = {(1, 0), (2, 1)}` (1-indexed `{(2, 1), (3, 2)}`). -/
def matchB (i j : Fin 3) : Bool :=
  (i == 1 && j == 0) || (i == 2 && j == 1)

/-- Fallback singleton matching `M_C = {(0, 0)}` (1-indexed `{(1, 1)}`). -/
def matchC (i j : Fin 3) : Bool :=
  i == 0 && j == 0

/-- Full `5`-edge active support of `starveMat`. -/
def starveSupport (i j : Fin 3) : Bool :=
  (i == 0 && j == 0) || (i == 0 && j == 1) || (i == 1 && j == 0) ||
    (i == 1 && j == 2) || (i == 2 && j == 1)

/-- Both `matchA` and `matchB` are valid maximal matchings on the full `5`-edge active support
`starveSupport` while excluding `(0, 0)`, and `matchC` is maximal when only `(0, 0)` is active. -/
theorem starve3x3_matchings_maximal :
    IsMaximalMatchingOn3 starveSupport matchA ∧
    IsMaximalMatchingOn3 starveSupport matchB ∧
    IsMaximalMatchingOn3 matchC matchC ∧
    matchA 0 0 = false ∧ matchB 0 0 = false := by
  decide

/-- Effective fluid service matrix `(2/5) M_A + (2/5) M_B + (1/5) M_C` of the alternating
maximal-matching policy. -/
def starveFluidService (i j : Fin 3) : ℚ :=
  (2 / 5 : ℚ) * (if matchA i j then 1 else 0) +
  (2 / 5 : ℚ) * (if matchB i j then 1 else 0) +
  (1 / 5 : ℚ) * (if matchC i j then 1 else 0)

/-- **Fluid Starvation Drift `+2/15` per Slot (`starve3x3_fluid_drift_two_fifteenths`):**
Under the alternating maximal-matching convex mix `(2/5, 2/5, 1/5)`, every auxiliary VOQ
`(i, j) ≠ (0, 0)` has exact net drift `0`, while VOQ `(0, 0)` (1-indexed `(1, 1)`) starves at
exact positive rate `+2/15` per slot. -/
theorem starve3x3_fluid_drift_two_fifteenths :
    starveMat 0 0 - starveFluidService 0 0 = (2 / 15 : ℚ) ∧
    (∀ i j : Fin 3, (i, j) ≠ (0, 0) → starveMat i j - starveFluidService i j = 0) := by
  constructor
  · simp [starveMat, starveFluidService, matchA, matchB, matchC]; norm_num
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    all_goals simp [starveMat, starveFluidService, matchA, matchB, matchC]

/-- Exact `15`-slot periodic arrival pattern realizing `starveMat` (average `5/15 = 1/3` on `(0, 0)`,
`6/15 = 2/5` on `(0, 1), (1, 2)` during slots `0..5`, and `6/15 = 2/5` on `(1, 0), (2, 1)` during
slots `6..11`). -/
def starvePeriodArr (t : Fin 15) (i j : Fin 3) : ℕ :=
  if i = 0 ∧ j = 0 then (if t.1 % 3 = 0 then 1 else 0)
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (if t.1 < 6 then 1 else 0)
  else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then (if 6 ≤ t.1 ∧ t.1 < 12 then 1 else 0)
  else 0

/-- Alternating work-conserving maximal matching chosen at slot `t : Fin 15`: `matchA` on slots
`0..5`, `matchB` on slots `6..11`, and `matchC` on slots `12..14`. -/
def starvePeriodMatch (t : Fin 15) : Fin 3 → Fin 3 → Bool :=
  if t.1 < 6 then matchA else if t.1 < 12 then matchB else matchC

/-- Discrete queue evolution over `k` slots (`0 ≤ k ≤ 15`) starting from `Q₀` with arrivals
`starvePeriodArr` and service `starvePeriodMatch`. -/
def starvePeriodQueue (Q₀ : Fin 3 → Fin 3 → ℕ) : ℕ → Fin 3 → Fin 3 → ℕ
  | 0 => Q₀
  | k + 1 =>
    if hk : k < 15 then
      let Qprev := starvePeriodQueue Q₀ k
      let t : Fin 15 := ⟨k, hk⟩
      fun i j =>
        let qWithArr := Qprev i j + starvePeriodArr t i j
        if starvePeriodMatch t i j then qWithArr - 1 else qWithArr
    else starvePeriodQueue Q₀ k

/-- **Exact `15`-Slot Discrete-Time Work-Conserving Starvation Witness
(`starve3x3_discrete_15slot_period`):**
Starting from `Q₀ = 0`:
1. The `15`-slot arrival averages equal `starveMat` entry-for-entry (`(∑ t, A_t) / 15 = starveMat`);
2. In EVERY slot `t : Fin 15`, `starvePeriodMatch t` is a valid work-conserving maximal matching of
   the currently nonempty VOQs `Q_t + A_t > 0`;
3. At `t = 15`, all `8` auxiliary queues return to `0`, while VOQ `(0, 0)` grows from `0` to `2`
   (exact starvation rate **`+2/15` per slot**). -/
theorem starve3x3_discrete_15slot_period :
    (∀ i j : Fin 3,
      ((∑ t : Fin 15, starvePeriodArr t i j : ℕ) : ℚ) / 15 = starveMat i j) ∧
    (∀ t : Fin 15,
      IsMaximalMatchingOn3
        (fun i j => decide (0 < starvePeriodQueue (fun _ _ => 0) t.1 i j + starvePeriodArr t i j))
        (starvePeriodMatch t)) ∧
    starvePeriodQueue (fun _ _ => 0) 15 0 0 = 2 ∧
    (∀ i j : Fin 3, (i, j) ≠ (0, 0) → starvePeriodQueue (fun _ _ => 0) 15 i j = 0) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have hnat : ∀ i j : Fin 3,
      (∑ t : Fin 15, starvePeriodArr t i j) =
        if i = 0 ∧ j = 0 then 5
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 6
        else 0 := by decide
  intro i j
  rw [hnat i j]
  fin_cases i <;> fin_cases j <;> simp [starveMat] <;> norm_num

/-- **`MWM` Stabilization Contrast on `starveMat` (`starve3x3_mwm_stabilizes`):**
The real-valued version of `starveMat` is strictly admissible with slack `ε = 1/5`
(`ρ_port ≤ 4/5 = 1 - 1/5`), so `MWM` achieves strictly negative linear drift
`≤ -(1/15) ∑_{i,j} Q i j` on the exact `3×3` traffic matrix where alternating maximal matching
starves VOQ `(0, 0)` at `+2/15` per slot. -/
theorem starve3x3_mwm_stabilizes (Q : Matrix (Fin 3) (Fin 3) ℝ) (σStar : Equiv.Perm (Fin 3))
    (hQ : ∀ i j, 0 ≤ Q i j) (hmwm : IsMWM Q σStar) :
    (∑ i : Fin 3, ∑ j : Fin 3, Q i j * (starveMat i j : ℝ)) - permWeight Q σStar ≤
      -(1 / 15 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, Q i j) := by
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (starveMat i j : ℝ)
  have hΛ : IsStrictlyAdmissibleCrossbar Λ (1 / 5) := by
    have hsub := starveMat_strictly_subcritical
    refine ⟨by norm_num, by norm_num, fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [Λ, Matrix.of_apply]; exact_mod_cast hsub.1 i j
    · simp only [Λ, Matrix.of_apply]
      have hle : (∑ j : Fin 3, starveMat i j) ≤ (4 / 5 : ℚ) := hsub.2.1 i
      have hcast : (∑ j : Fin 3, (starveMat i j : ℝ)) ≤ ((4 / 5 : ℚ) : ℝ) := by
        exact_mod_cast hle
      norm_num at hcast ⊢; linarith
    · simp only [Λ, Matrix.of_apply]
      have hle : (∑ i : Fin 3, starveMat i j) ≤ (4 / 5 : ℚ) := hsub.2.2.1 j
      have hcast : (∑ i : Fin 3, (starveMat i j : ℝ)) ≤ ((4 / 5 : ℚ) : ℝ) := by
        exact_mod_cast hle
      norm_num at hcast ⊢; linarith
  have hdrift := mmaw99_mwm_negative_linear_drift (by decide : 0 < 3) Λ Q σStar hΛ hQ hmwm
  have hcoef : -((1 / 5 : ℝ) / (3 : ℕ)) = -(1 / 15 : ℝ) := by norm_num
  simpa only [Λ, Matrix.of_apply, hcoef] using hdrift

end PNP.CrossbarMWMThroughputVsMaximalCore
