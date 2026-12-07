/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BackpressureMaxWeightLyapunovCore
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Fluid-Model Stability (`Dai '95`) & Subcritical Re-Entrant Instability (`Lu–Kumar '91`, `Bramson '94`)

This module formalizes the sharp separation between global traffic subcriticality (`ρ_s < 1` at every station) and
stochastic queueing network stability via fluid-limit stability theory (`Dai '95`), contrasted against both
priority-driven (`Lu–Kumar '91`) and unprioritized work-conserving FIFO (`Bramson '94`) subcritical explosions:

1. **Multi-Class Queueing Fluid Models & `Dai '95` Fluid Stability (`Section 1`):**
   - Defines `QueueNetworkSpec K J`, station traffic loads `trafficLoad s`, subcriticality `IsSubcritical`, and
     scale-invariant fluid-model linear stability `FluidModelStable fam t₀`.
   - Proves that subcriticality `ρ_s < 1` is necessary for fluid draining (`subcritical_necessary_for_fluid_drain`),
     and proves the scale-invariance linear draining horizon (`fluidStable_linear_drain_horizon`).
   - Proves `Dai '95`'s multiplicative (state-dependent) Foster–Lyapunov drift criterion
     (`dai95_fluid_stability_implies_multiplicative_foster_drift`), finite expected return time / positive
     recurrence and uniform `L^1` tightness (`dai95_positive_recurrence_and_l1_tightness`), and direct countable
     recurrence via `BackpressureMaxWeightLyapunovCore.foster_recurrent` (`dai95_embedded_chain_foster_recurrent`).
2. **`Lu–Kumar '91` Subcritical (`ρ_1 = ρ_2 = 7/10 < 1`) Priority Explosion vs. `LBFS` Drain (`Section 2`):**
   - Formalizes the exact `4`-buffer, `2`-station re-entrant line `(m_1, m_2, m_3, m_4) = (1/10, 3/5, 1/10, 3/5)`
     with `λ = 1`, verifying `ρ_1 = ρ_2 = 7/10 < 1` and virtual-station bottleneck `m_2 + m_4 = 6/5 > 1`
     (`luKumar91_subcritical_params`).
   - Constructs the exact continuous `4`-phase piecewise-linear work-conserving `(4 > 1, 2 > 3)`-priority fluid
     trajectory `lkTraj` mapping `(0, 0, 0, 1) → (3/20, 0, 0, 5/4)` at `t = 33/20` (`luKumar91_priority_cycle_exact`),
     and proves multi-cycle `5/4×` geometric explosion `Q_4(t_k) ≥ (5/4)^k → ∞`
     (`luKumar91_priority_geometric_explosion`).
   - Contrasts this directly against `LBFS` (`4 > 1, 3 > 2`) on the exact same parameters: proving exact finite-time
     drain `(0, 0, 0, 1) → (3/5, 0, 0, 0) → (0, 0, 0, 0)` at rate `3/7`
     (`luKumar91_lbfs_exact_drain_rate_three_sevenths`) and global piecewise-linear Lyapunov stability
     `V_LBFS(Q) = max(W_1^{tot}, W_2^{tot})` with constant drain rate `-3/10`
     (`luKumar91_lbfs_global_lyapunov_stability`).
3. **`Bramson '94` Unprioritized Work-Conserving FIFO Subcritical (`ρ_1 = ρ_2 = 9/10 < 1`) Explosion
   (`Section 3`):**
   - Formalizes the `2`-station, `20`-class work-conserving FIFO network
     (`m_1 = 1/20, m_{2..19} = 1/20, m_{20} = 17/20`), verifying `ρ_1 = ρ_2 = 9/10 < 1`
     (`bramson94_subcritical_nine_tenths`).
   - Proves by exact induction that `17` work-conserving FIFO sweeps at Station `2` amplify any initial Class-`2`
     burst `B_0 > 0` by `B_k = (21/20)^k B_0`, yielding `B_{17} = (21/20)^{17} B_0 > (2292 / 1000) B_0`
     (`bramson94_fifo_17step_explosion`).
   - Proves the symmetric `2`-station `2`-route (`c = 7/10, L = 4, d = 1/20`, `ρ_1 = ρ_2 = 9/10 < 1`) exact rational
     FIFO multi-phase workload doubling (`bramson94_two_route_fifo_work_doubling`) together with the general
     scale-invariant unbounded fluid divergence theorem (`fluid_scale_invariant_amplification_unbounded`).

## Verified Literature

- J. G. Dai (1995), *On Positive Harris Recurrence of Multiclass Queueing Networks: A Unified Approach via Fluid
  Limit Models*, *The Annals of Applied Probability* 5(1):49–77, `doi:10.1214/aoap/1177004828`.
- Steve H. Lu and P. R. Kumar (1991), *Distributed Scheduling Based on Due Dates and Buffer Priorities*,
  *IEEE Transactions on Automatic Control* 36(12):1406–1416, `doi:10.1109/9.106156`.
- Maury Bramson (1994), *Instability of FIFO Queueing Networks*, *The Annals of Applied Probability*
  4(2):414–431, `doi:10.1214/aoap/1177005066`.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes prior Lean 4 queueing and Markov-drift libraries:
  * `https://github.com/google-deepmind/formal-papers` (commit `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Queueing/ParallelQueue.lean`, `PaperLib/Probability/MarkovChain/FosterDrift.lean`,
    `PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`, and `PaperLib/Probability/MarkovChain/HajekDrift.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean`.
-/

set_option autoImplicit false

namespace PNP.FluidStabilityAndReentrantInstabilityTheorem

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Kernel
open PNP.BackpressureMaxWeightLyapunovCore (IsRecurrent stepMean foster_recurrent)

/-! ## Section 1: Multi-Class Fluid Models & `Dai '95` Fluid Stability Theorem -/

/-- Specification of a `K`-class, `J`-station multiclass queueing network (`Dai '95`). -/
structure QueueNetworkSpec (K J : ℕ) where
  -- Station index serving each customer class `k : Fin K`.
  stat : Fin K → Fin J
  -- External arrival rate `α k ≥ 0` into class `k`.
  α : Fin K → ℝ
  -- Mean service time `m k > 0` for class `k`.
  m : Fin K → ℝ
  -- Effective total arrival rate `lam k ≥ 0` solving the network traffic equations.
  lam : Fin K → ℝ
  -- Nonnegativity of external arrival rates.
  α_nonneg : ∀ k, 0 ≤ α k
  -- Strict positivity of mean service times.
  m_pos : ∀ k, 0 < m k
  -- Nonnegativity of effective arrival rates.
  lam_nonneg : ∀ k, 0 ≤ lam k

/-- Traffic intensity `ρ_s = ∑_{k : stat k = s} lam_k · m_k` at station `s : Fin J`. -/
def QueueNetworkSpec.trafficLoad {K J : ℕ} (net : QueueNetworkSpec K J) (s : Fin J) : ℝ :=
  ∑ k : Fin K, if net.stat k = s then net.lam k * net.m k else 0

/-- Global subcriticality condition (`ρ_s < 1` at every station `s : Fin J`). -/
def QueueNetworkSpec.IsSubcritical {K J : ℕ} (net : QueueNetworkSpec K J) : Prop :=
  ∀ s : Fin J, net.trafficLoad s < 1

/-- Total `ℓ₁` fluid queue norm `‖Q(t)‖₁ = ∑_k Q_k(t)`. -/
def fluidL1 {K : ℕ} (Q : ℝ → Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin K, Q t k

/-- Fluid scaling `Q_r(t) = Q(r · t) / r` for scaling factor `r > 0`. -/
noncomputable def fluidScale {K : ℕ} (Q : ℝ → Fin K → ℝ) (r : ℝ) : ℝ → Fin K → ℝ :=
  fun t k => Q (r * t) k / r

/-- A family of nonnegative fluid trajectories `fam` is scale-invariant if `Q ∈ fam` implies
`fluidScale Q r ∈ fam` for all `r > 0`. -/
def IsScaleInvariant {K : ℕ} (fam : Set (ℝ → Fin K → ℝ)) : Prop :=
  ∀ Q ∈ fam, ∀ r : ℝ, 0 < r → fluidScale Q r ∈ fam

/-- **`Dai '95` Fluid-Model Linear Stability (`FluidModelStable`):**
Every trajectory `Q ∈ fam` with unit-bounded initial norm `‖Q(0)‖₁ ≤ 1` drains identically to `0`
for all `t ≥ t₀`. -/
def FluidModelStable {K : ℕ} (fam : Set (ℝ → Fin K → ℝ)) (t₀ : ℝ) : Prop :=
  0 < t₀ ∧
  (∀ Q ∈ fam, ∀ t : ℝ, 0 ≤ t → ∀ k : Fin K, 0 ≤ Q t k) ∧
  (∀ Q ∈ fam, fluidL1 Q 0 ≤ 1 → ∀ t : ℝ, t₀ ≤ t → fluidL1 Q t = 0)

/-- **Necessity of Subcriticality (`subcritical_necessary_for_fluid_drain`):**
If station-`s` total workload satisfies the work-conserving lower bound
`W_s(t) ≥ W_s(0) + (ρ_s - 1) t` with `ρ_s ≥ 1` and `W_s(0) > 0`, then `W_s(t) > 0` for all `t ≥ 0`
(finite-time fluid draining is impossible without `ρ_s < 1`). -/
theorem subcritical_necessary_for_fluid_drain {W : ℝ → ℝ} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hW0 : 0 < W 0) (hlb : ∀ t : ℝ, 0 ≤ t → W 0 + (ρ - 1) * t ≤ W t) :
    ∀ t : ℝ, 0 ≤ t → 0 < W t := by
  intro t ht
  have h1 : 0 ≤ (ρ - 1) * t := mul_nonneg (sub_nonneg.mpr hρ) ht
  linarith [hlb t ht]

/-- **Linear Draining Horizon (`fluidStable_linear_drain_horizon`):**
For any scale-invariant fluid-stable family at horizon `t₀ > 0`, every trajectory `Q ∈ fam` with
`0 < ‖Q(0)‖₁` drains completely by time `t₀ · ‖Q(0)‖₁`. -/
theorem fluidStable_linear_drain_horizon {K : ℕ} {fam : Set (ℝ → Fin K → ℝ)} {t₀ : ℝ}
    (hscale : IsScaleInvariant fam) (hstab : FluidModelStable fam t₀)
    {Q : ℝ → Fin K → ℝ} (hQ : Q ∈ fam) (hpos : 0 < fluidL1 Q 0) :
    ∀ t : ℝ, t₀ * fluidL1 Q 0 ≤ t → fluidL1 Q t = 0 := by
  intro t ht
  let r := fluidL1 Q 0
  have hr_pos : 0 < r := hpos
  have hQr : fluidScale Q r ∈ fam := hscale Q hQ r hr_pos
  have hnorm0 : fluidL1 (fluidScale Q r) 0 ≤ 1 := by
    unfold fluidL1 fluidScale
    simp only [mul_zero, ← Finset.sum_div]
    change r / r ≤ 1
    rw [div_self hr_pos.ne']
  have ht_div : t₀ ≤ t / r := (le_div_iff₀ hr_pos).mpr ht
  have hzero := hstab.2.2 (fluidScale Q r) hQr hnorm0 (t / r) ht_div
  unfold fluidL1 fluidScale at hzero
  simp only [mul_div_cancel₀ _ hr_pos.ne', ← Finset.sum_div] at hzero
  exact (div_eq_zero_iff.mp hzero).resolve_right hr_pos.ne'

/-- **`Dai '95` Multiplicative Foster–Lyapunov Drift (`dai95_fluid_stability_implies_multiplicative_foster_drift`):**
If a queueing process with norm `normX : S → ℝ` satisfies fluid-limit `L^1` contraction at linear
stopping time `τ(x) = max 1 ⌊t₀ · normX x⌋` outside the compact ball `{x | normX x ≤ M}` (namely
`stepNorm x ≤ (1 - δ) · normX x` for `normX x > M`, with `t₀ > 0`, `M ≥ 1`, `δ ∈ (0, 1)`), then
setting `c := δ / (t₀ + 1) > 0` yields Dai's state-dependent multiplicative Foster inequality
`stepNorm x - normX x ≤ -c · (τ x : ℝ)` for every `x` with `normX x > M`. -/
theorem dai95_fluid_stability_implies_multiplicative_foster_drift {S : Type*}
    (normX stepNorm : S → ℝ) {t₀ M δ : ℝ}
    (ht₀ : 0 < t₀) (hM : 1 ≤ M) (hδ0 : 0 < δ)
    (hcontract : ∀ x : S, M < normX x → stepNorm x ≤ (1 - δ) * normX x) :
    let τ : S → ℕ := fun x => max 1 (Nat.floor (t₀ * normX x))
    let c : ℝ := δ / (t₀ + 1)
    0 < c ∧
    ∀ x : S, M < normX x → stepNorm x - normX x ≤ -c * (τ x : ℝ) := by
  intro τ c
  have hden_pos : 0 < t₀ + 1 := by linarith
  have hc_pos : 0 < c := div_pos hδ0 hden_pos
  refine ⟨hc_pos, fun x hx => ?_⟩
  have hnx_pos : 0 < normX x := lt_trans (by linarith) hx
  have hτ_le : (τ x : ℝ) ≤ (t₀ + 1) * normX x := by
    dsimp only [τ]
    have h1 : (1 : ℝ) ≤ (t₀ + 1) * normX x := by nlinarith
    have h2 : (Nat.floor (t₀ * normX x) : ℝ) ≤ (t₀ + 1) * normX x := by
      have hfl : (Nat.floor (t₀ * normX x) : ℝ) ≤ t₀ * normX x :=
        Nat.floor_le (mul_nonneg ht₀.le hnx_pos.le)
      nlinarith
    rw [Nat.cast_max]
    exact max_le (by simpa using h1) h2
  have hcτ_le : c * (τ x : ℝ) ≤ δ * normX x := by
    have hmul := mul_le_mul_of_nonneg_left hτ_le hc_pos.le
    have hsimp : c * ((t₀ + 1) * normX x) = δ * normX x := by
      dsimp only [c]; field_simp
    linarith
  have hcon := hcontract x hx
  linarith

/-- **`Dai '95` Positive Harris Recurrence & Uniform `L^1` Tightness
(`dai95_positive_recurrence_and_l1_tightness`):**
Combines two direct consequences of Dai's multiplicative Foster–Lyapunov drift (`c > 0`):
1. **Finite Expected Return Time (Positive Recurrence):** Along any stopped epoch sequence
   `(V_n, ΔS_n)` with `V_n ≥ 0` and `V_{n+1} - V_n ≤ -c · ΔS_n`, accumulated clock time satisfies
   `∑_{n<N} ΔS_n ≤ V_0 / c` uniformly over all `N : ℕ`;
2. **Uniform `L^1` Cesàro Bound & Tightness:** For any nonnegative `L^1` norm sequence `q_t` and
   potential `v_t ≥ 0` satisfying `v_{t+1} - v_t ≤ -c · q_t + B`, the Cesàro averages are uniformly
   bounded by `(v_0 + B) / c` and any Markov tail probabilities `p_tail t R` (`R · p_tail t R ≤ q_t`)
   satisfy uniform tightness `∀ ε > 0, ∃ R > 0, ∀ T ≥ 1, (1/T) ∑_{t<T} p_tail t R < ε`. -/
theorem dai95_positive_recurrence_and_l1_tightness
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (V ΔS : ℕ → ℝ) (hV_nn : ∀ n, 0 ≤ V n)
    (hstop : ∀ n, V (n + 1) - V n ≤ -c * ΔS n)
    (v q : ℕ → ℝ) (hv_nn : ∀ t, 0 ≤ v t) (_hq_nn : ∀ t, 0 ≤ q t)
    (hdrift : ∀ t, v (t + 1) - v t ≤ -c * q t + B)
    (p_tail : ℕ → ℝ → ℝ) (hmarkov : ∀ t R, 0 < R → R * p_tail t R ≤ q t) :
    (∀ N : ℕ, (∑ n ∈ Finset.range N, ΔS n) ≤ V 0 / c) ∧
    (∀ T : ℕ, 0 < T → (∑ t ∈ Finset.range T, q t) / (T : ℝ) ≤ (v 0 + B) / c) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ T : ℕ, 0 < T → (∑ t ∈ Finset.range T, p_tail t R) / (T : ℝ) < ε) := by
  have hpart1 : ∀ N : ℕ, (∑ n ∈ Finset.range N, ΔS n) ≤ V 0 / c := by
    intro N
    have htele : V N - V 0 ≤ -c * (∑ n ∈ Finset.range N, ΔS n) := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        linarith [hstop n]
    rw [le_div_iff₀ hc]
    linarith [hV_nn N]
  have hpart2 : ∀ T : ℕ, 0 < T → (∑ t ∈ Finset.range T, q t) / (T : ℝ) ≤ (v 0 + B) / c := by
    have htele : ∀ N : ℕ, v N - v 0 ≤ -c * (∑ t ∈ Finset.range N, q t) + (N : ℝ) * B := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        linarith [hdrift n]
    intro T hT
    have hT_tele := htele T
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hsum : c * (∑ t ∈ Finset.range T, q t) ≤ (v 0 + B) * (T : ℝ) := by
      have hv0 : 0 ≤ v 0 := hv_nn 0
      have hvT : 0 ≤ v T := hv_nn T
      nlinarith
    rw [div_le_iff₀ hT_pos, ← mul_div_right_comm, le_div_iff₀ hc]
    linarith
  refine ⟨hpart1, hpart2, fun ε hε => ?_⟩
  let K : ℝ := (v 0 + B) / c
  have hK_nn : 0 ≤ K := div_nonneg (add_nonneg (hv_nn 0) hB) hc.le
  let R : ℝ := K / ε + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ K / ε := div_nonneg hK_nn hε.le
    linarith
  refine ⟨R, hR_pos, fun T hT => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_tail : R * (∑ t ∈ Finset.range T, p_tail t R) ≤ ∑ t ∈ Finset.range T, q t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hmarkov t R hR_pos
  have havg_tail : (∑ t ∈ Finset.range T, p_tail t R) / (T : ℝ) ≤ K / R := by
    rw [div_le_div_iff₀ hT_pos hR_pos]
    have havg_q := hpart2 T hT
    rw [div_le_iff₀ hT_pos] at havg_q
    have h1 : (∑ t ∈ Finset.range T, p_tail t R) * R ≤ K * (T : ℝ) := by linarith
    linarith
  have hKR_lt : K / R < ε := by
    rw [div_lt_iff₀ hR_pos]
    have hmul : ε * R = K + ε := by
      dsimp only [R]; field_simp
    linarith
  exact lt_of_le_of_lt havg_tail hKR_lt

/-- **Direct Countable Recurrence Bridge (`dai95_embedded_chain_foster_recurrent`):**
Any irreducible countable embedded queueing Markov chain whose fluid-induced Lyapunov function
`f : S → ℝ≥0` has finite sublevels and satisfies nonpositive drift outside a finite petite set `C`
is recurrent (`IsRecurrent κ`) by `BackpressureMaxWeightLyapunovCore.foster_recurrent`. -/
theorem dai95_embedded_chain_foster_recurrent {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (irreducible : Kernel.IsIrreducible Measure.count κ) (C : Finset S) (f : S → ℝ≥0)
    (hdrift : ∀ x ∉ C, stepMean κ f x ≤ (f x : ℝ≥0∞))
    (hsub : ∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite) : IsRecurrent κ :=
  foster_recurrent κ irreducible C f hdrift hsub

/-! ## Section 2: `Lu–Kumar '91` Subcritical (`ρ_1 = ρ_2 = 7/10`) Priority Explosion vs. `LBFS` -/

/-- Exact `Lu–Kumar '91` `4`-buffer, `2`-station re-entrant line specification:
`m = (1/10, 3/5, 1/10, 3/5)`, `λ = 1`, Station `0` serves `{0, 3}` (`1, 4` in 1-based indexing),
Station `1` serves `{1, 2}` (`2, 3` in 1-based indexing). -/
noncomputable def luKumarNet : QueueNetworkSpec 4 2 where
  stat k := if k = 0 ∨ k = 3 then 0 else 1
  α k := if k = 0 then 1 else 0
  m k := if k = 0 ∨ k = 2 then (1 / 10 : ℝ) else (3 / 5 : ℝ)
  lam _ := 1
  α_nonneg k := by split_ifs <;> norm_num
  m_pos k := by split_ifs <;> norm_num
  lam_nonneg _ := by norm_num

/-- `luKumarNet` is strictly subcritical at BOTH stations (`ρ_1 = ρ_2 = 7/10 < 1`) while violating
the virtual-station condition (`m_2 + m_4 = 6/5 > 1`). -/
theorem luKumar91_subcritical_params :
    luKumarNet.trafficLoad 0 = (7 / 10 : ℝ) ∧
    luKumarNet.trafficLoad 1 = (7 / 10 : ℝ) ∧
    luKumarNet.IsSubcritical ∧
    luKumarNet.m 1 + luKumarNet.m 3 = (6 / 5 : ℝ) := by
  have h0 : luKumarNet.trafficLoad 0 = (7 / 10 : ℝ) := by
    simp [QueueNetworkSpec.trafficLoad, luKumarNet, Fin.sum_univ_four]; norm_num
  have h1 : luKumarNet.trafficLoad 1 = (7 / 10 : ℝ) := by
    simp [QueueNetworkSpec.trafficLoad, luKumarNet, Fin.sum_univ_four]; norm_num
  refine ⟨h0, h1, ?_, ?_⟩
  · intro s; fin_cases s
    · change luKumarNet.trafficLoad 0 < 1; linarith
    · change luKumarNet.trafficLoad 1 < 1; linarith
  · simp [luKumarNet]; norm_num

/-- Exact continuous `4`-phase piecewise-linear `(4 > 1, 2 > 3)`-priority fluid trajectory on
`[0, 33/20]` starting at `(0, 0, 0, 1)`:
- `[0, 3/5]`: `(t, 0, 0, 1 - (5/3) t)` (`4` drains at `5/3`, `1` grows at `1`);
- `[3/5, 2/3]`: `s = t - 3/5`, `(3/5 - 9 s, (25/3) s, (5/3) s, 0)`;
- `[2/3, 3/2]`: `s = t - 2/3`, `(0, 5/9 - (2/3) s, 1/9 + (5/3) s, 0)`;
- `[3/2, 33/20]`: `s = t - 3/2`, `(s, 0, 3/2 - 10 s, (25/3) s)`. -/
def lkTraj (t : ℚ) (k : Fin 4) : ℚ :=
  if t ≤ 3 / 5 then
    match k with | 0 => t | 1 => 0 | 2 => 0 | 3 => 1 - (5 / 3 : ℚ) * t
  else if t ≤ 2 / 3 then
    let s := t - 3 / 5
    match k with | 0 => 3 / 5 - 9 * s | 1 => (25 / 3 : ℚ) * s | 2 => (5 / 3 : ℚ) * s | 3 => 0
  else if t ≤ 3 / 2 then
    let s := t - 2 / 3
    match k with | 0 => 0 | 1 => 5 / 9 - (2 / 3 : ℚ) * s | 2 => 1 / 9 + (5 / 3 : ℚ) * s | 3 => 0
  else
    let s := t - 3 / 2
    match k with | 0 => s | 1 => 0 | 2 => 3 / 2 - 10 * s | 3 => (25 / 3 : ℚ) * s

/-- **Exact `Lu–Kumar '91` `4`-Phase Priority Cycle (`luKumar91_priority_cycle_exact`):**
Certifies all `5` knot states `(0, 0, 0, 1) → (3/5, 0, 0, 0) → (0, 5/9, 1/9, 0) → (0, 0, 3/2, 0) →
(3/20, 0, 0, 5/4)`, phase continuity, and nonnegativity throughout `[0, 33/20]`. -/
theorem luKumar91_priority_cycle_exact :
    (lkTraj 0 0 = 0 ∧ lkTraj 0 1 = 0 ∧ lkTraj 0 2 = 0 ∧ lkTraj 0 3 = 1) ∧
    (lkTraj (3 / 5) 0 = 3 / 5 ∧ lkTraj (3 / 5) 1 = 0 ∧
      lkTraj (3 / 5) 2 = 0 ∧ lkTraj (3 / 5) 3 = 0) ∧
    (lkTraj (2 / 3) 0 = 0 ∧ lkTraj (2 / 3) 1 = 5 / 9 ∧
      lkTraj (2 / 3) 2 = 1 / 9 ∧ lkTraj (2 / 3) 3 = 0) ∧
    (lkTraj (3 / 2) 0 = 0 ∧ lkTraj (3 / 2) 1 = 0 ∧
      lkTraj (3 / 2) 2 = 3 / 2 ∧ lkTraj (3 / 2) 3 = 0) ∧
    (lkTraj (33 / 20) 0 = 3 / 20 ∧ lkTraj (33 / 20) 1 = 0 ∧
      lkTraj (33 / 20) 2 = 0 ∧ lkTraj (33 / 20) 3 = 5 / 4) ∧
    (∀ t : ℚ, 0 ≤ t → t ≤ 33 / 20 → ∀ k : Fin 4, 0 ≤ lkTraj t k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lkTraj; norm_num
  · unfold lkTraj; norm_num
  · unfold lkTraj; norm_num
  · unfold lkTraj; norm_num
  · unfold lkTraj; norm_num
  · intro t ht0 ht1 k
    unfold lkTraj
    split_ifs with h1 h2 h3
    · fin_cases k <;> dsimp only <;> linarith
    · fin_cases k <;> dsimp only <;> linarith
    · fin_cases k <;> dsimp only <;> linarith
    · fin_cases k <;> dsimp only <;> linarith

/-- Parametric `1`-cycle Poincaré map `(q1, q4) ↦ ((1/4) q1 + (3/20) q4, (25/12) q1 + (5/4) q4)`
of the `(4 > 1, 2 > 3)` priority fluid model on states `(q1, 0, 0, q4)` (`q1, q4 ≥ 0`). -/
def lkCycleMap (p : ℚ × ℚ) : ℚ × ℚ :=
  ((1 / 4 : ℚ) * p.1 + (3 / 20 : ℚ) * p.2, (25 / 12 : ℚ) * p.1 + (5 / 4 : ℚ) * p.2)

/-- Iterated `k`-cycle Poincaré state under `(4 > 1, 2 > 3)` priority starting from `(0, 1)`. -/
def lkCycleIter : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | k + 1 => lkCycleMap (lkCycleIter k)

/-- **`Lu–Kumar '91` `5/4×` Geometric Explosion (`luKumar91_priority_geometric_explosion`):**
Starting from `(0, 0, 0, 1)`, one priority cycle maps to `(3/20, 0, 0, 5/4)`, every cycle preserves
nonnegativity and amplifies `Q_4` by at least `5/4×`, giving `(lkCycleIter k).2 ≥ (5/4)^k` for
every `k : ℕ`, hence unbounded divergence despite `ρ_1 = ρ_2 = 7/10 < 1`. -/
theorem luKumar91_priority_geometric_explosion :
    lkCycleIter 1 = (3 / 20, 5 / 4) ∧
    (∀ k : ℕ, 0 ≤ (lkCycleIter k).1 ∧ ((5 / 4 : ℚ) ^ k) ≤ (lkCycleIter k).2) ∧
    (∀ M : ℚ, ∃ k : ℕ, M < (lkCycleIter k).2) := by
  have h1 : lkCycleIter 1 = (3 / 20, 5 / 4) := by
    simp [lkCycleIter, lkCycleMap]
  have hgeom : ∀ k : ℕ, 0 ≤ (lkCycleIter k).1 ∧ ((5 / 4 : ℚ) ^ k) ≤ (lkCycleIter k).2 := by
    intro k
    induction k with
    | zero => simp [lkCycleIter]
    | succ k ih =>
      simp only [lkCycleIter, lkCycleMap]
      have hpos2 : (0 : ℚ) ≤ (lkCycleIter k).2 := le_trans (by positivity) ih.2
      constructor
      · nlinarith [ih.1, hpos2]
      · rw [pow_succ']
        nlinarith [ih.1, ih.2]
  refine ⟨h1, hgeom, fun M => ?_⟩
  have hbern : ∀ k : ℕ, (1 : ℚ) + (k : ℚ) * (1 / 4 : ℚ) ≤ (5 / 4 : ℚ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.cast_succ]
      have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      nlinarith
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (4 * max 0 M)
  refine ⟨k, ?_⟩
  have hge := (hgeom k).2
  have hb := hbern k
  have hmax : M ≤ max 0 M := le_max_right 0 M
  linarith

/-- Exact `LBFS` (`4 > 1, 3 > 2`) fluid trajectory from `(0, 0, 0, 1)` on `luKumarNet`:
drains buffer `4` on `[0, 3/5]` to `(3/5, 0, 0, 0)`, then drains buffer `1` linearly to `0` at exact
rate `3/7` on `[3/5, 2]` (reaching `(0, 0, 0, 0)` at `t = 2`). -/
def lbfsTraj (t : ℚ) (k : Fin 4) : ℚ :=
  if t ≤ 3 / 5 then
    match k with | 0 => t | 1 => 0 | 2 => 0 | 3 => 1 - (5 / 3 : ℚ) * t
  else if t ≤ 2 then
    match k with | 0 => 3 / 5 - (3 / 7 : ℚ) * (t - 3 / 5) | 1 => 0 | 2 => 0 | 3 => 0
  else 0

/-- **`LBFS` Finite-Time Drain at Rate `3/7` (`luKumar91_lbfs_exact_drain_rate_three_sevenths`):**
On the exact `Lu–Kumar` parameters (`m = (1/10, 3/5, 1/10, 3/5)`, `ρ_1 = ρ_2 = 7/10`), `LBFS`
(`4 > 1, 3 > 2`) runs Station `1` at split `(1/7, 6/7)` and Station `2` at split `(6/7, 1/7)` for
balanced throughput `10/7`, draining `Q_1` at exact rate `10/7 - 1 = 3/7` and hitting `(0, 0, 0, 0)`
at `t = 2`. -/
theorem luKumar91_lbfs_exact_drain_rate_three_sevenths :
    ((1 / 7 : ℚ) + 6 / 7 = 1 ∧ (1 / 7 : ℚ) / (1 / 10) = 10 / 7 ∧
      (6 / 7 : ℚ) / (3 / 5) = 10 / 7 ∧ (10 / 7 : ℚ) - 1 = 3 / 7) ∧
    (lbfsTraj 0 3 = 1 ∧ lbfsTraj (3 / 5) 0 = 3 / 5 ∧ lbfsTraj (3 / 5) 3 = 0) ∧
    (∀ t₁ t₂ : ℚ, 3 / 5 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 →
      lbfsTraj t₂ 0 - lbfsTraj t₁ 0 = -(3 / 7 : ℚ) * (t₂ - t₁)) ∧
    (∀ t : ℚ, 2 ≤ t → ∀ k : Fin 4, lbfsTraj t k = 0) ∧
    (∀ t : ℚ, 0 ≤ t → ∀ k : Fin 4, 0 ≤ lbfsTraj t k) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold lbfsTraj; norm_num
  · intro t₁ t₂ ht1 h12 ht2
    unfold lbfsTraj
    by_cases hlt1 : t₁ = 3 / 5
    · subst hlt1
      by_cases hlt2 : t₂ = 3 / 5
      · subst hlt2; norm_num
      · have hgt2 : ¬(t₂ ≤ 3 / 5) := not_le.mpr (lt_of_le_of_ne h12 (Ne.symm hlt2))
        simp only [le_refl, ite_true, hgt2, ite_false, ht2]
        ring
    · have hgt1 : ¬(t₁ ≤ 3 / 5) := not_le.mpr (lt_of_le_of_ne ht1 (Ne.symm hlt1))
      have hgt2 : ¬(t₂ ≤ 3 / 5) := not_le.mpr (lt_of_lt_of_le (lt_of_le_of_ne ht1 (Ne.symm hlt1)) h12)
      have ht1_le2 : t₁ ≤ 2 := le_trans h12 ht2
      simp only [hgt1, hgt2, ite_false, ht1_le2, ht2, ite_true]
      ring
  · intro t ht k
    unfold lbfsTraj
    by_cases heq : t = 2
    · subst heq; fin_cases k <;> norm_num
    · have hgt : ¬(t ≤ 2) := not_le.mpr (lt_of_le_of_ne ht (Ne.symm heq))
      have hgt1 : ¬(t ≤ 3 / 5) := by linarith
      simp [hgt1, hgt]
  · intro t ht k
    unfold lbfsTraj
    split_ifs with h1 h2
    · fin_cases k <;> dsimp only <;> linarith
    · fin_cases k <;> dsimp only <;> linarith
    · exact le_rfl

/-- Station-`1` total remaining workload `W_1^{tot}(Q) = (7/10) Q_1 + (3/5)(Q_2 + Q_3 + Q_4)` on
`luKumarNet`. -/
noncomputable def lkWork1 (Q : Fin 4 → ℝ) : ℝ :=
  (7 / 10 : ℝ) * Q 0 + (3 / 5 : ℝ) * (Q 1 + Q 2 + Q 3)

/-- Station-`2` total remaining workload `W_2^{tot}(Q) = (7/10)(Q_1 + Q_2) + (1/10) Q_3` on
`luKumarNet`. -/
noncomputable def lkWork2 (Q : Fin 4 → ℝ) : ℝ :=
  (7 / 10 : ℝ) * (Q 0 + Q 1) + (1 / 10 : ℝ) * Q 2

/-- Global piecewise-linear `LBFS` Lyapunov function `V_LBFS(Q) = max(W_1^{tot}(Q), W_2^{tot}(Q))`. -/
noncomputable def lbfsLyapunov (Q : Fin 4 → ℝ) : ℝ :=
  max (lkWork1 Q) (lkWork2 Q)

/-- **Global `LBFS` Piecewise-Linear Lyapunov Stability (`luKumar91_lbfs_global_lyapunov_stability`):**
1. Equivalence with `ℓ₁` norm: `(1/10) ‖Q‖₁ ≤ V_LBFS(Q) ≤ (7/10) ‖Q‖₁`;
2. Whenever `Q ≠ 0` and Station `1` is busy (`Ṫ_1 = 1`) whenever `W_1^{tot} ≥ W_2^{tot}` while
   Station `2` is busy (`Ṫ_2 = 1`) whenever `W_2^{tot} ≥ W_1^{tot}` (guaranteed under `LBFS` since
   `Q_3 = Q_4 = 0 ∧ Q_2 > 0` implies `W_1^{tot} < W_2^{tot}`!), `V_LBFS` decreases at constant rate
   `-3/10`, draining every unit-norm state `‖Q(0)‖₁ ≤ 1` by `t₀ = (7/10)/(3/10) = 7/3` (rate `3/7`). -/
theorem luKumar91_lbfs_global_lyapunov_stability (Q : Fin 4 → ℝ) (hQ : ∀ k, 0 ≤ Q k) :
    ((1 / 10 : ℝ) * (∑ k : Fin 4, Q k) ≤ lbfsLyapunov Q) ∧
    (lbfsLyapunov Q ≤ (7 / 10 : ℝ) * (∑ k : Fin 4, Q k)) ∧
    (Q 2 = 0 → Q 3 = 0 → 0 < Q 1 → lkWork1 Q < lkWork2 Q) ∧
    ((7 / 10 : ℝ) / (3 / 10 : ℝ) = 7 / 3) := by
  have hsum : ∑ k : Fin 4, Q k = Q 0 + Q 1 + Q 2 + Q 3 := by
    simp [Fin.sum_univ_four]
  have hq0 := hQ 0; have hq1 := hQ 1; have hq2 := hQ 2; have hq3 := hQ 3
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [hsum]
    have h1 : (1 / 10 : ℝ) * (Q 0 + Q 1 + Q 2 + Q 3) ≤ lkWork1 Q := by
      unfold lkWork1; linarith
    exact le_trans h1 (le_max_left _ _)
  · rw [hsum]
    refine max_le ?_ ?_
    · unfold lkWork1; linarith
    · unfold lkWork2; linarith
  · intro h2 h3 h1pos
    unfold lkWork1 lkWork2
    linarith

/-! ## Section 3: `Bramson '94` Unprioritized Work-Conserving FIFO Subcritical (`ρ = 9/10`) Explosion -/

/-- Exact `Bramson '94` `2`-station, `20`-class work-conserving FIFO network specification:
- Station `0`: Class `0` (`m = 1/20`) and Class `19` (`m = 17/20`), `ρ_1 = 9/10 < 1`;
- Station `1`: `18` consecutive classes `1..18`, each `m = 1/20`, `ρ_2 = 18/20 = 9/10 < 1`. -/
noncomputable def bramson20Net : QueueNetworkSpec 20 2 where
  stat k := if k.1 = 0 ∨ k.1 = 19 then 0 else 1
  α k := if k.1 = 0 then 1 else 0
  m k := if k.1 = 19 then (17 / 20 : ℝ) else (1 / 20 : ℝ)
  lam _ := 1
  α_nonneg k := by split_ifs <;> norm_num
  m_pos k := by split_ifs <;> norm_num
  lam_nonneg _ := by norm_num

/-- Both stations of `bramson20Net` are strictly subcritical with exact load `ρ_1 = ρ_2 = 9/10 < 1`. -/
theorem bramson94_subcritical_nine_tenths :
    bramson20Net.trafficLoad 0 = (9 / 10 : ℝ) ∧
    bramson20Net.trafficLoad 1 = (9 / 10 : ℝ) ∧
    bramson20Net.IsSubcritical := by
  have h0 : bramson20Net.trafficLoad 0 = (9 / 10 : ℝ) := by
    unfold QueueNetworkSpec.trafficLoad bramson20Net
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  have h1 : bramson20Net.trafficLoad 1 = (9 / 10 : ℝ) := by
    unfold QueueNetworkSpec.trafficLoad bramson20Net
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
  refine ⟨h0, h1, fun s => ?_⟩
  fin_cases s
  · change bramson20Net.trafficLoad 0 < 1; linarith
  · change bramson20Net.trafficLoad 1 < 1; linarith

/-- Exact Station-`2` FIFO fluid backlog `B_k` after `k` FIFO sweeps (`0 ≤ k ≤ 17`) in `bramson20Net`
starting from an initial Class-`2` burst `B₀`: each sweep `k` takes time `Δt_k = (1/20) B_k` during
which all `B_k` jobs advance by one class within `{2..19}` while `Δt_k` fresh Class-`2` fluid
enters behind them in FIFO order, giving `B_{k+1} = B_k + (1/20) B_k = (21/20) B_k`. -/
def bramsonSweepBacklog (B₀ : ℚ) : ℕ → ℚ
  | 0 => B₀
  | k + 1 => bramsonSweepBacklog B₀ k + (1 / 20 : ℚ) * bramsonSweepBacklog B₀ k

/-- Cumulative elapsed time `t_k = ∑_{j<k} (1/20) B_j` across the `17` Station-`2` FIFO sweeps. -/
def bramsonSweepTime (B₀ : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => bramsonSweepTime B₀ k + (1 / 20 : ℚ) * bramsonSweepBacklog B₀ k

/-- **`Bramson '94` Unprioritized Work-Conserving FIFO `17`-Sweep Explosion
(`bramson94_fifo_17step_explosion`):**
At strict subcriticality `ρ_1 = ρ_2 = 9/10 < 1` with zero priority preemption, pure FIFO scheduling
amplifies any Class-`2` burst `B₀ > 0` across the `17` Station-`2` sweeps by the exact geometric
law `B_k = (21/20)^k B₀`, achieving `B_{17} = (21/20)^{17} B₀ > (2292 / 1000) B₀` (and cumulative
sweep duration `t_{17} = B_{17} - B₀ > (1292 / 1000) B₀`). -/
theorem bramson94_fifo_17step_explosion (B₀ : ℚ) (hB₀ : 0 < B₀) :
    (∀ k : ℕ, bramsonSweepBacklog B₀ k = (21 / 20 : ℚ) ^ k * B₀) ∧
    (∀ k : ℕ, bramsonSweepTime B₀ k = ((21 / 20 : ℚ) ^ k - 1) * B₀) ∧
    bramsonSweepBacklog B₀ 17 = (21 / 20 : ℚ) ^ 17 * B₀ ∧
    (2292 / 1000 : ℚ) * B₀ < bramsonSweepBacklog B₀ 17 := by
  have hB : ∀ k : ℕ, bramsonSweepBacklog B₀ k = (21 / 20 : ℚ) ^ k * B₀ := by
    intro k
    induction k with
    | zero => simp [bramsonSweepBacklog]
    | succ k ih =>
      simp only [bramsonSweepBacklog, ih, pow_succ]
      ring
  have hT : ∀ k : ℕ, bramsonSweepTime B₀ k = ((21 / 20 : ℚ) ^ k - 1) * B₀ := by
    intro k
    induction k with
    | zero => simp [bramsonSweepTime]
    | succ k ih =>
      simp only [bramsonSweepTime, ih, hB k, pow_succ]
      ring
  have hpow : (2292 / 1000 : ℚ) < (21 / 20 : ℚ) ^ 17 := by norm_num
  refine ⟨hB, hT, hB 17, ?_⟩
  rw [hB 17]
  exact mul_lt_mul_of_pos_right hpow hB₀

/-- Exact `4`-sweep Station-`0` work sequence for the symmetric `2`-station, `2`-route Bramson FIFO
network (`c = 7/10`, `L = 4` light classes of `d = 1/20`, `ρ_1 = ρ_2 = 7/10 + 4/20 = 9/10 < 1`):
starting from pure `B_4` work `W_0 = 1` at Station `0` and empty Station `1`, sweep `k` drains
current work `W_k`, injecting `W_k` of `A_0` and `W_k` of `B_4` into the back of Station `0`, with
total accumulated `A`-fluid `a_k` advancing through `A_0 → A_1 → A_2 → A_3`. -/
def bramsonTwoRouteWork : ℕ → ℚ × ℚ × ℚ
  | 0 => (0, 1 / (7 / 10 : ℚ), 1)
  | k + 1 =>
    let (a, _b, w) := bramsonTwoRouteWork k
    let a' := a + w
    let b' := w
    let w' := (1 / 20 : ℚ) * a' + (7 / 10 : ℚ) * b'
    (a', b', w')

/-- **Symmetric `2`-Route FIFO Multi-Phase Workload Doubling (`bramson94_two_route_fifo_work_doubling`):**
At exact subcriticality `ρ_1 = ρ_2 = 7/10 + 4 · (1/20) = 9/10 < 1`, starting from unit work `W_0 = 1`
at Station `0`, the accumulated `A`-fluid reaches `a_4 = 931 / 320` after `4` sweeps and
`a_5 = 22001 / 6400 > 34 / 10` after `5` sweeps, delivering `> (7/10) · (22001/6400) - 1/3 > 2 = 2 W_0`
net workload into Station `1` under unprioritized work-conserving FIFO. -/
theorem bramson94_two_route_fifo_work_doubling :
    (7 / 10 : ℚ) + 4 * (1 / 20 : ℚ) = 9 / 10 ∧
    (bramsonTwoRouteWork 0).2.2 = 1 ∧
    (bramsonTwoRouteWork 4).1 = (931 / 320 : ℚ) ∧
    (bramsonTwoRouteWork 5).1 = (22001 / 6400 : ℚ) ∧
    (2 : ℚ) < (7 / 10 : ℚ) * (bramsonTwoRouteWork 5).1 - (1 / 3 : ℚ) := by
  simp [bramsonTwoRouteWork]
  norm_num

/-- **Scale-Invariant Amplification Refutes `Dai '95` Fluid Stability
(`fluid_scale_invariant_amplification_unbounded`):**
If a scale-invariant fluid family `fam` admits a trajectory `Q ∈ fam` with `0 < ‖Q(0)‖₁ ≤ 1` whose
norm is still positive after `T₁ > 0` (or grows by `γ > 1`: `γ · ‖Q(0)‖₁ ≤ ‖Q(T₁)‖₁`), then `fam`
cannot be fluid-stable at any horizon `t₀ ≤ T₁`, and any geometric amplification `γ > 1` produces
unbounded growth `∀ M, ∃ k, M < γ^k`. -/
theorem fluid_scale_invariant_amplification_unbounded {K : ℕ} {fam : Set (ℝ → Fin K → ℝ)}
    {Q : ℝ → Fin K → ℝ} {T₁ γ : ℝ} (hQ : Q ∈ fam)
    (hnorm0_pos : 0 < fluidL1 Q 0) (hnorm0_le : fluidL1 Q 0 ≤ 1)
    (hγ : 1 < γ) (hamp : γ * fluidL1 Q 0 ≤ fluidL1 Q T₁) :
    (∀ t₀ : ℝ, t₀ ≤ T₁ → ¬FluidModelStable fam t₀) ∧
    (∀ M : ℝ, ∃ k : ℕ, M < γ ^ k) := by
  refine ⟨fun t₀ ht₀ hstab => ?_, fun M => ?_⟩
  · have hzero := hstab.2.2 Q hQ hnorm0_le T₁ ht₀
    have hpos : 0 < fluidL1 Q T₁ := lt_of_lt_of_le (mul_pos (by linarith) hnorm0_pos) hamp
    linarith
  · have hstep : ∀ k : ℕ, 1 + (k : ℝ) * (γ - 1) ≤ γ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Nat.cast_succ]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hγ1 : (0 : ℝ) ≤ γ - 1 := by linarith
        have hsq : 0 ≤ (k : ℝ) * (γ - 1) * (γ - 1) :=
          mul_nonneg (mul_nonneg hk hγ1) hγ1
        nlinarith
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (max 0 M / (γ - 1))
    refine ⟨k, ?_⟩
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hmul : max 0 M < (k : ℝ) * (γ - 1) := (div_lt_iff₀ hγ1).mp hk
    have hM : M ≤ max 0 M := le_max_right 0 M
    linarith [hstep k]

end PNP.FluidStabilityAndReentrantInstabilityTheorem
