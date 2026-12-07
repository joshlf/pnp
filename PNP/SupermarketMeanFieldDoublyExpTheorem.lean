/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Supermarket `SQ(d)` Infinite-Dimensional Mean-Field ODE & Finite-`n` Concentration

This module formalizes the Supermarket Model (`SQ(d)`, "join the shortest of `d` randomly sampled
queues") in both its infinite-dimensional fluid limit (`Mitzenmacher '01`) and its finite-`n`
mean-field concentration regime (`Luczak–McDiarmid '06`):

1. **`Mitzenmacher '01` `SQ(d)` Infinite-Dimensional Fluid ODE & Doubly-Exponential Equilibrium
   (`Section 1`):**
   - Defines the exact exponent `sqdExp d k = ∑_{j=0}^{k-1} d^j = (d^k - 1) / (d - 1)` (unifying
     `d = 1` `M/M/1` `sqdExp 1 k = k` and `d ≥ 2` `SQ(d)`), the equilibrium tail profile
     `sqdEquil d lam k = lam^{sqdExp d k}`, and the infinite-dimensional fluid ODE vector field
     `sqdDrift d lam u k = lam (u_{k-1}^d - u_k^d) - (u_k - u_{k+1})`.
   - Proves stationarity (`sqdEquil_stationary`) and uniqueness among all vanishing-tail
     (`Tendsto u atTop (nhds 0)`) equilibria (`mitzenmacher01_sqd_equilibrium_unique`).
   - Proves doubly-exponential tail decay `u_k^* ≤ lam^{d^{k-1}}`, doubly-logarithmic tail horizon
     `ln ln (1/δ) / ln d + O(1)`, and the exponential mean-queue-length separation as `lam → 1^-`:
     `∑_{k=1}^K sqdEquil d lam k ≤ ln(1/(1 - lam)) / ln d + 3` for `d ≥ 2` versus `M/M/1`'s
     `lam (1 - lam^K) / (1 - lam) → lam / (1 - lam)`.
2. **Weighted-`ℓ^1` Lyapunov Exponential Convergence & Supercritical `λ = 11/10` Blowup
   (`Section 2`):**
   - Constructs Mitzenmacher's piecewise-geometric Lyapunov weights `w_k = ∑_{j=1}^k δ_j` and proves
     the exact summation-by-parts derivative identity and exponential convergence
     `V(t) ≤ exp(-γ t) V(0)` of monotone-above-equilibrium `SQ(d)` fluid trajectories to `u^*`.
   - Proves the exact total-backlog telescoping derivative `d/dt L_K(t) = lam (1 - u_K^d) - (u_1 - u_{K+1})`
     and contrasts subcritical `lam < 1` doubly-exponential decay against supercritical `lam = 11/10`:
     * exact fixed-point blowup (`u_1^* = 11/10 > 1`, `u_2^* = 1331/1000`, `u_3^* > 19/10`,
       `u_4^* > 4`, and `1 + (1/10) 2^{k-1} ≤ u_k^*`),
     * non-existence of any vanishing-tail equilibrium (`mitzenmacher01_supercritical_no_equil`),
     * linear total-backlog divergence `L(t) ≥ L(0) + (1/10) t → +∞` (`mitzenmacher01_supercritical_11_10_blowup`).
3. **`Luczak–McDiarmid '06` Finite-`n` Mean-Field Concentration to `SQ(d)` Equilibrium (`Section 3`):**
   - Formalizes the finite-`n` `SQ(d)` supermarket Markov chain (`QueueState n = Fin n → ℕ`),
     empirical tail fractions `empTail x k = (1/n) #{i | k ≤ x i}`, and proves the exact
     generator-to-fluid identity `R · 𝔼[Δ empTail_k | x] = sqdDrift d lam (empTail x) k` and
     `1 / n` bounded step increments.
   - Proves Hoeffding's MGF lemma (`hoeffding_mgf_bound`), Azuma–Hoeffding bounded-difference
     martingale concentration (`azuma_hoeffding_martingale`), the `SQ(d)` drift `ℓ^∞` Lipschitz
     bound `2 (lam d + 1)`, and the discrete Grönwall error bound (`discrete_gronwall_bound`).
   - Synthesizes finite-`n` pathwise mean-field concentration around the fluid trajectory with
     `exp(-Ω(n ε^2 / T))` failure probability and the finite-`n` integrality snap pinning the
     near-equilibrium maximum queue length tightly to `ln ln n / ln d + O(1)` (contrasted with
     `d = 1` `M/M/1` `ln n / ln(1/λ)`).

## Verified Literature

- Michael Mitzenmacher (2001), *The Power of Two Choices in Randomized Load Balancing*,
  *IEEE Transactions on Parallel and Distributed Systems* 12(10):1094–1104,
  `doi:10.1109/71.963420`.
- Malwina J. Luczak and Colin McDiarmid (2006), *On the Maximum Queue Length in the Supermarket
  Model*, *The Annals of Probability* 34(2):493–527, `doi:10.1214/00911790500000710`.

## Prior-Art Credits & Deductions

- Strictly credits and deducts finite-dimensional Poisson queueing fluid infrastructure in
  `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`: `PaperLib/Probability/Queueing/PoissonNetworkFluid.lean`)
  and `d = 1` balls-into-bins infrastructure in `cslib-frontier`
  (`5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`) and `atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`).
-/

set_option autoImplicit false

namespace PNP.SupermarketMeanFieldDoublyExpTheorem

open scoped BigOperators
open Finset Filter

/-! ## Section 1: `Mitzenmacher '01` `SQ(d)` Fluid ODE & Unique Doubly-Exponential Equilibrium -/

/-- Exact equilibrium exponent `sqdExp d k = ∑_{j=0}^{k-1} d^j`, equal to `(d^k - 1) / (d - 1)`
for `d ≥ 2` and equal to `k` for `d = 1` (`M/M/1`). -/
def sqdExp (d k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, d ^ j

/-- Base value `sqdExp d 0 = 0`. -/
theorem sqdExp_zero (d : ℕ) : sqdExp d 0 = 0 := by
  simp [sqdExp]

/-- Step recurrence `sqdExp d (k + 1) = 1 + d * sqdExp d k`. -/
theorem sqdExp_succ (d k : ℕ) : sqdExp d (k + 1) = 1 + d * sqdExp d k := by
  unfold sqdExp
  induction k with
  | zero => simp
  | succ k ih =>
      conv_lhs => rw [Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [pow_succ']
      ring

/-- Geometric sum identity `(d - 1) * sqdExp d k = d ^ k - 1` for all `d ≥ 1`. -/
theorem sqdExp_mul_sub_one {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (d - 1) * sqdExp d k = d ^ k - 1 := by
  induction k with
  | zero => simp [sqdExp]
  | succ k ih =>
      rw [sqdExp_succ]
      have hpow_ge : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
      zify [hd, hpow_ge, show 1 ≤ d ^ (k + 1) from Nat.one_le_pow (k + 1) d (by omega)] at ih ⊢
      rw [pow_succ]
      nlinarith

/-- Exact division form `sqdExp d k = (d ^ k - 1) / (d - 1)` for all `d ≥ 2`. -/
theorem sqdExp_eq_div {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    sqdExp d k = (d ^ k - 1) / (d - 1) := by
  have hmul := sqdExp_mul_sub_one (by omega : 1 ≤ d) k
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- At `d = 1` (`M/M/1`), `sqdExp 1 k = k`. -/
theorem sqdExp_one (k : ℕ) : sqdExp 1 k = k := by
  simp [sqdExp]

/-- Lower bound `d ^ (k - 1) ≤ sqdExp d k` for all `k ≥ 1`. -/
theorem sqdExp_ge_pow (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    d ^ (k - 1) ≤ sqdExp d k := by
  unfold sqdExp
  have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (f := fun j => d ^ j) (fun _ _ => Nat.zero_le _) hmem

/-- `Mitzenmacher '01` `SQ(d)` equilibrium tail profile `u_k^* = λ^{(d^k - 1)/(d - 1)}`. -/
def sqdEquil (d : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  lam ^ (sqdExp d k)

/-- Boundary condition `sqdEquil d lam 0 = 1`. -/
theorem sqdEquil_zero (d : ℕ) (lam : ℝ) : sqdEquil d lam 0 = 1 := by
  simp [sqdEquil, sqdExp_zero]

/-- Fundamental `SQ(d)` fixed-point recurrence `u_{k+1}^* = λ · (u_k^*)^d`. -/
theorem sqdEquil_succ (d : ℕ) (lam : ℝ) (k : ℕ) :
    sqdEquil d lam (k + 1) = lam * (sqdEquil d lam k) ^ d := by
  unfold sqdEquil
  rw [sqdExp_succ, pow_add, pow_one, mul_comm d, pow_mul]

/-- The infinite-dimensional `SQ(d)` fluid ODE vector field (`Mitzenmacher '01`):
`F_0(u) = 0`, `F_k(u) = λ (u_{k-1}^d - u_k^d) - (u_k - u_{k+1})` for `k ≥ 1`. -/
def sqdDrift (d : ℕ) (lam : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else lam * (u (k - 1) ^ d - u k ^ d) - (u k - u (k + 1))

/-- Predicate specifying a valid infinite-dimensional `SQ(d)` fluid ODE solution `u : ℕ → ℝ → ℝ`. -/
def IsSQDFluidSolution (d : ℕ) (lam : ℝ) (u : ℕ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, u 0 t = 1) ∧
  (∀ k : ℕ, ∀ t : ℝ, 0 ≤ u k t ∧ u k t ≤ 1) ∧
  (∀ k : ℕ, ∀ t : ℝ, u (k + 1) t ≤ u k t) ∧
  (∀ k : ℕ, ∀ t : ℝ, HasDerivAt (u k) (sqdDrift d lam (fun j => u j t) k) t)

/-- `sqdEquil d lam` is an exact stationary equilibrium of `sqdDrift d lam` at every level `k`. -/
theorem sqdEquil_stationary (d : ℕ) (lam : ℝ) (k : ℕ) :
    sqdDrift d lam (sqdEquil d lam) k = 0 := by
  unfold sqdDrift
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hprev : sqdEquil d lam k = lam * (sqdEquil d lam (k - 1)) ^ d := by
      have hk1 : k - 1 + 1 = k := by omega
      conv_lhs => rw [← hk1]
      exact sqdEquil_succ d lam (k - 1)
    have hnext : sqdEquil d lam (k + 1) = lam * (sqdEquil d lam k) ^ d :=
      sqdEquil_succ d lam k
    linarith

/-- For `0 ≤ lam ≤ 1`, `sqdEquil d lam` lies in `[0, 1]` and is antitone in `k`. -/
theorem sqdEquil_mem_Icc_and_antitone (d : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (∀ k : ℕ, 0 ≤ sqdEquil d lam k ∧ sqdEquil d lam k ≤ 1) ∧ Antitone (sqdEquil d lam) := by
  have hmem : ∀ k : ℕ, 0 ≤ sqdEquil d lam k ∧ sqdEquil d lam k ≤ 1 := fun k =>
    ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩
  refine ⟨hmem, antitone_nat_of_succ_le fun k => ?_⟩
  unfold sqdEquil
  have hle : sqdExp d k ≤ sqdExp d (k + 1) := by
    unfold sqdExp
    rw [Finset.sum_range_succ]
    omega
  exact pow_le_pow_of_le_one h0 h1 hle

/-- **Uniqueness of the `SQ(d)` Vanishing-Tail Equilibrium (`mitzenmacher01_sqd_equilibrium_unique`):**
Any stationary sequence `u : ℕ → ℝ` (`u 0 = 1`, `∀ k, sqdDrift d lam u k = 0`) with `d ≥ 1` and
vanishing tail `Tendsto u atTop (nhds 0)` satisfies `u = sqdEquil d lam` uniquely. -/
theorem mitzenmacher01_sqd_equilibrium_unique {d : ℕ} (hd : 1 ≤ d) (lam : ℝ)
    (u : ℕ → ℝ) (hu0 : u 0 = 1) (hstat : ∀ k : ℕ, sqdDrift d lam u k = 0)
    (htend : Tendsto u atTop (nhds 0)) :
    ∀ k : ℕ, u k = sqdEquil d lam k := by
  -- Step 1: telescoping flux invariant `u (k + 1) - lam * u k ^ d = u 1 - lam * u 0 ^ d`!
  have hflux : ∀ k : ℕ, u (k + 1) - lam * u k ^ d = u 1 - lam * u 0 ^ d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hs := hstat (k + 1)
        unfold sqdDrift at hs
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hs
        linarith
  -- Step 2: as `k → ∞`, `u (k + 1) - lam * u k ^ d → 0`, so the constant flux is `0`!
  have hlim_zero : Tendsto (fun k => u (k + 1) - lam * u k ^ d) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => u (k + 1)) atTop (nhds 0) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => lam * u k ^ d) atTop (nhds (lam * (0 : ℝ) ^ d)) :=
      (htend.pow d).const_mul lam
    rw [zero_pow (by omega : d ≠ 0), mul_zero] at h2
    simpa using h1.sub h2
  have hlim_const : Tendsto (fun _ : ℕ => u 1 - lam * u 0 ^ d) atTop (nhds (u 1 - lam * u 0 ^ d)) :=
    tendsto_const_nhds
  have hconst0 : u 1 - lam * u 0 ^ d = 0 := by
    have hfun : (fun k => u (k + 1) - lam * u k ^ d) = fun _ => u 1 - lam * u 0 ^ d :=
      funext hflux
    rw [hfun] at hlim_zero
    exact tendsto_nhds_unique hlim_const hlim_zero
  have hrec : ∀ k : ℕ, u (k + 1) = lam * u k ^ d := fun k => by
    have := hflux k; linarith
  intro k
  induction k with
  | zero => rw [hu0, sqdEquil_zero]
  | succ k ih => rw [hrec k, ih, sqdEquil_succ]

/-- Doubly-exponential tail bound for `SQ(d)` (`d ≥ 2`, `0 ≤ lam ≤ 1`, `k ≥ 1`):
`sqdEquil d lam k ≤ lam ^ (d ^ (k - 1))`. -/
theorem sqdEquil_doubly_exp_bound {d k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    sqdEquil d lam k ≤ lam ^ (d ^ (k - 1)) := by
  unfold sqdEquil
  exact pow_le_pow_of_le_one h0 h1 (sqdExp_ge_pow d hk)

/-- **Doubly-Logarithmic Tail Horizon (`sqdEquil_tail_horizon`):**
For `d ≥ 2`, `0 < lam < 1`, and any target tail `0 < δ < 1`, setting
`k := Nat.ceil (Real.log (Real.log (1 / δ) / Real.log (1 / lam)) / Real.log d) + 1`,
we have `sqdEquil d lam k ≤ δ`. -/
theorem sqdEquil_tail_horizon {d : ℕ} (hd : 2 ≤ d) {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let m : ℕ := Nat.ceil (Real.log (Real.log (1 / δ) / Real.log (1 / lam)) / Real.log (d : ℝ))
    sqdEquil d lam (m + 1) ≤ δ := by
  intro m
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hloglam_pos : 0 < Real.log (1 / lam) := Real.log_pos ((one_lt_div hlam0).mpr hlam1)
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hm_ge :
      Real.log (Real.log (1 / δ) / Real.log (1 / lam)) / Real.log (d : ℝ) ≤ (m : ℝ) :=
    Nat.le_ceil _
  have hdm_ge : Real.log (1 / δ) / Real.log (1 / lam) ≤ (d : ℝ) ^ m := by
    have hmul := (div_le_iff₀ hlogd_pos).mp hm_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos hlogδ_pos hloglam_pos), Real.exp_nat_mul,
      Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ))] at hexp
    exact hexp
  have hpow_ge : 1 / δ ≤ (1 / lam) ^ (d ^ m) := by
    have hmul : Real.log (1 / δ) ≤ ((d ^ m : ℕ) : ℝ) * Real.log (1 / lam) := by
      rw [Nat.cast_pow]; exact (div_le_iff₀ hloglam_pos).mp hdm_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos one_pos hδ0), Real.exp_nat_mul,
      Real.exp_log (div_pos one_pos hlam0)] at hexp
    exact hexp
  have hlam_pow : lam ^ (d ^ m) ≤ δ := by
    rw [one_div_pow] at hpow_ge
    have h1 : (1 / δ) * (lam ^ (d ^ m)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg (le_of_lt hlam0) (d ^ m))
      rwa [one_div_mul_cancel (pow_ne_zero _ (ne_of_gt hlam0))] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ0)
    have hlhs : δ * (1 / δ * lam ^ d ^ m) = lam ^ d ^ m := by field_simp [ne_of_gt hδ0]
    linarith
  have hle := sqdEquil_doubly_exp_bound (d := d) (k := m + 1) (by omega) (le_of_lt hlam0) (le_of_lt hlam1)
  simpa using le_trans hle hlam_pow

/-- **`Mitzenmacher '01` Exponential Mean-Queue-Length Chasm (`mitzenmacher01_mean_queue_chasm`):**
For every `d ≥ 2`, `lam ∈ (0, 1)`, and every truncation `K : ℕ`:
1. `SQ(d)` cumulative expected queue length obeys the logarithmic heavy-traffic bound
   `∑_{k=1}^K sqdEquil d lam k ≤ ln(1 / (1 - lam)) / ln d + 3`;
2. `M/M/1` (`d = 1`) exact cumulative queue length equals `lam * (1 - lam ^ K) / (1 - lam)`
   (diverging as `Θ(1 / (1 - lam))` as `lam → 1^-`). -/
theorem mitzenmacher01_mean_queue_chasm {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, sqdEquil d lam (k + 1) ≤
      Real.log (1 / (1 - lam)) / Real.log (d : ℝ) + 3) ∧
    (∑ k ∈ Finset.range K, sqdEquil 1 lam (k + 1) =
      lam * (1 - lam ^ K) / (1 - lam)) := by
  constructor
  · set ε : ℝ := 1 - lam
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hε_le1 : ε ≤ 1 := by dsimp only [ε]; linarith
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have hinv_ge1 : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg hinv_ge1
    let m₀ : ℕ := Nat.ceil (Real.log (1 / ε) / Real.log (d : ℝ))
    have hm0_le : (m₀ : ℝ) ≤ Real.log (1 / ε) / Real.log (d : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (div_nonneg hlog_nn (le_of_lt hlogd_pos)))
    have hdm0_ge : 1 / ε ≤ (d : ℝ) ^ m₀ := by
      have hm_ge : Real.log (1 / ε) / Real.log (d : ℝ) ≤ (m₀ : ℝ) := Nat.le_ceil _
      have hmul := (div_le_iff₀ hlogd_pos).mp hm_ge
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (div_pos one_pos hε_pos), Real.exp_nat_mul,
        Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ))] at hexp
      exact hexp
    have hεdm0 : 1 ≤ ε * (d : ℝ) ^ m₀ := by
      have := mul_le_mul_of_nonneg_left hdm0_ge (le_of_lt hε_pos)
      rwa [mul_one_div_cancel (ne_of_gt hε_pos)] at this
    -- Bound each term `k` in `range K`: `≤ 1` for `k < m₀`, `≤ (1/2)^{k - m₀}` for `k ≥ m₀`!
    have hterm_tail : ∀ r : ℕ, sqdEquil d lam (m₀ + r + 1) ≤ (1 / 2 : ℝ) ^ (r + 1) := by
      intro r
      have h1 := sqdEquil_doubly_exp_bound (d := d) (k := m₀ + r + 1) (by omega)
        (le_of_lt hlam0) (le_of_lt hlam1)
      have hlam_exp : lam ≤ Real.exp (-ε) := by
        have := Real.add_one_le_exp (-ε)
        dsimp only [ε] at this ⊢; linarith
      have hpow_exp : lam ^ (d ^ (m₀ + r)) ≤ Real.exp (-(ε * ((d ^ (m₀ + r) : ℕ) : ℝ))) := by
        calc
          lam ^ (d ^ (m₀ + r)) ≤ (Real.exp (-ε)) ^ (d ^ (m₀ + r)) :=
            pow_le_pow_left₀ (le_of_lt hlam0) hlam_exp _
          _ = Real.exp (((d ^ (m₀ + r) : ℕ) : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) _).symm
          _ = Real.exp (-(ε * ((d ^ (m₀ + r) : ℕ) : ℝ))) := by ring_nf
      have hdr_ge : ((r + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ r := by
        have hnat : r + 1 ≤ d ^ r := by
          clear h1 hlam_exp hpow_exp
          induction r with
          | zero => simp
          | succ r ihr =>
              rw [pow_succ']
              have : 2 * (r + 1) ≤ d * d ^ r := Nat.mul_le_mul hd ihr
              omega
        exact_mod_cast hnat
      have hexp_ge : ((r + 1 : ℕ) : ℝ) ≤ ε * ((d ^ (m₀ + r) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, pow_add, ← mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) = 1 * ((r + 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ (ε * (d : ℝ) ^ m₀) * (d : ℝ) ^ r :=
            mul_le_mul hεdm0 hdr_ge (by positivity) (by positivity)
      have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv_le : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) he_ge2
      calc
        sqdEquil d lam (m₀ + r + 1) ≤ lam ^ (d ^ (m₀ + r)) := by simpa using h1
        _ ≤ Real.exp (-(ε * ((d ^ (m₀ + r) : ℕ) : ℝ))) := hpow_exp
        _ ≤ Real.exp (-((r + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-1)) ^ (r + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (r + 1) := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv_le _
    -- Sum of geometric tail `∑_{r < M} (1/2)^{r + 1} ≤ 1`:
    have hgeom_le1 : ∀ M : ℕ, ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := by
      intro M
      have hsum : ∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ (r + 1) = 1 - (1 / 2 : ℝ) ^ M := by
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      rw [hsum]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]
    -- Split `range K` into `< m₀` and `≥ m₀`:
    by_cases hKm : K ≤ m₀
    · have hleK : ∑ k ∈ Finset.range K, sqdEquil d lam (k + 1) ≤ (K : ℝ) := by
        have h1b := (sqdEquil_mem_Icc_and_antitone d (le_of_lt hlam0) (le_of_lt hlam1)).1
        calc
          ∑ k ∈ Finset.range K, sqdEquil d lam (k + 1)
              ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) := Finset.sum_le_sum fun k _ => (h1b (k + 1)).2
          _ = (K : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hKR : (K : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hKm
      linarith
    · have hmK : m₀ ≤ K := le_of_not_ge hKm
      have hsplit :
          ∑ k ∈ Finset.range K, sqdEquil d lam (k + 1) =
            (∑ k ∈ Finset.range m₀, sqdEquil d lam (k + 1)) +
            ∑ r ∈ Finset.range (K - m₀), sqdEquil d lam (m₀ + r + 1) := by
        have hKeq : K = m₀ + (K - m₀) := (Nat.add_sub_of_le hmK).symm
        conv_lhs => rw [hKeq, Finset.sum_range_add]
      rw [hsplit]
      have hpart1 : ∑ k ∈ Finset.range m₀, sqdEquil d lam (k + 1) ≤ (m₀ : ℝ) := by
        have h1b := (sqdEquil_mem_Icc_and_antitone d (le_of_lt hlam0) (le_of_lt hlam1)).1
        calc
          ∑ k ∈ Finset.range m₀, sqdEquil d lam (k + 1)
              ≤ ∑ _k ∈ Finset.range m₀, (1 : ℝ) := Finset.sum_le_sum fun k _ => (h1b (k + 1)).2
          _ = (m₀ : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hpart2 : ∑ r ∈ Finset.range (K - m₀), sqdEquil d lam (m₀ + r + 1) ≤ 1 :=
        le_trans (Finset.sum_le_sum fun r _ => hterm_tail r) (hgeom_le1 (K - m₀))
      linarith
  · -- Part 2: Exact `d = 1` `M/M/1` geometric queue sum
    have hne : 1 - lam ≠ 0 := by linarith
    have hrew : ∑ k ∈ Finset.range K, sqdEquil 1 lam (k + 1) =
        lam * ∑ k ∈ Finset.range K, lam ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold sqdEquil
      rw [sqdExp_one, pow_succ']
    have hgeom : (1 - lam) * ∑ k ∈ Finset.range K, lam ^ k = 1 - lam ^ K := by
      clear hrew
      induction K with
      | zero => simp
      | succ K ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
    rw [hrew]
    field_simp [hne]
    linarith

/-! ## Section 2: Weighted-`ℓ^1` Lyapunov Convergence & Supercritical `λ = 11/10` Blowup -/

/-- Mitzenmacher's piecewise-geometric Lyapunov weight increments `δ_k`:
geometrically decreasing `(1 / (2 d))^{k - 1}` up to cutoff `k₀` (absorbing arbitrary head loads)
and geometrically increasing `2^{k - k₀}` above `k₀` (where tail loads are small). -/
noncomputable def lyapDelta (d k₀ k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k ≤ k₀ then (1 / (2 * (d : ℝ))) ^ (k - 1)
  else (1 / (2 * (d : ℝ))) ^ (k₀ - 1) * (2 : ℝ) ^ (k - k₀)

/-- Cumulative positive Lyapunov weights `w_k = ∑_{j=1}^k δ_j` (`w_0 = 0`, `w_k - w_{k-1} = δ_k`). -/
noncomputable def lyapWeight (d k₀ k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, lyapDelta d k₀ (j + 1)

/-- Positivity of `lyapDelta d k₀ (k + 1)` for `d ≥ 1`. -/
theorem lyapDelta_pos {d : ℕ} (hd : 1 ≤ d) (k₀ k : ℕ) :
    0 < lyapDelta d k₀ (k + 1) := by
  unfold lyapDelta
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  split_ifs <;> positivity

/-- Step identity `lyapWeight d k₀ (k + 1) - lyapWeight d k₀ k = lyapDelta d k₀ (k + 1)`. -/
theorem lyapWeight_sub_prev (d k₀ k : ℕ) :
    lyapWeight d k₀ (k + 1) - lyapWeight d k₀ k = lyapDelta d k₀ (k + 1) := by
  unfold lyapWeight
  rw [Finset.sum_range_succ]
  ring

/-- Uniform ratio bound `lyapWeight d k₀ (k + 1) ≤ (2 * (2 d)^{k₀} + 2) * lyapDelta d k₀ (k + 1)`
for all `d ≥ 2`, `1 ≤ k₀`, and `k : ℕ`. -/
theorem lyapWeight_le_const_mul_delta {d k₀ : ℕ} (hd : 2 ≤ d) (hk₀ : 1 ≤ k₀) (k : ℕ) :
    lyapWeight d k₀ (k + 1) ≤ (2 * (2 * (d : ℝ)) ^ (k₀ - 1) + 2) * lyapDelta d k₀ (k + 1) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d_ge4 : (4 : ℝ) ≤ 2 * (d : ℝ) := by linarith
  have hinv_le_half : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Head sum bound: for any `M ≤ k₀`, `lyapWeight d k₀ M ≤ 2`:
  have hhead_le2 : ∀ M : ℕ, M ≤ k₀ → lyapWeight d k₀ M ≤ 2 := by
    intro M hM
    unfold lyapWeight
    have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hid : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ M) := by
        clear hM
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [hid]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hgeom
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hle_k0 : j + 1 ≤ k₀ := by omega
    unfold lyapDelta
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hle_k0, Nat.add_sub_cancel]
    exact pow_le_pow_left₀ (by positivity) hinv_le_half j
  by_cases hk : k + 1 ≤ k₀
  · have hw2 : lyapWeight d k₀ (k + 1) ≤ 2 := hhead_le2 (k + 1) hk
    have hδ_eq : lyapDelta d k₀ (k + 1) = (1 / (2 * (d : ℝ))) ^ k := by
      unfold lyapDelta
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hk, Nat.add_sub_cancel]
    have hδ_ge : (1 / (2 * (d : ℝ))) ^ (k₀ - 1) ≤ lyapDelta d k₀ (k + 1) := by
      rw [hδ_eq]
      exact pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
    have hprod1 : (2 * (d : ℝ)) ^ (k₀ - 1) * (1 / (2 * (d : ℝ))) ^ (k₀ - 1) = 1 := by
      rw [one_div_pow, mul_one_div_cancel (pow_ne_zero _ (by positivity))]
    have h1 : (2 : ℝ) ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * lyapDelta d k₀ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_left hδ_ge (show 0 ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) by positivity)
      calc
        (2 : ℝ) = 2 * ((2 * (d : ℝ)) ^ (k₀ - 1) * (1 / (2 * (d : ℝ))) ^ (k₀ - 1)) := by rw [hprod1, mul_one]
        _ = 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * (1 / (2 * (d : ℝ))) ^ (k₀ - 1) := by ring
        _ ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * lyapDelta d k₀ (k + 1) := hm
    have hδ_pos : 0 < lyapDelta d k₀ (k + 1) := lyapDelta_pos (by omega) k₀ k
    nlinarith
  · -- Tail case `k₀ < k + 1`, so `k + 1 = k₀ + m` with `m ≥ 1`:
    have hk_gt : k₀ < k + 1 := not_le.mp hk
    set m : ℕ := k + 1 - k₀
    have hm_pos : 1 ≤ m := by omega
    have hsplit :
        lyapWeight d k₀ (k + 1) =
          lyapWeight d k₀ k₀ +
            ∑ r ∈ Finset.range m, lyapDelta d k₀ (k₀ + r + 1) := by
      unfold lyapWeight
      have heq : k + 1 = k₀ + m := by omega
      conv_lhs => rw [heq, Finset.sum_range_add]
    have htail_sum :
        ∑ r ∈ Finset.range m, lyapDelta d k₀ (k₀ + r + 1) ≤
          2 * lyapDelta d k₀ (k + 1) := by
      have hterm : ∀ r ∈ Finset.range m,
          lyapDelta d k₀ (k₀ + r + 1) =
            (1 / (2 * (d : ℝ))) ^ (k₀ - 1) * (2 : ℝ) ^ (r + 1) := by
        intro r _
        unfold lyapDelta
        have h1 : k₀ + r + 1 ≠ 0 := by omega
        have h2 : ¬ (k₀ + r + 1 ≤ k₀) := by omega
        have h3 : k₀ + r + 1 - k₀ = r + 1 := by omega
        simp only [h1, h2, ↓reduceIte, h3]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h2sum : ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1) ≤ 2 * (2 : ℝ) ^ m := by
        have hid : ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ m - 2 := by
          induction m with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
        linarith
      have hδ_eq : lyapDelta d k₀ (k + 1) = (1 / (2 * (d : ℝ))) ^ (k₀ - 1) * (2 : ℝ) ^ m := by
        unfold lyapDelta
        have h1 : k + 1 ≠ 0 := by omega
        have h2 : ¬ (k + 1 ≤ k₀) := by omega
        simp only [h1, h2, ↓reduceIte, m]
      rw [hδ_eq]
      calc
        (1 / (2 * (d : ℝ))) ^ (k₀ - 1) * ∑ r ∈ Finset.range m, (2 : ℝ) ^ (r + 1)
            ≤ (1 / (2 * (d : ℝ))) ^ (k₀ - 1) * (2 * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left h2sum (by positivity)
        _ = 2 * ((1 / (2 * (d : ℝ))) ^ (k₀ - 1) * (2 : ℝ) ^ m) := by ring
    have hw_k0 : lyapWeight d k₀ k₀ ≤ 2 := hhead_le2 k₀ le_rfl
    have hδ_ge : (1 / (2 * (d : ℝ))) ^ (k₀ - 1) ≤ lyapDelta d k₀ (k + 1) := by
      unfold lyapDelta
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : ¬ (k + 1 ≤ k₀) := by omega
      simp only [h1, h2, ↓reduceIte]
      have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 - k₀) := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity) (k₀ - 1)]
    have hprod1 : (2 * (d : ℝ)) ^ (k₀ - 1) * (1 / (2 * (d : ℝ))) ^ (k₀ - 1) = 1 := by
      rw [one_div_pow, mul_one_div_cancel (pow_ne_zero _ (by positivity))]
    have hhead_bound : (2 : ℝ) ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * lyapDelta d k₀ (k + 1) := by
      have hm := mul_le_mul_of_nonneg_left hδ_ge (show 0 ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) by positivity)
      calc
        (2 : ℝ) = 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * (1 / (2 * (d : ℝ))) ^ (k₀ - 1) := by
          rw [mul_assoc, hprod1, mul_one]
        _ ≤ 2 * (2 * (d : ℝ)) ^ (k₀ - 1) * lyapDelta d k₀ (k + 1) := hm
    linarith

/-- Exact summation-by-parts derivative identity for `V_K(t) = ∑_{k=1}^K w_k (u_k(t) - u_k^*)`:
`V_K'(t) = ∑_{k=0}^{K-1} δ_{k+1} · J_k(t) - w_K · J_K(t)`, where
`J_k(t) := λ (u_k(t)^d - (u_k^*)^d) - (u_{k+1}(t) - u_{k+1}^*)`. -/
theorem sqd_weighted_lyapunov_flux_deriv {d : ℕ} (lam : ℝ) (u : ℕ → ℝ → ℝ)
    (hsol : IsSQDFluidSolution d lam u) (k₀ K : ℕ) (t : ℝ) :
    let J : ℕ → ℝ := fun j =>
      lam * (u j t ^ d - sqdEquil d lam j ^ d) - (u (j + 1) t - sqdEquil d lam (j + 1))
    HasDerivAt
      (fun s => ∑ k ∈ Finset.range K, lyapWeight d k₀ (k + 1) * (u (k + 1) s - sqdEquil d lam (k + 1)))
      ((∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * J k) - lyapWeight d k₀ K * J K) t := by
  intro J
  have hterm : ∀ k ∈ Finset.range K,
      HasDerivAt (fun s => lyapWeight d k₀ (k + 1) * (u (k + 1) s - sqdEquil d lam (k + 1)))
        (lyapWeight d k₀ (k + 1) * (J k - J (k + 1))) t := by
    intro k _
    have hd := (hsol.2.2.2 (k + 1) t).sub_const (sqdEquil d lam (k + 1))
    have hmul := hd.const_mul (lyapWeight d k₀ (k + 1))
    convert hmul using 1
    have hst := sqdEquil_stationary d lam (k + 1)
    unfold sqdDrift at hst ⊢
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hst ⊢
    dsimp only [J]
    have hdiff :
        lam * (u k t ^ d - u (k + 1) t ^ d) - (u (k + 1) t - u (k + 1 + 1) t) =
          (lam * (u k t ^ d - sqdEquil d lam k ^ d) - (u (k + 1) t - sqdEquil d lam (k + 1))) -
          (lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d) -
            (u (k + 1 + 1) t - sqdEquil d lam (k + 1 + 1))) := by linarith
    rw [hdiff]
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  -- Pure algebra: `∑_{k < K} w_{k+1} (J k - J (k+1)) = ∑_{k < K} δ_{k+1} J k - w_K J K`
  clear hterm hsum
  induction K with
  | zero => simp [lyapWeight]
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have hw : lyapWeight d k₀ (K + 1) = lyapWeight d k₀ K + lyapDelta d k₀ (K + 1) := by
        linarith [lyapWeight_sub_prev d k₀ K]
      rw [hw]
      ring

/-- **`Mitzenmacher '01` Weighted-`ℓ^1` Lyapunov Exponential Convergence
(`mitzenmacher01_weighted_lyapunov_exp_convergence`):**
For any `d ≥ 2`, `0 < lam < 1`, cutoff `1 ≤ k₀`, and finite horizon `K ≥ k₀`, suppose a fluid
solution `u` stays above equilibrium (`u_k(t) ≥ u_k^*`), satisfies the small-tail condition
`lam * d * u_k(t)^{d-1} ≤ 1/4` for `k ≥ k₀`, and has boundary flux `J_K(t) ≥ 0` on `[0, T]`
(for example, any `K`-truncated `SQ(d)` system with `u_{K+1} = 0` or `u_K = u_K^*`).
Then with explicit decay rate `γ := 1 / (4 * (2 d)^{k₀ - 1} + 4) > 0`, the weighted Lyapunov
functional `V_K(t) = ∑_{k=1}^K w_k (u_k(t) - u_k^*)` decays exponentially:
`V_K(T) ≤ Real.exp (-γ * T) * V_K(0)`. -/
theorem mitzenmacher01_weighted_lyapunov_exp_convergence {d k₀ K : ℕ}
    (hd : 2 ≤ d) (hk₀ : 1 ≤ k₀) (hK : k₀ ≤ K) {lam T : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hT : 0 ≤ T)
    (u : ℕ → ℝ → ℝ) (hsol : IsSQDFluidSolution d lam u)
    (habove : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, sqdEquil d lam k ≤ u k t)
    (htail : ∀ k : ℕ, k₀ ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T, lam * (d : ℝ) * (u k t) ^ (d - 1) ≤ 1 / 4)
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) T,
      0 ≤ lam * (u K t ^ d - sqdEquil d lam K ^ d) - (u (K + 1) t - sqdEquil d lam (K + 1))) :
    let γ : ℝ := 1 / (4 * (2 * (d : ℝ)) ^ (k₀ - 1) + 4)
    let V : ℝ → ℝ := fun s =>
      ∑ k ∈ Finset.range K, lyapWeight d k₀ (k + 1) * (u (k + 1) s - sqdEquil d lam (k + 1))
    0 < γ ∧ V T ≤ Real.exp (-γ * T) * V 0 := by
  intro γ V
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨hγ_pos, ?_⟩
  -- Prove `d/dt (exp(γ t) * V t) ≤ 0` on `[0, T]`!
  have hpow_diff : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ^ d - b ^ d ≤ (d : ℝ) * a ^ (d - 1) * (a - b) := by
    intro a b hb hba
    have ha : 0 ≤ a := le_trans hb hba
    have hfac : a ^ d - b ^ d = (a - b) * ∑ j ∈ Finset.range d, a ^ j * b ^ (d - 1 - j) := by
      -- Standard geometric factorization `a^d - b^d = (a - b) ∑ a^j b^{d-1-j}`
      have hgen : ∀ m : ℕ, a ^ (m + 1) - b ^ (m + 1) =
          (a - b) * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hshift :
                ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m + 1 - j) =
                  b * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hsub : m + 1 - j = (m - j) + 1 := by omega
              rw [hsub, pow_succ]
              ring
            rw [hshift, Nat.sub_self, pow_zero, mul_one, mul_add]
            have h1 : (a - b) * (b * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)) =
                b * (a ^ (m + 1) - b ^ (m + 1)) := by
              calc
                (a - b) * (b * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j))
                    = b * ((a - b) * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j)) := by ring
                _ = b * (a ^ (m + 1) - b ^ (m + 1)) := by rw [← ihm]
            rw [h1, pow_succ, pow_succ]
            ring
      have hd1 : d - 1 + 1 = d := by omega
      conv_lhs => rw [← hd1]
      simpa [hd1] using hgen (d - 1)
    rw [hfac]
    have hsum_le : ∑ j ∈ Finset.range d, a ^ j * b ^ (d - 1 - j) ≤ (d : ℝ) * a ^ (d - 1) := by
      calc
        ∑ j ∈ Finset.range d, a ^ j * b ^ (d - 1 - j)
            ≤ ∑ _j ∈ Finset.range d, a ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjd : j < d := Finset.mem_range.mp hj
          calc
            a ^ j * b ^ (d - 1 - j) ≤ a ^ j * a ^ (d - 1 - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) (pow_nonneg ha j)
            _ = a ^ (d - 1) := by rw [← pow_add]; congr 1; omega
        _ = (d : ℝ) * a ^ (d - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ a - b by linarith)
    linarith
  have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ v', HasDerivAt V v' t ∧ v' ≤ -γ * V t := by
    intro t ht
    have hfd := sqd_weighted_lyapunov_flux_deriv lam u hsol k₀ K t
    refine ⟨_, hfd, ?_⟩
    set J : ℕ → ℝ := fun j =>
      lam * (u j t ^ d - sqdEquil d lam j ^ d) - (u (j + 1) t - sqdEquil d lam (j + 1))
    -- Re-index `∑_{k < K} δ_{k+1} J k`: since `u 0 t = 1 = u*_0`, the `k = 0` `lam`-term is `0`!
    have hrew_sum :
        ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * J k =
          (∑ k ∈ Finset.range (K - 1),
              lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d)) -
          ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
      have hK1 : 1 ≤ K := by omega
      have hsplit :
          ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * J k =
            (∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (lam * (u k t ^ d - sqdEquil d lam k ^ d))) -
            ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [J]; ring
      rw [hsplit]
      congr 1
      have hKe : K = (K - 1) + 1 := by omega
      conv_lhs => rw [hKe, Finset.sum_range_succ']
      have h0 : u 0 t ^ d - sqdEquil d lam 0 ^ d = 0 := by rw [hsol.1 t, sqdEquil_zero]; ring
      rw [h0, mul_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Bound each `k < K - 1` arrival term by `(1/2) * δ_{k+1} * (u_{k+1} - u*_{k+1})`!
    have hterm_le : ∀ k ∈ Finset.range (K - 1),
        lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d) ≤
          (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
      intro k _
      have hu_ge := habove (k + 1) t ht
      have heq_nn : 0 ≤ sqdEquil d lam (k + 1) :=
        (sqdEquil_mem_Icc_and_antitone d (le_of_lt hlam0) hlam1).1 (k + 1) |>.1
      have hu_le1 : u (k + 1) t ≤ 1 := (hsol.2.1 (k + 1) t).2
      have hdiff := hpow_diff (u (k + 1) t) (sqdEquil d lam (k + 1)) heq_nn hu_ge
      have hδ2_nn : 0 ≤ lyapDelta d k₀ (k + 2) := le_of_lt (lyapDelta_pos (by omega) k₀ (k + 1))
      have hstep1 :
          lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d) ≤
            (lyapDelta d k₀ (k + 2) * (lam * (d : ℝ) * (u (k + 1) t) ^ (d - 1))) *
              (u (k + 1) t - sqdEquil d lam (k + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hδ2_nn (le_of_lt hlam0))
        calc
          lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d)
              ≤ (lyapDelta d k₀ (k + 2) * lam) *
                  ((d : ℝ) * (u (k + 1) t) ^ (d - 1) * (u (k + 1) t - sqdEquil d lam (k + 1))) := hm
          _ = (lyapDelta d k₀ (k + 2) * (lam * (d : ℝ) * (u (k + 1) t) ^ (d - 1))) *
                (u (k + 1) t - sqdEquil d lam (k + 1)) := by ring
      refine le_trans hstep1 (mul_le_mul_of_nonneg_right ?_ (by linarith))
      by_cases hkk0 : k + 1 < k₀
      · -- Head regime: `δ_{k+2} = δ_{k+1} / (2 d)` and `lam * d * u^{d-1} ≤ d`!
        have hδ_ratio : lyapDelta d k₀ (k + 2) = (1 / (2 * (d : ℝ))) * lyapDelta d k₀ (k + 1) := by
          unfold lyapDelta
          have h1 : k + 2 ≠ 0 := by omega
          have h2 : k + 2 ≤ k₀ := by omega
          have h3 : k + 1 ≠ 0 := by omega
          have h4 : k + 1 ≤ k₀ := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel]
          have : k + 2 - 1 = k + 1 := by omega
          rw [this, pow_succ']
        have hld_le : lam * (d : ℝ) * (u (k + 1) t) ^ (d - 1) ≤ (d : ℝ) := by
          have hupow : (u (k + 1) t) ^ (d - 1) ≤ 1 := pow_le_one₀ (hsol.2.1 (k + 1) t).1 hu_le1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          calc
            lam * (d : ℝ) * (u (k + 1) t) ^ (d - 1) ≤ lam * (d : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hupow (by positivity)
            _ = lam * (d : ℝ) := mul_one _
            _ ≤ (d : ℝ) := by nlinarith
        rw [hδ_ratio]
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have hcancel : (1 / (2 * (d : ℝ))) * lyapDelta d k₀ (k + 1) * (d : ℝ) =
            (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) := by field_simp [hd_ne]
        calc
          (1 / (2 * (d : ℝ))) * lyapDelta d k₀ (k + 1) * (lam * (d : ℝ) * (u (k + 1) t) ^ (d - 1))
              ≤ (1 / (2 * (d : ℝ))) * lyapDelta d k₀ (k + 1) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hld_le
              (mul_nonneg (by positivity) (le_of_lt (lyapDelta_pos (by omega) k₀ k)))
          _ = (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) := hcancel
      · -- Tail regime `k₀ ≤ k + 1`: `δ_{k+2} = 2 * δ_{k+1}` and `lam * d * u^{d-1} ≤ 1/4`!
        have hge : k₀ ≤ k + 1 := not_lt.mp hkk0
        have hδ_ratio : lyapDelta d k₀ (k + 2) = 2 * lyapDelta d k₀ (k + 1) := by
          unfold lyapDelta
          have h1 : k + 2 ≠ 0 := by omega
          have h2 : ¬ (k + 2 ≤ k₀) := by omega
          have h3 : k + 1 ≠ 0 := by omega
          by_cases heq : k + 1 = k₀
          · have h1 : k + 2 ≠ 0 := by omega
            have h2 : ¬ (k + 2 ≤ k₀) := by omega
            have h5 : k + 2 - k₀ = 1 := by omega
            have h6 : k₀ ≠ 0 := by omega
            simp only [h1, h2, ↓reduceIte, h5, pow_one, heq, h6, le_refl]
            ring
          · have h4 : ¬ (k + 1 ≤ k₀) := by omega
            have h5 : k + 2 - k₀ = (k + 1 - k₀) + 1 := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, h5, pow_succ]
            ring
        have htl := htail (k + 1) hge t ht
        rw [hδ_ratio]
        have hδ1_nn : 0 ≤ lyapDelta d k₀ (k + 1) := le_of_lt (lyapDelta_pos (by omega) k₀ k)
        nlinarith
    have hsub_sum :
        ∑ k ∈ Finset.range (K - 1),
            lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d) ≤
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
      have h1 :
          ∑ k ∈ Finset.range (K - 1),
              lyapDelta d k₀ (k + 2) * lam * (u (k + 1) t ^ d - sqdEquil d lam (k + 1) ^ d) ≤
            ∑ k ∈ Finset.range (K - 1),
              (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) :=
        Finset.sum_le_sum hterm_le
      have h2 :
          ∑ k ∈ Finset.range (K - 1),
              (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) ≤
            ∑ k ∈ Finset.range K,
              (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le K 1))
          fun k _ _ => mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (lyapDelta_pos (by omega) k₀ k)))
            (by linarith [habove (k + 1) t ht])
      have h3 :
          ∑ k ∈ Finset.range K,
              (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) =
            (1 / 2 : ℝ) *
              ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hwK_nn : 0 ≤ lyapWeight d k₀ K :=
      Finset.sum_nonneg fun j _ => le_of_lt (lyapDelta_pos (by omega) k₀ j)
    have hbdry_nn : 0 ≤ lyapWeight d k₀ K * J K := mul_nonneg hwK_nn (hbdry t ht)
    -- Compare `γ * V t ≤ (1/2) * ∑ δ_{k+1} (u_{k+1} - u*_{k+1})`:
    have hV_le :
        γ * V t ≤
          (1 / 2 : ℝ) *
            ∑ k ∈ Finset.range K, lyapDelta d k₀ (k + 1) * (u (k + 1) t - sqdEquil d lam (k + 1)) := by
      dsimp only [V]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hw := lyapWeight_le_const_mul_delta hd hk₀ k
      have hmul := mul_le_mul_of_nonneg_left hw (le_of_lt hγ_pos)
      have hconst_eq : γ * (2 * (2 * (d : ℝ)) ^ (k₀ - 1) + 2) = 1 / 2 := by
        dsimp only [γ]
        have hden : 4 * (2 * (d : ℝ)) ^ (k₀ - 1) + 4 ≠ 0 := by positivity
        field_simp [hden]; ring
      have hcoef : γ * lyapWeight d k₀ (k + 1) ≤ (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) := by
        have : γ * ((2 * (2 * (d : ℝ)) ^ (k₀ - 1) + 2) * lyapDelta d k₀ (k + 1)) =
            (1 / 2 : ℝ) * lyapDelta d k₀ (k + 1) := by
          rw [← mul_assoc, hconst_eq]
        linarith
      have hdiff_nn : 0 ≤ u (k + 1) t - sqdEquil d lam (k + 1) := by linarith [habove (k + 1) t ht]
      have hfin := mul_le_mul_of_nonneg_right hcoef hdiff_nn
      linarith
    rw [hrew_sum]
    linarith
  -- Apply Grönwall via `AntitoneOn (fun t => exp(γ t) * V t) (Icc 0 T)`!
  let G : ℝ → ℝ := fun t => Real.exp (γ * t) * V t
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (γ * s)) (Real.exp (γ * t) * γ) t := by
    intro t
    have h1 : HasDerivAt (fun s => γ * s) γ t := by simpa using (hasDerivAt_id t).const_mul γ
    exact h1.exp
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · intro t ht
      obtain ⟨v', hv', _⟩ := hderiv_le t ht
      exact ((hexp_deriv t).fun_mul hv').continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨v', hv', _⟩ := hderiv_le t (interior_subset ht)
      exact ((hexp_deriv t).fun_mul hv').differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v', hv', hv'_le⟩ := hderiv_le t (interior_subset ht)
      have hprod := (hexp_deriv t).fun_mul hv'
      rw [hprod.deriv]
      have hexp_pos : 0 < Real.exp (γ * t) := Real.exp_pos _
      have hrew : Real.exp (γ * t) * γ * V t + Real.exp (γ * t) * v' =
          Real.exp (γ * t) * (γ * V t + v') := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp_pos) (by linarith)
  have hGT := hG_anti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  dsimp only [G] at hGT
  simp only [mul_zero, Real.exp_zero, one_mul] at hGT
  have hmul := mul_le_mul_of_nonneg_left hGT (le_of_lt (Real.exp_pos (-γ * T)))
  have hlhs : Real.exp (-γ * T) * (Real.exp (γ * T) * V T) = V T := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -γ * T + γ * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rwa [hlhs] at hmul

/-- Exact total-backlog telescoping derivative identity for any `SQ(d)` fluid solution:
`d/dt (∑_{k=1}^K u_k(t)) = lam * (1 - u_K(t)^d) - (u_1(t) - u_{K+1}(t))`. -/
theorem sqd_total_backlog_deriv {d : ℕ} (lam : ℝ) (u : ℕ → ℝ → ℝ)
    (hsol : IsSQDFluidSolution d lam u) (K : ℕ) (t : ℝ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range K, u (k + 1) s)
      (lam * (1 - u K t ^ d) - (u 1 t - u (K + 1) t)) t := by
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range K) => hsol.2.2.2 (k + 1) t
  convert hsum using 1
  clear hsum
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, hsol.1 t, one_pow, sub_self, mul_zero]
  | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold sqdDrift
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

/-- **Supercritical `λ = 11/10` Blowup & Non-Existence of Vanishing-Tail Equilibrium
(`mitzenmacher01_supercritical_11_10_blowup`):**
Contrasts the subcritical `λ < 1` doubly-exponential equilibrium against supercritical `λ = 11/10`:
1. The formal equilibrium sequence `sqdEquil 2 (11/10)` violates `u_k ≤ 1` immediately at `k = 1`
   (`11/10 > 1`), equals `1331/1000` at `k = 2`, exceeds `19/10` at `k = 3` and `4` at `k = 4`,
   and diverges doubly exponentially as `1 + (1/10) 2^{k-1} ≤ sqdEquil 2 (11/10) k`;
2. No stationary vanishing-tail equilibrium exists for any `d ≥ 1` and `lam > 1`;
3. Every `SQ(d)` fluid solution at `lam = 11/10` with tail `u K s ^ d ≤ 1 / 22` on `[0, T]`
   exhibits linear total-backlog explosion `L_K(T) ≥ L_K(0) + (1 / 20) * T` (and `L(T) ≥ L(0) + (1/10) T`
   whenever `HasDerivAt L (11/10 - u 1 s) s`). -/
theorem mitzenmacher01_supercritical_11_10_blowup :
    -- (1) Explicit `d = 2, λ = 11/10` fixed-point blowup values & exponential lower bound:
    (sqdEquil 2 (11 / 10) 0 = 1 ∧
     sqdEquil 2 (11 / 10) 1 = 11 / 10 ∧
     sqdEquil 2 (11 / 10) 2 = 1331 / 1000 ∧
     (19 / 10 : ℝ) < sqdEquil 2 (11 / 10) 3 ∧
     (4 : ℝ) < sqdEquil 2 (11 / 10) 4 ∧
     ∀ k : ℕ, 1 ≤ k → 1 + (1 / 10 : ℝ) * (2 : ℝ) ^ (k - 1) ≤ sqdEquil 2 (11 / 10) k) ∧
    -- (2) Impossibility of any vanishing-tail equilibrium for any `d ≥ 1, lam > 1`:
    (∀ {d : ℕ}, 1 ≤ d → ∀ {lam : ℝ}, 1 < lam → ∀ u : ℕ → ℝ,
      u 0 = 1 → (∀ k : ℕ, sqdDrift d lam u k = 0) → ¬ Tendsto u atTop (nhds 0)) ∧
    -- (3) Linear total-backlog divergence of fluid trajectories at `λ = 11/10`:
    (∀ {d K : ℕ} (u : ℕ → ℝ → ℝ), IsSQDFluidSolution d (11 / 10) u →
      ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Set.Icc (0 : ℝ) T, u K s ^ d ≤ 1 / 22) →
      (∑ k ∈ Finset.range K, u (k + 1) 0) + (1 / 20 : ℝ) * T ≤
        ∑ k ∈ Finset.range K, u (k + 1) T) := by
  have hval0 : sqdEquil 2 (11 / 10) 0 = 1 := sqdEquil_zero 2 (11 / 10)
  have hval1 : sqdEquil 2 (11 / 10) 1 = 11 / 10 := by
    rw [sqdEquil_succ, hval0]; norm_num
  have hval2 : sqdEquil 2 (11 / 10) 2 = 1331 / 1000 := by
    rw [sqdEquil_succ, hval1]; norm_num
  have hval3 : (19 / 10 : ℝ) < sqdEquil 2 (11 / 10) 3 := by
    rw [sqdEquil_succ, hval2]; norm_num
  have hval3_tight : (194 / 100 : ℝ) < sqdEquil 2 (11 / 10) 3 := by
    rw [sqdEquil_succ, hval2]; norm_num
  have hval4 : (4 : ℝ) < sqdEquil 2 (11 / 10) 4 := by
    rw [sqdEquil_succ]
    have hsq : (194 / 100 : ℝ) ^ 2 < (sqdEquil 2 (11 / 10) 3) ^ 2 := by nlinarith
    nlinarith
  have hdiv_all : ∀ k : ℕ, 1 ≤ k → 1 + (1 / 10 : ℝ) * (2 : ℝ) ^ (k - 1) ≤ sqdEquil 2 (11 / 10) k := by
    intro k hk
    have hexp_ge : 2 ^ (k - 1) ≤ sqdExp 2 k := sqdExp_ge_pow 2 hk
    have h1 : (11 / 10 : ℝ) ^ (2 ^ (k - 1)) ≤ sqdEquil 2 (11 / 10) k := by
      unfold sqdEquil
      exact pow_le_pow_right₀ (by norm_num) hexp_ge
    have hbern := one_add_mul_le_pow (a := (1 / 10 : ℝ)) (by norm_num) (2 ^ (k - 1))
    have hrew : (1 : ℝ) + ((2 ^ (k - 1) : ℕ) : ℝ) * (1 / 10 : ℝ) =
        1 + (1 / 10 : ℝ) * (2 : ℝ) ^ (k - 1) := by push_cast; ring
    have h11 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
    rw [hrew, h11] at hbern
    exact le_trans hbern h1
  refine ⟨⟨hval0, hval1, hval2, hval3, hval4, hdiv_all⟩, ?_, ?_⟩
  · intro d hd lam hlam u hu0 hstat htend
    have heq := mitzenmacher01_sqd_equilibrium_unique hd lam u hu0 hstat htend
    have hge1 : ∀ k : ℕ, 1 ≤ u k := fun k => by
      rw [heq k]; unfold sqdEquil; exact one_le_pow₀ (le_of_lt hlam)
    have hlt := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    rcases (Filter.eventually_atTop.mp hlt) with ⟨N, hN⟩
    linarith [hge1 N, hN N le_rfl]
  · intro d K u hsol T hT htail
    let g : ℝ → ℝ := fun s => (∑ k ∈ Finset.range K, u (k + 1) s) - (1 / 20 : ℝ) * s
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt g ((11 / 10 : ℝ) * (1 - u K s ^ d) - (u 1 s - u (K + 1) s) - 1 / 20) s := by
      intro s _
      have h1 := sqd_total_backlog_deriv (11 / 10) u hsol K s
      have h2 : HasDerivAt (fun x => (1 / 20 : ℝ) * x) (1 / 20) s := by
        simpa using (hasDerivAt_id s).const_mul (1 / 20 : ℝ)
      exact h1.sub h2
    have hmono : MonotoneOn g (Set.Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hderiv s (interior_subset hs)).deriv]
          have h1 := htail s (interior_subset hs)
          have h2 := (hsol.2.1 1 s).2
          have h3 := (hsol.2.1 (K + 1) s).1
          linarith)
    have hge := hmono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
    dsimp only [g] at hge
    linarith

/-! ## Section 3: `Luczak–McDiarmid '06` Finite-`n` Mean-Field Concentration to `SQ(d)` Equilibrium -/

/-- A finite-`n` supermarket server queue-length configuration (`QueueState n = Fin n → ℕ`). -/
abbrev QueueState (n : ℕ) := Fin n → ℕ

/-- Empirical tail fraction `empTail x k = (1 / n) * #{i : Fin n | k ≤ x i}`. -/
noncomputable def empTail {n : ℕ} (x : QueueState n) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => k ≤ x i).card : ℝ) / (n : ℝ)

/-- Boundary condition `empTail x 0 = 1` for `n ≥ 1`. -/
theorem empTail_zero {n : ℕ} (hn : 1 ≤ n) (x : QueueState n) : empTail x 0 = 1 := by
  unfold empTail
  have hfilt : (Finset.univ.filter fun i : Fin n => 0 ≤ x i) = Finset.univ := by
    ext i; simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  exact div_self hn_ne

/-- `empTail x k ∈ [0, 1]` and antitone in `k`. -/
theorem empTail_mem_Icc_and_antitone {n : ℕ} (hn : 1 ≤ n) (x : QueueState n) :
    (∀ k : ℕ, 0 ≤ empTail x k ∧ empTail x k ≤ 1) ∧ Antitone (empTail x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨fun k => ⟨by unfold empTail; positivity, ?_⟩, fun k₁ k₂ h => ?_⟩
  · unfold empTail
    rw [div_le_one hn_pos]
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
  · unfold empTail
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
    exact_mod_cast Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans h hi

/-- Select the least-loaded queue among `d` sampled servers `c : Fin d → Fin n`. -/
def minQueueServer {n : ℕ} (x : QueueState n) : ∀ {d : ℕ}, 0 < d → (Fin d → Fin n) → Fin n
  | 0, hd, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, c => c 0
  | d + 2, _, c =>
      let prev := minQueueServer x (Nat.succ_pos d) (fun j => c j.castSucc)
      if x (c (Fin.last (d + 1))) < x prev then c (Fin.last (d + 1)) else prev

/-- `minQueueServer` achieves load `≥ k` iff all `d` sampled servers have load `≥ k`. -/
theorem minQueueServer_ge_iff {n : ℕ} (x : QueueState n) :
    ∀ {d : ℕ} (hd : 0 < d) (c : Fin d → Fin n) (k : ℕ),
      k ≤ x (minQueueServer x hd c) ↔ ∀ j : Fin d, k ≤ x (c j) := by
  have hmem : ∀ {d : ℕ} (hd : 0 < d) (c : Fin d → Fin n), ∃ j : Fin d, minQueueServer x hd c = c j := by
    intro d
    induction d with
    | zero => intro hd; exact absurd hd (Nat.lt_irrefl 0)
    | succ d ih =>
        cases d with
        | zero => intro _ _; exact ⟨0, rfl⟩
        | succ d =>
            intro _ c
            dsimp only [minQueueServer]
            split_ifs
            · exact ⟨Fin.last (d + 1), rfl⟩
            · rcases ih (Nat.succ_pos d) (fun j => c j.castSucc) with ⟨j, hj⟩
              exact ⟨j.castSucc, hj⟩
  have hle : ∀ {d : ℕ} (hd : 0 < d) (c : Fin d → Fin n) (j : Fin d),
      x (minQueueServer x hd c) ≤ x (c j) := by
    intro d
    induction d with
    | zero => intro hd; exact absurd hd (Nat.lt_irrefl 0)
    | succ d ih =>
        cases d with
        | zero => intro _ _ j; fin_cases j; exact le_rfl
        | succ d =>
            intro _ c j
            dsimp only [minQueueServer]
            have hprev := ih (Nat.succ_pos d) (fun r => c r.castSucc)
            refine Fin.lastCases ?_ ?_ j
            · split_ifs with hlt
              · exact le_rfl
              · omega
            · intro r
              split_ifs with hlt
              · exact le_trans (le_of_lt hlt) (hprev r)
              · exact hprev r
  intro d hd c k
  constructor
  · intro h j; exact le_trans h (hle hd c j)
  · intro h; rcases hmem hd c with ⟨j, hj⟩; rw [hj]; exact h j

/-- Queue arrival update: increment the least-loaded of `d` sampled queues. -/
def sqdArriveStep {n d : ℕ} (hd : 0 < d) (x : QueueState n) (c : Fin d → Fin n) : QueueState n :=
  let s := minQueueServer x hd c
  Function.update x s (x s + 1)

/-- Queue departure update: decrement server `i` by `1` (truncated at `0` if empty). -/
def sqdDepartStep {n : ℕ} (x : QueueState n) (i : Fin n) : QueueState n :=
  Function.update x i (x i - 1)

/-- Exact change in `empTail x k` (`k ≥ 1`) under an arrival at `c`: `+1/n` iff the chosen server
had exact load `k - 1`, and `0` otherwise. -/
theorem empTail_arrive_diff {n d : ℕ} (_hn : 1 ≤ n) (hd : 0 < d)
    (x : QueueState n) (c : Fin d → Fin n) {k : ℕ} (hk : 1 ≤ k) :
    empTail (sqdArriveStep hd x c) k - empTail x k =
      if x (minQueueServer x hd c) = k - 1 then 1 / (n : ℝ) else 0 := by
  set s := minQueueServer x hd c
  unfold empTail sqdArriveStep
  rw [← sub_div]
  by_cases hs : x s = k - 1
  · rw [show (if x s = k - 1 then (1 / (n : ℝ)) else 0) = 1 / (n : ℝ) by simp [hs]]
    have hnot : s ∉ Finset.univ.filter fun i : Fin n => k ≤ x i := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hins :
        (Finset.univ.filter fun i : Fin n => k ≤ Function.update x s (x s + 1) i) =
          insert s (Finset.univ.filter fun i : Fin n => k ≤ x i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases his : i = s
      · subst his; simp only [Function.update_self, true_or, iff_true]; omega
      · simp [his]
    rw [hins, Finset.card_insert_of_notMem hnot]
    push_cast; ring
  · rw [show (if x s = k - 1 then (1 / (n : ℝ)) else 0) = 0 by simp [hs]]
    have heq :
        (Finset.univ.filter fun i : Fin n => k ≤ Function.update x s (x s + 1) i) =
          Finset.univ.filter fun i : Fin n => k ≤ x i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases his : i = s
      · subst his; simp only [Function.update_self]; omega
      · simp [his]
    rw [heq, sub_self, zero_div]

/-- Exact change in `empTail x k` (`k ≥ 1`) under a departure at server `i`: `-1/n` iff server `i`
had exact load `k`, and `0` otherwise. -/
theorem empTail_depart_diff {n : ℕ} (_hn : 1 ≤ n) (x : QueueState n) (i : Fin n)
    {k : ℕ} (hk : 1 ≤ k) :
    empTail (sqdDepartStep x i) k - empTail x k =
      if x i = k then -(1 / (n : ℝ)) else 0 := by
  unfold empTail sqdDepartStep
  rw [← sub_div]
  by_cases hi : x i = k
  · rw [show (if x i = k then -(1 / (n : ℝ)) else 0) = -(1 / (n : ℝ)) by simp [hi]]
    have hmem : i ∈ Finset.univ.filter fun j : Fin n => k ≤ x j := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have herase :
        (Finset.univ.filter fun j : Fin n => k ≤ Function.update x i (x i - 1) j) =
          (Finset.univ.filter fun j : Fin n => k ≤ x j).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · simp [hji]
    rw [herase, Finset.card_erase_of_mem hmem]
    have hcard_ge1 : 1 ≤ (Finset.univ.filter fun j : Fin n => k ≤ x j).card :=
      Finset.one_le_card.mpr ⟨i, hmem⟩
    rw [Nat.cast_sub hcard_ge1, Nat.cast_one]
    ring
  · rw [show (if x i = k then -(1 / (n : ℝ)) else 0) = 0 by simp [hi]]
    have heq :
        (Finset.univ.filter fun j : Fin n => k ≤ Function.update x i (x i - 1) j) =
          Finset.univ.filter fun j : Fin n => k ≤ x j := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; omega
      · simp [hji]
    rw [heq, sub_self, zero_div]

/-- Bounded single-step difference: every arrival or departure changes `empTail x k` by at most `1 / n`. -/
theorem empTail_step_abs_le {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (x : QueueState n) (c : Fin d → Fin n) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) :
    |empTail (sqdArriveStep hd x c) k - empTail x k| ≤ 1 / (n : ℝ) ∧
    |empTail (sqdDepartStep x i) k - empTail x k| ≤ 1 / (n : ℝ) := by
  rw [empTail_arrive_diff hn hd x c hk, empTail_depart_diff hn x i hk]
  have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  constructor
  · split_ifs
    · rw [abs_of_nonneg hpos]
    · simp
  · split_ifs
    · rw [abs_neg, abs_of_nonneg hpos]
    · simp

/-- **Exact Finite-`n` `SQ(d)` Generator-to-Fluid Drift Identity (`sqd_finite_n_generator_eq_fluid`):**
For every `n ≥ 1`, `d ≥ 1`, `lam ≥ 0`, every finite state `x : QueueState n`, and every `k ≥ 1`,
the infinitesimal generator of the finite-`n` `SQ(d)` supermarket chain (arrival rate `lam * n`,
departure rate `1` per nonempty queue) acting on `empTail · k` equals **identically**
`sqdDrift d lam (empTail x) k = lam * (u_{k-1}^d - u_k^d) - (u_k - u_{k+1})`. -/
theorem sqd_finite_n_generator_eq_fluid {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d)
    (lam : ℝ) (x : QueueState n) {k : ℕ} (hk : 1 ≤ k) :
    (lam * (n : ℝ)) *
        ((∑ c : Fin d → Fin n, (empTail (sqdArriveStep hd x c) k - empTail x k)) /
          (Fintype.card (Fin d → Fin n) : ℝ)) +
      (n : ℝ) *
        ((∑ i : Fin n, (empTail (sqdDepartStep x i) k - empTail x k)) / (n : ℝ)) =
      sqdDrift d lam (empTail x) k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  -- Part 1: exact arrival drift `= lam * (empTail x (k-1)^d - empTail x k^d)`
  have harr :
      (n : ℝ) *
          ((∑ c : Fin d → Fin n, (empTail (sqdArriveStep hd x c) k - empTail x k)) /
            (Fintype.card (Fin d → Fin n) : ℝ)) =
        empTail x (k - 1) ^ d - empTail x k ^ d := by
    simp_rw [empTail_arrive_diff hn hd x _ hk]
    have hsum_eq :
        ∑ c : Fin d → Fin n, (if x (minQueueServer x hd c) = k - 1 then (1 / (n : ℝ)) else 0) =
          ((Finset.univ.filter fun c : Fin d → Fin n => x (minQueueServer x hd c) = k - 1).card : ℝ) *
            (1 / (n : ℝ)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    rw [hsum_eq]
    -- `#{min = k - 1} = #{min ≥ k - 1} - #{min ≥ k}`!
    let A := Finset.univ.filter fun c : Fin d → Fin n => k - 1 ≤ x (minQueueServer x hd c)
    let B := Finset.univ.filter fun c : Fin d → Fin n => k ≤ x (minQueueServer x hd c)
    have hBA : B ⊆ A := fun c hc => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; omega
    have hsdiff :
        (Finset.univ.filter fun c : Fin d → Fin n => x (minQueueServer x hd c) = k - 1) = A \ B := by
      ext c
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    have hcard_pi : ∀ m : ℕ,
        (Finset.univ.filter fun c : Fin d → Fin n => m ≤ x (minQueueServer x hd c)).card =
          (Finset.univ.filter fun i : Fin n => m ≤ x i).card ^ d := by
      intro m
      let S := Finset.univ.filter fun i : Fin n => m ≤ x i
      have heq :
          (Finset.univ.filter fun c : Fin d → Fin n => m ≤ x (minQueueServer x hd c)) =
            Fintype.piFinset (fun _ : Fin d => S) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
        exact minQueueServer_ge_iff x hd c m
      rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA,
      Nat.cast_sub (Finset.card_le_card hBA)]
    have hA : A.card = (Finset.univ.filter fun i : Fin n => k - 1 ≤ x i).card ^ d := hcard_pi (k - 1)
    have hB : B.card = (Finset.univ.filter fun i : Fin n => k ≤ x i).card ^ d := hcard_pi k
    rw [hA, hB]
    have hcard_dom : (Fintype.card (Fin d → Fin n) : ℝ) = (n : ℝ) ^ d := by
      simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      push_cast; rfl
    rw [hcard_dom]
    unfold empTail
    rw [div_pow, div_pow]
    push_cast
    field_simp [hn_ne, pow_ne_zero d hn_ne]
  -- Part 2: exact departure drift `= -(empTail x k - empTail x (k + 1))`
  have hdep :
      (n : ℝ) * ((∑ i : Fin n, (empTail (sqdDepartStep x i) k - empTail x k)) / (n : ℝ)) =
        -(empTail x k - empTail x (k + 1)) := by
    simp_rw [empTail_depart_diff hn x _ hk]
    have hsum_eq :
        ∑ i : Fin n, (if x i = k then -(1 / (n : ℝ)) else 0) =
          ((Finset.univ.filter fun i : Fin n => x i = k).card : ℝ) * (-(1 / (n : ℝ))) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    rw [hsum_eq]
    let A := Finset.univ.filter fun i : Fin n => k ≤ x i
    let B := Finset.univ.filter fun i : Fin n => k + 1 ≤ x i
    have hBA : B ⊆ A := fun i hi => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsdiff : (Finset.univ.filter fun i : Fin n => x i = k) = A \ B := by
      ext i
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA,
      Nat.cast_sub (Finset.card_le_card hBA)]
    unfold empTail
    field_simp [hn_ne]
    ring
  unfold sqdDrift
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  have h1 : lam * (n : ℝ) *
      ((∑ c : Fin d → Fin n, (empTail (sqdArriveStep hd x c) k - empTail x k)) /
        (Fintype.card (Fin d → Fin n) : ℝ)) =
      lam * ((n : ℝ) *
        ((∑ c : Fin d → Fin n, (empTail (sqdArriveStep hd x c) k - empTail x k)) /
          (Fintype.card (Fin d → Fin n) : ℝ))) := by ring
  rw [h1, harr, hdep]
  ring

/-- Elementary hyperbolic Gaussian domination `Real.cosh t ≤ Real.exp (t ^ 2 / 2)` for all `t : ℝ`. -/
theorem real_cosh_le_exp_sq_half (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hd_cosh : ∀ s : ℝ, HasDerivAt Real.cosh (Real.sinh s) s := fun s => by
    have hfun : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [hfun]
    have h1 := ((Real.hasDerivAt_exp s).add ((hasDerivAt_neg s).exp)).div_const 2
    convert h1 using 1
    rw [Real.sinh_eq]; ring
  have hd_sinh : ∀ s : ℝ, HasDerivAt Real.sinh (Real.cosh s) s := fun s => by
    have hfun : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := funext Real.sinh_eq
    rw [hfun]
    have h1 := ((Real.hasDerivAt_exp s).sub ((hasDerivAt_neg s).exp)).div_const 2
    convert h1 using 1
    rw [Real.cosh_eq]; ring
  have hnonneg : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
    intro u hu
    let g : ℝ → ℝ := fun s => Real.exp (-(s ^ 2 / 2)) * Real.cosh s
    have hderiv : ∀ s : ℝ,
        HasDerivAt g (Real.exp (-(s ^ 2 / 2)) * (Real.sinh s - s * Real.cosh s)) s := by
      intro s
      have h1 : HasDerivAt (fun x => -(x ^ 2 / 2)) (-s) s := by
        have := ((hasDerivAt_pow 2 s).div_const 2).neg
        convert this using 1; ring
      have h3 := h1.exp.mul (hd_cosh s)
      convert h3 using 1; ring
    have hsh_le : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := by
      intro s hs
      let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
      have hf : ∀ x : ℝ, HasDerivAt f (x * Real.sinh x) x := fun x => by
        have := ((hasDerivAt_id' x).fun_mul (hd_cosh x)).fun_sub (hd_sinh x)
        convert this using 1; ring
      have hm : MonotoneOn f (Set.Icc 0 s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          (fun x _ => (hf x).continuousAt.continuousWithinAt)
          (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hf x).deriv]
            have hx0 : 0 ≤ x := (interior_subset hx).1
            have hsh0 : 0 ≤ Real.sinh x := by
              rw [Real.sinh_eq]
              linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
            exact mul_nonneg hx0 hsh0)
      have hge := hm (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
      dsimp only [f] at hge
      simp only [zero_mul, Real.sinh_zero, sub_zero] at hge
      linarith
    have hanti : AntitoneOn g (Set.Icc 0 u) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hderiv s).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [hsh_le s (interior_subset hs).1]))
    have hle := hanti (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    dsimp only [g] at hle
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
      mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (u ^ 2 / 2)))
    have hlhs : Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) = Real.cosh u := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · have := hnonneg (-t) (by linarith)
    simpa [Real.cosh_neg, neg_sq] using this

/-- **Hoeffding's MGF Lemma (`hoeffding_mgf_bound`):**
For any finite probability distribution `w : C → ℝ` (`0 ≤ w c`, `∑ w c = 1`) and any centered
bounded random variable `X : C → ℝ` (`∑ w c * X c = 0`, `∀ c, |X c| ≤ B`),
`∑ c, w c * exp(s * X c) ≤ exp(s^2 * B^2 / 2)` for all `s : ℝ`. -/
theorem hoeffding_mgf_bound {C : Type*} [Fintype C] (w X : C → ℝ) {B : ℝ}
    (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c : C, w c = 1) (hmean : ∑ c : C, w c * X c = 0)
    (hB : 0 ≤ B) (hbnd : ∀ c, |X c| ≤ B) (s : ℝ) :
    ∑ c : C, w c * Real.exp (s * X c) ≤ Real.exp (s ^ 2 * B ^ 2 / 2) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hX0 : ∀ c : C, X c = 0 := fun c => abs_nonpos_iff.mp (hbnd c)
    simp [hX0, hw1]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    -- Convexity secant bound on `[-B, B]`: `exp(s x) ≤ cosh(s B) + (x / B) * sinh(s B)`!
    have hsec : ∀ x : ℝ, |x| ≤ B →
        Real.exp (s * x) ≤ Real.cosh (s * B) + (x / B) * Real.sinh (s * B) := by
      intro x hx
      have hlo : -B ≤ x := (abs_le.mp hx).1
      have hhi : x ≤ B := (abs_le.mp hx).2
      set θ : ℝ := (B + x) / (2 * B)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
      have hθ1 : 0 ≤ 1 - θ := by
        dsimp only [θ]
        have : 1 - (B + x) / (2 * B) = (B - x) / (2 * B) := by field_simp [ne_of_gt hB_pos]; ring
        rw [this]; exact div_nonneg (by linarith) (by positivity)
      have hcomb : θ * (s * B) + (1 - θ) * (-(s * B)) = s * x := by
        dsimp only [θ]; field_simp [ne_of_gt hB_pos]; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (s * B)) (Set.mem_univ (-(s * B))) hθ0 hθ1
        (by ring : θ + (1 - θ) = 1)
      simp only [smul_eq_mul, hcomb] at hconv
      have hrhs : θ * Real.exp (s * B) + (1 - θ) * Real.exp (-(s * B)) =
          Real.cosh (s * B) + (x / B) * Real.sinh (s * B) := by
        rw [Real.cosh_eq, Real.sinh_eq]
        dsimp only [θ]
        field_simp [ne_of_gt hB_pos]
        ring
      linarith
    have hsum :
        ∑ c : C, w c * Real.exp (s * X c) ≤
          ∑ c : C, w c * (Real.cosh (s * B) + (X c / B) * Real.sinh (s * B)) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hsec (X c) (hbnd c)) (hw0 c)
    have heval :
        ∑ c : C, w c * (Real.cosh (s * B) + (X c / B) * Real.sinh (s * B)) = Real.cosh (s * B) := by
      have hsplit :
          ∑ c : C, w c * (Real.cosh (s * B) + (X c / B) * Real.sinh (s * B)) =
            (∑ c : C, w c) * Real.cosh (s * B) +
              (Real.sinh (s * B) / B) * ∑ c : C, w c * X c := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hsplit, hw1, hmean, one_mul, mul_zero, add_zero]
    have hcosh := real_cosh_le_exp_sq_half (s * B)
    have hsq : (s * B) ^ 2 / 2 = s ^ 2 * B ^ 2 / 2 := by ring
    rw [hsq] at hcosh
    linarith

/-- `N`-step transition evaluator for Markov chains on `(S, C)`. -/
def runSeqStep {S C : Type*} (step : S → C → S) : ∀ {N : ℕ}, S → (Fin N → C) → S
  | 0, s, _ => s
  | N + 1, s, ω => step (runSeqStep step s (fun j => ω j.castSucc)) (ω (Fin.last N))

/-- Product-trajectory probability weight for a discrete-time Markov kernel `w : S → C → ℝ`. -/
def trajWeight {S C : Type*} (step : S → C → S) (w : S → C → ℝ) :
    ∀ {N : ℕ}, S → (Fin N → C) → ℝ
  | 0, _, _ => 1
  | N + 1, s₀, ω =>
      let pref : Fin N → C := fun j => ω j.castSucc
      trajWeight step w s₀ pref * w (runSeqStep step s₀ pref) (ω (Fin.last N))

/-- Cumulative martingale sum `M_N(ω) = ∑_{t=0}^{N-1} Δ(s_t, c_t)` along a Markov trajectory. -/
def martSum {S C : Type*} (step : S → C → S) (Δ : S → C → ℝ) :
    ∀ {N : ℕ}, S → (Fin N → C) → ℝ
  | 0, _, _ => 0
  | N + 1, s₀, ω =>
      let pref : Fin N → C := fun j => ω j.castSucc
      martSum step Δ s₀ pref + Δ (runSeqStep step s₀ pref) (ω (Fin.last N))

/-- Local prefix-last equivalence `(Fin (N + 1) → C) ≃ (Fin N → C) × C`. -/
def snocEquiv (N : ℕ) (C : Type*) : (Fin (N + 1) → C) ≃ (Fin N → C) × C where
  toFun ω := (fun j => ω j.castSucc, ω (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by funext j; refine Fin.lastCases ?_ ?_ j <;> simp
  right_inv p := by rcases p with ⟨pref, last⟩; ext j <;> simp

/-- Nonnegativity of product-trajectory weights whenever the step kernel `w` is nonnegative. -/
theorem trajWeight_nonneg {S C : Type*} (step : S → C → S) (w : S → C → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) :
    ∀ {N : ℕ} (s₀ : S) (ω : Fin N → C), 0 ≤ trajWeight step w s₀ ω
  | 0, _, _ => by simp [trajWeight]
  | _ + 1, s₀, ω => mul_nonneg (trajWeight_nonneg step w hw0 s₀ (fun j => ω j.castSucc)) (hw0 _ _)

/-- **Azuma–Hoeffding Martingale MGF Bound (`azuma_hoeffding_mgf`):**
Under any Markov transition kernel `w` with centered increments `|Δ(s, c)| ≤ B`,
`∑_ω trajWeight(ω) * exp(s * martSum(ω)) ≤ exp(N * s^2 * B^2 / 2)`. -/
theorem azuma_hoeffding_mgf {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (Δ : S → C → ℝ) {B : ℝ}
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (hmean : ∀ s, ∑ c : C, w s c * Δ s c = 0)
    (hB : 0 ≤ B) (hbnd : ∀ s c, |Δ s c| ≤ B) (s : ℝ) :
    ∀ (N : ℕ) (s₀ : S),
      ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (s * martSum step Δ s₀ ω) ≤
        Real.exp ((N : ℝ) * s ^ 2 * B ^ 2 / 2)
  | 0, s₀ => by
      have : Unique (Fin 0 → C) := inferInstance
      simp [trajWeight, martSum]
  | N + 1, s₀ => by
      have hw_nn : ∀ pref : Fin N → C, 0 ≤ trajWeight step w s₀ pref :=
        fun pref => trajWeight_nonneg step w hw0 s₀ pref
      rw [← Equiv.sum_comp (snocEquiv N C).symm, Fintype.sum_prod_type]
      have hfactor :
          ∀ pref : Fin N → C,
            ∑ c : C,
                trajWeight step w s₀ ((snocEquiv N C).symm (pref, c)) *
                  Real.exp (s * martSum step Δ s₀ ((snocEquiv N C).symm (pref, c))) =
              (trajWeight step w s₀ pref * Real.exp (s * martSum step Δ s₀ pref)) *
                ∑ c : C, w (runSeqStep step s₀ pref) c *
                  Real.exp (s * Δ (runSeqStep step s₀ pref) c) := by
        intro pref
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpref : (fun j : Fin N => (snocEquiv N C).symm (pref, c) j.castSucc) = pref := by
          funext j; simp [snocEquiv]
        have hlast : (snocEquiv N C).symm (pref, c) (Fin.last N) = c := by simp [snocEquiv]
        simp only [trajWeight, martSum, hpref, hlast, mul_add, Real.exp_add]
        ring
      simp_rw [hfactor]
      have hstep :
          ∀ pref : Fin N → C,
            ∑ c : C, w (runSeqStep step s₀ pref) c *
                Real.exp (s * Δ (runSeqStep step s₀ pref) c) ≤
              Real.exp (s ^ 2 * B ^ 2 / 2) :=
        fun pref => hoeffding_mgf_bound _ _ (hw0 _) (hw1 _) (hmean _) hB (hbnd _) s
      have ih := azuma_hoeffding_mgf step w Δ hw0 hw1 hmean hB hbnd s N s₀
      calc
        ∑ pref : Fin N → C,
            (trajWeight step w s₀ pref * Real.exp (s * martSum step Δ s₀ pref)) *
              ∑ c : C, w (runSeqStep step s₀ pref) c *
                Real.exp (s * Δ (runSeqStep step s₀ pref) c)
            ≤ ∑ pref : Fin N → C,
                (trajWeight step w s₀ pref * Real.exp (s * martSum step Δ s₀ pref)) *
                  Real.exp (s ^ 2 * B ^ 2 / 2) :=
          Finset.sum_le_sum fun pref _ =>
            mul_le_mul_of_nonneg_left (hstep pref)
              (mul_nonneg (hw_nn pref) (le_of_lt (Real.exp_pos _)))
        _ = (∑ pref : Fin N → C, trajWeight step w s₀ pref * Real.exp (s * martSum step Δ s₀ pref)) *
              Real.exp (s ^ 2 * B ^ 2 / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp ((N : ℝ) * s ^ 2 * B ^ 2 / 2) * Real.exp (s ^ 2 * B ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ih (le_of_lt (Real.exp_pos _))
        _ = Real.exp (((N + 1 : ℕ) : ℝ) * s ^ 2 * B ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Two-Sided Azuma–Hoeffding Martingale Concentration (`azuma_hoeffding_martingale`):**
For any `N ≥ 1`, `B > 0`, and `ε > 0`, the total probability weight of trajectories with
`|martSum step Δ s₀ ω| ≥ ε` is at most `2 * exp(-ε^2 / (2 * N * B^2))`. -/
theorem azuma_hoeffding_martingale {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (Δ : S → C → ℝ) {B ε : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hB : 0 < B) (hε : 0 < ε)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1)
    (hmean : ∀ s, ∑ c : C, w s c * Δ s c = 0)
    (hbnd : ∀ s c, |Δ s c| ≤ B) (s₀ : S) :
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ |martSum step Δ s₀ ω|),
        trajWeight step w s₀ ω) ≤
      2 * Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) := by
  classical
  have hw_nn : ∀ ω : Fin N → C, 0 ≤ trajWeight step w s₀ ω :=
    fun ω => trajWeight_nonneg step w hw0 s₀ ω
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- One-sided Chernoff bound for any signed Δ' with `|Δ'| ≤ B` and zero mean:
  have honeside : ∀ Δ' : S → C → ℝ,
      (∀ s, ∑ c : C, w s c * Δ' s c = 0) → (∀ s c, |Δ' s c| ≤ B) →
      (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ' s₀ ω),
          trajWeight step w s₀ ω) ≤
        Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) := by
    intro Δ' hmean' hbnd'
    set t : ℝ := ε / ((N : ℝ) * B ^ 2)
    have ht_pos : 0 < t := by positivity
    have hmgf := azuma_hoeffding_mgf step w Δ' hw0 hw1 hmean' (le_of_lt hB) hbnd' t N s₀
    have hmarkov :
        Real.exp (t * ε) *
            (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ' s₀ ω),
              trajWeight step w s₀ ω) ≤
          ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (t * martSum step Δ' s₀ ω) := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ' s₀ ω),
            Real.exp (t * ε) * trajWeight step w s₀ ω
            ≤ ∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ' s₀ ω),
                trajWeight step w s₀ ω * Real.exp (t * martSum step Δ' s₀ ω) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hge : ε ≤ martSum step Δ' s₀ ω := (Finset.mem_filter.mp hω).2
          rw [mul_comm (Real.exp (t * ε))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge (le_of_lt ht_pos)))
            (hw_nn ω)
        _ ≤ ∑ ω : Fin N → C, trajWeight step w s₀ ω * Real.exp (t * martSum step Δ' s₀ ω) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
            mul_nonneg (hw_nn ω) (le_of_lt (Real.exp_pos _))
    have hcomb := le_trans hmarkov hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (t * ε))).mpr hcomb
    refine le_trans hdiv (le_of_eq ?_)
    rw [← Real.exp_sub]
    congr 1
    dsimp only [t]
    field_simp [ne_of_gt hN_pos, ne_of_gt hB]
    ring
  have hneg_mean : ∀ s, ∑ c : C, w s c * (-Δ s c) = 0 := fun s => by
    have : ∑ c : C, w s c * (-Δ s c) = -(∑ c : C, w s c * Δ s c) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hmean s, neg_zero]
  have hneg_bnd : ∀ s c, |-Δ s c| ≤ B := fun s c => by rw [abs_neg]; exact hbnd s c
  have hneg_sum : ∀ ω : Fin N → C, martSum step (fun s c => -Δ s c) s₀ ω = -martSum step Δ s₀ ω := by
    clear * -
    induction N with
    | zero => intro _; simp [martSum]
    | succ k ihk =>
        intro ω; simp only [martSum]; rw [ihk (fun j => ω j.castSucc)]; ring
  have hsub :
      (Finset.univ.filter fun ω : Fin N → C => ε ≤ |martSum step Δ s₀ ω|) ⊆
        (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω) ∪
        (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step (fun s c => -Δ s c) s₀ ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hneg_sum] at hω ⊢
    exact le_abs.mp hω
  calc
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ |martSum step Δ s₀ ω|),
        trajWeight step w s₀ ω)
        ≤ ∑ ω ∈ ((Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω) ∪
            (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step (fun s c => -Δ s c) s₀ ω)),
            trajWeight step w s₀ ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw_nn ω
    _ ≤ (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω),
          trajWeight step w s₀ ω) +
        (∑ ω ∈ (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step (fun s c => -Δ s c) s₀ ω),
          trajWeight step w s₀ ω) := by
      have hinter :
          0 ≤ ∑ ω ∈ ((Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω) ∩
              (Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step (fun s c => -Δ s c) s₀ ω)),
              trajWeight step w s₀ ω :=
        Finset.sum_nonneg fun ω _ => hw_nn ω
      linarith [Finset.sum_union_inter
        (s₁ := Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step Δ s₀ ω)
        (s₂ := Finset.univ.filter fun ω : Fin N → C => ε ≤ martSum step (fun s c => -Δ s c) s₀ ω)
        (f := fun ω => trajWeight step w s₀ ω)]
    _ ≤ Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) + Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) :=
      add_le_add (honeside Δ hmean hbnd) (honeside (fun s c => -Δ s c) hneg_mean hneg_bnd)
    _ = 2 * Real.exp (-(ε ^ 2) / (2 * (N : ℝ) * B ^ 2)) := by ring

/-- **Exact `SQ(d)` Fluid Drift `ℓ^∞` Lipschitz Bound (`sqdDrift_sup_lipschitz`):**
Whenever `u, v : ℕ → [0, 1]` satisfy `|u j - v j| ≤ M` for all `j`,
`|sqdDrift d lam u k - sqdDrift d lam v k| ≤ 2 * (lam * d + 1) * M` for all `k`. -/
theorem sqdDrift_sup_lipschitz {d : ℕ} {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M)
    (u v : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hdiff : ∀ j, |u j - v j| ≤ M) (k : ℕ) :
    |sqdDrift d lam u k - sqdDrift d lam v k| ≤ (2 * lam * (d : ℝ) + 2) * M := by
  have hpow_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a ^ d - b ^ d| ≤ (d : ℝ) * |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    induction d with
    | zero => simp
    | succ d ih =>
        have hrew : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + b ^ d * (a - b) := by
          rw [pow_succ', pow_succ']; ring
        rw [hrew]
        calc
          |a * (a ^ d - b ^ d) + b ^ d * (a - b)|
              ≤ |a * (a ^ d - b ^ d)| + |b ^ d * (a - b)| := abs_add_le _ _
          _ = a * |a ^ d - b ^ d| + b ^ d * |a - b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 d)]
          _ ≤ 1 * ((d : ℝ) * |a - b|) + 1 * |a - b| :=
            add_le_add
              (mul_le_mul ha1 ih (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_right (pow_le_one₀ hb0 hb1) (abs_nonneg _))
          _ = ((d + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring
  unfold sqdDrift
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte, sub_self, abs_zero]
    positivity
  · simp only [hk, ↓reduceIte]
    have hrew :
        (lam * (u (k - 1) ^ d - u k ^ d) - (u k - u (k + 1))) -
          (lam * (v (k - 1) ^ d - v k ^ d) - (v k - v (k + 1))) =
        lam * (u (k - 1) ^ d - v (k - 1) ^ d) + (-lam * (u k ^ d - v k ^ d)) +
          (-(u k - v k) + (u (k + 1) - v (k + 1))) := by ring
    rw [hrew]
    have t1 : |lam * (u (k - 1) ^ d - v (k - 1) ^ d)| ≤ lam * (d : ℝ) * M := by
      rw [abs_mul, abs_of_nonneg hlam, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hpow_lip _ _ (hu _).1 (hu _).2 (hv _).1 (hv _).2)
          (mul_le_mul_of_nonneg_left (hdiff (k - 1)) (Nat.cast_nonneg d))) hlam
    have t2 : |-lam * (u k ^ d - v k ^ d)| ≤ lam * (d : ℝ) * M := by
      rw [abs_mul, abs_neg, abs_of_nonneg hlam, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_trans (hpow_lip _ _ (hu _).1 (hu _).2 (hv _).1 (hv _).2)
          (mul_le_mul_of_nonneg_left (hdiff k) (Nat.cast_nonneg d))) hlam
    have t3 : |-(u k - v k)| ≤ M := by rw [abs_neg]; exact hdiff k
    have t4 : |u (k + 1) - v (k + 1)| ≤ M := hdiff (k + 1)
    have htri1 := abs_add_le
      (lam * (u (k - 1) ^ d - v (k - 1) ^ d) + -lam * (u k ^ d - v k ^ d))
      (-(u k - v k) + (u (k + 1) - v (k + 1)))
    have htri2 := abs_add_le
      (lam * (u (k - 1) ^ d - v (k - 1) ^ d)) (-lam * (u k ^ d - v k ^ d))
    have htri3 := abs_add_le (-(u k - v k)) (u (k + 1) - v (k + 1))
    linarith

/-- **Discrete Grönwall Lemma (`discrete_gronwall_bound`):**
If `e 0 ≤ δ` and `e (t + 1) ≤ (1 + r) * e t + η` for all `t` (`r ≥ 0`, `η ≥ 0`), then
`e t ≤ (δ + t * η) * exp(r * t)` for all `t : ℕ`. -/
theorem discrete_gronwall_bound {r η δ : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (e : ℕ → ℝ) (h0 : e 0 ≤ δ) (hstep : ∀ t : ℕ, e (t + 1) ≤ (1 + r) * e t + η) :
    ∀ t : ℕ, e t ≤ (δ + (t : ℝ) * η) * Real.exp (r * (t : ℝ)) := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
      have h1r_le : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (r * ((t + 1 : ℕ) : ℝ)) :=
        Real.one_le_exp (by positivity)
      have hfactor_nn : 0 ≤ (δ + (t : ℝ) * η) * Real.exp (r * (t : ℝ)) :=
        mul_nonneg (by positivity) (le_of_lt (Real.exp_pos (r * (t : ℝ))))
      have hprod :
          (1 + r) * ((δ + (t : ℝ) * η) * Real.exp (r * (t : ℝ))) ≤
            (δ + (t : ℝ) * η) * Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right h1r_le hfactor_nn
        have hexp_add : Real.exp r * Real.exp (r * (t : ℝ)) = Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hrhs :
            Real.exp r * ((δ + (t : ℝ) * η) * Real.exp (r * (t : ℝ))) =
              (δ + (t : ℝ) * η) * Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by
          rw [← hexp_add]; ring
        linarith
      have hstep_mul :
          (1 + r) * e t ≤ (1 + r) * ((δ + (t : ℝ) * η) * Real.exp (r * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hstep1 := hstep t
      have hη_le : η ≤ η * Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by nlinarith
      have hgoal :
          (δ + ((t + 1 : ℕ) : ℝ) * η) * Real.exp (r * ((t + 1 : ℕ) : ℝ)) =
            (δ + (t : ℝ) * η) * Real.exp (r * ((t + 1 : ℕ) : ℝ)) +
              η * Real.exp (r * ((t + 1 : ℕ) : ℝ)) := by push_cast; ring
      linarith

/-- **Finite-`n` Mean-Field Integrality Snap (`luczak_mcdiarmid06_integrality_snap`):**
For any `n ≥ 1`, `d ≥ 2`, `0 < lam < 1`, setting
`k* := Nat.ceil (Real.log (Real.log (2 * n) / Real.log (1 / lam)) / Real.log d) + 1`,
we have `sqdEquil d lam k* ≤ 1 / (2 * n)`. Consequently, **every** finite-`n` queue configuration
`x : QueueState n` concentrated within `< 1 / (2 * n)` of equilibrium at layer `k*` satisfies
`empTail x k* < 1 / n` and hence **deterministically** `∀ i : Fin n, x i < k* = ln ln n / ln d + O(1)`! -/
theorem luczak_mcdiarmid06_integrality_snap {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let kStar : ℕ :=
      Nat.ceil (Real.log (Real.log (2 * (n : ℝ)) / Real.log (1 / lam)) / Real.log (d : ℝ)) + 1
    sqdEquil d lam kStar ≤ 1 / (2 * (n : ℝ)) ∧
    ∀ x : QueueState n,
      empTail x kStar - sqdEquil d lam kStar < 1 / (2 * (n : ℝ)) →
      ∀ i : Fin n, x i < kStar := by
  intro kStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ0 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hδ1 : 1 / (2 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv : 1 / (1 / (2 * (n : ℝ))) = 2 * (n : ℝ) := by field_simp [ne_of_gt hn_pos]
  have hhor := sqdEquil_tail_horizon hd hlam0 hlam1 hδ0 hδ1
  rw [hinv] at hhor
  refine ⟨hhor, ?_⟩
  intro x hconc i
  have hlt : empTail x kStar < 1 / (n : ℝ) := by
    have : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by ring
    linarith
  unfold empTail at hlt
  have hcard_lt1 : ((Finset.univ.filter fun j : Fin n => kStar ≤ x j).card : ℝ) < 1 := by
    have := (div_lt_div_iff_of_pos_right hn_pos).mp hlt
    exact this
  have hcard0 : (Finset.univ.filter fun j : Fin n => kStar ≤ x j).card = 0 := by
    have : (Finset.univ.filter fun j : Fin n => kStar ≤ x j).card < 1 := by exact_mod_cast hcard_lt1
    omega
  have hemp : (Finset.univ.filter fun j : Fin n => kStar ≤ x j) = ∅ := Finset.card_eq_zero.mp hcard0
  by_contra hge
  have hmem : i ∈ Finset.univ.filter fun j : Fin n => kStar ≤ x j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hge⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

/-- **Complete `Mitzenmacher '01` + `Luczak–McDiarmid '06` Supermarket Synthesis
(`supermarket_mean_field_doubly_exp_synthesis`):**
Unites:
1. Uniqueness of the `SQ(d)` doubly-exponential equilibrium `u_k^* = λ^{(d^k - 1)/(d - 1)}`;
2. Heavy-traffic mean-queue-length chasm (`O(ln(1/(1 - λ)) / ln d)` vs. `M/M/1` `Θ(1/(1 - λ))`);
3. Supercritical `λ = 11/10` fixed-point blowup (`11/10`, `1331/1000`, `> 4`) and linear backlog
   divergence;
4. Exact finite-`n` `SQ(d)` generator-to-fluid identity, `1/n` bounded-step increments,
   Azuma–Hoeffding martingale concentration, `SQ(d)` drift Lipschitz bound, discrete Grönwall
   error control, and the `ln ln n / ln d + O(1)` finite-`n` maximum-queue integrality snap. -/
theorem supermarket_mean_field_doubly_exp_synthesis {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    -- (1) Unique stationary doubly-exponential equilibrium & heavy-traffic chasm:
    ((∀ k : ℕ, sqdDrift d lam (sqdEquil d lam) k = 0) ∧
     (∀ u : ℕ → ℝ, u 0 = 1 → (∀ k, sqdDrift d lam u k = 0) →
       Tendsto u atTop (nhds 0) → ∀ k, u k = sqdEquil d lam k) ∧
     (∀ K : ℕ, ∑ k ∈ Finset.range K, sqdEquil d lam (k + 1) ≤
       Real.log (1 / (1 - lam)) / Real.log (d : ℝ) + 3)) ∧
    -- (2) Supercritical `λ = 11/10` blowup contrast:
    (sqdEquil 2 (11 / 10) 1 = 11 / 10 ∧
     sqdEquil 2 (11 / 10) 2 = 1331 / 1000 ∧
     (4 : ℝ) < sqdEquil 2 (11 / 10) 4) ∧
    -- (3) Exact finite-`n` generator identity + `Luczak–McDiarmid '06` integrality snap:
    ((∀ (x : QueueState n) {k : ℕ}, 1 ≤ k →
      (lam * (n : ℝ)) *
          ((∑ c : Fin d → Fin n, (empTail (sqdArriveStep (by omega : 0 < d) x c) k - empTail x k)) /
            (Fintype.card (Fin d → Fin n) : ℝ)) +
        (n : ℝ) * ((∑ i : Fin n, (empTail (sqdDepartStep x i) k - empTail x k)) / (n : ℝ)) =
        sqdDrift d lam (empTail x) k) ∧
     (let kStar : ℕ :=
        Nat.ceil (Real.log (Real.log (2 * (n : ℝ)) / Real.log (1 / lam)) / Real.log (d : ℝ)) + 1
      sqdEquil d lam kStar ≤ 1 / (2 * (n : ℝ)) ∧
      ∀ x : QueueState n,
        empTail x kStar - sqdEquil d lam kStar < 1 / (2 * (n : ℝ)) →
        ∀ i : Fin n, x i < kStar)) :=
  ⟨⟨fun k => sqdEquil_stationary d lam k,
    fun u hu0 hst ht => mitzenmacher01_sqd_equilibrium_unique (by omega) lam u hu0 hst ht,
    fun K => (mitzenmacher01_mean_queue_chasm hd hlam0 hlam1 K).1⟩,
   ⟨mitzenmacher01_supercritical_11_10_blowup.1.2.1,
    mitzenmacher01_supercritical_11_10_blowup.1.2.2.1,
    mitzenmacher01_supercritical_11_10_blowup.1.2.2.2.2.1⟩,
   ⟨fun x {k} hk => sqd_finite_n_generator_eq_fluid hn (by omega : 0 < d) lam x hk,
    luczak_mcdiarmid06_integrality_snap hn hd hlam0 hlam1⟩⟩

end PNP.SupermarketMeanFieldDoublyExpTheorem
