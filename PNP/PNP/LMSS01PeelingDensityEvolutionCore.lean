/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Luby02SolitonFountainRippleCore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irregular Peeling on the Erasure Channel: Density Evolution, Stability, and Capacity

This module formalizes the density-evolution analysis of the peeling (belief-propagation) decoder
for irregular low-density parity-check ensembles on the binary erasure channel, following
* Luby, Mitzenmacher, Shokrollahi, and Spielman, *"Efficient erasure correcting codes"*, *IEEE
  Transactions on Information Theory* 47(2):569–584, 2001, `doi:10.1109/18.910575`;
* Luby, Mitzenmacher, Shokrollahi, and Spielman, *"Improved low-density parity-check codes using
  irregular graphs"*, *IEEE Transactions on Information Theory* 47(2):585–598, 2001,
  `doi:10.1109/18.910576`;
* Richardson and Urbanke, *"The capacity of low-density parity-check codes under message-passing
  decoding"*, *IEEE Transactions on Information Theory* 47(2):599–618, 2001,
  `doi:10.1109/18.910577`.

For edge-perspective degree distributions `λ` (variable nodes) and `ρ` (check nodes) and channel
erasure probability `ε`, the erased fraction evolves as `x_{n+1} = ε · λ(1 - ρ(1 - x_n))`.

1. **`and-or` tree node laws (`Section 1`).** `check_node_erasure_prob` (`1 - (1 - x) ^ m`),
   `variable_node_erasure_prob` (`ε · y ^ m`), and `and_or_tree_recursion`, which averages them
   over the degree distributions into one density-evolution step.
2. **Density evolution and the fixed-point characterisation (`Section 2`).** `deMap`,
   `DegreePair`, monotonicity `DegreePair.deMap_monotoneOn` and `DegreePair.deMap_mono_channel`,
   the trajectory `DegreePair.iter`, `DegreePair.iter_antitone`,
   `DegreePair.iter_ge_of_postfixed`, `DegreePair.iter_tendsto_zero`, the characterisation
   `DegreePair.converges_iff` (peeling succeeds iff `ε · λ(1 - ρ(1 - x)) < x` on `(0, ε]`), and
   threshold monotonicity `DegreePair.converges_of_le`.
3. **Stability condition (`Section 3`).** `hasDerivAt_deMap_zero`, local sufficiency
   `stability_sufficient` (`ε · λ'(0) · ρ'(1) < 1`), necessity `stability_necessary`
   (`ε · λ'(0) · ρ'(1) > 1` keeps every trajectory from a positive start bounded away from zero),
   and `bec_stability_condition`.
4. **Regular ensembles (`Section 4`).** `regularPair`, the exact stability-limited behaviour of
   cycle codes `cycle_code_threshold`, and `regular36_stalls` (the `(3, 6)` ensemble fails at
   `ε = 0.43`).
5. **Certified thresholds (`Section 5`).** Monotone grid certificates `gridCert` with soundness
   `gridCert_sound`; `regular36_converges` (`ε = 0.42`) and `irregular_converges` (`ε = 0.46` for
   `irregularPair`), both through kernel-checked rational certificates.
6. **Design rates and the threshold gap (`Section 6`).** `designRate`, `designRate_regular`,
   `designRate_irregular`, `irregular_beats_regular36`, `stability_witnesses`.
7. **Heavy-tail / Poisson (Tornado) ensembles (`Section 7`).** `heavyTailLam`, `poissonRho`,
   `heavyTailPoissonPair`, linear domination `heavyTail_deMap_le`, the exact behaviour
   `heavyTail_threshold_exact` around `H_D / α`, the integrals `integral_heavyTailLam` and
   `integral_poissonRho`, `tornado_rate_identity`, `tornado_capacity_sandwich`, and
   `tornado_capacity_approaching`.
8. **The threshold (`Section 8`).** `deThreshold`, `deThreshold_eq_of_dichotomy`,
   `threshold_gap_irregular_regular36` (`0.42 ≤ ε*(3, 6) ≤ 0.43` and `ε* ≥ 0.46` for the irregular
   ensemble), `cycle_code_deThreshold` (`ε* = 1 / (b + 1)`), and `heavyTail_deThreshold`
   (`ε* = H_D / α` with `(1 - R) · D / (D + 1) < ε* ≤ 1 - R`).

## Honest Scope Boundary

Density evolution is the asymptotic (tree-like neighbourhood) description of peeling; the node
laws of `Section 1` are proved exactly, but the concentration of finite random graphs around
density evolution is not formalized. The Poisson right degree distribution is the idealized
power series used by Luby, Mitzenmacher, Shokrollahi, and Spielman before truncation. The
converse `ε* ≤ 1 - R` is proved for the heavy-tail / Poisson family, not for arbitrary ensembles.

## Prior-Art Credit

Peeling on *regular* random bipartite graphs and regular Gallager ensembles is formalized in
`https://github.com/google-deepmind/formal-papers` (`TwoCorePeeling.lean`, `GallagerEnsemble.lean`,
`StoppingDistance.lean`, `TannerGraph/BeliefPropagation.lean`). This module treats *irregular*
degree distributions, stability, and capacity-approaching sequences and does not duplicate those
developments.
-/

set_option autoImplicit false

namespace PNP.LMSS01PeelingDensityEvolutionCore

open Finset Filter
open scoped BigOperators Topology
open PNP.Luby02SolitonFountainRippleCore

/-! ## Section 1: The `and-or` Tree Node Laws -/

/-- The two-point law of one message: `true` (an erasure) with probability `p`. -/
def erasureLaw (p : ℝ) (c : Bool) : ℝ := if c then p else 1 - p

/-- The erasure law is a probability law. -/
theorem erasureLaw_total (p : ℝ) : erasureLaw p true + erasureLaw p false = 1 := by
  simp [erasureLaw]

/-- **Check node (`OR`) law:** a check node with `m` further neighbours, each independently erased
with probability `x`, sends an erasure along its remaining edge exactly when at least one of them
is erased, which happens with probability `1 - (1 - x) ^ m`. -/
theorem check_node_erasure_prob (x : ℝ) (m : ℕ) :
    ∑ b : Fin m → Bool, trialWeight (erasureLaw x) b * (if ∃ i, b i = true then 1 else 0) =
      1 - (1 - x) ^ m := by
  have htot := trialWeight_total (n := m) (erasureLaw x) (erasureLaw_total x)
  have hall := trialWeight_all (n := m) (erasureLaw x) (erasureLaw_total x) false
  have hsplit : ∀ b : Fin m → Bool,
      trialWeight (erasureLaw x) b * (if ∃ i, b i = true then (1 : ℝ) else 0) =
        trialWeight (erasureLaw x) b -
          trialWeight (erasureLaw x) b * (if ∀ i, b i = false then 1 else 0) := by
    intro b
    by_cases h : ∃ i, b i = true
    · have h' : ¬ ∀ i, b i = false := by
        obtain ⟨i, hi⟩ := h
        intro hf
        rw [hf i] at hi
        exact Bool.false_ne_true hi
      rw [ite_eq_left h, ite_eq_right h']
      ring
    · have h' : ∀ i, b i = false := by
        intro i
        by_contra hi
        exact h ⟨i, by simpa using hi⟩
      rw [ite_eq_right h, ite_eq_left h']
      ring
  rw [sum_congr rfl (fun b _ => hsplit b), sum_sub_distrib, htot, hall]
  simp [erasureLaw]

/-- **Variable node (`AND`) law:** a variable node erased by the channel with probability `ε`,
with `m` further check neighbours each independently sending an erasure with probability `y`,
remains erased along its remaining edge exactly when all of them are erasures, which happens with
probability `ε · y ^ m`. -/
theorem variable_node_erasure_prob (ε y : ℝ) (m : ℕ) :
    ε * ∑ b : Fin m → Bool, trialWeight (erasureLaw y) b * (if ∀ i, b i = true then 1 else 0) =
      ε * y ^ m := by
  rw [trialWeight_all (erasureLaw y) (erasureLaw_total y) true]
  simp [erasureLaw]

/-- Edge-perspective degree polynomial `∑_{i=1}^{N} c_i x ^ (i - 1)`, where `c_i` is the fraction
of edges attached to nodes of degree `i`. -/
def edgePoly (c : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Icc 1 N, c i * x ^ (i - 1)

/-- **One `and-or` tree level is one density-evolution step:** averaging the check-node law over
the right edge-degree distribution `ρ` and the variable-node law over the left edge-degree
distribution `λ` yields `ε · λ(1 - ρ(1 - x))`. -/
theorem and_or_tree_recursion (lamC rhoC : ℕ → ℝ) (N M : ℕ) (hρ : ∑ j ∈ Icc 1 M, rhoC j = 1)
    (ε x : ℝ) :
    ∑ i ∈ Icc 1 N, lamC i * (ε * (∑ j ∈ Icc 1 M, rhoC j * (1 - (1 - x) ^ (j - 1))) ^ (i - 1)) =
      ε * edgePoly lamC N (1 - edgePoly rhoC M (1 - x)) := by
  have hinner : ∑ j ∈ Icc 1 M, rhoC j * (1 - (1 - x) ^ (j - 1)) = 1 - edgePoly rhoC M (1 - x) := by
    unfold edgePoly
    have hterm : ∀ j ∈ Icc 1 M, rhoC j * (1 - (1 - x) ^ (j - 1)) =
        rhoC j - rhoC j * (1 - x) ^ (j - 1) := fun j _ => by ring
    rw [sum_congr rfl hterm, sum_sub_distrib, hρ]
  rw [hinner]
  unfold edgePoly
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

/-! ## Section 2: Density Evolution, Monotonicity, and the Fixed-Point Characterisation -/

/-- The **density-evolution map** of the binary erasure channel with erasure probability `ε` for an
ensemble with edge-perspective degree functions `λ` and `ρ`: `x ↦ ε · λ(1 - ρ(1 - x))`. -/
def deMap (ε : ℝ) (lam rho : ℝ → ℝ) (x : ℝ) : ℝ := ε * lam (1 - rho (1 - x))

/-- A **degree-distribution pair** `(λ, ρ)` from the edge perspective: continuous functions that
are monotone on `[0, 1]` with `λ(0) = 0`, `λ(1) = 1`, `ρ(0) ≥ 0`, and `ρ(1) = 1`. Polynomials and
power series with non-negative coefficients summing to `1` (and no constant term in `λ`) are the
intended instances. -/
structure DegreePair where
  -- The variable-node (left) edge-degree function `λ`.
  lam : ℝ → ℝ
  -- The check-node (right) edge-degree function `ρ`.
  rho : ℝ → ℝ
  -- `λ` is monotone on `[0, 1]`.
  lam_mono : MonotoneOn lam (Set.Icc 0 1)
  -- `ρ` is monotone on `[0, 1]`.
  rho_mono : MonotoneOn rho (Set.Icc 0 1)
  -- `λ(0) = 0`: there are no variable nodes of degree one.
  lam_zero : lam 0 = 0
  -- `λ(1) = 1`.
  lam_one : lam 1 = 1
  -- `ρ(0) ≥ 0`.
  rho_zero_nonneg : 0 ≤ rho 0
  -- `ρ(1) = 1`.
  rho_one : rho 1 = 1
  -- `λ` is continuous.
  lam_cont : Continuous lam
  -- `ρ` is continuous.
  rho_cont : Continuous rho

namespace DegreePair

variable (P : DegreePair)

/-- `ρ` maps `[0, 1]` into `[0, 1]`. -/
theorem rho_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : P.rho x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  exact ⟨P.rho_zero_nonneg.trans (P.rho_mono h0 hx hx.1), (P.rho_mono hx h1 hx.2).trans_eq P.rho_one⟩

/-- `λ` maps `[0, 1]` into `[0, 1]`. -/
theorem lam_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : P.lam x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  exact ⟨P.lam_zero.symm.le.trans (P.lam_mono h0 hx hx.1), (P.lam_mono hx h1 hx.2).trans_eq P.lam_one⟩

/-- The inner argument `1 - ρ(1 - x)` stays in `[0, 1]`. -/
theorem inner_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - P.rho (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := P.rho_mem h1x
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Density evolution maps `[0, 1]` into `[0, ε]`. -/
theorem deMap_mem {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deMap ε P.lam P.rho x ∈ Set.Icc (0 : ℝ) ε := by
  have h := P.lam_mem (P.inner_mem hx)
  exact ⟨mul_nonneg hε h.1, by
    unfold deMap
    nlinarith [h.2]⟩

/-- **Monotonicity in the erasure fraction:** the density-evolution map is monotone on `[0, 1]`. -/
theorem deMap_monotoneOn {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOn (deMap ε P.lam P.rho) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 : P.rho (1 - y) ≤ P.rho (1 - x) := P.rho_mono hy' hx' (by linarith)
  have h2 : P.lam (1 - P.rho (1 - x)) ≤ P.lam (1 - P.rho (1 - y)) :=
    P.lam_mono (P.inner_mem hx) (P.inner_mem hy) (by linarith)
  exact mul_le_mul_of_nonneg_left h2 hε

/-- **Monotonicity in the channel parameter:** a worse channel gives a larger erasure fraction. -/
theorem deMap_mono_channel {ε ε' x : ℝ} (hεε' : ε ≤ ε') (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deMap ε P.lam P.rho x ≤ deMap ε' P.lam P.rho x :=
  mul_le_mul_of_nonneg_right hεε' (P.lam_mem (P.inner_mem hx)).1

/-- Zero is always a fixed point of density evolution. -/
theorem deMap_zero (ε : ℝ) : deMap ε P.lam P.rho 0 = 0 := by
  simp [deMap, P.rho_one, P.lam_zero]

/-- The density-evolution map is continuous. -/
theorem deMap_continuous (ε : ℝ) : Continuous (deMap ε P.lam P.rho) := by
  unfold deMap
  exact continuous_const.mul
    (P.lam_cont.comp (continuous_const.sub (P.rho_cont.comp (continuous_const.sub continuous_id))))

/-- The density-evolution trajectory `x_n` started from `x₀`: `x_{n+1} = ε · λ(1 - ρ(1 - x_n))`. -/
def iter (ε x₀ : ℝ) (n : ℕ) : ℝ := (deMap ε P.lam P.rho)^[n] x₀

/-- The trajectory starts at `x₀`. -/
theorem iter_zero (ε x₀ : ℝ) : P.iter ε x₀ 0 = x₀ := rfl

/-- The trajectory follows the density-evolution recursion. -/
theorem iter_succ (ε x₀ : ℝ) (n : ℕ) :
    P.iter ε x₀ (n + 1) = deMap ε P.lam P.rho (P.iter ε x₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- The trajectory stays in `[0, 1]`. -/
theorem iter_mem {ε x₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    P.iter ε x₀ n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iter_succ]
    have h := P.deMap_mem hε0 ih
    exact ⟨h.1, h.2.trans hε1⟩

/-- If the first step does not increase the erasure fraction, the whole trajectory is antitone. -/
theorem iter_antitone {ε x₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hle : deMap ε P.lam P.rho x₀ ≤ x₀) : Antitone (P.iter ε x₀) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    rw [iter_succ, iter_zero]
    exact hle
  | succ n ih =>
    calc P.iter ε x₀ (n + 1 + 1) = deMap ε P.lam P.rho (P.iter ε x₀ (n + 1)) := P.iter_succ ε x₀ _
      _ ≤ deMap ε P.lam P.rho (P.iter ε x₀ n) :=
          P.deMap_monotoneOn hε0 (P.iter_mem hε0 hε1 hx (n + 1)) (P.iter_mem hε0 hε1 hx n) ih
      _ = P.iter ε x₀ (n + 1) := (P.iter_succ ε x₀ n).symm

/-- **Post-fixed points trap the trajectory:** if `0 ≤ z ≤ x₀` and `z ≤ ε · λ(1 - ρ(1 - z))`, the
trajectory never drops below `z`. -/
theorem iter_ge_of_postfixed {ε x₀ z : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (hz0 : 0 ≤ z) (hz : z ≤ deMap ε P.lam P.rho z) (hzx : z ≤ x₀) :
    ∀ n, z ≤ P.iter ε x₀ n := by
  intro n
  induction n with
  | zero => exact hzx
  | succ n ih =>
    have hzmem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0, hzx.trans hx.2⟩
    calc z ≤ deMap ε P.lam P.rho z := hz
      _ ≤ deMap ε P.lam P.rho (P.iter ε x₀ n) :=
          P.deMap_monotoneOn hε0 hzmem (P.iter_mem hε0 hε1 hx n) ih
      _ = P.iter ε x₀ (n + 1) := (P.iter_succ ε x₀ n).symm

/-- **Convergence criterion:** if the first step does not increase `x₀` and
`ε · λ(1 - ρ(1 - x)) < x` on `(0, x₀]`, the trajectory converges to zero. -/
theorem iter_tendsto_zero {ε x₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hx : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hle : deMap ε P.lam P.rho x₀ ≤ x₀)
    (hlt : ∀ x, 0 < x → x ≤ x₀ → deMap ε P.lam P.rho x < x) :
    Tendsto (P.iter ε x₀) atTop (𝓝 0) := by
  have hanti := P.iter_antitone hε0 hε1 hx hle
  have hbdd : BddBelow (Set.range (P.iter ε x₀)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (P.iter_mem hε0 hε1 hx n).1⟩
  have hconv := tendsto_atTop_ciInf hanti hbdd
  have hconv' : Tendsto (fun n => (deMap ε P.lam P.rho)^[n] x₀) atTop
      (𝓝 (⨅ n, P.iter ε x₀ n)) := hconv
  have hfix : Function.IsFixedPt (deMap ε P.lam P.rho) (⨅ n, P.iter ε x₀ n) :=
    isFixedPt_of_tendsto_iterate hconv' (P.deMap_continuous ε).continuousAt
  have hL0 : 0 ≤ ⨅ n, P.iter ε x₀ n := le_ciInf (fun n => (P.iter_mem hε0 hε1 hx n).1)
  have hLx : (⨅ n, P.iter ε x₀ n) ≤ x₀ := ciInf_le hbdd 0
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [← h0] at hconv
    exact hconv
  · exact absurd hfix.eq (ne_of_lt (hlt _ hpos hLx))

/-- **Non-convergence criterion:** a positive post-fixed point below `x₀` prevents convergence. -/
theorem iter_not_tendsto_zero_of_postfixed {ε x₀ z : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (hz0 : 0 < z) (hz : z ≤ deMap ε P.lam P.rho z) (hzx : z ≤ x₀) :
    ¬ Tendsto (P.iter ε x₀) atTop (𝓝 0) := by
  intro h
  have hge := ge_of_tendsto' h (P.iter_ge_of_postfixed hε0 hε1 hx hz0.le hz hzx)
  linarith

/-- **Fixed-point characterisation of successful peeling (LMSS):** started from the channel
erasure fraction `x₀ = ε`, density evolution converges to zero if and only if
`ε · λ(1 - ρ(1 - x)) < x` for every `x ∈ (0, ε]`, i.e. there is no fixed point in `(0, ε]`. -/
theorem converges_iff {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Tendsto (P.iter ε ε) atTop (𝓝 0) ↔ ∀ x, 0 < x → x ≤ ε → deMap ε P.lam P.rho x < x := by
  have hx : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  constructor
  · intro h x hx0 hxε
    by_contra hnot
    exact P.iter_not_tendsto_zero_of_postfixed hε0 hε1 hx hx0 (not_lt.mp hnot) hxε h
  · intro h
    exact P.iter_tendsto_zero hε0 hε1 hx (P.deMap_mem hε0 hx).2 h

/-- **Threshold monotonicity:** trajectories are ordered by the channel parameter. -/
theorem iter_mono_channel {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hεε' : ε ≤ ε') (hε1 : ε' ≤ 1) (n : ℕ) :
    P.iter ε ε n ≤ P.iter ε' ε' n := by
  have hx : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hεε'.trans hε1⟩
  have hx' : ε' ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.trans hεε', hε1⟩
  induction n with
  | zero => exact hεε'
  | succ n ih =>
    rw [iter_succ, iter_succ]
    have hm := P.iter_mem hε0 (hεε'.trans hε1) hx n
    have hm' := P.iter_mem (hε0.trans hεε') hε1 hx' n
    exact (P.deMap_monotoneOn hε0 hm hm' ih).trans (P.deMap_mono_channel hεε' hm')

/-- **The set of good channels is an interval:** if peeling succeeds at erasure probability `ε'`,
it succeeds at every `ε ≤ ε'`; hence the threshold `ε* = sup {ε | x_n → 0}` is well defined. -/
theorem converges_of_le {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hεε' : ε ≤ ε') (hε1 : ε' ≤ 1)
    (h : Tendsto (P.iter ε' ε') atTop (𝓝 0)) : Tendsto (P.iter ε ε) atTop (𝓝 0) := by
  have hx : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hεε'.trans hε1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (P.iter_mem hε0 (hεε'.trans hε1) hx n).1) (fun n => P.iter_mono_channel hε0 hεε' hε1 n)

end DegreePair

/-! ## Section 3: The Stability Condition -/

/-- **Derivative of density evolution at zero:** if `λ'(0) = l₀`, `ρ'(1) = r₁`, and `ρ(1) = 1`, the
density-evolution map has derivative `ε · λ'(0) · ρ'(1)` at `x = 0`. -/
theorem hasDerivAt_deMap_zero {lam rho : ℝ → ℝ} {l0 r1 : ℝ} (ε : ℝ) (hl : HasDerivAt lam l0 0)
    (hr : HasDerivAt rho r1 1) (hρ : rho 1 = 1) :
    HasDerivAt (deMap ε lam rho) (ε * l0 * r1) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hr' : HasDerivAt rho r1 ((fun x : ℝ => 1 - x) 0) := by simpa using hr
  have h2 : HasDerivAt (fun x : ℝ => rho (1 - x)) (r1 * -1) 0 := hr'.comp 0 h1
  have h3 : HasDerivAt (fun x : ℝ => 1 - rho (1 - x)) (-(r1 * -1)) 0 := h2.const_sub 1
  have hl' : HasDerivAt lam l0 ((fun x : ℝ => 1 - rho (1 - x)) 0) := by simpa [hρ] using hl
  have h4 : HasDerivAt (fun x : ℝ => lam (1 - rho (1 - x))) (l0 * -(r1 * -1)) 0 := hl'.comp 0 h3
  have h5 : HasDerivAt (fun y : ℝ => ε * lam (1 - rho (1 - y))) (ε * (l0 * -(r1 * -1))) 0 :=
    h4.const_mul ε
  have he : ε * (l0 * -(r1 * -1)) = ε * l0 * r1 := by ring
  rw [he] at h5
  exact h5

/-- A function vanishing at zero with derivative `c < 1` there lies strictly below the diagonal
on a punctured right-neighbourhood of zero. -/
theorem eventually_lt_of_hasDerivAt_zero {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0)
    (hf0 : f 0 = 0) (hc : c < 1) : ∃ ξ > 0, ∀ x, 0 < x → x < ξ → f x < x := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), slope f 0 x < 1 := h.eventually (eventually_lt_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ξ, hξ, hball⟩ := hev
  refine ⟨ξ, hξ, fun x hx0 hxξ => ?_⟩
  have hs := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact hxξ) (ne_of_gt hx0)
  rw [slope_def_field, hf0, sub_zero, sub_zero, div_lt_one hx0] at hs
  exact hs

/-- A function vanishing at zero with derivative `c > 1` there lies strictly above the diagonal
on a punctured right-neighbourhood of zero. -/
theorem eventually_gt_of_hasDerivAt_zero {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0)
    (hf0 : f 0 = 0) (hc : 1 < c) : ∃ ξ > 0, ∀ x, 0 < x → x < ξ → x < f x := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 1 < slope f 0 x := h.eventually (eventually_gt_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ξ, hξ, hball⟩ := hev
  refine ⟨ξ, hξ, fun x hx0 hxξ => ?_⟩
  have hs := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact hxξ) (ne_of_gt hx0)
  rw [slope_def_field, hf0, sub_zero, sub_zero, one_lt_div hx0] at hs
  exact hs

/-- **Sufficiency of the stability condition (local):** if `ε · λ'(0) · ρ'(1) < 1`, then zero is a
locally attracting fixed point: there is `ξ > 0` such that density evolution started from any
`x₀ ∈ [0, ξ)` converges to zero. -/
theorem stability_sufficient (P : DegreePair) {ε l0 r1 : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hl : HasDerivAt P.lam l0 0) (hr : HasDerivAt P.rho r1 1) (hstab : ε * l0 * r1 < 1) :
    ∃ ξ > 0, ∀ x₀, 0 ≤ x₀ → x₀ < ξ → Tendsto (P.iter ε x₀) atTop (𝓝 0) := by
  obtain ⟨ξ, hξ, hlt⟩ := eventually_lt_of_hasDerivAt_zero
    (hasDerivAt_deMap_zero ε hl hr P.rho_one) (P.deMap_zero ε) hstab
  refine ⟨min ξ 1, lt_min hξ one_pos, fun x₀ hx0 hxξ => ?_⟩
  have hx1 : x₀ < 1 := hxξ.trans_le (min_le_right _ _)
  have hxξ' : x₀ < ξ := hxξ.trans_le (min_le_left _ _)
  have hmem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
  have hle : deMap ε P.lam P.rho x₀ ≤ x₀ := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h, P.deMap_zero]
    · exact (hlt x₀ h hxξ').le
  exact P.iter_tendsto_zero hε0 hε1 hmem hle (fun x hx hxx => hlt x hx (hxx.trans_lt hxξ'))

/-- **Necessity of the stability condition:** if `ε · λ'(0) · ρ'(1) > 1`, then for *every* starting
point `x₀ ∈ (0, 1]` the density-evolution trajectory is bounded away from zero; in particular it
does not converge to zero, however small `x₀ > 0` is. -/
theorem stability_necessary (P : DegreePair) {ε l0 r1 : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hl : HasDerivAt P.lam l0 0) (hr : HasDerivAt P.rho r1 1) (hunstab : 1 < ε * l0 * r1)
    {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1) :
    (∃ c > 0, ∀ n, c ≤ P.iter ε x₀ n) ∧ ¬ Tendsto (P.iter ε x₀) atTop (𝓝 0) := by
  obtain ⟨ξ, hξ, hgt⟩ := eventually_gt_of_hasDerivAt_zero
    (hasDerivAt_deMap_zero ε hl hr P.rho_one) (P.deMap_zero ε) hunstab
  have hc0 : 0 < min x₀ (ξ / 2) := lt_min hx0 (by linarith)
  have hcξ : min x₀ (ξ / 2) < ξ := (min_le_right _ _).trans_lt (by linarith)
  have hcx : min x₀ (ξ / 2) ≤ x₀ := min_le_left _ _
  have hpost : min x₀ (ξ / 2) ≤ deMap ε P.lam P.rho (min x₀ (ξ / 2)) := (hgt _ hc0 hcξ).le
  have hmem : x₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
  exact ⟨⟨_, hc0, P.iter_ge_of_postfixed hε0 hε1 hmem hc0.le hpost hcx⟩,
    P.iter_not_tendsto_zero_of_postfixed hε0 hε1 hmem hc0 hpost hcx⟩

/-- **The BEC stability condition (Richardson–Urbanke):** if density evolution converges to zero
from some starting point `x₀ ∈ (0, 1]`, then necessarily `ε · λ'(0) · ρ'(1) ≤ 1`. -/
theorem bec_stability_condition (P : DegreePair) {ε l0 r1 x₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hl : HasDerivAt P.lam l0 0) (hr : HasDerivAt P.rho r1 1) (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1)
    (hconv : Tendsto (P.iter ε x₀) atTop (𝓝 0)) : ε * l0 * r1 ≤ 1 := by
  by_contra hnot
  exact (stability_necessary P hε0 hε1 hl hr (not_le.mp hnot) hx0 hx1).2 hconv

/-! ## Section 4: Regular Ensembles and Cycle Codes -/

/-- The `(a + 2, b + 2)`-regular ensemble from the edge perspective: `λ(x) = x ^ (a + 1)` and
`ρ(x) = x ^ (b + 1)`. For example `regularPair 1 4` is the `(3, 6)`-regular Gallager ensemble. -/
def regularPair (a b : ℕ) : DegreePair where
  lam := fun x => x ^ (a + 1)
  rho := fun x => x ^ (b + 1)
  lam_mono := fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1 hxy _
  rho_mono := fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1 hxy _
  lam_zero := by simp
  lam_one := by simp
  rho_zero_nonneg := by simp
  rho_one := by simp
  lam_cont := continuous_pow _
  rho_cont := continuous_pow _

/-- Bernoulli's inequality in the form `1 - (1 - x) ^ n ≤ n · x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_one_sub_pow_le {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) : 1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  have h := one_add_mul_le_pow (a := -x) (by linarith) n
  have he : (1 : ℝ) + -x = 1 - x := by ring
  rw [he] at h
  linarith

/-- **Exact threshold of cycle codes:** for the `(2, b + 2)`-regular ensemble the threshold is
governed by the stability condition alone: density evolution converges to zero from every start
when `ε · (b + 1) < 1`, and from no positive start when `ε · (b + 1) > 1`. -/
theorem cycle_code_threshold (b : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (ε * ((b : ℝ) + 1) < 1 → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto ((regularPair 0 b).iter ε x₀) atTop (𝓝 0)) ∧
    (1 < ε * ((b : ℝ) + 1) → ∀ x₀, 0 < x₀ → x₀ ≤ 1 →
      ¬ Tendsto ((regularPair 0 b).iter ε x₀) atTop (𝓝 0)) := by
  constructor
  · intro hstab x₀ hx
    have hbound : ∀ x, 0 ≤ x → x ≤ 1 →
        deMap ε (regularPair 0 b).lam (regularPair 0 b).rho x ≤ ε * ((b : ℝ) + 1) * x := by
      intro x _ hx1
      have hB := one_sub_one_sub_pow_le hx1 (b + 1)
      push_cast at hB
      have hmul := mul_le_mul_of_nonneg_left hB hε0
      have he : deMap ε (regularPair 0 b).lam (regularPair 0 b).rho x =
          ε * (1 - (1 - x) ^ (b + 1)) := by
        simp only [deMap, regularPair, zero_add, pow_one]
      rw [he]
      linarith
    have hstrict : ∀ x, 0 < x → x ≤ 1 →
        deMap ε (regularPair 0 b).lam (regularPair 0 b).rho x < x := by
      intro x hx0 hx1
      have h := hbound x hx0.le hx1
      nlinarith
    apply DegreePair.iter_tendsto_zero _ hε0 hε1 hx
    · rcases hx.1.eq_or_lt with h | h
      · rw [← h]
        exact ((regularPair 0 b).deMap_zero ε).le
      · exact (hstrict x₀ h hx.2).le
    · intro x hx0 hxx
      exact hstrict x hx0 (hxx.trans hx.2)
  · intro hunstab x₀ hx0 hx1
    have hl : HasDerivAt (regularPair 0 b).lam 1 0 := by
      have h := hasDerivAt_pow (0 + 1) (0 : ℝ)
      simpa [regularPair] using h
    have hr : HasDerivAt (regularPair 0 b).rho ((b : ℝ) + 1) 1 := by
      have h := hasDerivAt_pow (b + 1) (1 : ℝ)
      simpa [regularPair] using h
    have h1 : 1 < ε * 1 * ((b : ℝ) + 1) := by linarith
    exact (stability_necessary (regularPair 0 b) hε0 hε1 hl hr h1 hx0 hx1).2

/-- **The `(3, 6)`-regular ensemble stalls at `ε = 0.43`:** `z = 0.26` is a post-fixed point of
density evolution, so the erasure fraction never drops below `0.26`. The `(3, 6)` threshold is
therefore at most `0.43 < 1 / 2 = 1 - R`. -/
theorem regular36_stalls :
    (∀ n, (13 / 50 : ℝ) ≤ (regularPair 1 4).iter (43 / 100) (43 / 100) n) ∧
    ¬ Tendsto ((regularPair 1 4).iter (43 / 100) (43 / 100)) atTop (𝓝 0) := by
  have hε0 : (0 : ℝ) ≤ 43 / 100 := by norm_num
  have hε1 : (43 / 100 : ℝ) ≤ 1 := by norm_num
  have hmem : (43 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  have hpost : (13 / 50 : ℝ) ≤
      deMap (43 / 100) (regularPair 1 4).lam (regularPair 1 4).rho (13 / 50) := by
    simp only [deMap, regularPair]
    norm_num
  exact ⟨(regularPair 1 4).iter_ge_of_postfixed hε0 hε1 hmem (by norm_num) hpost (by norm_num),
    (regularPair 1 4).iter_not_tendsto_zero_of_postfixed hε0 hε1 hmem (by norm_num) hpost
      (by norm_num)⟩

/-! ## Section 5: Certified Thresholds via Monotone Grid Certificates -/

/-- A **monotone grid certificate** for a rational map `f`: starting from the left endpoint `a`,
each next grid point `b` satisfies `a ≤ b ≤ 1` and `f b < a`. For a monotone `f` this certifies
`f x ≤ f b < a ≤ x` on every cell `[a, b]`. -/
def gridCert (f : ℚ → ℚ) : ℚ → List ℚ → Bool
  | _, [] => true
  | a, b :: rest => decide (a ≤ b) && decide (b ≤ 1) && decide (f b < a) && gridCert f b rest

/-- **Soundness of grid certificates:** if the real map `F` is monotone on `[0, 1]` and agrees
with `f` on rationals, a grid certificate from `a ≥ 0` proves `F x < x` on the whole interval
from `a` to the last grid point. -/
theorem gridCert_sound (F : ℝ → ℝ) (f : ℚ → ℚ) (hF : ∀ q : ℚ, F (q : ℝ) = ((f q : ℚ) : ℝ))
    (hmono : MonotoneOn F (Set.Icc 0 1)) :
    ∀ (l : List ℚ) (a : ℚ), 0 ≤ a → l ≠ [] → gridCert f a l = true →
      ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ ((l.getLastD a : ℚ) : ℝ) → F x < x := by
  intro l
  induction l with
  | nil =>
    intro a _ hne
    exact absurd rfl hne
  | cons b rest ih =>
    intro a ha _ hcert x hax hxl
    simp only [gridCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨⟨hab, hb1⟩, hfb⟩, hrest⟩ := hcert
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
    have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rcases le_or_gt x (b : ℝ) with hxb | hxb
    · have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0R.trans hax, hxb.trans hb1R⟩
      have hbmem : (b : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0R.trans habR, hb1R⟩
      calc F x ≤ F b := hmono hxmem hbmem hxb
        _ = ((f b : ℚ) : ℝ) := hF b
        _ < (a : ℝ) := by exact_mod_cast hfb
        _ ≤ x := hax
    · rw [List.getLastD_cons] at hxl
      have hne : rest ≠ [] := by
        rintro rfl
        rw [List.getLastD_nil] at hxl
        linarith
      exact ih b (ha.trans hab) hne hrest x hxb.le hxl

/-- Rational evaluation of `(3, 6)`-regular density evolution at `ε = 0.42`. -/
def de36Q (x : ℚ) : ℚ := 21 / 50 * (1 - (1 - x) ^ 5) ^ 2

/-- Grid for the `(3, 6)`-regular ensemble at `ε = 0.42`, continuing from the left endpoint
`0.069` up to `0.42`. -/
def grid36 : List ℚ :=
  [49/500, 123/1000, 18/125, 161/1000, 7/40, 187/1000, 197/1000, 103/500, 107/500,
   221/1000, 227/1000, 233/1000, 239/1000, 61/250, 249/1000, 127/500, 259/1000, 33/125, 27/100,
   69/250, 283/1000, 29/100, 149/500, 77/250, 321/1000, 339/1000, 367/1000, 21/50]

/-- The `(3, 6)` grid at `ε = 0.42` is a valid certificate (kernel-checked rational arithmetic). -/
theorem grid36_cert : gridCert de36Q (69 / 1000) grid36 = true := by decide +kernel

/-- **The `(3, 6)`-regular ensemble succeeds at `ε = 0.42`:** density evolution started from the
channel erasure fraction converges to zero. Together with `regular36_stalls` this brackets the
`(3, 6)` threshold in `[0.42, 0.43]`, strictly below the Shannon limit `1 - R = 0.5`. -/
theorem regular36_converges :
    Tendsto ((regularPair 1 4).iter (21 / 50) (21 / 50)) atTop (𝓝 0) := by
  have hε0 : (0 : ℝ) ≤ 21 / 50 := by norm_num
  have hε1 : (21 / 50 : ℝ) ≤ 1 := by norm_num
  rw [DegreePair.converges_iff _ hε0 hε1]
  intro x hx0 hxε
  rcases le_or_gt x (69 / 1000) with hsmall | hbig
  · have hy : 1 - (1 - x) ^ 5 ≤ 5 * x := by
      have h := one_sub_one_sub_pow_le (x := x) (by linarith) 5
      push_cast at h
      exact h
    have hy0 : 0 ≤ 1 - (1 - x) ^ 5 := by
      have h : (1 - x) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hy2 : (1 - (1 - x) ^ 5) ^ 2 ≤ (5 * x) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    have h2 : (21 / 50 : ℝ) * (5 * x) ^ 2 < x := by nlinarith
    show (21 / 50 : ℝ) * (1 - (1 - x) ^ 5) ^ 2 < x
    linarith
  · have hF : ∀ q : ℚ, deMap (21 / 50) (regularPair 1 4).lam (regularPair 1 4).rho (q : ℝ) =
        ((de36Q q : ℚ) : ℝ) := by
      intro q
      simp only [deMap, regularPair, de36Q]
      push_cast
      ring
    have hlast : grid36.getLastD (69 / 1000) = 21 / 50 := rfl
    exact gridCert_sound _ de36Q hF ((regularPair 1 4).deMap_monotoneOn hε0) grid36 (69 / 1000)
      (by norm_num) (by decide) grid36_cert x (by push_cast; linarith)
      (by rw [hlast]; push_cast; linarith)

/-- An **irregular rate-`1/2` ensemble**: `λ(x) = (2/5) x + (1/5) x² + (2/5) x⁵` (variable degrees
`2`, `3`, `6`) and `ρ(x) = x⁵` (check degree `6`). -/
noncomputable def irregularPair : DegreePair where
  lam := fun x => 2 / 5 * x + 1 / 5 * x ^ 2 + 2 / 5 * x ^ 5
  rho := fun x => x ^ 5
  lam_mono := by
    intro x hx y _ hxy
    have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.1 hxy 2
    have h5 : x ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ hx.1 hxy 5
    show 2 / 5 * x + 1 / 5 * x ^ 2 + 2 / 5 * x ^ 5 ≤ 2 / 5 * y + 1 / 5 * y ^ 2 + 2 / 5 * y ^ 5
    linarith
  rho_mono := fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1 hxy _
  lam_zero := by norm_num
  lam_one := by norm_num
  rho_zero_nonneg := by norm_num
  rho_one := by norm_num
  lam_cont := by fun_prop
  rho_cont := continuous_pow _

/-- Rational evaluation of density evolution for `irregularPair` at `ε = 0.46`. -/
def deIrrQ (x : ℚ) : ℚ :=
  23 / 50 * (2 / 5 * (1 - (1 - x) ^ 5) + 1 / 5 * (1 - (1 - x) ^ 5) ^ 2 + 2 / 5 * (1 - (1 - x) ^ 5) ^ 5)

/-- Grid for `irregularPair` at `ε = 0.46`, continuing from the left endpoint `0.0097` up to
`0.46`. -/
def gridIrr : List ℚ :=
  [13/1250, 7/625, 121/10000, 13/1000, 7/500, 151/10000, 163/10000, 11/625, 189/10000,
   203/10000, 219/10000, 59/2500, 127/5000, 273/10000, 147/5000, 79/2500, 17/500, 183/5000,
   197/5000, 53/1250, 57/1250, 49/1000, 527/10000, 567/10000, 61/1000, 41/625, 353/5000, 19/250,
   409/5000, 881/10000, 237/2500, 51/500, 137/1250, 1177/10000, 631/5000, 1351/10000, 1443/10000,
   1537/10000, 102/625, 108/625, 114/625, 1919/10000, 2013/10000, 421/2000, 439/2000, 571/2500,
   2371/10000, 2457/10000, 2543/10000, 2629/10000, 679/2500, 561/2000, 1449/5000, 749/2500,
   3103/10000, 1611/5000, 3359/10000, 141/400, 3739/10000, 253/625, 23/50]

/-- The irregular grid at `ε = 0.46` is a valid certificate (kernel-checked rational
arithmetic). -/
theorem gridIrr_cert : gridCert deIrrQ (97 / 10000) gridIrr = true := by decide +kernel

/-- **The irregular ensemble succeeds at `ε = 0.46`:** density evolution for `irregularPair`
started from the channel erasure fraction `0.46` converges to zero. -/
theorem irregular_converges :
    Tendsto (irregularPair.iter (23 / 50) (23 / 50)) atTop (𝓝 0) := by
  have hε0 : (0 : ℝ) ≤ 23 / 50 := by norm_num
  have hε1 : (23 / 50 : ℝ) ≤ 1 := by norm_num
  rw [DegreePair.converges_iff _ hε0 hε1]
  intro x hx0 hxε
  rcases le_or_gt x (97 / 10000) with hsmall | hbig
  · have hy : 1 - (1 - x) ^ 5 ≤ 5 * x := by
      have h := one_sub_one_sub_pow_le (x := x) (by linarith) 5
      push_cast at h
      exact h
    have hpow0 : 0 ≤ (1 - x) ^ 5 := pow_nonneg (by linarith) 5
    have hy0 : 0 ≤ 1 - (1 - x) ^ 5 := by
      have h : (1 - x) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hy1 : 1 - (1 - x) ^ 5 ≤ 1 := by linarith
    have hy2 : (1 - (1 - x) ^ 5) ^ 2 ≤ (5 * x) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    have hy5 : (1 - (1 - x) ^ 5) ^ 5 ≤ (1 - (1 - x) ^ 5) ^ 2 :=
      pow_le_pow_of_le_one hy0 hy1 (by norm_num)
    have h2 : (23 / 50 : ℝ) * (2 / 5 * (5 * x) + 3 / 5 * (5 * x) ^ 2) < x := by nlinarith
    show (23 / 50 : ℝ) * (2 / 5 * (1 - (1 - x) ^ 5) + 1 / 5 * (1 - (1 - x) ^ 5) ^ 2 +
      2 / 5 * (1 - (1 - x) ^ 5) ^ 5) < x
    nlinarith
  · have hF : ∀ q : ℚ, deMap (23 / 50) irregularPair.lam irregularPair.rho (q : ℝ) =
        ((deIrrQ q : ℚ) : ℝ) := by
      intro q
      simp only [deMap, irregularPair, deIrrQ]
      push_cast
      ring
    have hlast : gridIrr.getLastD (97 / 10000) = 23 / 50 := rfl
    exact gridCert_sound _ deIrrQ hF (irregularPair.deMap_monotoneOn hε0) gridIrr (97 / 10000)
      (by norm_num) (by decide) gridIrr_cert x (by push_cast; linarith)
      (by rw [hlast]; push_cast; linarith)

/-! ## Section 6: Design Rates and the Irregular-versus-Regular Threshold Gap -/

/-- The **design rate** `1 - (∫₀¹ ρ) / (∫₀¹ λ)` of an ensemble with edge-degree functions
`(λ, ρ)`. -/
noncomputable def designRate (lam rho : ℝ → ℝ) : ℝ :=
  1 - (∫ x in (0 : ℝ)..1, rho x) / (∫ x in (0 : ℝ)..1, lam x)

/-- The `(a + 2, b + 2)`-regular ensemble has design rate `1 - (a + 2) / (b + 2)`. -/
theorem designRate_regular (a b : ℕ) :
    designRate (regularPair a b).lam (regularPair a b).rho = 1 - ((a : ℝ) + 2) / ((b : ℝ) + 2) := by
  unfold designRate
  show 1 - (∫ x in (0 : ℝ)..1, x ^ (b + 1)) / (∫ x in (0 : ℝ)..1, x ^ (a + 1)) = _
  rw [integral_pow, integral_pow]
  have ha : ((a : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hb : ((b : ℝ) + 1 + 1) ≠ 0 := by positivity
  push_cast
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  field_simp
  ring

/-- The irregular ensemble `irregularPair` has design rate exactly `1 / 2`. -/
theorem designRate_irregular : designRate irregularPair.lam irregularPair.rho = 1 / 2 := by
  unfold designRate
  show 1 - (∫ x in (0 : ℝ)..1, x ^ 5) /
    (∫ x in (0 : ℝ)..1, (2 / 5 * x + 1 / 5 * x ^ 2 + 2 / 5 * x ^ 5)) = 1 / 2
  have h1 : IntervalIntegrable (fun x : ℝ => 2 / 5 * x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 2 / 5 * x).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => 1 / 5 * x ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 1 / 5 * x ^ 2).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x : ℝ => 2 / 5 * x ^ 5) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 2 / 5 * x ^ 5).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  norm_num

/-- **Irregular beats regular at equal rate:** `irregularPair` and the `(3, 6)`-regular ensemble
both have design rate `1 / 2`, yet at erasure probability `ε = 0.43` peeling succeeds for the
irregular ensemble and fails for the regular one. The thresholds are separated by the interval
`[0.43, 0.46]`. -/
theorem irregular_beats_regular36 :
    designRate (regularPair 1 4).lam (regularPair 1 4).rho = 1 / 2 ∧
    designRate irregularPair.lam irregularPair.rho = 1 / 2 ∧
    Tendsto (irregularPair.iter (43 / 100) (43 / 100)) atTop (𝓝 0) ∧
    ¬ Tendsto ((regularPair 1 4).iter (43 / 100) (43 / 100)) atTop (𝓝 0) ∧
    Tendsto (irregularPair.iter (23 / 50) (23 / 50)) atTop (𝓝 0) ∧
    Tendsto ((regularPair 1 4).iter (21 / 50) (21 / 50)) atTop (𝓝 0) := by
  refine ⟨?_, designRate_irregular, ?_, regular36_stalls.2, irregular_converges, regular36_converges⟩
  · rw [designRate_regular]
    norm_num
  · exact irregularPair.converges_of_le (by norm_num) (by norm_num) (by norm_num) irregular_converges

/-- **Stability of the two rate-`1/2` ensembles:** the `(3, 6)`-regular ensemble has `λ'(0) = 0`,
so it is stable for every `ε`; the irregular ensemble has `λ'(0) · ρ'(1) = (2/5) · 5 = 2`, so its
stability condition reads `2 ε < 1`. -/
theorem stability_witnesses :
    HasDerivAt (regularPair 1 4).lam 0 0 ∧ HasDerivAt (regularPair 1 4).rho 5 1 ∧
    HasDerivAt irregularPair.lam (2 / 5) 0 ∧ HasDerivAt irregularPair.rho 5 1 ∧
    (23 / 50 : ℝ) * (2 / 5) * 5 < 1 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · have h := hasDerivAt_pow (1 + 1) (0 : ℝ)
    simpa [regularPair] using h
  · have h := hasDerivAt_pow (4 + 1) (1 : ℝ)
    simpa [regularPair] using h
  · have h1 : HasDerivAt (fun x : ℝ => 2 / 5 * x) (2 / 5) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 / 5 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 1 / 5 * x ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 5 : ℝ)
    have h5 : HasDerivAt (fun x : ℝ => 2 / 5 * x ^ 5) 0 0 := by
      simpa using (hasDerivAt_pow 5 (0 : ℝ)).const_mul (2 / 5 : ℝ)
    have h := (h1.fun_add h2).fun_add h5
    simpa [irregularPair] using h
  · have h := hasDerivAt_pow 5 (1 : ℝ)
    simpa [irregularPair] using h

/-! ## Section 7: Heavy-Tail / Poisson (Tornado) Ensembles Approach Capacity -/

/-- The **heavy-tail left distribution** of Luby–Mitzenmacher–Shokrollahi–Spielman:
`λ_D(x) = (1 / H_D) · ∑_{i=1}^{D} x ^ i / i` (variable degrees `2, …, D + 1`). -/
noncomputable def heavyTailLam (D : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ range D, x ^ (i + 1) / ((i : ℝ) + 1)) / ((harmonic D : ℚ) : ℝ)

/-- The **Poisson right distribution** `ρ_α(x) = exp (α (x - 1))`. -/
noncomputable def poissonRho (α : ℝ) (x : ℝ) : ℝ := Real.exp (α * (x - 1))

/-- The heavy-tail / Poisson pair as a degree-distribution pair. -/
noncomputable def heavyTailPoissonPair (D : ℕ) (hD : 1 ≤ D) (α : ℝ) (hα : 0 ≤ α) : DegreePair where
  lam := heavyTailLam D
  rho := poissonRho α
  lam_mono := by
    intro x hx y _ hxy
    unfold heavyTailLam
    apply div_le_div_of_nonneg_right _ (harmonic_pos_real D hD).le
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy _) (by positivity)
  rho_mono := by
    intro x _ y _ hxy
    unfold poissonRho
    apply Real.exp_le_exp.mpr
    nlinarith
  lam_zero := by
    unfold heavyTailLam
    simp
  lam_one := by
    unfold heavyTailLam
    rw [harmonic_cast_eq]
    simp only [one_pow]
    exact div_self (by
      rw [← harmonic_cast_eq]
      exact (harmonic_pos_real D hD).ne')
  rho_zero_nonneg := (Real.exp_pos _).le
  rho_one := by simp [poissonRho]
  lam_cont := by
    unfold heavyTailLam
    fun_prop
  rho_cont := by
    unfold poissonRho
    fun_prop

/-- Partial sums of the logarithm series: `∑_{i=1}^{D} y ^ i / i ≤ -ln (1 - y)` for `0 ≤ y < 1`. -/
theorem sum_pow_div_le_neg_log (D : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    ∑ i ∈ range D, y ^ (i + 1) / ((i : ℝ) + 1) ≤ -Real.log (1 - y) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := y) (by
    rw [abs_of_nonneg h0]
    exact h1)
  exact sum_le_hasSum (range D) (fun i _ => by positivity) hs

/-- **Linear domination of heavy-tail / Poisson density evolution:**
`ε · λ_D(1 - ρ_α(1 - x)) ≤ (ε α / H_D) · x` for `x ≥ 0`, because `λ_D(y) ≤ -ln (1 - y) / H_D` and
`1 - ρ_α(1 - x) = 1 - exp (-α x)`. -/
theorem heavyTail_deMap_le (D : ℕ) (hD : 1 ≤ D) {α ε x : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hx : 0 ≤ x) :
    deMap ε (heavyTailLam D) (poissonRho α) x ≤ ε * α * x / ((harmonic D : ℚ) : ℝ) := by
  have hH := harmonic_pos_real D hD
  have hy0 : 0 ≤ 1 - Real.exp (-(α * x)) := by
    have h : Real.exp (-(α * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hy1 : 1 - Real.exp (-(α * x)) < 1 := by linarith [Real.exp_pos (-(α * x))]
  have hsum := sum_pow_div_le_neg_log D hy0 hy1
  have hlog : -Real.log (1 - (1 - Real.exp (-(α * x)))) = α * x := by
    rw [sub_sub_cancel, Real.log_exp]
    ring
  rw [hlog] at hsum
  have hrho : poissonRho α (1 - x) = Real.exp (-(α * x)) := by
    unfold poissonRho
    congr 1
    ring
  unfold deMap heavyTailLam
  rw [hrho]
  calc ε * ((∑ i ∈ range D, (1 - Real.exp (-(α * x))) ^ (i + 1) / ((i : ℝ) + 1)) /
        ((harmonic D : ℚ) : ℝ))
      ≤ ε * (α * x / ((harmonic D : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hH.le) hε
    _ = ε * α * x / ((harmonic D : ℚ) : ℝ) := by ring

/-- **Heavy-tail / Poisson peeling succeeds below `H_D / α`:** if `ε · α < H_D`, density evolution
converges to zero from every starting point in `[0, 1]`. -/
theorem heavyTail_converges (D : ℕ) (hD : 1 ≤ D) {α ε x₀ : ℝ} (hα : 0 ≤ α) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hx : x₀ ∈ Set.Icc (0 : ℝ) 1) (hlt : ε * α < ((harmonic D : ℚ) : ℝ)) :
    Tendsto ((heavyTailPoissonPair D hD α hα).iter ε x₀) atTop (𝓝 0) := by
  have hH := harmonic_pos_real D hD
  have hstrict : ∀ x, 0 < x → deMap ε (heavyTailLam D) (poissonRho α) x < x := by
    intro x hx0
    calc deMap ε (heavyTailLam D) (poissonRho α) x
        ≤ ε * α * x / ((harmonic D : ℚ) : ℝ) := heavyTail_deMap_le D hD hα hε0 hx0.le
      _ < x := by
          rw [div_lt_iff₀ hH]
          nlinarith
  apply DegreePair.iter_tendsto_zero _ hε0 hε1 hx
  · rcases hx.1.eq_or_lt with h | h
    · rw [← h]
      exact ((heavyTailPoissonPair D hD α hα).deMap_zero ε).le
    · exact (hstrict x₀ h).le
  · intro x hx0 _
    exact hstrict x hx0

/-- The heavy-tail distribution has `λ_D'(0) = 1 / H_D`. -/
theorem hasDerivAt_heavyTailLam_zero (D : ℕ) (hD : 1 ≤ D) :
    HasDerivAt (heavyTailLam D) (1 / ((harmonic D : ℚ) : ℝ)) 0 := by
  have hterm : ∀ i ∈ range D,
      HasDerivAt (fun x : ℝ => x ^ (i + 1) / ((i : ℝ) + 1)) ((0 : ℝ) ^ i) 0 := by
    intro i _
    have h := (hasDerivAt_pow (i + 1) (0 : ℝ)).div_const ((i : ℝ) + 1)
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    have he : ((i + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (i + 1 - 1) / ((i : ℝ) + 1) = (0 : ℝ) ^ i := by
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [he] at h
    exact h
  have hsum := HasDerivAt.fun_sum hterm
  have hval : ∑ i ∈ range D, (0 : ℝ) ^ i = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      exact zero_pow hi
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  rw [hval] at hsum
  exact hsum.div_const _

/-- The Poisson distribution has `ρ_α'(1) = α`. -/
theorem hasDerivAt_poissonRho_one (α : ℝ) : HasDerivAt (poissonRho α) α 1 := by
  have h1 : HasDerivAt (fun x : ℝ => α * (x - 1)) α 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul α
  have h2 := h1.exp
  have he : Real.exp (α * ((1 : ℝ) - 1)) * α = α := by simp
  rw [he] at h2
  exact h2

/-- **Exact density-evolution threshold of heavy-tail / Poisson ensembles:** `ε* = H_D / α`.
Peeling succeeds from every start when `ε α < H_D` and, by the stability condition, from no
positive start when `ε α > H_D`. -/
theorem heavyTail_threshold_exact (D : ℕ) (hD : 1 ≤ D) {α ε : ℝ} (hα : 0 ≤ α) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    (ε * α < ((harmonic D : ℚ) : ℝ) → ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto ((heavyTailPoissonPair D hD α hα).iter ε x₀) atTop (𝓝 0)) ∧
    (((harmonic D : ℚ) : ℝ) < ε * α → ∀ x₀, 0 < x₀ → x₀ ≤ 1 →
      ¬ Tendsto ((heavyTailPoissonPair D hD α hα).iter ε x₀) atTop (𝓝 0)) := by
  have hH := harmonic_pos_real D hD
  constructor
  · intro hlt x₀ hx
    exact heavyTail_converges D hD hα hε0 hε1 hx hlt
  · intro hgt x₀ hx0 hx1
    have hunstab : 1 < ε * (1 / ((harmonic D : ℚ) : ℝ)) * α := by
      have he : ε * (1 / ((harmonic D : ℚ) : ℝ)) * α = ε * α / ((harmonic D : ℚ) : ℝ) := by ring
      rw [he, one_lt_div hH]
      exact hgt
    exact (stability_necessary (heavyTailPoissonPair D hD α hα) hε0 hε1
      (hasDerivAt_heavyTailLam_zero D hD) (hasDerivAt_poissonRho_one α) hunstab hx0 hx1).2

/-- Telescoping sum `∑_{i=0}^{D-1} 1 / ((i + 1) (i + 2)) = D / (D + 1)`. -/
theorem sum_inv_succ_mul (D : ℕ) :
    ∑ i ∈ range D, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) = (D : ℝ) / ((D : ℝ) + 1) := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Left integral:** `∫₀¹ λ_D = (D / (D + 1)) / H_D`, so the average variable degree is
`H_D (D + 1) / D ≈ ln D`. -/
theorem integral_heavyTailLam (D : ℕ) :
    ∫ x in (0 : ℝ)..1, heavyTailLam D x = (D : ℝ) / ((D : ℝ) + 1) / ((harmonic D : ℚ) : ℝ) := by
  unfold heavyTailLam
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ i ∈ range D, ∫ x in (0 : ℝ)..1, x ^ (i + 1) / ((i : ℝ) + 1) =
        1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      intro i _
      rw [intervalIntegral.integral_div, integral_pow]
      have h1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((i : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, sub_zero]
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_inv_succ_mul]
  · intro i _
    exact (by fun_prop : Continuous fun x : ℝ => x ^ (i + 1) / ((i : ℝ) + 1)).intervalIntegrable 0 1

/-- **Right integral:** `∫₀¹ ρ_α = (1 - exp (-α)) / α` for `α ≠ 0`. -/
theorem integral_poissonRho {α : ℝ} (hα : α ≠ 0) :
    ∫ x in (0 : ℝ)..1, poissonRho α x = (1 - Real.exp (-α)) / α := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.exp (α * (x - 1)) / α) (poissonRho α x) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => α * (x - 1)) α x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul α
    have h2 := (h1.exp).div_const α
    have he : Real.exp (α * (x - 1)) * α / α = poissonRho α x := by
      unfold poissonRho
      field_simp
    rw [he] at h2
    exact h2
  have hint : IntervalIntegrable (poissonRho α) MeasureTheory.volume 0 1 :=
    (by unfold poissonRho; fun_prop : Continuous (poissonRho α)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : α * ((1 : ℝ) - 1) = 0 := by ring
  have e0 : α * ((0 : ℝ) - 1) = -α := by ring
  rw [e1, e0, Real.exp_zero]
  field_simp

/-- **Rate identity for heavy-tail / Poisson ensembles:** with threshold `ε* = H_D / α`,
`1 - R = (1 - exp (-α)) · ((D + 1) / D) · ε*`. -/
theorem tornado_rate_identity (D : ℕ) (hD : 1 ≤ D) {α : ℝ} (hα : 0 < α) :
    1 - designRate (heavyTailLam D) (poissonRho α) =
      (1 - Real.exp (-α)) * (((D : ℝ) + 1) / (D : ℝ)) * (((harmonic D : ℚ) : ℝ) / α) := by
  have hH := harmonic_pos_real D hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  unfold designRate
  rw [integral_heavyTailLam, integral_poissonRho hα.ne']
  field_simp
  ring

/-- **Capacity sandwich:** the exact threshold `ε* = H_D / α` of the heavy-tail / Poisson ensemble
satisfies `(1 - R) · D / (D + 1) < ε*`, and `ε* ≤ 1 - R` whenever `α ≥ H_D` (i.e. `ε* ≤ 1`).
The decodable erasure fraction is therefore within a factor `1 - 1 / (D + 1)` of the optimum
`1 - R` dictated by the capacity `1 - ε` of the erasure channel, at average variable degree
`H_D (D + 1) / D ≈ ln D`. -/
theorem tornado_capacity_sandwich (D : ℕ) (hD : 1 ≤ D) {α : ℝ} (hα : 0 < α) :
    (1 - designRate (heavyTailLam D) (poissonRho α)) * ((D : ℝ) / ((D : ℝ) + 1)) <
        ((harmonic D : ℚ) : ℝ) / α ∧
    (((harmonic D : ℚ) : ℝ) ≤ α →
      ((harmonic D : ℚ) : ℝ) / α ≤ 1 - designRate (heavyTailLam D) (poissonRho α)) := by
  have hH := harmonic_pos_real D hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hratio : (0 : ℝ) < ((harmonic D : ℚ) : ℝ) / α := div_pos hH hα
  rw [tornado_rate_identity D hD hα]
  constructor
  · have he : (1 - Real.exp (-α)) * (((D : ℝ) + 1) / (D : ℝ)) * (((harmonic D : ℚ) : ℝ) / α) *
        ((D : ℝ) / ((D : ℝ) + 1)) = (1 - Real.exp (-α)) * (((harmonic D : ℚ) : ℝ) / α) := by
      field_simp
    rw [he]
    have hexp := Real.exp_pos (-α)
    nlinarith
  · intro hle
    have hlog : Real.log ((D : ℝ) + 1) ≤ α := by
      have h := log_add_one_le_harmonic D
      push_cast at h
      linarith
    have hexp : Real.exp (-α) ≤ 1 / ((D : ℝ) + 1) := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      calc (D : ℝ) + 1 = Real.exp (Real.log ((D : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp α := Real.exp_le_exp.mpr hlog
    have hfac : 1 ≤ (1 - Real.exp (-α)) * (((D : ℝ) + 1) / (D : ℝ)) := by
      have h1 : (1 - 1 / ((D : ℝ) + 1)) * (((D : ℝ) + 1) / (D : ℝ)) = 1 := by
        field_simp
        ring
      have h2 : (0 : ℝ) ≤ ((D : ℝ) + 1) / (D : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show 1 - 1 / ((D : ℝ) + 1) ≤ 1 - Real.exp (-α) by
        linarith) h2]
    nlinarith

/-- **Heavy-tail / Poisson (Tornado) ensembles approach capacity:** for every erasure probability
`ε ≤ (1 - R) · D / (D + 1)`, where `R` is the design rate, density evolution converges to zero
from every starting point. As `D → ∞` the decodable erasure fraction approaches `1 - R`, i.e.
the rate approaches the capacity `1 - ε`. -/
theorem tornado_capacity_approaching (D : ℕ) (hD : 1 ≤ D) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hε : ε ≤ (1 - designRate (heavyTailLam D) (poissonRho α)) * ((D : ℝ) / ((D : ℝ) + 1))) :
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto ((heavyTailPoissonPair D hD α hα.le).iter ε x₀) atTop (𝓝 0) := by
  intro x₀ hx
  have hlt := (tornado_capacity_sandwich D hD hα).1
  have hεα : ε * α < ((harmonic D : ℚ) : ℝ) := by
    have h := lt_of_le_of_lt hε hlt
    rwa [lt_div_iff₀ hα] at h
  exact heavyTail_converges D hD hα.le hε0 hε1 hx hεα

/-! ## Section 8: The Density-Evolution Threshold -/

/-- The **density-evolution (peeling) threshold** `ε* = sup {ε ∈ [0, 1] | x_n → 0}` of an
ensemble, where `x_n` is the density-evolution trajectory started from the channel erasure
fraction `x₀ = ε`. -/
noncomputable def deThreshold (P : DegreePair) : ℝ :=
  sSup {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ Tendsto (P.iter ε ε) atTop (𝓝 0)}

/-- Density evolution trivially converges on the noiseless channel `ε = 0`. -/
theorem DegreePair.converges_zero (P : DegreePair) : Tendsto (P.iter 0 0) atTop (𝓝 0) :=
  (P.converges_iff (le_refl 0) zero_le_one).mpr (fun _ hx hx0 => absurd hx (not_lt.mpr hx0))

/-- A channel parameter at which peeling succeeds is a lower bound on the threshold. -/
theorem le_deThreshold (P : DegreePair) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : Tendsto (P.iter ε ε) atTop (𝓝 0)) : ε ≤ deThreshold P :=
  le_csSup ⟨1, fun _ hx => hx.2.1⟩ ⟨hε0, hε1, h⟩

/-- A channel parameter at which peeling fails is an upper bound on the threshold. -/
theorem deThreshold_le (P : DegreePair) {ε : ℝ} (hε0 : 0 ≤ ε)
    (h : ¬ Tendsto (P.iter ε ε) atTop (𝓝 0)) : deThreshold P ≤ ε := by
  refine csSup_le ?_ ?_
  · exact ⟨0, le_refl 0, zero_le_one, P.converges_zero⟩
  · intro x hx
    by_contra hlt
    exact h (P.converges_of_le hε0 (not_le.mp hlt).le hx.2.1 hx.2.2)

/-- The threshold lies in `[0, 1]`. -/
theorem deThreshold_mem (P : DegreePair) : deThreshold P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_deThreshold P (le_refl 0) zero_le_one P.converges_zero,
    csSup_le (show Set.Nonempty {ε : ℝ | 0 ≤ ε ∧ ε ≤ 1 ∧ Tendsto (P.iter ε ε) atTop (𝓝 0)} from
      ⟨0, le_refl 0, zero_le_one, P.converges_zero⟩) (fun _ hx => hx.2.1)⟩

/-- **Threshold from a dichotomy:** if peeling succeeds for every `ε < t` and fails for every
`ε ∈ (t, 1]`, where `0 < t ≤ 1`, then the threshold equals `t`. -/
theorem deThreshold_eq_of_dichotomy (P : DegreePair) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hgood : ∀ ε, 0 ≤ ε → ε < t → Tendsto (P.iter ε ε) atTop (𝓝 0))
    (hbad : ∀ ε, t < ε → ε ≤ 1 → ¬ Tendsto (P.iter ε ε) atTop (𝓝 0)) : deThreshold P = t := by
  have hmem := deThreshold_mem P
  apply le_antisymm
  · by_contra hlt
    have hlt' : t < deThreshold P := not_le.mp hlt
    have hmid1 : t < (t + deThreshold P) / 2 := by linarith
    have hmid2 : (t + deThreshold P) / 2 < deThreshold P := by linarith
    have hle := deThreshold_le P (by linarith) (hbad _ hmid1 (by linarith [hmem.2]))
    linarith
  · by_contra hlt
    have hlt' : deThreshold P < t := not_le.mp hlt
    have hmid1 : deThreshold P < (deThreshold P + t) / 2 := by linarith
    have hmid2 : (deThreshold P + t) / 2 < t := by linarith
    have hle := le_deThreshold P (by linarith [hmem.1]) (by linarith)
      (hgood _ (by linarith [hmem.1]) hmid2)
    linarith

/-- **Certified threshold gap between irregular and regular rate-`1/2` ensembles:**
`0.42 ≤ ε*(3, 6) ≤ 0.43` and `ε*(irregularPair) ≥ 0.46`, so the irregular ensemble's threshold
exceeds the `(3, 6)`-regular threshold by at least `0.03`. -/
theorem threshold_gap_irregular_regular36 :
    (21 / 50 : ℝ) ≤ deThreshold (regularPair 1 4) ∧ deThreshold (regularPair 1 4) ≤ 43 / 100 ∧
    (23 / 50 : ℝ) ≤ deThreshold irregularPair ∧
    deThreshold (regularPair 1 4) + 3 / 100 ≤ deThreshold irregularPair := by
  have h1 := le_deThreshold (regularPair 1 4) (by norm_num) (by norm_num) regular36_converges
  have h2 := deThreshold_le (regularPair 1 4) (ε := 43 / 100) (by norm_num) regular36_stalls.2
  have h3 := le_deThreshold irregularPair (by norm_num) (by norm_num) irregular_converges
  exact ⟨h1, h2, h3, by linarith⟩

/-- **Exact threshold of cycle codes:** the `(2, b + 2)`-regular ensemble with `b ≥ 1` has
threshold exactly `1 / (b + 1) = 1 / ρ'(1)`, the stability bound. -/
theorem cycle_code_deThreshold (b : ℕ) (hb : 1 ≤ b) :
    deThreshold (regularPair 0 b) = 1 / ((b : ℝ) + 1) := by
  have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  apply deThreshold_eq_of_dichotomy
  · positivity
  · rw [div_le_one hb0]
    linarith
  · intro ε hε0 hεt
    have hε1 : ε ≤ 1 := by
      have : 1 / ((b : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hb0]
        linarith
      linarith
    have hstab : ε * ((b : ℝ) + 1) < 1 := by rwa [lt_div_iff₀ hb0] at hεt
    exact (cycle_code_threshold b hε0 hε1).1 hstab ε ⟨hε0, hε1⟩
  · intro ε hεt hε1
    have hε0 : 0 < ε := lt_trans (by positivity) hεt
    have hunstab : 1 < ε * ((b : ℝ) + 1) := by rwa [div_lt_iff₀ hb0] at hεt
    exact (cycle_code_threshold b hε0.le hε1).2 hunstab ε hε0 hε1

/-- **Exact threshold of heavy-tail / Poisson ensembles:** if `H_D ≤ α`, the threshold is exactly
`ε* = H_D / α`, and it is sandwiched by the design rate `R`:
`(1 - R) · D / (D + 1) < ε* ≤ 1 - R`. -/
theorem heavyTail_deThreshold (D : ℕ) (hD : 1 ≤ D) {α : ℝ} (hα : 0 < α)
    (hHα : ((harmonic D : ℚ) : ℝ) ≤ α) :
    deThreshold (heavyTailPoissonPair D hD α hα.le) = ((harmonic D : ℚ) : ℝ) / α ∧
    (1 - designRate (heavyTailLam D) (poissonRho α)) * ((D : ℝ) / ((D : ℝ) + 1)) <
      deThreshold (heavyTailPoissonPair D hD α hα.le) ∧
    deThreshold (heavyTailPoissonPair D hD α hα.le) ≤
      1 - designRate (heavyTailLam D) (poissonRho α) := by
  have hH := harmonic_pos_real D hD
  have heq : deThreshold (heavyTailPoissonPair D hD α hα.le) = ((harmonic D : ℚ) : ℝ) / α := by
    apply deThreshold_eq_of_dichotomy
    · positivity
    · rwa [div_le_one hα]
    · intro ε hε0 hεt
      have hε1 : ε ≤ 1 := by
        have : ((harmonic D : ℚ) : ℝ) / α ≤ 1 := by rwa [div_le_one hα]
        linarith
      have hlt : ε * α < ((harmonic D : ℚ) : ℝ) := by rwa [lt_div_iff₀ hα] at hεt
      exact (heavyTail_threshold_exact D hD hα.le hε0 hε1).1 hlt ε ⟨hε0, hε1⟩
    · intro ε hεt hε1
      have hε0 : 0 < ε := lt_trans (by positivity) hεt
      have hgt : ((harmonic D : ℚ) : ℝ) < ε * α := by rwa [div_lt_iff₀ hα] at hεt
      exact (heavyTail_threshold_exact D hD hα.le hε0.le hε1).2 hgt ε hε0 hε1
  have hsand := tornado_capacity_sandwich D hD hα
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact hsand.1
  · rw [heq]
    exact hsand.2 hHα

end PNP.LMSS01PeelingDensityEvolutionCore
