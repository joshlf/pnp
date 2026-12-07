/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Optimal Available (`OA`), `BKP '07` Online Speed Scaling & Thermal Duality

This module formalizes the online deadline speed-scaling and thermal-management theory of
Bansal, Kimbrel, and Pruhs (`BKP '07`, `doi:10.1145/1206035.1206038`, *Speed Scaling to Manage
Energy and Temperature*, JACM 54(1), 2007):

1. **Exact `α ^ α` Characterization of Optimal Available (`OA`):**
   - *Upper bound*: Using the `BKP '07` potential
     `Φ = α ∑ Δ_v s_A(v)^α - α^2 ∑ w_{O,j} s_A(d_j)^{α-1}`, together with a self-contained
     proof of pointwise arrival monotonicity (`s_A ≤ s_A'`) and Abel summation-by-parts KKT
     identities for remaining-workload YDS profiles, every online `OA` trace satisfies
     `E(OA) ≤ α ^ α * E(OPT)` for all `α > 1`.
   - *Exact tight lower bound*: A geometric staircase adversarial family proves that for every
     real `α > 1` and every `ε > 0`, there exists an instance with `E(OA) > (α^α - ε) * E(OPT)`.
     Explicit finite rational witnesses certify `E(OA) / E(OPT) > 3.8984` (approaching `4 = 2^2`)
     at `α = 2` and `E(OA) / E(OPT) > 25.5715` (approaching `27 = 3^3`) at `α = 3`.
2. **`BKP '07` Online Algorithm & `2 (α / (α - 1)) ^ α e ^ α` Competitive Ratio:**
   - Exact continuous feasibility kernel `∫_r^{d - (d - r)/e} 1/(d - t) dt = 1` via the
     Fundamental Theorem of Calculus, proving deadline feasibility for every interval.
   - Exact continuous sharpness on the uniform unit-density stream (`s_BKP(t) = min(t/(1-t), e-1)`,
     `∫_0^1 s_BKP(t) dt = 1`), yielding the unscaled `c = 9/10 < 1` deadline-miss counterexample
     (`9/10 < 1`) alongside a discrete single-job `c = 9/10` counterexample.
   - Discrete two-sided Hardy–Littlewood `L^p` maximal inequality (`2 (p / (p - 1)) ^ p`) via
     discrete sunrise lemmas and `N`-fold refinement, proving `BKP '07`'s competitive ratio
     `E(BKP) ≤ 2 (α / (α - 1)) ^ α e ^ α * E(OPT)` for all `α > 1`.
   - Quantitative separation at `α = 10`: `75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10`
     (`BKP` beats `OA` by more than `75,000×` at `α = 10`).
3. **Newtonian Cooling Thermal Duality (`dT / dt = P(s) - b T`):**
   - Continuous Duhamel integral solution `T(t) = T_0 e^{-bt} + ∫_0^t e^{-b(t-u)} P(u) du`
     verified via `HasDerivAt` (`dT/dt = P(t) - b T(t)`), plus steady-state equilibrium `P / b`.
   - Discrete thermal minimax Lagrangian duality with backward-cooled effective slot weights
     `w_eff(u) = ∑_{k ≥ u} η_k γ^{k - u}`, weak duality, and exact zero-gap KKT optimality.
   - Concrete 2-slot Energy-vs-Temperature Pareto separation (`γ = 3/4, W = 7, α = 2`):
     YDS `(7/2, 7/2)` minimizes energy (`49/2 < 25`) with peak temperature `343/16 > 21`,
     while thermal-KKT `(4, 3)` achieves zero thermal duality gap (`T_max = Dual = 21 < 343/16`)
     at strictly higher energy (`25 > 49/2`).

## Prior-Art Credit & Scope Distinction

This module formalizes *continuous-speed* strictly convex power scaling (`s ∈ ℝ≥0`, `P(s) = s^α`,
`α > 1`) and continuous Newtonian thermal dynamics (`dT/dt = P(s) - b T`). It is distinct from
and explicitly credits prior Lean formalizations of discrete-slot binary on/off sleep-state
power-down scheduling in `https://github.com/gbid/power-down-scheduling`
(`47eaa7460f3726879d6eef91f77db179ba0de3a9`) and `L_2`-norm parallel makespan barriers in
`joangorting/ainders-l2-makespan-barrier` (`ffcf6a8ed06aa9e678f9b95252a6f0efa9511e3b`).
-/

namespace PNP.BKPOptimalAvailableAndThermalDualityCore

open scoped BigOperators

/-! ## Section 1: Power Convexity, Young's Inequality & Ratio Constants -/

/-- Power function `P(s) = s ^ α` (`α > 1`, `s ≥ 0`). -/
noncomputable def bkpPower (α s : ℝ) : ℝ := s ^ α

/-- Legendre–Fenchel conjugate `P^*(λ) = (α - 1) (λ / α)^{α / (α - 1)}` of `P(s) = s ^ α`. -/
noncomputable def bkpPowerConj (α lam : ℝ) : ℝ :=
  (α - 1) * (lam / α) ^ (α / (α - 1))

/-- Exact competitive ratio `α ^ α` of Optimal Available (`OA`) under `P(s) = s ^ α`. -/
noncomputable def oaCompetitiveRatio (α : ℝ) : ℝ := α ^ α

/-- Competitive ratio bound `2 (α / (α - 1)) ^ α e ^ α` of the `BKP '07` online algorithm. -/
noncomputable def bkpCompetitiveRatio (α : ℝ) : ℝ :=
  2 * (α / (α - 1)) ^ α * (Real.exp 1) ^ α

/-- Nonnegativity of `bkpPower α s` for `s ≥ 0`. -/
theorem bkpPower_nonneg (α : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bkpPower α s :=
  Real.rpow_nonneg hs α

/-- Nonnegativity of `bkpPowerConj α lam` for `α > 1` and `lam ≥ 0`. -/
theorem bkpPowerConj_nonneg {α lam : ℝ} (hα : 1 < α) (hlam : 0 ≤ lam) :
    0 ≤ bkpPowerConj α lam := by
  unfold bkpPowerConj
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  exact mul_nonneg hα1.le (Real.rpow_nonneg (div_nonneg hlam hα0.le) _)

/-- Hölder conjugate pairing `(α, α / (α - 1))` for every `α > 1`. -/
theorem bkp_holderConjugate {α : ℝ} (hα : 1 < α) : Real.HolderConjugate α (α / (α - 1)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  rw [Real.holderConjugate_iff]
  refine ⟨hα, ?_⟩
  field_simp [hα0.ne', hα1.ne']
  ring

/-- **Fenchel–Young Inequality for `P(s) = s ^ α`:**
For all `α > 1` and `s, lam ≥ 0`, `lam * s ≤ s ^ α + P^*(lam)`. -/
theorem bkp_fenchel_young {α s lam : ℝ} (hα : 1 < α) (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    lam * s ≤ bkpPower α s + bkpPowerConj α lam := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hconj := bkp_holderConjugate hα
  have hq : 0 < α / (α - 1) := div_pos hα0 hα1
  have ha : 0 ≤ α ^ (1 / α) * s := mul_nonneg (Real.rpow_nonneg hα0.le _) hs
  have hb : 0 ≤ lam / α ^ (1 / α) := div_nonneg hlam (Real.rpow_nonneg hα0.le _)
  have hy := Real.young_inequality_of_nonneg ha hb hconj
  have hαpow_pos : 0 < α ^ (1 / α) := Real.rpow_pos_of_pos hα0 _
  have hmul : (α ^ (1 / α) * s) * (lam / α ^ (1 / α)) = lam * s := by
    field_simp [hαpow_pos.ne']
  have hterm1 : (α ^ (1 / α) * s) ^ α / α = s ^ α := by
    rw [Real.mul_rpow (Real.rpow_nonneg hα0.le _) hs, ← Real.rpow_mul hα0.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one]
    field_simp [hα0.ne']
  have hterm2 : (lam / α ^ (1 / α)) ^ (α / (α - 1)) / (α / (α - 1)) = bkpPowerConj α lam := by
    unfold bkpPowerConj
    rw [Real.div_rpow hlam hαpow_pos.le, ← Real.rpow_mul hα0.le]
    have hexp : (1 / α) * (α / (α - 1)) = 1 / (α - 1) := by
      field_simp [hα0.ne', hα1.ne']
    rw [hexp, Real.div_rpow hlam hα0.le]
    have hsplit : α ^ (α / (α - 1)) = α * α ^ (1 / (α - 1)) := by
      calc α ^ (α / (α - 1))
          = α ^ (1 + 1 / (α - 1)) := by
              congr 1
              field_simp [hα1.ne']
              ring
        _ = α ^ (1 : ℝ) * α ^ (1 / (α - 1)) := Real.rpow_add hα0 1 (1 / (α - 1))
        _ = α * α ^ (1 / (α - 1)) := by rw [Real.rpow_one]
    rw [hsplit]
    have hpow_ne : α ^ (1 / (α - 1)) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
    field_simp [hα0.ne', hα1.ne', hpow_ne]
  rw [hmul, hterm1, hterm2] at hy
  exact hy

/-- **Exact Conjugate Value at the Marginal Price `λ = α * s ^ (α - 1)`:**
`bkpPowerConj α (α * s ^ (α - 1)) = (α - 1) * s ^ α` for all `α > 1` and `s ≥ 0`. -/
theorem bkpPowerConj_grad {α s : ℝ} (hα : 1 < α) (hs : 0 ≤ s) :
    bkpPowerConj α (α * s ^ (α - 1)) = (α - 1) * bkpPower α s := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  unfold bkpPowerConj bkpPower
  rw [mul_div_cancel_left₀ _ hα0.ne', ← Real.rpow_mul hs]
  have hexp : (α - 1) * (α / (α - 1)) = α := mul_div_cancel₀ α hα1.ne'
  rw [hexp]

/-- **Convex Tangent Lower Bound for `P(s) = s ^ α`:**
For all `α > 1` and `s, z ≥ 0`, `z ^ α + α * z ^ (α - 1) * (s - z) ≤ s ^ α`. -/
theorem bkp_tangent_ineq {α s z : ℝ} (hα : 1 < α) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    z ^ α + α * z ^ (α - 1) * (s - z) ≤ s ^ α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hlam : 0 ≤ α * z ^ (α - 1) := mul_nonneg hα0.le (Real.rpow_nonneg hz _)
  have hfy := bkp_fenchel_young hα hs hlam
  rw [bkpPowerConj_grad hα hz] at hfy
  unfold bkpPower at hfy
  have hzmul : z ^ (α - 1) * z = z ^ α := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [Real.zero_rpow hα1.ne', zero_mul, Real.zero_rpow hα0.ne']
    · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
      calc z ^ (α - 1) * z
          = z ^ (α - 1) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = z ^ ((α - 1) + 1) := (Real.rpow_add hzpos (α - 1) 1).symm
        _ = z ^ α := by ring_nf
  have hexp : α * z ^ (α - 1) * (s - z) = (α * z ^ (α - 1)) * s - α * z ^ α := by
    calc α * z ^ (α - 1) * (s - z)
        = (α * z ^ (α - 1)) * s - α * (z ^ (α - 1) * z) := by ring
      _ = (α * z ^ (α - 1)) * s - α * z ^ α := by rw [hzmul]
  linarith

/-- **Bernoulli Inequality for Real Exponents `α > 1`:**
For all `α > 1` and `u ∈ [0, 1]`, `1 - α * u ≤ (1 - u) ^ α`. -/
theorem bkp_bernoulli_rpow {α u : ℝ} (hα : 1 < α) (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - α * u ≤ (1 - u) ^ α := by
  have h := bkp_tangent_ineq hα (s := 1 - u) (z := 1) (by linarith) (by norm_num)
  rw [Real.one_rpow, Real.one_rpow] at h
  linarith

/-- **`BKP '07` Core Drift Young Inequality for `OA`:**
For every `α > 1` and `sA, sO ≥ 0`,
`(1 - α) * sA ^ α + α ^ 2 * sA ^ (α - 1) * sO ≤ α ^ α * sO ^ α`,
with exact equality when `sA = α * sO`. -/
theorem oa_drift_young_ineq {α sA sO : ℝ} (hα : 1 < α) (hsA : 0 ≤ sA) (hsO : 0 ≤ sO) :
    (1 - α) * sA ^ α + α ^ 2 * sA ^ (α - 1) * sO ≤ α ^ α * sO ^ α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hconj := bkp_holderConjugate hα
  have ha : 0 ≤ α * sO := mul_nonneg hα0.le hsO
  have hb : 0 ≤ sA ^ (α - 1) := Real.rpow_nonneg hsA _
  have hy := Real.young_inequality_of_nonneg ha hb hconj
  have hterm1 : (α * sO) ^ α / α = α ^ (α - 1) * sO ^ α := by
    rw [Real.mul_rpow hα0.le hsO]
    have hpow : α ^ α / α = α ^ (α - 1) := by
      calc α ^ α / α = α ^ ((α - 1) + 1) / α := by ring_nf
        _ = (α ^ (α - 1) * α ^ (1 : ℝ)) / α := by rw [Real.rpow_add hα0 (α - 1) 1]
        _ = (α ^ (α - 1) * α) / α := by rw [Real.rpow_one]
        _ = α ^ (α - 1) := mul_div_cancel_right₀ _ hα0.ne'
    calc α ^ α * sO ^ α / α = (α ^ α / α) * sO ^ α := by ring
      _ = α ^ (α - 1) * sO ^ α := by rw [hpow]
  have hterm2 : (sA ^ (α - 1)) ^ (α / (α - 1)) / (α / (α - 1)) = ((α - 1) / α) * sA ^ α := by
    rw [← Real.rpow_mul hsA, mul_div_cancel₀ α hα1.ne']
    field_simp [hα0.ne', hα1.ne']
  rw [hterm1, hterm2] at hy
  have hmul := mul_le_mul_of_nonneg_left hy hα0.le
  have hαpow : α * α ^ (α - 1) = α ^ α := by
    calc α * α ^ (α - 1) = α ^ (1 : ℝ) * α ^ (α - 1) := by rw [Real.rpow_one]
      _ = α ^ (1 + (α - 1)) := (Real.rpow_add hα0 1 (α - 1)).symm
      _ = α ^ α := by ring_nf
  have hrhs : α * (α ^ (α - 1) * sO ^ α + (α - 1) / α * sA ^ α) =
      α ^ α * sO ^ α + (α - 1) * sA ^ α := by
    calc α * (α ^ (α - 1) * sO ^ α + (α - 1) / α * sA ^ α)
        = (α * α ^ (α - 1)) * sO ^ α + (α * ((α - 1) / α)) * sA ^ α := by ring
      _ = α ^ α * sO ^ α + (α - 1) * sA ^ α := by
            rw [hαpow, mul_div_cancel₀ _ hα0.ne']
  have hlhs : α * (α * sO * sA ^ (α - 1)) = α ^ 2 * sA ^ (α - 1) * sO := by ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- Equality case of `oa_drift_young_ineq`: attained exactly at `sA = α * sO`. -/
theorem oa_drift_young_eq {α sO : ℝ} (hα : 1 < α) (hsO : 0 ≤ sO) :
    (1 - α) * (α * sO) ^ α + α ^ 2 * (α * sO) ^ (α - 1) * sO = α ^ α * sO ^ α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  by_cases hs0 : sO = 0
  · subst hs0
    simp [Real.zero_rpow hα0.ne', Real.zero_rpow hα1.ne']
  · have hspos : 0 < sO := lt_of_le_of_ne hsO (Ne.symm hs0)
    have hmul : (α * sO) ^ (α - 1) * (α * sO) = (α * sO) ^ α := by
      calc (α * sO) ^ (α - 1) * (α * sO)
          = (α * sO) ^ (α - 1) * (α * sO) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (α * sO) ^ ((α - 1) + 1) := (Real.rpow_add (mul_pos hα0 hspos) (α - 1) 1).symm
        _ = (α * sO) ^ α := by ring_nf
    calc (1 - α) * (α * sO) ^ α + α ^ 2 * (α * sO) ^ (α - 1) * sO
        = (1 - α) * (α * sO) ^ α + α * ((α * sO) ^ (α - 1) * (α * sO)) := by ring
      _ = (1 - α) * (α * sO) ^ α + α * (α * sO) ^ α := by rw [hmul]
      _ = (α * sO) ^ α := by ring
      _ = α ^ α * sO ^ α := Real.mul_rpow hα0.le hsO

/-- **Quantitative `BKP '07` vs. `OA` Separation at `α = 10` (`> 75,000×`):**
At `α = 10`, `oaCompetitiveRatio 10 = 10^10` while `bkpCompetitiveRatio 10 < 128,000`, so `BKP`
strictly beats `OA` by more than a factor of `75,000`. -/
theorem bkp_beats_oa_at_ten :
    75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10 ∧
    bkpCompetitiveRatio 10 < 128000 ∧
    oaCompetitiveRatio 10 = 10000000000 := by
  have hexp_lt : Real.exp 1 < (272 : ℝ) / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hrpow10 : ∀ x : ℝ, x ^ (10 : ℝ) = x ^ (10 : ℕ) := fun x => by
    norm_cast
  have hbkp_lt : bkpCompetitiveRatio 10 < 2 * ((10 : ℝ) / 9) ^ (10 : ℕ) * ((272 : ℝ) / 100) ^ (10 : ℕ) := by
    unfold bkpCompetitiveRatio
    have hsub : (10 : ℝ) - 1 = 9 := by norm_num
    rw [hsub, hrpow10, hrpow10]
    have hpow_lt : (Real.exp 1) ^ (10 : ℕ) < ((272 : ℝ) / 100) ^ (10 : ℕ) :=
      pow_lt_pow_left₀ hexp_lt hexp_pos.le (by norm_num)
    have hcpos : 0 < 2 * ((10 : ℝ) / 9) ^ (10 : ℕ) := by positivity
    exact mul_lt_mul_of_pos_left hpow_lt hcpos
  have hoa : oaCompetitiveRatio 10 = 10000000000 := by
    unfold oaCompetitiveRatio
    rw [hrpow10]
    norm_num
  have hnum1 : 75000 * (2 * ((10 : ℝ) / 9) ^ (10 : ℕ) * ((272 : ℝ) / 100) ^ (10 : ℕ)) < 10000000000 := by
    norm_num
  have hnum2 : 2 * ((10 : ℝ) / 9) ^ (10 : ℕ) * ((272 : ℝ) / 100) ^ (10 : ℕ) < 128000 := by
    norm_num
  refine ⟨?_, lt_trans hbkp_lt hnum2, hoa⟩
  rw [hoa]
  linarith

/-! ## Section 2: `OA` Exact `α ^ α` Upper Bound via Arrival-Monotone KKT Potential (`BKP '07`) -/

/-- Remaining-workload `OA` (YDS) speed profile `s : Fin m → ℝ` over `m` future slots of durations
`Δ : Fin m → ℝ` (`Δ_v > 0`) for active jobs `j : Fin n` with nonnegative remaining work `w j` and
deadline slot `d j : Fin m`. Because all active jobs are already released at the current time, the
optimal remaining speed profile is characterized uniquely by monotonicity, prefix feasibility, and
tightness at every strict speed drop (and at the final slot when positive). -/
structure OAProfile {m n : ℕ} (Δ : Fin m → ℝ) (d : Fin n → Fin m) (w : Fin n → ℝ) where
  -- Planned speed on each future slot `v`.
  speed : Fin m → ℝ
  -- Speeds are nonnegative.
  speed_nonneg : ∀ v, 0 ≤ speed v
  -- Optimal remaining speed profile is nonincreasing in time.
  speed_antitone : ∀ u v : Fin m, u.val ≤ v.val → speed v ≤ speed u
  -- Cumulative planned capacity covers cumulative remaining work up to every deadline `u`.
  prefix_feas : ∀ u : Fin m,
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ u.val), w j) ≤
      ∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ u.val), Δ v * speed v
  -- Whenever speed strictly drops between `u` and `u + 1`, prefix capacity is tight at `u`.
  drop_tight : ∀ (u : Fin m) (hu : u.val + 1 < m),
    speed ⟨u.val + 1, hu⟩ < speed u →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ u.val), w j) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ u.val), Δ v * speed v
  -- Whenever the final slot has strictly positive speed, total capacity equals total remaining work.
  end_tight : ∀ (hm : 0 < m),
    0 < speed ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ →
      (∑ j : Fin n, w j) = ∑ v : Fin m, Δ v * speed v

/-- Prefix sum of remaining work with deadline at or before `u`. -/
def prefixWork {m n : ℕ} (d : Fin n → Fin m) (w : Fin n → ℝ) (u : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ u.val), w j

/-- Prefix sum of planned work capacity `Δ_v * s_v` up to slot `u`. -/
def prefixCap {m : ℕ} (Δ s : Fin m → ℝ) (u : Fin m) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ u.val), Δ v * s v

-- Interval sum decomposition: subtracting prefix up to `k - 1` from prefix up to `b` leaves `[k, b]`.
private lemma prefix_sub_eq_Icc {m : ℕ} (f : Fin m → ℝ) (k b : ℕ) (hk : 0 < k) (hkb : k ≤ b) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ b), f v) -
      (∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ k - 1), f v) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin m => k ≤ v.val ∧ v.val ≤ b), f v := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : Fin m => v.val ≤ k - 1))
      (Finset.univ.filter (fun v : Fin m => k ≤ v.val ∧ v.val ≤ b)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun v : Fin m => v.val ≤ k - 1) ∪
        Finset.univ.filter (fun v : Fin m => k ≤ v.val ∧ v.val ≤ b) =
        Finset.univ.filter (fun v : Fin m => v.val ≤ b) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

-- Job-indexed version of the interval prefix decomposition.
private lemma prefixWork_sub_eq_Icc {m n : ℕ} (d : Fin n → Fin m) (w : Fin n → ℝ)
    (k b : ℕ) (hk : 0 < k) (hkb : k ≤ b) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ b), w j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ k - 1), w j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ (d j).val ∧ (d j).val ≤ b), w j := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun j : Fin n => (d j).val ≤ k - 1))
      (Finset.univ.filter (fun j : Fin n => k ≤ (d j).val ∧ (d j).val ≤ b)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun j : Fin n => (d j).val ≤ k - 1) ∪
        Finset.univ.filter (fun j : Fin n => k ≤ (d j).val ∧ (d j).val ≤ b) =
        Finset.univ.filter (fun j : Fin n => (d j).val ≤ b) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  ring

/-- **Pointwise Arrival Monotonicity of `OA` Profiles:**
Adding nonnegative work (`w j ≤ w' j` for all `j`) can never decrease `OA`'s planned speed at any
future slot (`p.speed u ≤ p'.speed u`). -/
theorem oa_arrival_monotone {m n : ℕ} {Δ : Fin m → ℝ} (hΔ : ∀ v, 0 < Δ v)
    {d : Fin n → Fin m} {w w' : Fin n → ℝ} (hww' : ∀ j, w j ≤ w' j)
    (p : OAProfile Δ d w) (p' : OAProfile Δ d w') :
    ∀ u : Fin m, p.speed u ≤ p'.speed u := by
  intro u
  by_contra hlt
  push Not at hlt
  have hu_pos : 0 < p.speed u := lt_of_le_of_lt (p'.speed_nonneg u) hlt
  -- Choose `b` to be the rightmost slot where `p.speed b ≥ p.speed u`.
  let S : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => p.speed u ≤ p.speed v)
  have hS_ne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩⟩
  let b : Fin m := S.max' hS_ne
  have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
  have hsu_le_sb : p.speed u ≤ p.speed b := (Finset.mem_filter.mp hb_mem).2
  have hu_le_b : u.val ≤ b.val := by
    have : u ≤ b := Finset.le_max' S u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩)
    exact this
  have hsb_eq_su : p.speed b = p.speed u :=
    le_antisymm (p.speed_antitone u b hu_le_b) hsu_le_sb
  have hb_tight :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ b.val), w j) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ b.val), Δ v * p.speed v := by
    by_cases hlast : b.val + 1 < m
    · let b1 : Fin m := ⟨b.val + 1, hlast⟩
      have hb1_not : b1 ∉ S := by
        intro hmem
        have hle : b1 ≤ b := Finset.le_max' S b1 hmem
        have : b.val + 1 ≤ b.val := hle
        omega
      have hdrop : p.speed b1 < p.speed b := by
        rw [hsb_eq_su]
        by_contra hge
        push Not at hge
        exact hb1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b1, hge⟩)
      exact p.drop_tight b hlast hdrop
    · have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
      have hb_eq : b.val = m - 1 := by omega
      have hpos : 0 < p.speed ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
        have hfin : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = b := Fin.ext hb_eq.symm
        rw [hfin, hsb_eq_su]
        exact hu_pos
      have hend := p.end_tight hm hpos
      have hfltJ : Finset.univ.filter (fun j : Fin n => (d j).val ≤ b.val) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      have hfltV : Finset.univ.filter (fun v : Fin m => v.val ≤ b.val) = Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [hfltJ, hfltV]
      exact hend
  -- Choose `k` to be the leftmost slot `≤ b` where `p'.speed k < p.speed b`.
  let Tset : Finset (Fin m) :=
    Finset.univ.filter (fun v : Fin m => v.val ≤ b.val ∧ p'.speed v < p.speed b)
  have hT_ne : Tset.Nonempty := by
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_le_b, ?_⟩⟩
    rw [hsb_eq_su]; exact hlt
  let k : Fin m := Tset.min' hT_ne
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem Tset hT_ne)
  have hk_le_b : k.val ≤ b.val := hk_mem.2.1
  have hsk'_lt : p'.speed k < p.speed b := hk_mem.2.2
  by_cases hk0 : k.val = 0
  · -- Every slot `v ≤ b` has `p'.speed v < p.speed v`, contradicting prefix feasibility.
    have hsum_lt :
        (∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ b.val), Δ v * p'.speed v) <
          ∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ b.val), Δ v * p.speed v := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro v hv
        have hvb : v.val ≤ b.val := (Finset.mem_filter.mp hv).2
        have hkv : k.val ≤ v.val := by omega
        have h1 : p'.speed v ≤ p'.speed k := p'.speed_antitone k v hkv
        have h2 : p.speed b ≤ p.speed v := p.speed_antitone v b hvb
        exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans hsk'_lt.le h2)) (hΔ v).le
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩, ?_⟩
        have h1 : p'.speed b ≤ p'.speed k := p'.speed_antitone k b hk_le_b
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hsk'_lt) (hΔ b)
    have hw_le :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ b.val), w j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ b.val), w' j :=
      Finset.sum_le_sum fun j _ => hww' j
    have hfeas' := p'.prefix_feas b
    linarith
  · -- `k > 0`: `p'` has a strict drop at `k - 1`, so `p'` is tight at `k - 1`.
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    let km1 : Fin m := ⟨k.val - 1, by omega⟩
    have hkm1_lt : km1.val + 1 < m := by simp [km1]; omega
    have hkm1_not : km1 ∉ Tset := by
      intro hmem
      have hle : k ≤ km1 := Finset.min'_le Tset km1 hmem
      have : k.val ≤ k.val - 1 := hle
      omega
    have hsb_le_km1 : p.speed b ≤ p'.speed km1 := by
      by_contra hlt'
      push Not at hlt'
      exact hkm1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ km1, by simp [km1]; omega, hlt'⟩)
    have hdrop' : p'.speed ⟨km1.val + 1, hkm1_lt⟩ < p'.speed km1 := by
      have hfin : (⟨km1.val + 1, hkm1_lt⟩ : Fin m) = k := Fin.ext (by simp [km1]; omega)
      rw [hfin]
      exact lt_of_lt_of_le hsk'_lt hsb_le_km1
    have hkm1_tight' := p'.drop_tight km1 hkm1_lt hdrop'
    have hkm1_feas := p.prefix_feas km1
    have hb_feas' := p'.prefix_feas b
    have hIcc_lt :
        (∑ v ∈ Finset.univ.filter (fun v : Fin m => k.val ≤ v.val ∧ v.val ≤ b.val),
            Δ v * p'.speed v) <
          ∑ v ∈ Finset.univ.filter (fun v : Fin m => k.val ≤ v.val ∧ v.val ≤ b.val),
            Δ v * p.speed v := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro v hv
        have hkv := (Finset.mem_filter.mp hv).2.1
        have hvb := (Finset.mem_filter.mp hv).2.2
        have h1 : p'.speed v ≤ p'.speed k := p'.speed_antitone k v hkv
        have h2 : p.speed b ≤ p.speed v := p.speed_antitone v b hvb
        exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans hsk'_lt.le h2)) (hΔ v).le
      · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hk_le_b, le_rfl⟩, ?_⟩
        have h1 : p'.speed b ≤ p'.speed k := p'.speed_antitone k b hk_le_b
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hsk'_lt) (hΔ b)
    have hW_le :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ (d j).val ∧ (d j).val ≤ b.val), w j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val ≤ (d j).val ∧ (d j).val ≤ b.val),
            w' j :=
      Finset.sum_le_sum fun j _ => hww' j
    have hsub1 := prefix_sub_eq_Icc (fun v => Δ v * p.speed v) k.val b.val hk_pos hk_le_b
    have hsub2 := prefix_sub_eq_Icc (fun v => Δ v * p'.speed v) k.val b.val hk_pos hk_le_b
    have hsubW1 := prefixWork_sub_eq_Icc d w k.val b.val hk_pos hk_le_b
    have hsubW2 := prefixWork_sub_eq_Icc d w' k.val b.val hk_pos hk_le_b
    simp only [km1] at hkm1_tight' hkm1_feas
    linarith

/-- **Uniqueness of `OA` Profiles:**
Any two `OA` profiles for the same remaining workload `(Δ, d, w)` have identical speeds everywhere. -/
theorem oa_profile_unique {m n : ℕ} {Δ : Fin m → ℝ} (hΔ : ∀ v, 0 < Δ v)
    {d : Fin n → Fin m} {w : Fin n → ℝ} (p₁ p₂ : OAProfile Δ d w) :
    p₁.speed = p₂.speed := by
  funext u
  exact le_antisymm
    (oa_arrival_monotone hΔ (fun _ => le_rfl) p₁ p₂ u)
    (oa_arrival_monotone hΔ (fun _ => le_rfl) p₂ p₁ u)

-- Helper: suffix drop increment `g r - g (r + 1)` when `r + 1 < m`, and `0` at the final slot.
private def abelDrop {m : ℕ} (g : Fin m → ℝ) (r : Fin m) : ℝ :=
  if h : r.val + 1 < m then g r - g ⟨r.val + 1, h⟩ else 0

-- Helper: Abel summation by parts expressing `g u` as tail value plus suffix drop increments.
private lemma abel_decompose {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (u : Fin m) :
    g u = g ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ +
      ∑ r : Fin m, if u.val ≤ r.val then abelDrop g r else 0 := by
  suffices h : ∀ (k : ℕ) (u : Fin m), m - 1 - u.val = k →
      g u = g ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ +
        ∑ r : Fin m, if u.val ≤ r.val then abelDrop g r else 0 from h (m - 1 - u.val) u rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    have hu_lt := u.isLt
    have hu_val : u.val = m - 1 := by omega
    have hu_eq : u = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hu_val
    rw [hu_eq]
    have hzero : (∑ r : Fin m, if (m - 1) ≤ r.val then abelDrop g r else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hle
      · unfold abelDrop
        have hnot : ¬ (r.val + 1 < m) := by omega
        simp only [hnot, ↓reduceDIte]
      · rfl
    simp only [hzero, add_zero]
  | succ k ih =>
    intro u hu
    have hu1_lt : u.val + 1 < m := by omega
    let u1 : Fin m := ⟨u.val + 1, hu1_lt⟩
    have ih_u1 := ih u1 (by simp [u1]; omega)
    have hdrop_u : abelDrop g u = g u - g u1 := by
      unfold abelDrop
      simp only [hu1_lt, ↓reduceDIte, u1]
    have hsplit :
        (∑ r : Fin m, if u.val ≤ r.val then abelDrop g r else 0) =
          abelDrop g u + ∑ r : Fin m, if u1.val ≤ r.val then abelDrop g r else 0 := by
      have hterm : ∀ r : Fin m,
          (if u.val ≤ r.val then abelDrop g r else 0) =
            (if r = u then abelDrop g u else 0) +
              (if u1.val ≤ r.val then abelDrop g r else 0) := by
        intro r
        by_cases hru : r = u
        · subst hru
          have hnot : ¬ (u1.val ≤ r.val) := by simp [u1]
          simp only [le_rfl, hnot, ↓reduceIte, add_zero]
        · have hne : r.val ≠ u.val := fun heq => hru (Fin.ext heq)
          have hiff : u.val ≤ r.val ↔ u1.val ≤ r.val := by simp [u1]; omega
          simp only [hru, ↓reduceIte, zero_add, hiff]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      simp
    rw [hsplit, hdrop_u]
    linarith

/-- **Abel Summation-by-Parts Inequality for Any `OA` Profile:**
For any `OA` profile `p` and any nonnegative nonincreasing weight function `g : Fin m → ℝ`,
`∑ j, w j * g (d j) ≤ ∑ v, Δ v * p.speed v * g v`. -/
theorem oa_abel_sum_le {m n : ℕ} {Δ : Fin m → ℝ} {d : Fin n → Fin m} {w : Fin n → ℝ}
    (p : OAProfile Δ d w) (g : Fin m → ℝ)
    (hg_nonneg : ∀ v, 0 ≤ g v)
    (hg_anti : ∀ u v : Fin m, u.val ≤ v.val → g v ≤ g u) :
    (∑ j : Fin n, w j * g (d j)) ≤ ∑ v : Fin m, Δ v * p.speed v * g v := by
  by_cases hm : m = 0
  · subst hm
    have h1 : (∑ j : Fin n, w j * g (d j)) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 (d j)
    have h2 : (∑ v : Fin 0, Δ v * p.speed v * g v) = 0 := by simp
    rw [h1, h2]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let last : Fin m := ⟨m - 1, Nat.sub_lt hmpos Nat.one_pos⟩
    have hLHS : (∑ j : Fin n, w j * g (d j)) =
        g last * (∑ j : Fin n, w j) +
          ∑ r : Fin m, abelDrop g r *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ r.val), w j) := by
      conv_lhs =>
        arg 2; ext j
        rw [abel_decompose hmpos g (d j), mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    have hRHS : (∑ v : Fin m, Δ v * p.speed v * g v) =
        g last * (∑ v : Fin m, Δ v * p.speed v) +
          ∑ r : Fin m, abelDrop g r *
            (∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ r.val), Δ v * p.speed v) := by
      conv_lhs =>
        arg 2; ext v
        rw [abel_decompose hmpos g v, mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    rw [hLHS, hRHS]
    refine add_le_add ?_ ?_
    · have hlast_feas := p.prefix_feas last
      have hfltJ : Finset.univ.filter (fun j : Fin n => (d j).val ≤ last.val) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, last]; omega
      have hfltV : Finset.univ.filter (fun v : Fin m => v.val ≤ last.val) = Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, last]; omega
      rw [hfltJ, hfltV] at hlast_feas
      exact mul_le_mul_of_nonneg_left hlast_feas (hg_nonneg last)
    · refine Finset.sum_le_sum fun r _ => ?_
      have hdiff : 0 ≤ abelDrop g r := by
        unfold abelDrop
        split_ifs with hlt
        · exact sub_nonneg.mpr (hg_anti r ⟨r.val + 1, hlt⟩ (Nat.le_succ r.val))
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (p.prefix_feas r) hdiff

/-- **Exact KKT Abel Identity for an `OA` Profile:**
When `g v = (p.speed v) ^ (α - 1)` (`α > 1`), every strict drop of `g` is a strict drop of
`p.speed` and `g (m - 1) > 0 → p.speed (m - 1) > 0`, so the Abel inequality holds with exact
equality: `∑ v, Δ v * (p.speed v) ^ α = ∑ j, w j * (p.speed (d j)) ^ (α - 1)`. -/
theorem oa_kkt_energy_identity {m n : ℕ} {α : ℝ} (hα : 1 < α)
    {Δ : Fin m → ℝ} {d : Fin n → Fin m} {w : Fin n → ℝ} (p : OAProfile Δ d w) :
    (∑ v : Fin m, Δ v * (p.speed v) ^ α) = ∑ j : Fin n, w j * (p.speed (d j)) ^ (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hLHS_rw : (∑ v : Fin m, Δ v * (p.speed v) ^ α) =
      ∑ v : Fin m, Δ v * p.speed v * (p.speed v) ^ (α - 1) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hs0 : p.speed v = 0
    · simp [hs0, Real.zero_rpow hα0.ne']
    · have hspos : 0 < p.speed v := lt_of_le_of_ne (p.speed_nonneg v) (Ne.symm hs0)
      calc Δ v * (p.speed v) ^ α
          = Δ v * (p.speed v) ^ (1 + (α - 1)) := by ring_nf
        _ = Δ v * ((p.speed v) ^ (1 : ℝ) * (p.speed v) ^ (α - 1)) := by
              rw [Real.rpow_add hspos 1 (α - 1)]
        _ = Δ v * p.speed v * (p.speed v) ^ (α - 1) := by rw [Real.rpow_one]; ring
  rw [hLHS_rw]
  let g : Fin m → ℝ := fun v => (p.speed v) ^ (α - 1)
  by_cases hm : m = 0
  · subst hm
    have h1 : (∑ v : Fin 0, Δ v * p.speed v * g v) = 0 := by simp
    have h2 : (∑ j : Fin n, w j * g (d j)) = 0 :=
      Finset.sum_eq_zero fun j _ => Fin.elim0 (d j)
    exact h1.trans h2.symm
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let last : Fin m := ⟨m - 1, Nat.sub_lt hmpos Nat.one_pos⟩
    have hLHS : (∑ v : Fin m, Δ v * p.speed v * g v) =
        g last * (∑ v : Fin m, Δ v * p.speed v) +
          ∑ r : Fin m, abelDrop g r *
            (∑ v ∈ Finset.univ.filter (fun v : Fin m => v.val ≤ r.val), Δ v * p.speed v) := by
      conv_lhs =>
        arg 2; ext v
        rw [abel_decompose hmpos g v, mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    have hRHS : (∑ j : Fin n, w j * g (d j)) =
        g last * (∑ j : Fin n, w j) +
          ∑ r : Fin m, abelDrop g r *
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => (d j).val ≤ r.val), w j) := by
      conv_lhs =>
        arg 2; ext j
        rw [abel_decompose hmpos g (d j), mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    change (∑ v : Fin m, Δ v * p.speed v * g v) = ∑ j : Fin n, w j * g (d j)
    rw [hLHS, hRHS]
    congr 1
    · by_cases hsl : p.speed last = 0
      · have hgl : g last = 0 := by simp [g, hsl, Real.zero_rpow hα1.ne']
        rw [hgl, zero_mul, zero_mul]
      · have hpos : 0 < p.speed last := lt_of_le_of_ne (p.speed_nonneg last) (Ne.symm hsl)
        rw [p.end_tight hmpos hpos]
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold abelDrop
      split_ifs with hlt
      · by_cases heq : p.speed ⟨r.val + 1, hlt⟩ = p.speed r
        · have hge : g r - g ⟨r.val + 1, hlt⟩ = 0 := by simp [g, heq]
          rw [hge, zero_mul, zero_mul]
        · have hdrop : p.speed ⟨r.val + 1, hlt⟩ < p.speed r :=
            lt_of_le_of_ne (p.speed_antitone r ⟨r.val + 1, hlt⟩ (Nat.le_succ r.val)) heq
          rw [p.drop_tight r hlt hdrop]
      · simp

/-- **`BKP '07` Potential Function for Optimal Available (`OA`):**
`Φ(s_A, w_O) = α * ∑_v Δ_v s_A(v) ^ α - α ^ 2 * ∑_j w_O(j) * s_A(d_j) ^ (α - 1)`. -/
noncomputable def oaPotential {m n : ℕ} (α : ℝ) (Δ : Fin m → ℝ) (sA : Fin m → ℝ)
    (d : Fin n → Fin m) (wO : Fin n → ℝ) : ℝ :=
  α * (∑ v : Fin m, Δ v * (sA v) ^ α) - α ^ 2 * (∑ j : Fin n, wO j * (sA (d j)) ^ (α - 1))

/-- **`BKP '07` Arrival Potential Non-Increase (`ΔΦ ≤ 0`):**
When an arbitrary batch of new work `δ j ≥ 0` arrives (added simultaneously to `OA`'s remaining work
`wA` and `OPT`'s remaining work `wO`), updating `OA`'s speed profile from `p` to `p'` never
increases the `BKP '07` potential `oaPotential`. -/
theorem oa_arrival_potential_le {m n : ℕ} {α : ℝ} (hα : 1 < α)
    {Δ : Fin m → ℝ} (hΔ : ∀ v, 0 < Δ v)
    {d : Fin n → Fin m} {wA wO δ : Fin n → ℝ}
    (hwO : ∀ j, 0 ≤ wO j) (hδ : ∀ j, 0 ≤ δ j)
    (p : OAProfile Δ d wA) (p' : OAProfile Δ d (fun j => wA j + δ j)) :
    oaPotential α Δ p'.speed d (fun j => wO j + δ j) ≤ oaPotential α Δ p.speed d wO := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hmono : ∀ v, p.speed v ≤ p'.speed v :=
    oa_arrival_monotone hΔ (fun j => by linarith [hδ j]) p p'
  -- Step 1: Convex tangent bound on `∑ Δ_v ((p'.speed v)^α - (p.speed v)^α)`.
  have htan :
      (∑ v : Fin m, Δ v * (p'.speed v) ^ α) - (∑ v : Fin m, Δ v * (p.speed v) ^ α) ≤
        α * ((∑ v : Fin m, Δ v * (p'.speed v) ^ α) -
          ∑ v : Fin m, Δ v * p.speed v * (p'.speed v) ^ (α - 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have ht := bkp_tangent_ineq hα (p.speed_nonneg v) (p'.speed_nonneg v)
    have hmul : (p'.speed v) ^ (α - 1) * p'.speed v = (p'.speed v) ^ α := by
      by_cases hs0 : p'.speed v = 0
      · rw [hs0, Real.zero_rpow hα1.ne', zero_mul, Real.zero_rpow hα0.ne']
      · have hpos : 0 < p'.speed v := lt_of_le_of_ne (p'.speed_nonneg v) (Ne.symm hs0)
        calc (p'.speed v) ^ (α - 1) * p'.speed v
            = (p'.speed v) ^ (α - 1) * (p'.speed v) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (p'.speed v) ^ ((α - 1) + 1) := (Real.rpow_add hpos (α - 1) 1).symm
          _ = (p'.speed v) ^ α := by ring_nf
    have hdiff : (p'.speed v) ^ α - (p.speed v) ^ α ≤
        α * ((p'.speed v) ^ α - p.speed v * (p'.speed v) ^ (α - 1)) := by
      have hexp : α * (p'.speed v) ^ (α - 1) * (p.speed v - p'.speed v) =
          α * p.speed v * (p'.speed v) ^ (α - 1) - α * ((p'.speed v) ^ (α - 1) * p'.speed v) := by
        ring
      rw [hexp, hmul] at ht
      linarith
    have hΔmul := mul_le_mul_of_nonneg_left hdiff (hΔ v).le
    linarith
  -- Step 2: Apply exact KKT identity to `p'` and Abel inequality to `p` with `g = (p'.speed)^(α-1)`.
  have hkkt' := oa_kkt_energy_identity hα p'
  have habel := oa_abel_sum_le p (fun v => (p'.speed v) ^ (α - 1))
    (fun v => Real.rpow_nonneg (p'.speed_nonneg v) _)
    (fun u v huv => Real.rpow_le_rpow (p'.speed_nonneg v) (p'.speed_antitone u v huv) hα1.le)
  have hdelta_sum :
      (∑ j : Fin n, (wA j + δ j) * (p'.speed (d j)) ^ (α - 1)) -
        (∑ j : Fin n, wA j * (p'.speed (d j)) ^ (α - 1)) =
        ∑ j : Fin n, δ j * (p'.speed (d j)) ^ (α - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hE_diff :
      (∑ v : Fin m, Δ v * (p'.speed v) ^ α) - (∑ v : Fin m, Δ v * (p.speed v) ^ α) ≤
        α * ∑ j : Fin n, δ j * (p'.speed (d j)) ^ (α - 1) := by
    have hsub :
        (∑ v : Fin m, Δ v * (p'.speed v) ^ α) -
          (∑ v : Fin m, Δ v * p.speed v * (p'.speed v) ^ (α - 1)) ≤
          ∑ j : Fin n, δ j * (p'.speed (d j)) ^ (α - 1) := by
      linarith
    have := mul_le_mul_of_nonneg_left hsub hα0.le
    linarith
  -- Step 3: Monotonicity on the `wO` cross-term.
  have hO_mono :
      (∑ j : Fin n, wO j * (p.speed (d j)) ^ (α - 1)) ≤
        ∑ j : Fin n, wO j * (p'.speed (d j)) ^ (α - 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (p.speed_nonneg (d j)) (hmono (d j)) hα1.le) (hwO j)
  have hO_split :
      (∑ j : Fin n, (wO j + δ j) * (p'.speed (d j)) ^ (α - 1)) =
        (∑ j : Fin n, wO j * (p'.speed (d j)) ^ (α - 1)) +
          ∑ j : Fin n, δ j * (p'.speed (d j)) ^ (α - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold oaPotential
  have hE_scaled := mul_le_mul_of_nonneg_left hE_diff hα0.le
  have hO_scaled := mul_le_mul_of_nonneg_left hO_mono (sq_nonneg α)
  rw [hO_split]
  nlinarith

/-- **`BKP '07` Execution-Step Amortized Drift (`dt * s_A^α + ΔΦ ≤ dt * α^α * s_O^α`):**
During an elementary execution step of duration `dt ≥ 0` on active slot `k` (so `Δ_k` decreases by
`dt`, `OA` runs at speed `s_A = sA k ≥ sA (d j)` for every active job `j`, and `OPT` runs at speed
`sO ≥ 0`, completing `x_j ≥ 0` on active jobs `d j ≥ k` with `∑ x_j = dt * sO`), the amortized
`OA` energy plus potential change is bounded by `α ^ α` times `OPT`'s energy `dt * sO ^ α`. -/
theorem oa_execution_step_drift {m n : ℕ} {α dt sO : ℝ} (hα : 1 < α)
    (hdt : 0 ≤ dt) (hsO : 0 ≤ sO)
    {Δ Δ' sA : Fin m → ℝ} {k : Fin m}
    (hsA_nonneg : ∀ v, 0 ≤ sA v)
    (hsA_anti : ∀ u v : Fin m, u.val ≤ v.val → sA v ≤ sA u)
    (hΔ_step : ∀ v, Δ' v = if v = k then Δ k - dt else Δ v)
    {d : Fin n → Fin m} {wO wO' x : Fin n → ℝ}
    (hx_nonneg : ∀ j, 0 ≤ x j)
    (hx_active : ∀ j, x j > 0 → k.val ≤ (d j).val)
    (hx_sum : ∑ j : Fin n, x j = dt * sO)
    (hwO_step : ∀ j, wO' j = wO j - x j) :
    dt * (sA k) ^ α + (oaPotential α Δ' sA d wO' - oaPotential α Δ sA d wO) ≤
      dt * α ^ α * sO ^ α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hE_change :
      (∑ v : Fin m, Δ' v * (sA v) ^ α) - (∑ v : Fin m, Δ v * (sA v) ^ α) =
        -(dt * (sA k) ^ α) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ v : Fin m,
        Δ' v * (sA v) ^ α - Δ v * (sA v) ^ α = if v = k then -(dt * (sA k) ^ α) else 0 := by
      intro v
      rw [hΔ_step v]
      by_cases hvk : v = k
      · subst hvk; simp only [↓reduceIte]; ring
      · simp only [hvk, ↓reduceIte, sub_self]
    simp_rw [hterm]
    simp
  have hO_change :
      (∑ j : Fin n, wO j * (sA (d j)) ^ (α - 1)) - (∑ j : Fin n, wO' j * (sA (d j)) ^ (α - 1)) =
        ∑ j : Fin n, x j * (sA (d j)) ^ (α - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hwO_step j]; ring
  have hx_bound :
      (∑ j : Fin n, x j * (sA (d j)) ^ (α - 1)) ≤ dt * sO * (sA k) ^ (α - 1) := by
    calc (∑ j : Fin n, x j * (sA (d j)) ^ (α - 1))
        ≤ ∑ j : Fin n, x j * (sA k) ^ (α - 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hxj : x j = 0
            · rw [hxj, zero_mul, zero_mul]
            · have hpos : x j > 0 := lt_of_le_of_ne (hx_nonneg j) (Ne.symm hxj)
              have hle : sA (d j) ≤ sA k := hsA_anti k (d j) (hx_active j hpos)
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hsA_nonneg (d j)) hle hα1.le) (hx_nonneg j)
      _ = (∑ j : Fin n, x j) * (sA k) ^ (α - 1) := by rw [← Finset.sum_mul]
      _ = dt * sO * (sA k) ^ (α - 1) := by rw [hx_sum]
  have hdrift := oa_drift_young_ineq hα (hsA_nonneg k) hsO
  have hdrift_dt := mul_le_mul_of_nonneg_left hdrift hdt
  unfold oaPotential
  have hO_scaled := mul_le_mul_of_nonneg_left hx_bound (sq_nonneg α)
  nlinarith

/-- A discrete online execution trace of `OA` vs. an arbitrary offline schedule `OPT` over `N`
events (each event is either a job-arrival batch with updated `OA` profile or an execution step on
the current active slot `k`), starting with zero remaining work and ending with all work completed.
-/
structure OAOnlineTrace (m n N : ℕ) (α : ℝ) where
  -- Remaining slot durations at step `t : Fin (N + 1)`.
  Δ : Fin (N + 1) → Fin m → ℝ
  -- Positive slot durations at arrival steps (or nonnegative everywhere).
  hΔ_nonneg : ∀ t v, 0 ≤ Δ t v
  -- Job deadlines.
  d : Fin n → Fin m
  -- `OA` remaining work at step `t`.
  wA : Fin (N + 1) → Fin n → ℝ
  -- `OPT` remaining work at step `t`.
  wO : Fin (N + 1) → Fin n → ℝ
  -- `OPT` remaining work is nonnegative.
  hwO_nonneg : ∀ t j, 0 ≤ wO t j
  -- `OA` speed profile at step `t`.
  sA : Fin (N + 1) → Fin m → ℝ
  -- Nonnegative `OA` speeds.
  hsA_nonneg : ∀ t v, 0 ≤ sA t v
  -- Nonincreasing `OA` speeds.
  hsA_anti : ∀ t (u v : Fin m), u.val ≤ v.val → sA t v ≤ sA t u
  -- Energy consumed by `OA` during step `t : Fin N`.
  energyOA : Fin N → ℝ
  -- Energy consumed by `OPT` during step `t : Fin N`.
  energyOPT : Fin N → ℝ
  -- Initial potential is zero (empty system before first arrival).
  hinit_zero : oaPotential α (Δ 0) (sA 0) d (wO 0) = 0
  -- Final potential is nonnegative (`0` once all work finishes).
  hfinal_nonneg : 0 ≤ oaPotential α (Δ (Fin.last N)) (sA (Fin.last N)) d (wO (Fin.last N))
  -- Every step `t : Fin N` is either a valid arrival event or a valid execution event.
  hstep : ∀ t : Fin N,
    (energyOA t = 0 ∧ energyOPT t = 0 ∧
      Δ t.succ = Δ t.castSucc ∧
      (∀ v, 0 < Δ t.castSucc v) ∧
      ∃ (δ : Fin n → ℝ) (p : OAProfile (Δ t.castSucc) d (wA t.castSucc))
        (p' : OAProfile (Δ t.castSucc) d (fun j => wA t.castSucc j + δ j)),
        (∀ j, 0 ≤ δ j) ∧
        wA t.succ = (fun j => wA t.castSucc j + δ j) ∧
        wO t.succ = (fun j => wO t.castSucc j + δ j) ∧
        sA t.castSucc = p.speed ∧
        sA t.succ = p'.speed) ∨
    (∃ (k : Fin m) (dt sO : ℝ) (x : Fin n → ℝ),
      0 ≤ dt ∧ 0 ≤ sO ∧
      energyOA t = dt * (sA t.castSucc k) ^ α ∧
      energyOPT t = dt * sO ^ α ∧
      sA t.succ = sA t.castSucc ∧
      (∀ v, Δ t.succ v = if v = k then Δ t.castSucc k - dt else Δ t.castSucc v) ∧
      (∀ j, 0 ≤ x j) ∧
      (∀ j, x j > 0 → k.val ≤ (d j).val) ∧
      (∑ j : Fin n, x j = dt * sO) ∧
      (∀ j, wO t.succ j = wO t.castSucc j - x j))

-- Telescoping sum over `Fin N` for any sequence `F : Fin (N + 1) → ℝ`.
private lemma fin_sum_telescope : ∀ {N : ℕ} (F : Fin (N + 1) → ℝ),
    (∑ t : Fin N, (F t.succ - F t.castSucc)) = F (Fin.last N) - F 0
  | 0, F => by simp
  | k + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have hih := fin_sum_telescope (N := k) (fun i => F i.castSucc)
    have hsub : ∀ i : Fin k, F i.castSucc.succ = F i.succ.castSucc := fun _ => rfl
    simp_rw [hsub]
    rw [hih]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [hlast, h0]
    ring

/-- **`BKP '07` Theorem 3.1 (`OA` Exact `α ^ α` Upper Bound):**
For every `α > 1` and every valid online execution trace `tr` of Optimal Available (`OA`) against
an arbitrary feasible offline schedule `OPT`,
`∑ t, tr.energyOA t ≤ oaCompetitiveRatio α * ∑ t, tr.energyOPT t`. -/
theorem oa_online_competitive_upper_bound {m n N : ℕ} {α : ℝ} (hα : 1 < α)
    (tr : OAOnlineTrace m n N α) :
    (∑ t : Fin N, tr.energyOA t) ≤ oaCompetitiveRatio α * ∑ t : Fin N, tr.energyOPT t := by
  have hstep_le : ∀ t : Fin N,
      tr.energyOA t +
        (oaPotential α (tr.Δ t.succ) (tr.sA t.succ) tr.d (tr.wO t.succ) -
          oaPotential α (tr.Δ t.castSucc) (tr.sA t.castSucc) tr.d (tr.wO t.castSucc)) ≤
        α ^ α * tr.energyOPT t := by
    intro t
    rcases tr.hstep t with hArr | hExec
    · rcases hArr with ⟨hEOA, hEOPT, hΔeq, hΔpos, δ, p, p', hδ, _, hwOeq, hsAeq, hsAeq'⟩
      rw [hEOA, hEOPT, hΔeq, hwOeq, hsAeq, hsAeq', mul_zero, zero_add]
      have hle := oa_arrival_potential_le hα hΔpos (tr.hwO_nonneg t.castSucc) hδ p p'
      linarith
    · rcases hExec with ⟨k, dt, sO, x, hdt, hsO, hEOA, hEOPT, hsAeq, hΔstep, hx0, hxact, hxsum, hwOstep⟩
      rw [hEOA, hEOPT, hsAeq]
      have hdr := oa_execution_step_drift hα hdt hsO
        (tr.hsA_nonneg t.castSucc) (tr.hsA_anti t.castSucc) hΔstep hx0 hxact hxsum hwOstep
      linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep_le t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele := fin_sum_telescope (fun i => oaPotential α (tr.Δ i) (tr.sA i) tr.d (tr.wO i))
  rw [htele, tr.hinit_zero, sub_zero] at hsum
  unfold oaCompetitiveRatio
  linarith [tr.hfinal_nonneg]

/-! ## Section 3: Tight `α ^ α` Lower Bound for `OA` (`3.8984 → 4` at `α = 2`, `25.5715 → 27` at `α = 3`) -/

/-- Geometric decay ratio `q = x ^ (-α)` of the adversarial staircase instance (`x > 1, α > 1`). -/
noncomputable def oaStaircaseRatio (α x : ℝ) : ℝ := x ^ (-α)

/-- Length `L_k = q ^ k * (1 - q)` of active staircase slot `k < n`. -/
noncomputable def oaStaircaseSlotLen (α x : ℝ) (k : ℕ) : ℝ :=
  (oaStaircaseRatio α x) ^ k * (1 - oaStaircaseRatio α x)

/-- Work `w_k = x ^ k * L_k` of job `k < n` arriving at time `1 - q ^ k` with common deadline `1`. -/
noncomputable def oaStaircaseJobWork (α x : ℝ) (k : ℕ) : ℝ :=
  x ^ k * oaStaircaseSlotLen α x k

/-- Exact `OA` speed `s_k = (1 - q) * ∑_{j=0}^k x ^ j` on slot `k < n` of the staircase instance. -/
noncomputable def oaStaircaseSpeed (α x : ℝ) (k : ℕ) : ℝ :=
  (1 - oaStaircaseRatio α x) * ∑ j ∈ Finset.range (k + 1), x ^ j

/-- Total remaining work at the start of slot `k` (`W_rem(k) = q ^ k * s_k`) under `OA`. -/
noncomputable def oaStaircaseRemWork (α x : ℝ) (k : ℕ) : ℝ :=
  (oaStaircaseRatio α x) ^ k * oaStaircaseSpeed α x k

/-- Verification that `oaStaircaseRemWork` obeys the exact online `OA` arrival-and-execution
recurrence: executing at speed `s_k = W_rem(k) / q^k` over slot `k` (length `L_k = q^k (1 - q)`)
and adding newly released job `k + 1` yields `W_rem(k + 1)`. -/
theorem oaStaircase_exact_recurrence (α x : ℝ) (k : ℕ) :
    oaStaircaseRemWork α x 0 = oaStaircaseJobWork α x 0 ∧
    oaStaircaseRemWork α x k - oaStaircaseSlotLen α x k * oaStaircaseSpeed α x k +
      oaStaircaseJobWork α x (k + 1) = oaStaircaseRemWork α x (k + 1) := by
  constructor
  · unfold oaStaircaseRemWork oaStaircaseSpeed oaStaircaseJobWork oaStaircaseSlotLen
    simp
  · unfold oaStaircaseRemWork oaStaircaseSpeed oaStaircaseJobWork oaStaircaseSlotLen
    rw [Finset.sum_range_succ (n := k + 1), pow_succ]
    ring

/-- Leading asymptotic ratio factor `C(α, x) = x * (1 - x ^ (-α)) / (x - 1)` of the staircase. -/
noncomputable def oaStaircaseFactor (α x : ℝ) : ℝ :=
  x * (1 - oaStaircaseRatio α x) / (x - 1)

/-- Closed-form expression `s_k = C(α, x) * x ^ k * (1 - (x ^ (k + 1))⁻¹)` for `x > 1`. -/
theorem oaStaircaseSpeed_closed_form {α x : ℝ} (hx : 1 < x) (k : ℕ) :
    oaStaircaseSpeed α x k =
      oaStaircaseFactor α x * x ^ k * (1 - (x ^ (k + 1))⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hxm1 : x - 1 ≠ 0 := by linarith
  have hpow_ne : x ^ (k + 1) ≠ 0 := (pow_pos hx0 (k + 1)).ne'
  unfold oaStaircaseSpeed oaStaircaseFactor
  rw [geom_sum_eq (ne_of_gt hx)]
  have hpow : x ^ (k + 1) = x * x ^ k := by rw [pow_succ']
  field_simp [hxm1, hpow_ne]
  rw [hpow]
  ring

/-- Total energy `E(OPT) = ∑_{k < n} L_k * (x ^ k) ^ α = n * (1 - q)` of the offline feasible
schedule that executes job `k` entirely during slot `k` at speed `x ^ k`. -/
noncomputable def oaStaircaseOptEnergy (α x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, oaStaircaseSlotLen α x k * (x ^ k) ^ α

/-- Exact closed form `oaStaircaseOptEnergy α x n = n * (1 - x ^ (-α))` for all `x > 0`. -/
theorem oaStaircaseOptEnergy_eq {α x : ℝ} (hx : 0 < x) (n : ℕ) :
    oaStaircaseOptEnergy α x n = (n : ℝ) * (1 - oaStaircaseRatio α x) := by
  unfold oaStaircaseOptEnergy oaStaircaseSlotLen oaStaircaseRatio
  have hterm : ∀ k : ℕ, (x ^ (-α)) ^ k * (1 - x ^ (-α)) * (x ^ k) ^ α = 1 - x ^ (-α) := by
    intro k
    have h1 : (x ^ (-α)) ^ k = x ^ (-(α * (k : ℝ))) := by
      rw [← Real.rpow_natCast (x ^ (-α)) k, ← Real.rpow_mul hx.le]
      congr 1; ring
    have h2 : (x ^ k) ^ α = x ^ (α * (k : ℝ)) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx.le]
      congr 1; ring
    calc (x ^ (-α)) ^ k * (1 - x ^ (-α)) * (x ^ k) ^ α
        = ((x ^ (-α)) ^ k * (x ^ k) ^ α) * (1 - x ^ (-α)) := by ring
      _ = (x ^ (-(α * (k : ℝ))) * x ^ (α * (k : ℝ))) * (1 - x ^ (-α)) := by rw [h1, h2]
      _ = x ^ (-(α * (k : ℝ)) + α * (k : ℝ)) * (1 - x ^ (-α)) := by
            rw [← Real.rpow_add hx]
      _ = 1 - x ^ (-α) := by simp
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Positivity of `oaStaircaseOptEnergy α x n` for `α > 1`, `x > 1`, `n ≥ 1`. -/
theorem oaStaircaseOptEnergy_pos {α x : ℝ} {n : ℕ} (hα : 1 < α) (hx : 1 < x) (hn : 0 < n) :
    0 < oaStaircaseOptEnergy α x n := by
  rw [oaStaircaseOptEnergy_eq (by linarith : 0 < x)]
  have hq_lt : oaStaircaseRatio α x < 1 := by
    unfold oaStaircaseRatio
    exact Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  exact mul_pos (Nat.cast_pos.mpr hn) (by linarith)

/-- Total online energy consumed by `OA` on the staircase instance (summing active slots `k < n`
plus the final drainage slot of length `q ^ n`). -/
noncomputable def oaStaircaseOAEnergy (α x : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, oaStaircaseSlotLen α x k * (oaStaircaseSpeed α x k) ^ α) +
    if 0 < n then (oaStaircaseRatio α x) ^ n * (oaStaircaseSpeed α x (n - 1)) ^ α else 0

/-- **Explicit Non-Asymptotic Staircase Lower Bound for `OA`:**
For every real `α > 1`, every `x > 1`, and every `n ≥ 1`,
`oaStaircaseOAEnergy α x n ≥ oaStaircaseOptEnergy α x n * C(α, x) ^ α * (1 - α / (n * (x - 1)))`.
-/
theorem oaStaircase_energy_lower_bound {α x : ℝ} {n : ℕ} (hα : 1 < α) (hx : 1 < x) (hn : 0 < n) :
    oaStaircaseOptEnergy α x n * (oaStaircaseFactor α x) ^ α *
        (1 - α / ((n : ℝ) * (x - 1))) ≤
      oaStaircaseOAEnergy α x n := by
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hq_pos : 0 < oaStaircaseRatio α x := Real.rpow_pos_of_pos hx0 _
  have hq_lt : oaStaircaseRatio α x < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  have h1mq : 0 < 1 - oaStaircaseRatio α x := by linarith
  have hC_pos : 0 < oaStaircaseFactor α x :=
    div_pos (mul_pos hx0 h1mq) hxm1
  have htail_nonneg :
      0 ≤ (if 0 < n then (oaStaircaseRatio α x) ^ n * (oaStaircaseSpeed α x (n - 1)) ^ α else 0) := by
    simp only [hn, ↓reduceIte]
    have hsp_nonneg : 0 ≤ oaStaircaseSpeed α x (n - 1) := by
      unfold oaStaircaseSpeed
      exact mul_nonneg h1mq.le (Finset.sum_nonneg fun j _ => pow_nonneg hx0.le j)
    exact mul_nonneg (pow_nonneg hq_pos.le n) (Real.rpow_nonneg hsp_nonneg α)
  -- Bound each active slot `k < n` via Bernoulli's inequality.
  have hslot_lb : ∀ k : ℕ,
      (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α * (1 - α * (x⁻¹) ^ (k + 1)) ≤
        oaStaircaseSlotLen α x k * (oaStaircaseSpeed α x k) ^ α := by
    intro k
    rw [oaStaircaseSpeed_closed_form hx k]
    have hinv_le : (x ^ (k + 1))⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ x ^ (k + 1) := one_le_pow₀ hx.le
      exact inv_le_one_of_one_le₀ h1
    have hinv_nonneg : 0 ≤ (x ^ (k + 1))⁻¹ := inv_nonneg.mpr (pow_nonneg hx0.le _)
    have hCxk_nonneg : 0 ≤ oaStaircaseFactor α x * x ^ k :=
      mul_nonneg hC_pos.le (pow_nonneg hx0.le k)
    have h1m_nonneg : 0 ≤ 1 - (x ^ (k + 1))⁻¹ := by linarith
    rw [Real.mul_rpow hCxk_nonneg h1m_nonneg,
      Real.mul_rpow hC_pos.le (pow_nonneg hx0.le k)]
    have hcancel : oaStaircaseSlotLen α x k * (x ^ k) ^ α = 1 - oaStaircaseRatio α x := by
      unfold oaStaircaseSlotLen oaStaircaseRatio
      have h1 : (x ^ (-α)) ^ k = x ^ (-(α * (k : ℝ))) := by
        rw [← Real.rpow_natCast (x ^ (-α)) k, ← Real.rpow_mul hx0.le]
        congr 1; ring
      have h2 : (x ^ k) ^ α = x ^ (α * (k : ℝ)) := by
        rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx0.le]
        congr 1; ring
      calc (x ^ (-α)) ^ k * (1 - x ^ (-α)) * (x ^ k) ^ α
          = ((x ^ (-α)) ^ k * (x ^ k) ^ α) * (1 - x ^ (-α)) := by ring
        _ = (x ^ (-(α * (k : ℝ))) * x ^ (α * (k : ℝ))) * (1 - x ^ (-α)) := by rw [h1, h2]
        _ = x ^ (-(α * (k : ℝ)) + α * (k : ℝ)) * (1 - x ^ (-α)) := by rw [← Real.rpow_add hx0]
        _ = 1 - x ^ (-α) := by simp
    have hrearr :
        oaStaircaseSlotLen α x k *
          ((oaStaircaseFactor α x) ^ α * (x ^ k) ^ α * (1 - (x ^ (k + 1))⁻¹) ^ α) =
        (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α * (1 - (x ^ (k + 1))⁻¹) ^ α := by
      calc oaStaircaseSlotLen α x k *
            ((oaStaircaseFactor α x) ^ α * (x ^ k) ^ α * (1 - (x ^ (k + 1))⁻¹) ^ α)
          = (oaStaircaseSlotLen α x k * (x ^ k) ^ α) *
              (oaStaircaseFactor α x) ^ α * (1 - (x ^ (k + 1))⁻¹) ^ α := by ring
        _ = (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α *
              (1 - (x ^ (k + 1))⁻¹) ^ α := by rw [hcancel]
    rw [hrearr]
    have hbern := bkp_bernoulli_rpow hα hinv_nonneg hinv_le
    rw [← inv_pow] at hbern
    have hbern' : 1 - α * (x⁻¹) ^ (k + 1) ≤ (1 - (x ^ (k + 1))⁻¹) ^ α := by
      simpa [inv_pow] using hbern
    exact mul_le_mul_of_nonneg_left hbern'
      (mul_nonneg h1mq.le (Real.rpow_nonneg hC_pos.le α))
  -- Sum the geometric error series `∑_{k < n} (x⁻¹)^(k + 1) ≤ 1 / (x - 1)`.
  have hgeom : (∑ k ∈ Finset.range n, (x⁻¹) ^ (k + 1)) ≤ 1 / (x - 1) := by
    have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have hsum_eq : (∑ k ∈ Finset.range n, (x⁻¹) ^ (k + 1)) =
        x⁻¹ * ∑ k ∈ Finset.range n, (x⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hsum_eq, geom_sum_eq (ne_of_lt hinv_lt)]
    have h1 : x⁻¹ * (((x⁻¹) ^ n - 1) / (x⁻¹ - 1)) = (1 - (x⁻¹) ^ n) / (x - 1) := by
      have hne1 : x⁻¹ - 1 ≠ 0 := by linarith
      have hne2 : 1 - x ≠ 0 := by linarith
      field_simp [hx0.ne', hxm1.ne', hne1, hne2]
      ring
    rw [h1]
    have hnonneg : 0 ≤ (x⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr hx0.le) n
    exact div_le_div_of_nonneg_right (by linarith) hxm1.le
  have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => hslot_lb k
  have hsum_eval :
      (∑ k ∈ Finset.range n,
        (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α * (1 - α * (x⁻¹) ^ (k + 1))) =
      (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α *
        ((n : ℝ) - α * ∑ k ∈ Finset.range n, (x⁻¹) ^ (k + 1)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hsum_eval] at hsum_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlhs_eq :
      oaStaircaseOptEnergy α x n * (oaStaircaseFactor α x) ^ α *
          (1 - α / ((n : ℝ) * (x - 1))) =
        (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α *
          ((n : ℝ) - α * (1 / (x - 1))) := by
    rw [oaStaircaseOptEnergy_eq hx0]
    field_simp [hn_pos.ne', hxm1.ne']
  have hinner :
      (n : ℝ) - α * (1 / (x - 1)) ≤
        (n : ℝ) - α * ∑ k ∈ Finset.range n, (x⁻¹) ^ (k + 1) := by
    have := mul_le_mul_of_nonneg_left hgeom (by linarith : 0 ≤ α)
    linarith
  have hpref_nonneg : 0 ≤ (1 - oaStaircaseRatio α x) * (oaStaircaseFactor α x) ^ α :=
    mul_nonneg h1mq.le (Real.rpow_nonneg hC_pos.le α)
  unfold oaStaircaseOAEnergy
  have hchain := mul_le_mul_of_nonneg_left hinner hpref_nonneg
  linarith

/-- **Asymptotic Tightness of `OA`'s `α ^ α` Competitive Ratio for Every `α > 1` (`BKP '07`):**
For every real `α > 1` and every `ε > 0`, there exist `x > 1` and `n ≥ 1` such that the geometric
staircase instance satisfies `(α ^ α - ε) * E(OPT) < E(OA)`. -/
theorem oa_competitive_ratio_tight_all_alpha {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ (x : ℝ) (n : ℕ), 1 < x ∧ 0 < n ∧
      (oaCompetitiveRatio α - ε) * oaStaircaseOptEnergy α x n <
        oaStaircaseOAEnergy α x n := by
  have hα0 : 0 < α := by linarith
  -- Show `oaStaircaseFactor α x → α` as `x → 1⁺` via the derivative of `t ↦ t ^ (-α)` at `1`.
  have hderiv : HasDerivAt (fun t : ℝ => t ^ (-α)) (-α) 1 := by
    have h := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -α) (Or.inl one_ne_zero)
    simpa using h
  have hslope : Filter.Tendsto (fun x : ℝ => (x - 1)⁻¹ * (x ^ (-α) - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-α)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have h2 : Filter.Tendsto (slope (fun t : ℝ => t ^ (-α)) 1)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (-α)) :=
      h1.mono_left (nhdsWithin_mono 1 fun x hx => ne_of_gt hx)
    refine h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ => ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hC_lim : Filter.Tendsto (fun x : ℝ => oaStaircaseFactor α x)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds α) := by
    have hid : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
      continuous_id.continuousWithinAt
    have hneg : Filter.Tendsto (fun x : ℝ => -((x - 1)⁻¹ * (x ^ (-α) - 1)))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (-(-α))) := hslope.neg
    have hprod := hid.mul hneg
    simp only [one_mul, neg_neg] at hprod
    refine hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
    have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    unfold oaStaircaseFactor oaStaircaseRatio
    field_simp [hxm1]
    ring
  have hCpow_lim : Filter.Tendsto (fun x : ℝ => (oaStaircaseFactor α x) ^ α)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (α ^ α)) :=
    hC_lim.rpow_const (Or.inl hα0.ne')
  have hev : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1),
      α ^ α - ε / 2 < (oaStaircaseFactor α x) ^ α :=
    (tendsto_order.mp hCpow_lim).1 (α ^ α - ε / 2) (by linarith)
  have hev_both : ∀ᶠ x in nhdsWithin 1 (Set.Ioi 1),
      1 < x ∧ α ^ α - ε / 2 < (oaStaircaseFactor α x) ^ α :=
    Filter.Eventually.and self_mem_nhdsWithin hev
  rcases hev_both.exists with ⟨x, hx, hC_gt⟩
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hC_pos : 0 < (oaStaircaseFactor α x) ^ α := by
    have hq_lt : oaStaircaseRatio α x < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hx0 (by linarith)) hxm1) α
  -- Choose `n ≥ 1` large enough that `C(α, x)^α * (α / (n * (x - 1))) < ε / 2`.
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((oaStaircaseFactor α x) ^ α * α / ((ε / 2) * (x - 1)))
  let n : ℕ := max n0 1
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right n0 1)
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_gt : (oaStaircaseFactor α x) ^ α * α / ((ε / 2) * (x - 1)) < (n : ℝ) := by
    have hle : (n0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n0 1
    linarith
  have herr_lt : (oaStaircaseFactor α x) ^ α * (α / ((n : ℝ) * (x - 1))) < ε / 2 := by
    have hden_pos : 0 < (ε / 2) * (x - 1) := mul_pos (by linarith) hxm1
    have hmul : (oaStaircaseFactor α x) ^ α * α < (n : ℝ) * ((ε / 2) * (x - 1)) :=
      (div_lt_iff₀ hden_pos).mp hn_gt
    have hden2 : 0 < (n : ℝ) * (x - 1) := mul_pos hn_cast_pos hxm1
    rw [mul_div_assoc', div_lt_iff₀ hden2]
    linarith
  have hratio_gt : α ^ α - ε < (oaStaircaseFactor α x) ^ α * (1 - α / ((n : ℝ) * (x - 1))) := by
    have hexp : (oaStaircaseFactor α x) ^ α * (1 - α / ((n : ℝ) * (x - 1))) =
        (oaStaircaseFactor α x) ^ α -
          (oaStaircaseFactor α x) ^ α * (α / ((n : ℝ) * (x - 1))) := by ring
    linarith
  have hopt_pos := oaStaircaseOptEnergy_pos hα hx hn_pos
  have hlb := oaStaircase_energy_lower_bound hα hx hn_pos
  refine ⟨x, n, hx, hn_pos, ?_⟩
  unfold oaCompetitiveRatio
  have hstrict := mul_lt_mul_of_pos_left hratio_gt hopt_pos
  linarith

/-- **Concrete `α = 2` Rational Lower-Bound Witness (`3.8984 → 4 = 2^2`):**
At `x = 201 / 200` and `n = 20000`, the staircase instance strictly exceeds `3.8984 * E(OPT)`
(approaching `oaCompetitiveRatio 2 = 4`). -/
theorem oa_lower_bound_alpha2_38984 :
    (38984 / 10000 : ℝ) * oaStaircaseOptEnergy 2 (201 / 200) 20000 <
      oaStaircaseOAEnergy 2 (201 / 200) 20000 ∧
    oaCompetitiveRatio 2 = 4 := by
  have hα : (1 : ℝ) < 2 := by norm_num
  have hx : (1 : ℝ) < 201 / 200 := by norm_num
  have hn : 0 < (20000 : ℕ) := by norm_num
  have hopt_pos := oaStaircaseOptEnergy_pos hα hx hn
  have hlb := oaStaircase_energy_lower_bound hα hx hn
  have hC : oaStaircaseFactor 2 (201 / 200) = 401 / 201 := by
    unfold oaStaircaseFactor oaStaircaseRatio
    have hr : ((201 / 200 : ℝ)) ^ (-(2 : ℝ)) = (200 / 201 : ℝ) ^ (2 : ℕ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 201 / 200)]
      have h2 : ((201 / 200 : ℝ)) ^ (2 : ℝ) = ((201 / 200 : ℝ)) ^ (2 : ℕ) := by norm_cast
      rw [h2]
      norm_num
    rw [hr]
    norm_num
  have hCsq : (oaStaircaseFactor 2 (201 / 200)) ^ (2 : ℝ) = (401 / 201 : ℝ) ^ (2 : ℕ) := by
    rw [hC]; norm_cast
  have hnum : (38984 / 10000 : ℝ) <
      (oaStaircaseFactor 2 (201 / 200)) ^ (2 : ℝ) * (1 - 2 / ((20000 : ℕ) * (201 / 200 - 1))) := by
    rw [hCsq]
    norm_num
  have hstrict := mul_lt_mul_of_pos_left hnum hopt_pos
  have hoa2 : oaCompetitiveRatio 2 = 4 := by
    unfold oaCompetitiveRatio
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [h2]; norm_num
  refine ⟨?_, hoa2⟩
  linarith

/-- **Concrete `α = 3` Rational Lower-Bound Witness (`25.5715 → 27 = 3^3`):**
At `x = 201 / 200` and `n = 20000`, the staircase instance strictly exceeds `25.5715 * E(OPT)`
(approaching `oaCompetitiveRatio 3 = 27`). -/
theorem oa_lower_bound_alpha3_255715 :
    (255715 / 10000 : ℝ) * oaStaircaseOptEnergy 3 (201 / 200) 20000 <
      oaStaircaseOAEnergy 3 (201 / 200) 20000 ∧
    oaCompetitiveRatio 3 = 27 := by
  have hα : (1 : ℝ) < 3 := by norm_num
  have hx : (1 : ℝ) < 201 / 200 := by norm_num
  have hn : 0 < (20000 : ℕ) := by norm_num
  have hopt_pos := oaStaircaseOptEnergy_pos hα hx hn
  have hlb := oaStaircase_energy_lower_bound hα hx hn
  have hC : oaStaircaseFactor 3 (201 / 200) = 120601 / 40401 := by
    unfold oaStaircaseFactor oaStaircaseRatio
    have hr : ((201 / 200 : ℝ)) ^ (-(3 : ℝ)) = (200 / 201 : ℝ) ^ (3 : ℕ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 201 / 200)]
      have h3 : ((201 / 200 : ℝ)) ^ (3 : ℝ) = ((201 / 200 : ℝ)) ^ (3 : ℕ) := by norm_cast
      rw [h3]
      norm_num
    rw [hr]
    norm_num
  have hCcube : (oaStaircaseFactor 3 (201 / 200)) ^ (3 : ℝ) = (120601 / 40401 : ℝ) ^ (3 : ℕ) := by
    rw [hC]; norm_cast
  have hnum : (255715 / 10000 : ℝ) <
      (oaStaircaseFactor 3 (201 / 200)) ^ (3 : ℝ) * (1 - 3 / ((20000 : ℕ) * (201 / 200 - 1))) := by
    rw [hCcube]
    norm_num
  have hstrict := mul_lt_mul_of_pos_left hnum hopt_pos
  have hoa3 : oaCompetitiveRatio 3 = 27 := by
    unfold oaCompetitiveRatio
    have h3 : (3 : ℝ) ^ (3 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_cast
    rw [h3]; norm_num
  refine ⟨?_, hoa3⟩
  linarith

/-! ## Section 4: `BKP '07` Feasibility, `c = 9/10` Counterexample & `2 (α/(α-1))^α e^α` Ratio -/

/-- **Continuous `BKP '07` Feasibility Kernel Identity:**
For every job window `[r, d]` (`r < d`), integrating `1 / (d - t)` over the `BKP` active window
`[r, d - (d - r) / e]` equals `1` exactly. Summing across all jobs with `[r_j, d_j] ⊆ [t_0, d]`
certifies that `BKP`'s speed satisfies every interval demand under EDF. -/
theorem bkp_kernel_integral_eq_one {r d : ℝ} (hrd : r < d) :
    ∫ t in r..(d - (d - r) / Real.exp 1), (1 / (d - t)) = 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := by linarith
  have hsub_pos : 0 < d - r := by linarith
  have ha_le_b : r ≤ d - (d - r) / Real.exp 1 := by
    have h1 : (d - r) / Real.exp 1 ≤ d - r :=
      div_le_self hsub_pos.le he.le
    linarith
  have hderiv : ∀ t ∈ Set.uIcc r (d - (d - r) / Real.exp 1),
      HasDerivAt (fun x => -Real.log (d - x)) (1 / (d - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le ha_le_b] at ht
    have hdt_pos : 0 < d - t := by
      have : (d - r) / Real.exp 1 ≤ d - t := by linarith [ht.2]
      exact lt_of_lt_of_le (div_pos hsub_pos he_pos) this
    have hinner : HasDerivAt (fun x => d - x) (-1) t := (hasDerivAt_id t).const_sub d
    have hlog := hinner.log hdt_pos.ne'
    have hneg := hlog.neg
    convert hneg using 1
    field_simp [hdt_pos.ne']
  have hcont : ContinuousOn (fun t => 1 / (d - t)) (Set.uIcc r (d - (d - r) / Real.exp 1)) := by
    rw [Set.uIcc_of_le ha_le_b]
    refine ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    have : (d - r) / Real.exp 1 ≤ d - t := by linarith [ht.2]
    exact (lt_of_lt_of_le (div_pos hsub_pos he_pos) this).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsimp : d - (d - (d - r) / Real.exp 1) = (d - r) / Real.exp 1 := by ring
  rw [hsimp, Real.log_div hsub_pos.ne' he_pos.ne', Real.log_exp]
  ring

/-- **Exact Sharpness of `BKP '07` Scaling Factor on the Continuous Unit-Density Stream:**
On the uniform unit-density workload on `[0, 1]` with common deadline `d = 1` (total work `1`),
the exact `BKP` speed is `t / (1 - t)` on `[0, 1 - 1/e]` and `e - 1` on `[1 - 1/e, 1]`, whose
total completed work over `[0, 1]` is `1 / e + (1 - 1 / e) = 1` exactly. -/
theorem bkp_uniform_stream_exact_work :
    (∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), (t / (1 - t))) +
      (∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), (Real.exp 1 - 1)) = 1 := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := by linarith
  have hbp_nonneg : 0 ≤ 1 - 1 / Real.exp 1 := by
    have : 1 / Real.exp 1 ≤ 1 := div_le_one_of_le₀ he.le he_pos.le
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - 1 / Real.exp 1),
      HasDerivAt (fun x => -x - Real.log (1 - x)) (t / (1 - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hbp_nonneg] at ht
    have h1mt : 0 < 1 - t := by
      have : 1 / Real.exp 1 ≤ 1 - t := by linarith [ht.2]
      exact lt_of_lt_of_le (one_div_pos.mpr he_pos) this
    have hinner : HasDerivAt (fun x => 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog := hinner.log h1mt.ne'
    have hnegid : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hall := hnegid.sub hlog
    convert hall using 1
    field_simp [h1mt.ne']
    ring
  have hcont : ContinuousOn (fun t : ℝ => t / (1 - t)) (Set.uIcc 0 (1 - 1 / Real.exp 1)) := by
    rw [Set.uIcc_of_le hbp_nonneg]
    refine ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    have : 1 / Real.exp 1 ≤ 1 - t := by linarith [ht.2]
    exact (lt_of_lt_of_le (one_div_pos.mpr he_pos) this).ne'
  have hint1 :
      ∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), (t / (1 - t)) = 1 / Real.exp 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hsub : 1 - (1 - 1 / Real.exp 1) = (Real.exp 1)⁻¹ := by rw [one_div]; ring
    rw [hsub, Real.log_inv, Real.log_exp]
    simp
  have hint2 :
      ∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), (Real.exp 1 - 1) = 1 - 1 / Real.exp 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [he_pos.ne']
    ring
  rw [hint1, hint2]
  ring

/-- **Unscaled Density `c = 9 / 10 < 1` Deadline-Miss Counterexample:**
1. Scaling `BKP`'s exact speed on the unit-density stream `[0, 1]` by `c = 9 / 10 < 1` completes
   strictly `9 / 10 < 1` units of work before deadline `1`, missing the deadline by `1 / 10`.
2. Likewise, running unscaled density `s(t) = (9 / 10) * (w / (d - r))` on a single unit job
   `[0, 1]` (`w = 1`) completes only `9 / 10 < 1` work before deadline `1`. -/
theorem bkp_unscaled_nine_tenths_deadline_miss :
    ((∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), ((9 / 10 : ℝ) * (t / (1 - t)))) +
      (∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), ((9 / 10 : ℝ) * (Real.exp 1 - 1))) = 9 / 10) ∧
    (9 / 10 : ℝ) < 1 ∧
    (∫ _t in (0 : ℝ)..(1 : ℝ), (9 / 10 : ℝ)) < 1 := by
  have h1 :
      (∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), ((9 / 10 : ℝ) * (t / (1 - t)))) +
        (∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), ((9 / 10 : ℝ) * (Real.exp 1 - 1))) =
        (9 / 10 : ℝ) *
          ((∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), (t / (1 - t))) +
            (∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), (Real.exp 1 - 1))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
  rw [h1, bkp_uniform_stream_exact_work, mul_one]
  refine ⟨rfl, by norm_num, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-! ### Discrete Two-Sided Hardy–Littlewood Maximal Inequality & `BKP '07` Competitive Ratio -/

/-- Weighted average of `g : Fin T → ℝ` on closed slot interval `[a, b]` (`a ≤ b`). -/
noncomputable def bkpSlotAvg {T : ℕ} (Δ g : Fin T → ℝ) (a b : Fin T) : ℝ :=
  (∑ u ∈ Finset.univ.filter (fun u : Fin T => a.val ≤ u.val ∧ u.val ≤ b.val), Δ u * g u) /
    (∑ u ∈ Finset.univ.filter (fun u : Fin T => a.val ≤ u.val ∧ u.val ≤ b.val), Δ u)

/-- Discrete right-sided Hardy–Littlewood maximal function `M_+ g (i) = max_{b ≥ i} avg[i, b]`. -/
noncomputable def bkpRightMax {T : ℕ} (Δ g : Fin T → ℝ) (i : Fin T) : ℝ :=
  (Finset.univ.filter (fun b : Fin T => i.val ≤ b.val)).sup'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun b => bkpSlotAvg Δ g i b)

/-- Discrete left-sided Hardy–Littlewood maximal function `M_- g (i) = max_{a ≤ i} avg[a, i]`. -/
noncomputable def bkpLeftMax {T : ℕ} (Δ g : Fin T → ℝ) (i : Fin T) : ℝ :=
  (Finset.univ.filter (fun a : Fin T => a.val ≤ i.val)).sup'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ (fun a => bkpSlotAvg Δ g a i)

/-- Full discrete two-sided Hardy–Littlewood maximal function
`M g (i) = max_{a ≤ i ≤ b} avg[a, b]` over all closed intervals containing slot `i`. -/
noncomputable def bkpTwoSidedMax {T : ℕ} (Δ g : Fin T → ℝ) (i : Fin T) : ℝ :=
  (Finset.univ.filter (fun p : Fin T × Fin T => p.1.val ≤ i.val ∧ i.val ≤ p.2.val)).sup'
    ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, i), le_rfl, le_rfl⟩⟩
    (fun p => bkpSlotAvg Δ g p.1 p.2)

-- Positivity of slot interval denominator.
private lemma bkp_interval_den_pos {T : ℕ} {Δ : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i)
    {a b : Fin T} (hab : a.val ≤ b.val) :
    0 < ∑ u ∈ Finset.univ.filter (fun u : Fin T => a.val ≤ u.val ∧ u.val ≤ b.val), Δ u :=
  Finset.sum_pos (fun u _ => hΔ u)
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hab⟩⟩

-- Discrete right-sided rising-sun (sunrise) weak-type (1, 1) inequality.
private lemma bkp_right_sunrise {T : ℕ} {Δ g : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i) (t : ℝ) :
    t * (∑ i ∈ Finset.univ.filter (fun i : Fin T => t < bkpRightMax Δ g i), Δ i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin T => t < bkpRightMax Δ g i), Δ i * g i := by
  let E : Finset (Fin T) := Finset.univ.filter (fun i : Fin T => t < bkpRightMax Δ g i)
  suffices h : ∀ k : ℕ, k ≤ T →
      t * (∑ i ∈ E.filter (fun i : Fin T => k ≤ i.val), Δ i) ≤
        ∑ i ∈ E.filter (fun i : Fin T => k ≤ i.val), Δ i * g i by
    have h0 := h 0 (Nat.zero_le T)
    have hflt : E.filter (fun i : Fin T => 0 ≤ i.val) = E := by
      ext i; simp
    simpa [hflt] using h0
  intro k hk
  induction hd : T - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    by_cases hkT : k = T
    · rw [hkT]
      have hempty : E.filter (fun i : Fin T => T ≤ i.val) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      simp [hempty]
    · have hk_lt : k < T := Nat.lt_of_le_of_ne hk hkT
      let ik : Fin T := ⟨k, hk_lt⟩
      by_cases hik : ik ∈ E
      · have hgt : t < bkpRightMax Δ g ik := (Finset.mem_filter.mp hik).2
        have hex : ∃ b ∈ Finset.univ.filter (fun b : Fin T => ik.val ≤ b.val),
            t < bkpSlotAvg Δ g ik b := by
          by_contra hno
          push Not at hno
          have hle : bkpRightMax Δ g ik ≤ t := Finset.sup'_le _ _ fun b hb => hno b hb
          linarith
        rcases hex with ⟨b, hb_mem, havg⟩
        have hkb : k ≤ b.val := (Finset.mem_filter.mp hb_mem).2
        have hden : 0 < ∑ u ∈ Finset.univ.filter (fun u : Fin T => k ≤ u.val ∧ u.val ≤ b.val),
            Δ u := bkp_interval_den_pos hΔ (a := ik) (b := b) hkb
        have hnum :
            t * (∑ u ∈ Finset.univ.filter (fun u : Fin T => k ≤ u.val ∧ u.val ≤ b.val), Δ u) <
              ∑ u ∈ Finset.univ.filter (fun u : Fin T => k ≤ u.val ∧ u.val ≤ b.val),
                Δ u * g u := (lt_div_iff₀ hden).mp havg
        -- Pick maximal `b` with `avg[k, b] > t`, or equivalently note every `u ∈ [k, b]`
        -- with `u ∉ E` has `avg[u, b] ≤ t`, so splitting `[k, b]` into `E ∩ [k, b]` and
        -- `Eᶜ ∩ [k, b]` (or taking minimal `b` where `avg[k, b] > t`) keeps all `[k, b] ⊆ E`!
        let Bset : Finset (Fin T) :=
          Finset.univ.filter (fun b' : Fin T => k ≤ b'.val ∧ t < bkpSlotAvg Δ g ik b')
        have hB_ne : Bset.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hkb, havg⟩⟩
        let b0 : Fin T := Bset.min' hB_ne
        have hb0_mem := Finset.mem_filter.mp (Finset.min'_mem Bset hB_ne)
        have hkb0 : k ≤ b0.val := hb0_mem.2.1
        have havg0 : t < bkpSlotAvg Δ g ik b0 := hb0_mem.2.2
        have hsubE : ∀ u : Fin T, k ≤ u.val → u.val ≤ b0.val → u ∈ E := by
          intro u hku hub0
          by_cases huk : u.val = k
          · have : u = ik := Fin.ext huk
            rw [this]; exact hik
          · have hku_lt : k < u.val := Nat.lt_of_le_of_ne hku (Ne.symm huk)
            let um1 : Fin T := ⟨u.val - 1, by omega⟩
            have hum1_not : um1 ∉ Bset := by
              intro hmem
              have hle : b0 ≤ um1 := Finset.min'_le Bset um1 hmem
              have : b0.val ≤ u.val - 1 := hle
              omega
            have havg_pre : bkpSlotAvg Δ g ik um1 ≤ t := by
              by_contra hgt'
              push Not at hgt'
              exact hum1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ um1, by simp [um1]; omega, hgt'⟩)
            have hden0 := bkp_interval_den_pos hΔ (a := ik) (b := b0) hkb0
            have hden1 := bkp_interval_den_pos hΔ (a := ik) (b := um1) (by simp [ik, um1]; omega)
            have hden2 := bkp_interval_den_pos hΔ (a := u) (b := b0) hub0
            have hnum0 : t * (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val),
                Δ v) < ∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val),
                  Δ v * g v := (lt_div_iff₀ hden0).mp havg0
            have hnum1 : ∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1),
                Δ v * g v ≤ t * ∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1),
                  Δ v := (div_le_iff₀ hden1).mp havg_pre
            have hdisj : Disjoint
                (Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1))
                (Finset.univ.filter (fun v : Fin T => u.val ≤ v.val ∧ v.val ≤ b0.val)) := by
              rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
            have hunion :
                Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1) ∪
                  Finset.univ.filter (fun v : Fin T => u.val ≤ v.val ∧ v.val ≤ b0.val) =
                  Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val) := by
              ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hsumΔ :
                (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val), Δ v) =
                  (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1), Δ v) +
                    ∑ v ∈ Finset.univ.filter (fun v : Fin T => u.val ≤ v.val ∧ v.val ≤ b0.val), Δ v := by
              rw [← hunion, Finset.sum_union hdisj]
            have hsumG :
                (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val), Δ v * g v) =
                  (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ u.val - 1), Δ v * g v) +
                    ∑ v ∈ Finset.univ.filter (fun v : Fin T => u.val ≤ v.val ∧ v.val ≤ b0.val),
                      Δ v * g v := by
              rw [← hunion, Finset.sum_union hdisj]
            have havg_u : t < bkpSlotAvg Δ g u b0 := by
              unfold bkpSlotAvg
              rw [lt_div_iff₀ hden2]
              rw [hsumΔ, mul_add, hsumG] at hnum0
              linarith
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
            unfold bkpRightMax
            exact lt_of_lt_of_le havg_u
              (Finset.le_sup'_of_le (s := Finset.univ.filter (fun b' : Fin T => u.val ≤ b'.val))
                (fun b' => bkpSlotAvg Δ g u b')
                (Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hub0⟩) le_rfl)
        -- Apply IH to `b0.val + 1`.
        have hih := ih (T - (b0.val + 1)) (by omega) (b0.val + 1) (by omega) rfl
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val))
            (E.filter (fun v : Fin T => b0.val + 1 ≤ v.val)) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := (Finset.mem_filter.mp hv2).2
          omega
        have hunion :
            Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val) ∪
              E.filter (fun v : Fin T => b0.val + 1 ≤ v.val) =
              E.filter (fun v : Fin T => k ≤ v.val) := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨hvE, h3⟩)
            · exact ⟨hsubE v h1 h2, h1⟩
            · exact ⟨hvE, by omega⟩
          · rintro ⟨hvE, hkv⟩
            by_cases hle : v.val ≤ b0.val
            · exact Or.inl ⟨hkv, hle⟩
            · exact Or.inr ⟨hvE, by omega⟩
        have hden0 := bkp_interval_den_pos hΔ (a := ik) (b := b0) hkb0
        have hnum0 : t * (∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val),
            Δ v) < ∑ v ∈ Finset.univ.filter (fun v : Fin T => k ≤ v.val ∧ v.val ≤ b0.val),
              Δ v * g v := (lt_div_iff₀ hden0).mp havg0
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
        linarith
      · have hih := ih (T - (k + 1)) (by omega) (k + 1) (by omega) rfl
        have heq : E.filter (fun v : Fin T => k ≤ v.val) = E.filter (fun v : Fin T => k + 1 ≤ v.val) := by
          ext v
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hvE, hkv⟩
            refine ⟨hvE, ?_⟩
            have hne : v.val ≠ k := fun he => hik (by rwa [show ik = v from Fin.ext he.symm])
            omega
          · rintro ⟨hvE, hkv⟩; exact ⟨hvE, by omega⟩
        rw [heq]
        exact hih

-- Discrete left-sided rising-sun inequality obtained by reversing slot indices.
private lemma bkp_left_sunrise {T : ℕ} {Δ g : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i) (t : ℝ) :
    t * (∑ i ∈ Finset.univ.filter (fun i : Fin T => t < bkpLeftMax Δ g i), Δ i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin T => t < bkpLeftMax Δ g i), Δ i * g i := by
  let Δr : Fin T → ℝ := fun i => Δ i.rev
  let gr : Fin T → ℝ := fun i => g i.rev
  have hΔr : ∀ i, 0 < Δr i := fun i => hΔ i.rev
  have havg_rev : ∀ a b : Fin T, bkpSlotAvg Δr gr a b = bkpSlotAvg Δ g b.rev a.rev := by
    intro a b
    unfold bkpSlotAvg Δr gr
    have hbij : ∀ f : Fin T → ℝ,
        (∑ u ∈ Finset.univ.filter (fun u : Fin T => a.val ≤ u.val ∧ u.val ≤ b.val), f u.rev) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin T => b.rev.val ≤ v.val ∧ v.val ≤ a.rev.val), f v := by
      intro f
      refine Finset.sum_bij (fun u _ => u.rev) ?_ ?_ ?_ ?_
      · intro u hu
        have := (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
        omega
      · intro u₁ _ u₂ _ h; exact Fin.rev_injective h
      · intro v hv
        have := (Finset.mem_filter.mp hv).2
        refine ⟨v.rev, ?_, Fin.rev_rev v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at this ⊢
        omega
      · intro u _; rfl
    rw [hbij (fun v => Δ v * g v), hbij Δ]
  have hmax_rev : ∀ i : Fin T, bkpRightMax Δr gr i = bkpLeftMax Δ g i.rev := by
    intro i
    unfold bkpRightMax bkpLeftMax
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b hb => ?_
      have hib : i.val ≤ b.val := (Finset.mem_filter.mp hb).2
      rw [havg_rev i b]
      refine Finset.le_sup'_of_le _ ?_ le_rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have hai : a.val ≤ i.rev.val := (Finset.mem_filter.mp ha).2
      have hrew : bkpSlotAvg Δ g a i.rev = bkpSlotAvg Δr gr i a.rev := by
        rw [havg_rev i a.rev, Fin.rev_rev]
      rw [hrew]
      refine Finset.le_sup'_of_le _ ?_ le_rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hai ⊢
      omega
  have hr := @bkp_right_sunrise T Δr gr hΔr t
  have hbijE : ∀ f : Fin T → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin T => t < bkpRightMax Δr gr i), f i.rev) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => t < bkpLeftMax Δ g j), f j := by
    intro f
    refine Finset.sum_bij (fun i _ => i.rev) ?_ ?_ ?_ ?_
    · intro i hi
      have hgt := (Finset.mem_filter.mp hi).2
      rw [hmax_rev i] at hgt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
    · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
    · intro j hj
      have hgt := (Finset.mem_filter.mp hj).2
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hmax_rev j.rev, Fin.rev_rev]
      exact hgt
    · intro i _; rfl
  have h1 := hbijE Δ
  have h2 := hbijE (fun j => Δ j * g j)
  simpa [Δr, gr, h1, h2] using hr

-- Elementary difference bound `b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a)` (equivalently convex tangent).
private lemma bkp_rpow_diff_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ p - a ^ p ≤ p * b ^ (p - 1) * (b - a) := by
  have ht := bkp_tangent_ineq hp ha hb
  linarith

-- Layer-cake `L^p` bound from any sunrise weak-type (1, 1) inequality.
private lemma bkp_maximal_lp_of_sunrise {T : ℕ} {p : ℝ} (hp : 1 < p)
    {Δ g M : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i) (hg : ∀ i, 0 ≤ g i) (hM : ∀ i, 0 ≤ M i)
    (hsunrise : ∀ t : ℝ,
      t * (∑ i ∈ Finset.univ.filter (fun i : Fin T => t < M i), Δ i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => t < M i), Δ i * g i) :
    (∑ i : Fin T, Δ i * (M i) ^ p) ≤ (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- Sort the distinct values `{0} ∪ {M i}` into strictly increasing thresholds `y_0 < y_1 < ...`.
  let vals : Finset ℝ := insert 0 (Finset.univ.image M)
  let L : List ℝ := vals.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := by
    have hle := vals.pairwise_sort (· ≤ ·)
    have hnd := vals.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun {_ _} hab => lt_of_le_of_ne hab.1 hab.2
  have hmemL : ∀ x, x ∈ L ↔ x ∈ vals := fun x => vals.mem_sort (· ≤ ·)
  have hnonnegL : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    rw [hmemL] at hx
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact le_rfl
    · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact hM i
  -- Prove `∑ Δ_i (M i)^p ≤ (p / (p - 1)) * ∑ Δ_i (M i)^(p-1) * g i` via discrete layer-cake sum.
  have hlayer :
      (∑ i : Fin T, Δ i * (M i) ^ p) ≤
        (p / (p - 1)) * ∑ i : Fin T, Δ i * (M i) ^ (p - 1) * g i := by
    -- Layer-cake telescoping identity over the sorted list `L` starting at `0`.
    have h0_mem : (0 : ℝ) ∈ L := (hmemL 0).mpr (Finset.mem_insert_self 0 _)
    have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
    cases hL : L with
    | nil => exact absurd hL hL_ne
    | cons y0 ys =>
      have hy0_eq : y0 = 0 := by
        have h0_in : (0 : ℝ) ∈ y0 :: ys := hL ▸ h0_mem
        rcases List.mem_cons.mp h0_in with h | h
        · exact h.symm
        · have hy0_ge : 0 ≤ y0 := hnonnegL y0 (hL ▸ List.mem_cons_self ..)
          have hlt : y0 < 0 := (List.pairwise_cons.mp (hL ▸ hsorted)).1 0 h
          linarith
      subst hy0_eq
      -- Telescope `∑_{k} (y_{k+1}^p - y_k^p) * 1_{y_k < M i} = (M i)^p` and
      -- `∑_{k} (y_{k+1}^{p-1} - y_k^{p-1}) * 1_{y_k < M i} = (M i)^{p-1}`.
      -- First prove the pairwise step inequality on any sorted list `a :: rest` with `a ≥ 0`:
      have hstep_list : ∀ (l : List ℝ), l.Pairwise (· < ·) → (∀ x ∈ l, 0 ≤ x) →
          ∀ (a : ℝ), a ∈ l →
            (∀ i : Fin T, a ≤ M i → M i ∈ l) →
            (∑ i : Fin T, if a < M i then Δ i * ((M i) ^ p - a ^ p) else 0) ≤
              (p / (p - 1)) *
                ∑ i : Fin T, if a < M i then Δ i * ((M i) ^ (p - 1) - a ^ (p - 1)) * g i else 0 := by
        intro l
        induction l with
        | nil => intro _ _ a ha; simp at ha
        | cons x xs ih =>
          intro hpw hnn a ha hMin
          rcases List.mem_cons.mp ha with hax | haxs
          · subst hax
            cases xs with
            | nil =>
              have hzero1 : (∑ i : Fin T, if a < M i then Δ i * ((M i) ^ p - a ^ p) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                by_cases hlt : a < M i
                · have hmem := hMin i hlt.le
                  simp at hmem
                  linarith
                · simp [hlt]
              have hzero2 : (∑ i : Fin T,
                  if a < M i then Δ i * ((M i) ^ (p - 1) - a ^ (p - 1)) * g i else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                by_cases hlt : a < M i
                · have hmem := hMin i hlt.le
                  simp at hmem
                  linarith
                · simp [hlt]
              rw [hzero1, hzero2, mul_zero]
            | cons y rest =>
              have hxy : a < y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
              have hx0 : 0 ≤ a := hnn a (List.mem_cons_self ..)
              have hy0 : 0 ≤ y := hnn y (List.mem_cons_of_mem a (List.mem_cons_self ..))
              have hih := ih (List.pairwise_cons.mp hpw).2
                (fun z hz => hnn z (List.mem_cons_of_mem a hz)) y (List.mem_cons_self ..)
                (fun i hyM => by
                  have hmem := hMin i (le_trans hxy.le hyM)
                  rcases List.mem_cons.mp hmem with hEq | hrest
                  · linarith
                  · exact hrest)
              -- Every `i` with `a < M i` satisfies `y ≤ M i`!
              have hgap : ∀ i : Fin T, a < M i → y ≤ M i := by
                intro i hxM
                have hmem := hMin i hxM.le
                rcases List.mem_cons.mp hmem with hEq | hrest
                · linarith
                · rcases List.mem_cons.mp hrest with hEq2 | htail
                  · linarith
                  · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 (M i) htail).le
              -- Since `hsunrise t` holds for all `t < y` on the exact same set `{i | a < M i}`,
              -- letting `t → y⁻` yields `y * ∑_{a < M i} Δ i ≤ ∑_{a < M i} Δ i * g i`.
              have hsun_y :
                  y * (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i) ≤
                    ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * g i := by
                by_contra hgt
                push Not at hgt
                have hsum_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i := by
                  by_contra hnp
                  push Not at hnp
                  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i = 0 :=
                    le_antisymm hnp (Finset.sum_nonneg fun i _ => (hΔ i).le)
                  have hemp : Finset.univ.filter (fun i : Fin T => a < M i) = ∅ := by
                    by_contra hne
                    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i, hi⟩
                    have := Finset.sum_pos (fun j _ => hΔ j) ⟨i, hi⟩
                    linarith
                  simp [hemp] at hgt
                let δ := min ((y - a) / 2)
                  ((y * (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i) -
                    ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * g i) /
                    (2 * ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i))
                have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
                have hδ1 : a < y - δ := by
                  have : δ ≤ (y - a) / 2 := min_le_left ..
                  linarith
                have hflt_eq :
                    Finset.univ.filter (fun i : Fin T => y - δ < M i) =
                      Finset.univ.filter (fun i : Fin T => a < M i) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro h; linarith
                  · intro h; have := hgap i h; linarith
                have hs := hsunrise (y - δ)
                rw [hflt_eq] at hs
                have hδ2 : δ ≤ (y * (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i) -
                    ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * g i) /
                    (2 * ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i) := min_le_right ..
                have hden2_pos :
                    0 < 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i := by
                  linarith
                have hmul := (le_div_iff₀ hden2_pos).mp hδ2
                nlinarith
              -- Scalar inequality `y^p - a^p ≤ (p/(p-1)) * y * (y^(p-1) - a^(p-1))` via `bkp_tangent_ineq`.
              have hscalar : y ^ p - a ^ p ≤ (p / (p - 1)) * y * (y ^ (p - 1) - a ^ (p - 1)) := by
                have htan := bkp_tangent_ineq hp hy0 hx0
                have hxmul : a ^ (p - 1) * a = a ^ p := by
                  by_cases hx_z : a = 0
                  · subst hx_z; rw [Real.zero_rpow hp1.ne', zero_mul, Real.zero_rpow hp0.ne']
                  · have hxp : 0 < a := lt_of_le_of_ne hx0 (Ne.symm hx_z)
                    calc a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
                      _ = a ^ ((p - 1) + 1) := (Real.rpow_add hxp (p - 1) 1).symm
                      _ = a ^ p := by ring_nf
                have hymul : y * y ^ (p - 1) = y ^ p := by
                  have hyp : 0 < y := lt_of_le_of_lt hx0 hxy
                  calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
                    _ = y ^ (1 + (p - 1)) := (Real.rpow_add hyp 1 (p - 1)).symm
                    _ = y ^ p := by ring_nf
                have h1 : (p - 1) * (y ^ p - a ^ p) ≤ p * (y * (y ^ (p - 1) - a ^ (p - 1))) := by
                  have h2 : p * a ^ (p - 1) * (y - a) =
                      p * (y * a ^ (p - 1)) - p * (a ^ (p - 1) * a) := by ring
                  rw [h2, hxmul] at htan
                  have h3 : p * (y * (y ^ (p - 1) - a ^ (p - 1))) =
                      p * (y * y ^ (p - 1)) - p * (y * a ^ (p - 1)) := by ring
                  rw [h3, hymul]
                  linarith
                calc y ^ p - a ^ p ≤ (p * y * (y ^ (p - 1) - a ^ (p - 1))) / (p - 1) := by
                      exact (le_div_iff₀ hp1).mpr (by linarith)
                  _ = (p / (p - 1)) * y * (y ^ (p - 1) - a ^ (p - 1)) := by ring
              -- Combine slice `[a, y]` with IH on `y :: rest`!
              have hdiff_nonneg : 0 ≤ y ^ (p - 1) - a ^ (p - 1) :=
                sub_nonneg.mpr (Real.rpow_le_rpow hx0 hxy.le hp1.le)
              have hslice :
                  (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * (y ^ p - a ^ p)) ≤
                    (p / (p - 1)) *
                      ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i),
                        Δ i * (y ^ (p - 1) - a ^ (p - 1)) * g i := by
                calc (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * (y ^ p - a ^ p))
                    = (y ^ p - a ^ p) *
                        ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ ((p / (p - 1)) * y * (y ^ (p - 1) - a ^ (p - 1))) *
                        ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i :=
                          mul_le_mul_of_nonneg_right hscalar
                            (Finset.sum_nonneg fun i _ => (hΔ i).le)
                  _ = (p / (p - 1)) * (y ^ (p - 1) - a ^ (p - 1)) *
                        (y * ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i) := by ring
                  _ ≤ (p / (p - 1)) * (y ^ (p - 1) - a ^ (p - 1)) *
                        (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * g i) :=
                          mul_le_mul_of_nonneg_left hsun_y
                            (mul_nonneg (div_nonneg hp0.le hp1.le) hdiff_nonneg)
                  _ = (p / (p - 1)) *
                        ∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i),
                          Δ i * (y ^ (p - 1) - a ^ (p - 1)) * g i := by
                          rw [mul_assoc, Finset.mul_sum]
                          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
              -- Split `a < M i` term into `[a, y]` slice plus `y < M i` remainder.
              have hsplitL :
                  (∑ i : Fin T, if a < M i then Δ i * ((M i) ^ p - a ^ p) else 0) =
                    (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i), Δ i * (y ^ p - a ^ p)) +
                      ∑ i : Fin T, if y < M i then Δ i * ((M i) ^ p - y ^ p) else 0 := by
                rw [Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hxM : a < M i
                · have hyM := hgap i hxM
                  by_cases hyM_lt : y < M i
                  · simp only [hxM, hyM_lt, ↓reduceIte]; ring
                  · have hEq : M i = y := le_antisymm (not_lt.mp hyM_lt) hyM
                    simp only [hxM, hyM_lt, ↓reduceIte, add_zero]
                    rw [hEq]
                · have hyM_not : ¬ (y < M i) := fun h => hxM (lt_trans hxy h)
                  simp only [hxM, hyM_not, ↓reduceIte, add_zero]
              have hsplitR :
                  (∑ i : Fin T, if a < M i then Δ i * ((M i) ^ (p - 1) - a ^ (p - 1)) * g i else 0) =
                    (∑ i ∈ Finset.univ.filter (fun i : Fin T => a < M i),
                        Δ i * (y ^ (p - 1) - a ^ (p - 1)) * g i) +
                      ∑ i : Fin T,
                        if y < M i then Δ i * ((M i) ^ (p - 1) - y ^ (p - 1)) * g i else 0 := by
                rw [Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hxM : a < M i
                · have hyM := hgap i hxM
                  by_cases hyM_lt : y < M i
                  · simp only [hxM, hyM_lt, ↓reduceIte]; ring
                  · have hEq : M i = y := le_antisymm (not_lt.mp hyM_lt) hyM
                    simp only [hxM, hyM_lt, ↓reduceIte, add_zero]
                    rw [hEq]
                · have hyM_not : ¬ (y < M i) := fun h => hxM (lt_trans hxy h)
                  simp only [hxM, hyM_not, ↓reduceIte, add_zero]
              rw [hsplitL, hsplitR, mul_add]
              linarith
          · exact ih (List.pairwise_cons.mp hpw).2
              (fun z hz => hnn z (List.mem_cons_of_mem x hz)) a haxs
              (fun i haM => by
                have hxa : x < a := (List.pairwise_cons.mp hpw).1 a haxs
                have hmem := hMin i haM
                rcases List.mem_cons.mp hmem with hEq | hrest
                · linarith
                · exact hrest)
      have h0_res := hstep_list (0 :: ys) (hL ▸ hsorted) (fun x hx => hnonnegL x (hL ▸ hx))
        0 (List.mem_cons_self ..)
        (fun i _ => hL ▸ (hmemL (M i)).mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem M (Finset.mem_univ i))))
      have hL_eq :
          (∑ i : Fin T, if (0 : ℝ) < M i then Δ i * ((M i) ^ p - (0 : ℝ) ^ p) else 0) =
            ∑ i : Fin T, Δ i * (M i) ^ p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.zero_rpow hp0.ne', sub_zero]
        by_cases hpos : 0 < M i
        · simp [hpos]
        · have hz : M i = 0 := le_antisymm (not_lt.mp hpos) (hM i)
          simp [hz, Real.zero_rpow hp0.ne']
      have hR_eq :
          (∑ i : Fin T, if (0 : ℝ) < M i then
              Δ i * ((M i) ^ (p - 1) - (0 : ℝ) ^ (p - 1)) * g i else 0) =
            ∑ i : Fin T, Δ i * (M i) ^ (p - 1) * g i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.zero_rpow hp1.ne', sub_zero]
        by_cases hpos : 0 < M i
        · simp [hpos]
        · have hz : M i = 0 := le_antisymm (not_lt.mp hpos) (hM i)
          simp [hz, Real.zero_rpow hp1.ne']
      rwa [hL_eq, hR_eq] at h0_res
  -- Finish by Young's inequality on each term `(p / (p - 1)) * (M i)^(p - 1) * g i`.
  have hyoung_term : ∀ i : Fin T,
      (p / (p - 1)) * (M i) ^ (p - 1) * g i ≤
        ((p - 1) / p) * (M i) ^ p + (1 / p) * (p / (p - 1)) ^ p * (g i) ^ p := by
    intro i
    have hconj := bkp_holderConjugate hp
    have ha : 0 ≤ (p / (p - 1)) * g i := mul_nonneg (div_nonneg hp0.le hp1.le) (hg i)
    have hb : 0 ≤ (M i) ^ (p - 1) := Real.rpow_nonneg (hM i) _
    have hy := Real.young_inequality_of_nonneg ha hb hconj
    have ht1 : ((p / (p - 1)) * g i) ^ p / p = (1 / p) * (p / (p - 1)) ^ p * (g i) ^ p := by
      rw [Real.mul_rpow (div_nonneg hp0.le hp1.le) (hg i)]; ring
    have ht2 : ((M i) ^ (p - 1)) ^ (p / (p - 1)) / (p / (p - 1)) = ((p - 1) / p) * (M i) ^ p := by
      rw [← Real.rpow_mul (hM i), mul_div_cancel₀ p hp1.ne']
      field_simp [hp0.ne', hp1.ne']
    rw [ht1, ht2] at hy
    linarith
  have hsum_y :
      (p / (p - 1)) * (∑ i : Fin T, Δ i * (M i) ^ (p - 1) * g i) ≤
        ((p - 1) / p) * (∑ i : Fin T, Δ i * (M i) ^ p) +
          (1 / p) * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hyoung_term i) (hΔ i).le
    linarith
  have hcomb : (1 / p) * (∑ i : Fin T, Δ i * (M i) ^ p) ≤
      (1 / p) * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
    have hsplit : (1 / p) * (∑ i : Fin T, Δ i * (M i) ^ p) =
        (∑ i : Fin T, Δ i * (M i) ^ p) - ((p - 1) / p) * (∑ i : Fin T, Δ i * (M i) ^ p) := by
      field_simp [hp0.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb hp0.le
  have hcancel : p * (1 / p) = 1 := by field_simp [hp0.ne']
  nlinarith

/-- **Discrete Two-Sided Hardy–Littlewood `L^p` Maximal Inequality (`2 (p / (p - 1)) ^ p`):**
For every `p > 1`, positive slot lengths `Δ : Fin T → ℝ`, and nonnegative `g : Fin T → ℝ`,
the full two-sided maximal function `bkpTwoSidedMax Δ g i = max_{a ≤ i ≤ b} avg[a, b]` obeys
`∑ i, Δ i * (bkpTwoSidedMax Δ g i) ^ p ≤ 2 * (p / (p - 1)) ^ p * ∑ i, Δ i * (g i) ^ p`. -/
theorem bkp_discrete_two_sided_maximal_lp {T : ℕ} {p : ℝ} (hp : 1 < p)
    {Δ g : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin T, Δ i * (bkpTwoSidedMax Δ g i) ^ p) ≤
      2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- Uniform `N`-fold slot subdivision: on each subslot `u` inside slot `i = u / N`,
  -- any macro-interval `[a, b]` containing `i` splits into `[aN, u]` and `[u, (b+1)N - 1]`
  -- overlapping on one subslot of length `Δ_i / N`, so `avg[a, b] ≤ (1 + 1/N) max(M_- u, M_+ u)`.
  have hN_bound : ∀ N : ℕ, 0 < N →
      (∑ i : Fin T, Δ i * (bkpTwoSidedMax Δ g i) ^ p) ≤
        (1 + 1 / (N : ℝ)) ^ p * (2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let proj : Fin (T * N) → Fin T :=
      fun u => ⟨u.val / N, Nat.div_lt_of_lt_mul (by linarith [u.isLt])⟩
    let ΔN : Fin (T * N) → ℝ := fun u => Δ (proj u) / (N : ℝ)
    let gN : Fin (T * N) → ℝ := fun u => g (proj u)
    have hΔN : ∀ u, 0 < ΔN u := fun u => div_pos (hΔ (proj u)) hN_pos
    have hgN : ∀ u, 0 ≤ gN u := fun u => hg (proj u)
    -- Helper: sum of `ΔN u * f (proj u)` over subslots of macro-interval `[a, b]` equals macro sum.
    have hmacro_sum : ∀ (a b : Fin T) (f : Fin T → ℝ),
        (∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) =>
            a.val * N ≤ u.val ∧ u.val ≤ b.val * N + (N - 1)), ΔN u * f (proj u)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val), Δ i * f i := by
      intro a b f
      have hgroup :
          (∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) =>
              a.val * N ≤ u.val ∧ u.val ≤ b.val * N + (N - 1)), ΔN u * f (proj u)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val),
              ∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) => proj u = i), ΔN u * f (proj u) := by
        have hbiu :
            (Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val)).biUnion
                (fun i => Finset.univ.filter (fun u : Fin (T * N) => proj u = i)) =
              Finset.univ.filter (fun u : Fin (T * N) =>
                a.val * N ≤ u.val ∧ u.val ≤ b.val * N + (N - 1)) := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, ⟨hai, hib⟩, hpi⟩
            have hu_div : u.val / N = i.val := congrArg Fin.val hpi
            have h1 : a.val * N ≤ u.val := by
              have hmul := Nat.mul_le_mul_right N hai
              have hdiv := Nat.div_mul_le_self u.val N
              rw [hu_div] at hdiv
              exact le_trans hmul hdiv
            have h2 : u.val ≤ b.val * N + (N - 1) := by
              have hrem : u.val % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt u.val hN)
              have hdivmod := Nat.div_add_mod u.val N
              have hmul : i.val * N ≤ b.val * N := Nat.mul_le_mul_right N hib
              nlinarith
            exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨proj u, ⟨?_, ?_⟩, rfl⟩
            · exact (Nat.le_div_iff_mul_le hN).mpr h1
            · have hmul : b.val * N + N = (b.val + 1) * N := by ring
              have hlt_u : u.val < (b.val + 1) * N := by omega
              have hlt := Nat.div_lt_of_lt_mul (by linarith : u.val < N * (b.val + 1))
              change u.val / N ≤ b.val
              omega
        rw [← hbiu, Finset.sum_biUnion]
        intro i₁ _ i₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact hne (h1.symm.trans h2)
      rw [hgroup]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconst :
          (∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) => proj u = i), ΔN u * f (proj u)) =
            ∑ _u ∈ Finset.univ.filter (fun u : Fin (T * N) => proj u = i), (Δ i / (N : ℝ)) * f i := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hpi : proj u = i := (Finset.mem_filter.mp hu).2
        simp [ΔN, hpi]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun u : Fin (T * N) => proj u = i)).card = N := by
        have hbij :
            Finset.univ.filter (fun u : Fin (T * N) => proj u = i) =
              Finset.univ.image (fun r : Fin N => (⟨i.val * N + r.val, by
                have hi := i.isLt
                have hr := r.isLt
                have h1 : (i.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N hi
                nlinarith⟩ : Fin (T * N))) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hpi
            have hdiv : u.val / N = i.val := congrArg Fin.val hpi
            refine ⟨⟨u.val % N, Nat.mod_lt u.val hN⟩, Fin.ext ?_⟩
            have hdm := Nat.div_add_mod u.val N
            nlinarith
          · rintro ⟨r, rfl⟩
            refine Fin.ext ?_
            change (i.val * N + r.val) / N = i.val
            rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt r.isLt, add_zero]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro r₁ r₂ heq
          have hval : i.val * N + r₁.val = i.val * N + r₂.val := congrArg Fin.val heq
          exact Fin.ext (by omega)
      rw [hcard]
      field_simp [hN_pos.ne']
    -- Pointwise bound on every subslot `u`: `bkpTwoSidedMax Δ g (proj u) ≤ (1 + 1/N) max(M_- u, M_+ u)`.
    have hpt : ∀ u : Fin (T * N),
        bkpTwoSidedMax Δ g (proj u) ≤
          (1 + 1 / (N : ℝ)) * max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u) := by
      intro u
      unfold bkpTwoSidedMax
      refine Finset.sup'_le _ _ fun ⟨a, b⟩ hab_mem => ?_
      have ha_le : a.val ≤ (proj u).val := (Finset.mem_filter.mp hab_mem).2.1
      have hb_ge : (proj u).val ≤ b.val := (Finset.mem_filter.mp hab_mem).2.2
      let aN : Fin (T * N) := ⟨a.val * N, Nat.mul_lt_mul_of_pos_right a.isLt hN⟩
      let bN : Fin (T * N) := ⟨b.val * N + (N - 1), by
        have h1 : (b.val + 1) * N ≤ T * N := Nat.mul_le_mul_right N b.isLt
        have h2 : b.val * N + N = (b.val + 1) * N := by ring
        omega⟩
      have haN_le_u : aN.val ≤ u.val := by
        have h1 : a.val * N ≤ (proj u).val * N := Nat.mul_le_mul_right N ha_le
        have h2 : (proj u).val * N ≤ u.val := Nat.div_mul_le_self u.val N
        exact le_trans h1 h2
      have hu_le_bN : u.val ≤ bN.val := by
        have hrem : u.val % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt u.val hN)
        have hdm := Nat.div_add_mod u.val N
        have hmul : (proj u).val * N ≤ b.val * N := Nat.mul_le_mul_right N hb_ge
        change u.val ≤ b.val * N + (N - 1)
        have hpu : (proj u).val = u.val / N := rfl
        nlinarith
      -- Macro numerator & denominator equal refined sums over `[aN, bN]`.
      have hnum_eq :
          (∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val), Δ i * g i) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v * gN v := (hmacro_sum a b g).symm
      have hden_eq :
          (∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val), Δ i) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v := by
        simpa [aN, bN, mul_one] using (hmacro_sum a b (fun _ => 1)).symm
      -- Split `[aN, bN]` into `[aN, u]` and `[u, bN]` (overlapping only at `{u}`).
      have hnum_le :
          (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v * gN v) ≤
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val),
                ΔN v * gN v) +
              (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val),
                ΔN v * gN v) := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val))
            (Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val)) := by
          rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
        have hunion :
            Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val) ∪
              Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val) =
              Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [← hunion, Finset.sum_union hdisj]
        refine add_le_add_right ?_ _
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => mul_nonneg (hΔN v).le (hgN v))
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      have hden_split :
          (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val), ΔN v) +
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v) =
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v) + ΔN u := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val))
            (Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val)) := by
          rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
        have hunion :
            Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val) ∪
              Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val) =
              Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val) := by
          ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hR :
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val),
                ΔN v) =
              ΔN u + ∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val),
                ΔN v := by
          have hdisj2 : Disjoint ({u} : Finset (Fin (T * N)))
              (Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val)) := by
            rw [Finset.disjoint_singleton_left]
            simp
          have hunion2 :
              ({u} : Finset (Fin (T * N))) ∪
                Finset.univ.filter (fun v : Fin (T * N) => u.val < v.val ∧ v.val ≤ bN.val) =
                Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val) := by
            ext v
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, hu_le_bN⟩; exact ⟨h1.le, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hveq : v = u
              · exact Or.inl hveq
              · exact Or.inr ⟨lt_of_le_of_ne h1 (fun he => hveq (Fin.ext he.symm)), h2⟩
          rw [← hunion2, Finset.sum_union hdisj2, Finset.sum_singleton]
        rw [hR, ← hunion, Finset.sum_union hdisj]
        ring
      have hL_le :
          (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val),
              ΔN v * gN v) ≤
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val), ΔN v) *
              bkpLeftMax ΔN gN u := by
        have hdenL := bkp_interval_den_pos hΔN haN_le_u
        have havgL : bkpSlotAvg ΔN gN aN u ≤ bkpLeftMax ΔN gN u :=
          Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ aN, haN_le_u⟩) le_rfl
        have := (div_le_iff₀ hdenL).mp havgL
        linarith
      have hR_le :
          (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v * gN v) ≤
            (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val), ΔN v) *
              bkpRightMax ΔN gN u := by
        have hdenR := bkp_interval_den_pos hΔN hu_le_bN
        have havgR : bkpSlotAvg ΔN gN u bN ≤ bkpRightMax ΔN gN u :=
          Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ bN, hu_le_bN⟩) le_rfl
        have := (div_le_iff₀ hdenR).mp havgR
        linarith
      have hden_macro : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val),
          Δ i := bkp_interval_den_pos hΔ (le_trans ha_le hb_ge)
      have hΔu_le : ΔN u ≤ (1 / (N : ℝ)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val), Δ i := by
        have hmem : proj u ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le, hb_ge⟩
        have hle : Δ (proj u) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin T => a.val ≤ i.val ∧ i.val ≤ b.val), Δ i :=
          Finset.single_le_sum (fun i _ => (hΔ i).le) hmem
        have := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hN_pos.le)
        simpa [ΔN, div_eq_inv_mul, one_div] using this
      have hM_nonneg : 0 ≤ max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u) := by
        have havg0 : 0 ≤ bkpSlotAvg ΔN gN u u := by
          unfold bkpSlotAvg
          exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hΔN v).le (hgN v))
            (bkp_interval_den_pos hΔN le_rfl).le
        have hle : bkpSlotAvg ΔN gN u u ≤ bkpRightMax ΔN gN u :=
          Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩) le_rfl
        exact le_trans (le_trans havg0 hle) (le_max_right ..)
      unfold bkpSlotAvg
      rw [div_le_iff₀ hden_macro, hnum_eq]
      have hcomb :
          (∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v * gN v) ≤
            ((∑ v ∈ Finset.univ.filter (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ bN.val),
              ΔN v) + ΔN u) * max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u) := by
        have hL_nn : 0 ≤ ∑ v ∈ Finset.univ.filter
            (fun v : Fin (T * N) => aN.val ≤ v.val ∧ v.val ≤ u.val), ΔN v :=
          Finset.sum_nonneg fun v _ => (hΔN v).le
        have hR_nn : 0 ≤ ∑ v ∈ Finset.univ.filter
            (fun v : Fin (T * N) => u.val ≤ v.val ∧ v.val ≤ bN.val), ΔN v :=
          Finset.sum_nonneg fun v _ => (hΔN v).le
        have hL_m := mul_le_mul_of_nonneg_left
          (le_max_left (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u)) hL_nn
        have hR_m := mul_le_mul_of_nonneg_left
          (le_max_right (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u)) hR_nn
        nlinarith
      rw [← hden_eq] at hcomb
      have hmul2 := mul_le_mul_of_nonneg_right hΔu_le hM_nonneg
      nlinarith
    -- Sum the `p`-th powers over all `u : Fin (T * N)` and apply `bkp_maximal_lp_of_sunrise` twice.
    have hsum_all : ∀ f : Fin T → ℝ,
        (∑ u : Fin (T * N), ΔN u * f (proj u)) = ∑ i : Fin T, Δ i * f i := by
      intro f
      by_cases hT : T = 0
      · subst hT; simp
      · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
        have h := hmacro_sum ⟨0, hTpos⟩ ⟨T - 1, Nat.sub_lt hTpos Nat.one_pos⟩ f
        have hflt1 :
            Finset.univ.filter (fun u : Fin (T * N) =>
              0 * N ≤ u.val ∧ u.val ≤ (T - 1) * N + (N - 1)) = Finset.univ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, zero_mul,
            Nat.zero_le]
          have : (T - 1) * N + N = T * N := by
            have := Nat.sub_add_cancel hTpos
            nlinarith
          have := u.isLt
          omega
        have hflt2 :
            Finset.univ.filter (fun i : Fin T => 0 ≤ i.val ∧ i.val ≤ T - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Nat.zero_le]
          have := i.isLt
          omega
        change (∑ u ∈ Finset.univ.filter (fun u : Fin (T * N) =>
              0 * N ≤ u.val ∧ u.val ≤ (T - 1) * N + (N - 1)), ΔN u * f (proj u)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin T => 0 ≤ i.val ∧ i.val ≤ T - 1), Δ i * f i at h
        rwa [hflt1, hflt2] at h
    have hL_nonneg : ∀ u, 0 ≤ bkpLeftMax ΔN gN u := fun u => by
      have havg0 : 0 ≤ bkpSlotAvg ΔN gN u u := by
        unfold bkpSlotAvg
        exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hΔN v).le (hgN v))
          (bkp_interval_den_pos hΔN le_rfl).le
      unfold bkpLeftMax
      exact le_trans havg0
        (Finset.le_sup'_of_le (s := Finset.univ.filter (fun a : Fin (T * N) => a.val ≤ u.val))
          (fun a => bkpSlotAvg ΔN gN a u)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩) le_rfl)
    have hR_nonneg : ∀ u, 0 ≤ bkpRightMax ΔN gN u := fun u => by
      have havg0 : 0 ≤ bkpSlotAvg ΔN gN u u := by
        unfold bkpSlotAvg
        exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hΔN v).le (hgN v))
          (bkp_interval_den_pos hΔN le_rfl).le
      exact le_trans havg0
        (Finset.le_sup'_of_le (fun b => bkpSlotAvg ΔN gN u b)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩) le_rfl)
    have hTS_nonneg : ∀ i, 0 ≤ bkpTwoSidedMax Δ g i := fun i => by
      have havg0 : 0 ≤ bkpSlotAvg Δ g i i := by
        unfold bkpSlotAvg
        exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hΔ v).le (hg v))
          (bkp_interval_den_pos hΔ le_rfl).le
      exact le_trans havg0
        (Finset.le_sup'_of_le (fun p : Fin T × Fin T => bkpSlotAvg Δ g p.1 p.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, i), le_rfl, le_rfl⟩) le_rfl)
    have hL_lp := bkp_maximal_lp_of_sunrise hp hΔN hgN hL_nonneg (bkp_left_sunrise hΔN)
    have hR_lp := bkp_maximal_lp_of_sunrise hp hΔN hgN hR_nonneg (bkp_right_sunrise hΔN)
    calc (∑ i : Fin T, Δ i * (bkpTwoSidedMax Δ g i) ^ p)
        = ∑ u : Fin (T * N), ΔN u * (bkpTwoSidedMax Δ g (proj u)) ^ p :=
            (hsum_all (fun i => (bkpTwoSidedMax Δ g i) ^ p)).symm
      _ ≤ ∑ u : Fin (T * N),
            ΔN u * ((1 + 1 / (N : ℝ)) * max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u)) ^ p := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hTS_nonneg (proj u)) (hpt u) hp0.le) (hΔN u).le
      _ = (1 + 1 / (N : ℝ)) ^ p *
            ∑ u : Fin (T * N), ΔN u * (max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u)) ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Real.mul_rpow (by positivity) (le_trans (hL_nonneg u) (le_max_left ..))]
            ring
      _ ≤ (1 + 1 / (N : ℝ)) ^ p *
            ((∑ u : Fin (T * N), ΔN u * (bkpLeftMax ΔN gN u) ^ p) +
              ∑ u : Fin (T * N), ΔN u * (bkpRightMax ΔN gN u) ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun u _ => ?_
            have hmax_le : (max (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u)) ^ p ≤
                (bkpLeftMax ΔN gN u) ^ p + (bkpRightMax ΔN gN u) ^ p := by
              rcases le_total (bkpLeftMax ΔN gN u) (bkpRightMax ΔN gN u) with h | h
              · rw [max_eq_right h]; linarith [Real.rpow_nonneg (hL_nonneg u) p]
              · rw [max_eq_left h]; linarith [Real.rpow_nonneg (hR_nonneg u) p]
            have := mul_le_mul_of_nonneg_left hmax_le (hΔN u).le
            linarith
      _ ≤ (1 + 1 / (N : ℝ)) ^ p *
            ((p / (p - 1)) ^ p * (∑ u : Fin (T * N), ΔN u * (gN u) ^ p) +
              (p / (p - 1)) ^ p * ∑ u : Fin (T * N), ΔN u * (gN u) ^ p) :=
            mul_le_mul_of_nonneg_left (add_le_add hL_lp hR_lp) (by positivity)
      _ = (1 + 1 / (N : ℝ)) ^ p *
            (2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p) := by
            have hg_eq := hsum_all (fun i => (g i) ^ p)
            rw [hg_eq]; ring
  -- Take `N → ∞`: `(1 + 1 / N) ^ p → 1`.
  have hlim : Filter.Tendsto (fun N : ℕ =>
      (1 + 1 / (N : ℝ)) ^ p * (2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p))
      Filter.atTop
      (nhds (2 * (p / (p - 1)) ^ p * ∑ i : Fin T, Δ i * (g i) ^ p)) := by
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have h1 : Filter.Tendsto (fun N : ℕ => 1 + (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at h1
    have hpow : Filter.Tendsto (fun N : ℕ => (1 + (1 : ℝ) / (N : ℝ)) ^ p) Filter.atTop
        (nhds ((1 : ℝ) ^ p)) := h1.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hpow
    simpa [one_mul] using hpow.mul tendsto_const_nhds
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun N hN => hN_bound N hN⟩)

/-- **`BKP '07` Theorem 4.1 (`2 (α / (α - 1)) ^ α e ^ α` Competitive Ratio):**
For every `α > 1`, positive slot durations `Δ : Fin T → ℝ`, offline feasible speed profile
`sO : Fin T → ℝ` (`sO i ≥ 0`), and any online `BKP` speed profile `sBKP : Fin T → ℝ` dominated
pointwise by `e * bkpTwoSidedMax Δ sO i` (as guaranteed by `BKP`'s interval-density definition
since every job counted in `w(t, t_1, t_2)` is processed by `OPT` inside `[t_1, t_2]`),
`∑ i, Δ i * (sBKP i) ^ α ≤ bkpCompetitiveRatio α * ∑ i, Δ i * (sO i) ^ α`. -/
theorem bkp_online_competitive_ratio_bound {T : ℕ} {α : ℝ} (hα : 1 < α)
    {Δ sO sBKP : Fin T → ℝ} (hΔ : ∀ i, 0 < Δ i) (hsO : ∀ i, 0 ≤ sO i)
    (hsBKP : ∀ i, 0 ≤ sBKP i)
    (hdom : ∀ i, sBKP i ≤ Real.exp 1 * bkpTwoSidedMax Δ sO i) :
    (∑ i : Fin T, Δ i * (sBKP i) ^ α) ≤
      bkpCompetitiveRatio α * ∑ i : Fin T, Δ i * (sO i) ^ α := by
  have hα0 : 0 < α := by linarith
  have he_nonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hM_nonneg : ∀ i, 0 ≤ bkpTwoSidedMax Δ sO i := fun i => by
    have havg0 : 0 ≤ bkpSlotAvg Δ sO i i := by
      unfold bkpSlotAvg
      exact div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hΔ v).le (hsO v))
        (bkp_interval_den_pos hΔ le_rfl).le
    exact le_trans havg0
      (Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, i), le_rfl, le_rfl⟩)
        le_rfl)
  have hlp := bkp_discrete_two_sided_maximal_lp hα hΔ hsO
  calc (∑ i : Fin T, Δ i * (sBKP i) ^ α)
      ≤ ∑ i : Fin T, Δ i * (Real.exp 1 * bkpTwoSidedMax Δ sO i) ^ α :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hsBKP i) (hdom i) hα0.le) (hΔ i).le
    _ = (Real.exp 1) ^ α * ∑ i : Fin T, Δ i * (bkpTwoSidedMax Δ sO i) ^ α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.mul_rpow he_nonneg (hM_nonneg i)]; ring
    _ ≤ (Real.exp 1) ^ α * (2 * (α / (α - 1)) ^ α * ∑ i : Fin T, Δ i * (sO i) ^ α) :=
          mul_le_mul_of_nonneg_left hlp (Real.rpow_nonneg he_nonneg α)
    _ = bkpCompetitiveRatio α * ∑ i : Fin T, Δ i * (sO i) ^ α := by
          unfold bkpCompetitiveRatio; ring

/-! ## Section 5: Newtonian Cooling Thermal Duality (`dT / dt = P(s) - b T`, `BKP '07` Sec. 5) -/

/-- Continuous Duhamel integral solution
`T(t) = T₀ e^{-b t} + ∫_0^t e^{-b (t - u)} p(u) du` to the Newtonian cooling ODE
`dT / dt = p(t) - b * T(t)` with ambient temperature normalized to `0`. -/
noncomputable def thermalResponse (T₀ b : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  T₀ * Real.exp (-b * t) + ∫ u in (0 : ℝ)..t, Real.exp (-b * (t - u)) * p u

/-- **Newtonian Cooling ODE Verification (`dT / dt = P(t) - b * T(t)`):**
For every continuous power schedule `p : ℝ → ℝ`, initial temperature `T₀`, cooling rate `b`, and
time `t`, `thermalResponse T₀ b p` satisfies `HasDerivAt (thermalResponse T₀ b p) (p t - b * T(t)) t`
with initial condition `T(0) = T₀`. -/
theorem newtonian_cooling_duhamel_ode (T₀ b : ℝ) {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    thermalResponse T₀ b p 0 = T₀ ∧
    HasDerivAt (thermalResponse T₀ b p) (p t - b * thermalResponse T₀ b p t) t := by
  constructor
  · unfold thermalResponse
    simp
  · -- Rewrite `thermalResponse T₀ b p x = exp (-b * x) * (T₀ + ∫_0^x exp (b * u) * p u du)`.
    have hrew : thermalResponse T₀ b p =
        fun x => Real.exp (-b * x) * (T₀ + ∫ u in (0 : ℝ)..x, Real.exp (b * u) * p u) := by
      funext x
      unfold thermalResponse
      have hintegrand :
          (∫ u in (0 : ℝ)..x, Real.exp (-b * (x - u)) * p u) =
            Real.exp (-b * x) * ∫ u in (0 : ℝ)..x, Real.exp (b * u) * p u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hexp : -b * (x - u) = -b * x + b * u := by ring
        rw [hexp, Real.exp_add]
        ring
      rw [hintegrand]
      ring
    rw [hrew]
    have hcont_g : Continuous (fun u => Real.exp (b * u) * p u) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hp
    have hderiv_int :
        HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, Real.exp (b * u) * p u)
          (Real.exp (b * t) * p t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont_g.intervalIntegrable 0 t)
        (hcont_g.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
        hcont_g.continuousAt
    have hderiv_sum :
        HasDerivAt (fun x => T₀ + ∫ u in (0 : ℝ)..x, Real.exp (b * u) * p u)
          (Real.exp (b * t) * p t) t := hderiv_int.const_add T₀
    have hderiv_exp : HasDerivAt (fun x => Real.exp (-b * x)) (Real.exp (-b * t) * (-b)) t := by
      have hlin : HasDerivAt (fun x => -b * x) (-b) t := by
        simpa using (hasDerivAt_id t).const_mul (-b)
      exact hlin.exp
    have hprod := hderiv_exp.mul hderiv_sum
    convert hprod using 1
    have hcancel : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc p t - b * (Real.exp (-b * t) * (T₀ + ∫ u in (0 : ℝ)..t, Real.exp (b * u) * p u))
        = (Real.exp (-b * t) * Real.exp (b * t)) * p t -
            b * (Real.exp (-b * t) * (T₀ + ∫ u in (0 : ℝ)..t, Real.exp (b * u) * p u)) := by
            rw [hcancel, one_mul]
      _ = Real.exp (-b * t) * (-b) * (T₀ + ∫ u in (0 : ℝ)..t, Real.exp (b * u) * p u) +
            Real.exp (-b * t) * (Real.exp (b * t) * p t) := by ring

/-- **Constant-Power Newtonian Cooling Steady-State Equilibrium (`P / b`):**
Under constant power `P` and cooling rate `b > 0`,
`thermalResponse T₀ b (fun _ => P) t = T₀ e^{-bt} + (P / b)(1 - e^{-bt})`, which is always bounded
by `max T₀ (P / b)` for every `t ≥ 0`. -/
theorem newtonian_cooling_const_power {b : ℝ} (hb : 0 < b) (T₀ P t : ℝ) :
    thermalResponse T₀ b (fun _ => P) t =
      T₀ * Real.exp (-b * t) + (P / b) * (1 - Real.exp (-b * t)) ∧
    (0 ≤ t → thermalResponse T₀ b (fun _ => P) t ≤ max T₀ (P / b)) := by
  have heq : thermalResponse T₀ b (fun _ => P) t =
      T₀ * Real.exp (-b * t) + (P / b) * (1 - Real.exp (-b * t)) := by
    unfold thermalResponse
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => (P / b) * Real.exp (-b * (t - x)))
          (Real.exp (-b * (t - u)) * P) u := by
      intro u _
      have hlin : HasDerivAt (fun x => -b * (t - x)) b u := by
        have hsub : HasDerivAt (fun x => t - x) (-1) u := (hasDerivAt_id u).const_sub t
        convert hsub.const_mul (-b) using 1
        ring
      convert (hlin.exp).const_mul (P / b) using 1
      field_simp [hb.ne']
    have hcont : Continuous (fun u : ℝ => Real.exp (-b * (t - u)) * P) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  refine ⟨heq, fun ht => ?_⟩
  rw [heq]
  have hexp_pos : 0 < Real.exp (-b * t) := Real.exp_pos _
  have hexp_le : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : T₀ * Real.exp (-b * t) ≤ max T₀ (P / b) * Real.exp (-b * t) :=
    mul_le_mul_of_nonneg_right (le_max_left ..) hexp_pos.le
  have h2 : (P / b) * (1 - Real.exp (-b * t)) ≤ max T₀ (P / b) * (1 - Real.exp (-b * t)) :=
    mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)
  linarith

/-! ### Discrete Thermal-Energy Convex Duality & Pareto Separation -/

/-- Discrete Newtonian cooling temperature at the end of slot `k : Fin T` with decay factor
`γ ∈ (0, 1)` (`γ = exp(-b Δ)`), initial temperature `T₀`, and unit-slot speeds `s : Fin T → ℝ`:
`T_k = T₀ * γ ^ (k + 1) + ∑_{u ≤ k} γ ^ (k - u) * (s u) ^ α`. -/
noncomputable def slotTemp {T : ℕ} (T₀ γ α : ℝ) (s : Fin T → ℝ) (k : Fin T) : ℝ :=
  T₀ * γ ^ (k.val + 1) +
    ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ k.val),
      γ ^ (k.val - u.val) * (s u) ^ α

/-- Exact one-step discrete Newtonian cooling recurrence:
`slotTemp (k + 1) = γ * slotTemp k + (s (k + 1)) ^ α`. -/
theorem slotTemp_succ {T : ℕ} (T₀ γ α : ℝ) (s : Fin T → ℝ) (k : Fin T) (hk : k.val + 1 < T) :
    slotTemp T₀ γ α s ⟨k.val + 1, hk⟩ =
      γ * slotTemp T₀ γ α s k + (s ⟨k.val + 1, hk⟩) ^ α := by
  unfold slotTemp
  let k1 : Fin T := ⟨k.val + 1, hk⟩
  have hdisj : Disjoint
      (Finset.univ.filter (fun u : Fin T => u.val ≤ k.val)) ({k1} : Finset (Fin T)) := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, k1, not_le]
    exact Nat.lt_succ_self k.val
  have hunion :
      Finset.univ.filter (fun u : Fin T => u.val ≤ k.val) ∪ {k1} =
        Finset.univ.filter (fun u : Fin T => u.val ≤ k.val + 1) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, k1]
    constructor
    · rintro (h | rfl); omega; exact le_rfl
    · intro hle
      by_cases heq : u.val = k.val + 1
      · exact Or.inr (Fin.ext heq)
      · exact Or.inl (by omega)
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hk1_sub : k.val + 1 - k1.val = 0 := by simp [k1]
  rw [hk1_sub, pow_zero, one_mul]
  have hscale :
      (∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ k.val),
          γ ^ (k.val + 1 - u.val) * (s u) ^ α) =
        γ * ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ k.val),
          γ ^ (k.val - u.val) * (s u) ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huk : u.val ≤ k.val := (Finset.mem_filter.mp hu).2
    have hexp : k.val + 1 - u.val = (k.val - u.val) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  rw [hscale, pow_succ']
  ring

/-- Peak temperature `max_k slotTemp T₀ γ α s k` across a nonempty `T`-slot horizon. -/
noncomputable def peakTemp {T : ℕ} (hT : 0 < T) (T₀ γ α : ℝ) (s : Fin T → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (slotTemp T₀ γ α s)

/-- Backward-cooled effective slot weight `w_eff(u) = ∑_{k ≥ u} η_k * γ ^ (k - u)` induced by
peak-temperature dual simplex multipliers `η : Fin T → ℝ`. -/
def cooledWeight {T : ℕ} (γ : ℝ) (η : Fin T → ℝ) (u : Fin T) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin T => u.val ≤ k.val), η k * γ ^ (k.val - u.val)

/-- Weighted sum of slot temperatures equals initial cooled term plus `w_eff`-weighted power sum. -/
theorem thermal_weighted_sum_identity {T : ℕ} (T₀ γ α : ℝ) (s η : Fin T → ℝ) :
    (∑ k : Fin T, η k * slotTemp T₀ γ α s k) =
      T₀ * (∑ k : Fin T, η k * γ ^ (k.val + 1)) +
        ∑ u : Fin T, cooledWeight γ η u * (s u) ^ α := by
  unfold slotTemp cooledWeight
  conv_lhs =>
    arg 2; ext k
    rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have hswap :
        (∑ k : Fin T, ∑ u ∈ Finset.univ.filter (fun u : Fin T => u.val ≤ k.val),
            η k * (γ ^ (k.val - u.val) * (s u) ^ α)) =
          ∑ u : Fin T, ∑ k ∈ Finset.univ.filter (fun k : Fin T => u.val ≤ k.val),
            η k * γ ^ (k.val - u.val) * (s u) ^ α := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases hle : u.val ≤ k.val
      · simp only [hle, ↓reduceIte]; ring
      · simp only [hle, ↓reduceIte]
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]

/-- A thermal minimax dual certificate `(η, μ, λ)` for unit-slot jobs with availability predicate
`active j u` and required work `w j`: simplex weights `η_k ≥ 0` (`∑ η_k = 1`), job prices
`μ_j ≥ 0`, and slot marginal prices `λ_u ≥ 0` with `μ_j ≤ λ_u` whenever `active j u` and
`cooledWeight γ η u = 0 → λ_u = 0`. -/
structure ThermalDualCert {T n : ℕ} (γ : ℝ) (active : Fin n → Fin T → Prop) where
  -- Simplex multipliers on per-slot temperature constraints.
  η : Fin T → ℝ
  -- Nonnegativity of simplex multipliers.
  η_nonneg : ∀ k, 0 ≤ η k
  -- Normalization `∑ η_k = 1`.
  η_sum : ∑ k : Fin T, η k = 1
  -- Job prices `μ_j ≥ 0`.
  μ : Fin n → ℝ
  -- Nonnegativity of job prices.
  μ_nonneg : ∀ j, 0 ≤ μ j
  -- Slot marginal prices `λ_u ≥ 0`.
  lam : Fin T → ℝ
  -- Nonnegativity of slot prices.
  lam_nonneg : ∀ u, 0 ≤ lam u
  -- Dual feasibility on active job-slot pairs.
  dual_feas : ∀ j u, active j u → μ j ≤ lam u
  -- Zero cooled weight forces zero slot marginal price (finite conjugate domain).
  lam_zero_of_weight_zero : ∀ u, cooledWeight γ η u = 0 → lam u = 0

/-- Thermal minimax Lagrangian dual objective:
`D_th(η, μ, λ) = T₀ ∑ η_k γ^{k+1} + ∑ μ_j w_j - ∑ w_eff(u) P^*(λ_u / w_eff(u))`. -/
noncomputable def thermalDualObj {T n : ℕ} {γ : ℝ} {active : Fin n → Fin T → Prop}
    (T₀ α : ℝ) (w : Fin n → ℝ) (cert : ThermalDualCert γ active) : ℝ :=
  T₀ * (∑ k : Fin T, cert.η k * γ ^ (k.val + 1)) +
    (∑ j : Fin n, cert.μ j * w j) -
    ∑ u : Fin T,
      if 0 < cooledWeight γ cert.η u then
        cooledWeight γ cert.η u * bkpPowerConj α (cert.lam u / cooledWeight γ cert.η u)
      else 0

/-- **Thermal Minimax Weak Duality (`BKP '07` Sec. 5):**
For every `α > 1`, cooling factor `γ ≥ 0`, nonempty horizon `T > 0`, feasible unit-slot schedule
`alloc j u ≥ 0` (with induced speeds `s u = ∑_j alloc j u`), and valid thermal dual certificate
`cert`, `thermalDualObj T₀ α w cert ≤ peakTemp hT T₀ γ α s`. -/
theorem thermal_minimax_weak_duality {T n : ℕ} (hT : 0 < T) {T₀ γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 1 < α)
    {active : Fin n → Fin T → Prop} {w : Fin n → ℝ}
    (alloc : Fin n → Fin T → ℝ)
    (halloc_nn : ∀ j u, 0 ≤ alloc j u)
    (halloc_supp : ∀ j u, ¬ active j u → alloc j u = 0)
    (halloc_comp : ∀ j, ∑ u : Fin T, alloc j u = w j)
    (cert : ThermalDualCert γ active) :
    thermalDualObj T₀ α w cert ≤ peakTemp hT T₀ γ α (fun u => ∑ j : Fin n, alloc j u) := by
  let s : Fin T → ℝ := fun u => ∑ j : Fin n, alloc j u
  have hs_nn : ∀ u, 0 ≤ s u := fun u => Finset.sum_nonneg fun j _ => halloc_nn j u
  have hcw_nn : ∀ u, 0 ≤ cooledWeight γ cert.η u := fun u =>
    Finset.sum_nonneg fun k _ => mul_nonneg (cert.η_nonneg k) (pow_nonneg hγ _)
  -- Step 1: `∑ μ_j w_j ≤ ∑ λ_u s_u`.
  have hprice : (∑ j : Fin n, cert.μ j * w j) ≤ ∑ u : Fin T, cert.lam u * s u := by
    calc (∑ j : Fin n, cert.μ j * w j)
        = ∑ j : Fin n, ∑ u : Fin T, cert.μ j * alloc j u := by
            refine Finset.sum_congr rfl fun j _ => by rw [← halloc_comp j, Finset.mul_sum]
      _ ≤ ∑ j : Fin n, ∑ u : Fin T, cert.lam u * alloc j u := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => ?_
            by_cases ha : active j u
            · exact mul_le_mul_of_nonneg_right (cert.dual_feas j u ha) (halloc_nn j u)
            · rw [halloc_supp j u ha, mul_zero, mul_zero]
      _ = ∑ u : Fin T, ∑ j : Fin n, cert.lam u * alloc j u := Finset.sum_comm
      _ = ∑ u : Fin T, cert.lam u * s u := by
            refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
  -- Step 2: Slotwise Fenchel–Young: `λ_u s_u ≤ w_eff(u) s_u^α + w_eff(u) P^*(λ_u / w_eff(u))`.
  have hfy_slot : ∀ u : Fin T,
      cert.lam u * s u ≤ cooledWeight γ cert.η u * (s u) ^ α +
        if 0 < cooledWeight γ cert.η u then
          cooledWeight γ cert.η u * bkpPowerConj α (cert.lam u / cooledWeight γ cert.η u)
        else 0 := by
    intro u
    by_cases hpos : 0 < cooledWeight γ cert.η u
    · simp only [hpos, ↓reduceIte]
      have hfy := bkp_fenchel_young hα (hs_nn u) (div_nonneg (cert.lam_nonneg u) hpos.le)
      unfold bkpPower at hfy
      have hmul := mul_le_mul_of_nonneg_left hfy hpos.le
      have hcancel : cooledWeight γ cert.η u * (cert.lam u / cooledWeight γ cert.η u * s u) =
          cert.lam u * s u := by field_simp [hpos.ne']
      linarith
    · have hzero : cooledWeight γ cert.η u = 0 := le_antisymm (not_lt.mp hpos) (hcw_nn u)
      have hlam0 : cert.lam u = 0 := cert.lam_zero_of_weight_zero u hzero
      simp [hzero, hlam0]
  have hfy_sum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hfy_slot u
  rw [Finset.sum_add_distrib] at hfy_sum
  -- Step 3: Simplex average `∑ η_k T_k ≤ peakTemp`.
  have hpeak : (∑ k : Fin T, cert.η k * slotTemp T₀ γ α s k) ≤ peakTemp hT T₀ γ α s := by
    calc (∑ k : Fin T, cert.η k * slotTemp T₀ γ α s k)
        ≤ ∑ k : Fin T, cert.η k * peakTemp hT T₀ γ α s :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                (Finset.le_sup'_of_le (slotTemp T₀ γ α s) (Finset.mem_univ k) le_rfl)
                (cert.η_nonneg k)
      _ = (∑ k : Fin T, cert.η k) * peakTemp hT T₀ γ α s := by rw [← Finset.sum_mul]
      _ = peakTemp hT T₀ γ α s := by rw [cert.η_sum, one_mul]
  have hid := thermal_weighted_sum_identity T₀ γ α s cert.η
  unfold thermalDualObj
  linarith

/-- **Thermal Minimax Zero Duality Gap (KKT Optimality):**
If a feasible unit-slot schedule `alloc` and thermal dual certificate `cert` satisfy the three
complementary-slackness conditions (`η_k > 0 → T_k = peakTemp`, `alloc j u > 0 → μ_j = λ_u`, and
`λ_u = cooledWeight γ η u * α * (s u) ^ (α - 1)`), then `thermalDualObj = peakTemp` exactly. -/
theorem thermal_kkt_zero_duality_gap {T n : ℕ} (hT : 0 < T) {T₀ γ α : ℝ}
    (hγ : 0 ≤ γ) (hα : 1 < α)
    {active : Fin n → Fin T → Prop} {w : Fin n → ℝ}
    (alloc : Fin n → Fin T → ℝ)
    (halloc_nn : ∀ j u, 0 ≤ alloc j u)
    (halloc_comp : ∀ j, ∑ u : Fin T, alloc j u = w j)
    (cert : ThermalDualCert γ active)
    (hcs_peak : ∀ k : Fin T, 0 < cert.η k →
      slotTemp T₀ γ α (fun u => ∑ j : Fin n, alloc j u) k =
        peakTemp hT T₀ γ α (fun u => ∑ j : Fin n, alloc j u))
    (hcs_job : ∀ j u, 0 < alloc j u → cert.μ j = cert.lam u)
    (hcs_slot : ∀ u : Fin T,
      cert.lam u = cooledWeight γ cert.η u * α * (∑ j : Fin n, alloc j u) ^ (α - 1)) :
    thermalDualObj T₀ α w cert = peakTemp hT T₀ γ α (fun u => ∑ j : Fin n, alloc j u) := by
  let s : Fin T → ℝ := fun u => ∑ j : Fin n, alloc j u
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hs_nn : ∀ u, 0 ≤ s u := fun u => Finset.sum_nonneg fun j _ => halloc_nn j u
  have hcw_nn : ∀ u, 0 ≤ cooledWeight γ cert.η u := fun u =>
    Finset.sum_nonneg fun k _ => mul_nonneg (cert.η_nonneg k) (pow_nonneg hγ _)
  have hprice_eq : (∑ j : Fin n, cert.μ j * w j) = ∑ u : Fin T, cert.lam u * s u := by
    calc (∑ j : Fin n, cert.μ j * w j)
        = ∑ j : Fin n, ∑ u : Fin T, cert.μ j * alloc j u := by
            refine Finset.sum_congr rfl fun j _ => by rw [← halloc_comp j, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ u : Fin T, cert.lam u * alloc j u := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
            by_cases hz : alloc j u = 0
            · rw [hz, mul_zero, mul_zero]
            · rw [hcs_job j u (lt_of_le_of_ne (halloc_nn j u) (Ne.symm hz))]
      _ = ∑ u : Fin T, ∑ j : Fin n, cert.lam u * alloc j u := Finset.sum_comm
      _ = ∑ u : Fin T, cert.lam u * s u := by
            refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
  have hslot_eq : ∀ u : Fin T,
      cert.lam u * s u -
        (if 0 < cooledWeight γ cert.η u then
          cooledWeight γ cert.η u * bkpPowerConj α (cert.lam u / cooledWeight γ cert.η u)
        else 0) = cooledWeight γ cert.η u * (s u) ^ α := by
    intro u
    by_cases hpos : 0 < cooledWeight γ cert.η u
    · simp only [hpos, ↓reduceIte]
      have hdiv : cert.lam u / cooledWeight γ cert.η u = α * (s u) ^ (α - 1) := by
        rw [hcs_slot u]
        field_simp [hpos.ne']
        rfl
      rw [hdiv, bkpPowerConj_grad hα (hs_nn u), hcs_slot u]
      unfold bkpPower
      have hmul : (s u) ^ (α - 1) * s u = (s u) ^ α := by
        by_cases hsz : s u = 0
        · rw [hsz, Real.zero_rpow hα1.ne', zero_mul, Real.zero_rpow hα0.ne']
        · have hsp : 0 < s u := lt_of_le_of_ne (hs_nn u) (Ne.symm hsz)
          calc (s u) ^ (α - 1) * s u = (s u) ^ (α - 1) * (s u) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (s u) ^ ((α - 1) + 1) := (Real.rpow_add hsp (α - 1) 1).symm
            _ = (s u) ^ α := by ring_nf
      calc cooledWeight γ cert.η u * α * (s u) ^ (α - 1) * s u -
            cooledWeight γ cert.η u * ((α - 1) * (s u) ^ α)
          = cooledWeight γ cert.η u * α * ((s u) ^ (α - 1) * s u) -
              cooledWeight γ cert.η u * ((α - 1) * (s u) ^ α) := by ring
        _ = cooledWeight γ cert.η u * α * (s u) ^ α -
              cooledWeight γ cert.η u * ((α - 1) * (s u) ^ α) := by rw [hmul]
        _ = cooledWeight γ cert.η u * (s u) ^ α := by ring
    · have hzero : cooledWeight γ cert.η u = 0 := le_antisymm (not_lt.mp hpos) (hcw_nn u)
      have hlam0 : cert.lam u = 0 := cert.lam_zero_of_weight_zero u hzero
      simp [hzero, hlam0]
  have hpeak_eq : (∑ k : Fin T, cert.η k * slotTemp T₀ γ α s k) = peakTemp hT T₀ γ α s := by
    calc (∑ k : Fin T, cert.η k * slotTemp T₀ γ α s k)
        = ∑ k : Fin T, cert.η k * peakTemp hT T₀ γ α s := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hz : cert.η k = 0
            · rw [hz, zero_mul, zero_mul]
            · rw [hcs_peak k (lt_of_le_of_ne (cert.η_nonneg k) (Ne.symm hz))]
      _ = (∑ k : Fin T, cert.η k) * peakTemp hT T₀ γ α s := by rw [← Finset.sum_mul]
      _ = peakTemp hT T₀ γ α s := by rw [cert.η_sum, one_mul]
  have hid := thermal_weighted_sum_identity T₀ γ α s cert.η
  unfold thermalDualObj
  rw [hprice_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hsum_eq :
      (∑ u : Fin T,
        (cert.lam u * s u -
          if 0 < cooledWeight γ cert.η u then
            cooledWeight γ cert.η u * bkpPowerConj α (cert.lam u / cooledWeight γ cert.η u)
          else 0)) = ∑ u : Fin T, cooledWeight γ cert.η u * (s u) ^ α :=
    Finset.sum_congr rfl fun u _ => hslot_eq u
  rw [hsum_eq, ← hid, hpeak_eq]

/-- **Energy vs. Temperature Pareto Separation Witness (`γ = 3/4, W = 7, α = 2`):**
On a 2-slot horizon with cooling factor `γ = 3 / 4`, initial temperature `T₀ = 0`, `α = 2`, and a
single job of total work `W = 7` active across both slots:
- Constant-speed YDS `s_YDS = (7 / 2, 7 / 2)` achieves strictly lower energy (`49 / 2 < 25`)
  but strictly higher peak temperature (`343 / 16 > 21`).
- Front-loaded thermal-KKT schedule `s_th = (4, 3)` achieves exact zero thermal duality gap
  (`peakTemp = thermalDualObj = 21 < 343 / 16`) via dual certificate `η = (0, 1), μ = 6, λ = (6, 6)`
  while consuming strictly more energy (`25 > 49 / 2`). -/
theorem energy_vs_temperature_pareto_separation :
    let active : Fin 1 → Fin 2 → Prop := fun _ _ => True
    let w : Fin 1 → ℝ := fun _ => 7
    let allocYDS : Fin 1 → Fin 2 → ℝ := fun _ _ => 7 / 2
    let allocTh : Fin 1 → Fin 2 → ℝ := fun _ u => if u.val = 0 then 4 else 3
    let sYDS : Fin 2 → ℝ := fun u => ∑ j : Fin 1, allocYDS j u
    let sTh : Fin 2 → ℝ := fun u => ∑ j : Fin 1, allocTh j u
    (∑ u : Fin 2, (sYDS u) ^ (2 : ℝ)) = 49 / 2 ∧
    (∑ u : Fin 2, (sTh u) ^ (2 : ℝ)) = 25 ∧
    (∑ u : Fin 2, (sYDS u) ^ (2 : ℝ)) < (∑ u : Fin 2, (sTh u) ^ (2 : ℝ)) ∧
    peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sYDS = 343 / 16 ∧
    peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh = 21 ∧
    peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh <
      peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sYDS ∧
    ∃ cert : ThermalDualCert (3 / 4 : ℝ) active,
      thermalDualObj 0 2 w cert = peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh := by
  intro active w allocYDS allocTh sYDS sTh
  have hrpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => by norm_cast
  have hsYDS_val : ∀ u : Fin 2, sYDS u = 7 / 2 := fun u => by simp [sYDS, allocYDS]
  have hsTh0 : sTh 0 = 4 := by simp [sTh, allocTh]
  have hsTh1 : sTh 1 = 3 := by simp [sTh, allocTh]
  have hEYDS : (∑ u : Fin 2, (sYDS u) ^ (2 : ℝ)) = 49 / 2 := by
    rw [Fin.sum_univ_two]; simp_rw [hsYDS_val, hrpow2]; norm_num
  have hETh : (∑ u : Fin 2, (sTh u) ^ (2 : ℝ)) = 25 := by
    rw [Fin.sum_univ_two, hsTh0, hsTh1, hrpow2, hrpow2]; norm_num
  have hTYDS0 : slotTemp 0 (3 / 4) 2 sYDS 0 = 49 / 4 := by
    unfold slotTemp
    have hflt : Finset.univ.filter (fun u : Fin 2 => u.val ≤ (0 : Fin 2).val) = {0} := by
      ext u; fin_cases u <;> simp
    rw [hflt, Finset.sum_singleton, hsYDS_val 0, hrpow2]; norm_num
  have hTYDS1 : slotTemp 0 (3 / 4) 2 sYDS 1 = 343 / 16 := by
    unfold slotTemp
    have hflt : Finset.univ.filter (fun u : Fin 2 => u.val ≤ (1 : Fin 2).val) = Finset.univ := by
      ext u; fin_cases u <;> simp
    rw [hflt, Fin.sum_univ_two]; simp_rw [hsYDS_val, hrpow2]; norm_num
  have hTTh0 : slotTemp 0 (3 / 4) 2 sTh 0 = 16 := by
    unfold slotTemp
    have hflt : Finset.univ.filter (fun u : Fin 2 => u.val ≤ (0 : Fin 2).val) = {0} := by
      ext u; fin_cases u <;> simp
    rw [hflt, Finset.sum_singleton, hsTh0, hrpow2]; norm_num
  have hTTh1 : slotTemp 0 (3 / 4) 2 sTh 1 = 21 := by
    unfold slotTemp
    have hflt : Finset.univ.filter (fun u : Fin 2 => u.val ≤ (1 : Fin 2).val) = Finset.univ := by
      ext u; fin_cases u <;> simp
    rw [hflt, Fin.sum_univ_two, hsTh0, hsTh1, hrpow2, hrpow2]; norm_num
  have hpeakYDS : peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sYDS = 343 / 16 := by
    unfold peakTemp
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ => ?_
      fin_cases k <;> dsimp only
      · change slotTemp 0 (3 / 4) 2 sYDS 0 ≤ 343 / 16; rw [hTYDS0]; norm_num
      · change slotTemp 0 (3 / 4) 2 sYDS 1 ≤ 343 / 16; rw [hTYDS1]
    · rw [← hTYDS1]
      exact Finset.le_sup'_of_le (slotTemp 0 (3 / 4) 2 sYDS) (Finset.mem_univ 1) le_rfl
  have hpeakTh : peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh = 21 := by
    unfold peakTemp
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ => ?_
      fin_cases k <;> dsimp only
      · change slotTemp 0 (3 / 4) 2 sTh 0 ≤ 21; rw [hTTh0]; norm_num
      · change slotTemp 0 (3 / 4) 2 sTh 1 ≤ 21; rw [hTTh1]
    · rw [← hTTh1]
      exact Finset.le_sup'_of_le (slotTemp 0 (3 / 4) 2 sTh) (Finset.mem_univ 1) le_rfl
  -- Construct exact KKT thermal dual certificate `η = (0, 1)`, `μ = 6`, `λ = (6, 6)`.
  let η : Fin 2 → ℝ := fun k => if k.val = 0 then 0 else 1
  have hcw0 : cooledWeight (3 / 4) η 0 = 3 / 4 := by
    unfold cooledWeight
    have hflt : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 2).val ≤ k.val) = Finset.univ := by
      ext k; fin_cases k <;> simp
    rw [hflt, Fin.sum_univ_two]
    simp [η]
  have hcw1 : cooledWeight (3 / 4) η 1 = 1 := by
    unfold cooledWeight
    have hflt : Finset.univ.filter (fun k : Fin 2 => (1 : Fin 2).val ≤ k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hflt, Finset.sum_singleton]
    simp [η]
  let cert : ThermalDualCert (3 / 4 : ℝ) active := {
    η := η
    η_nonneg := fun k => by fin_cases k <;> simp [η]
    η_sum := by rw [Fin.sum_univ_two]; simp [η]
    μ := fun _ => 6
    μ_nonneg := fun _ => by norm_num
    lam := fun _ => 6
    lam_nonneg := fun _ => by norm_num
    dual_feas := fun _ _ _ => le_rfl
    lam_zero_of_weight_zero := fun u hu => by
      fin_cases u
      · change cooledWeight (3 / 4) η 0 = 0 at hu; rw [hcw0] at hu; norm_num at hu
      · change cooledWeight (3 / 4) η 1 = 0 at hu; rw [hcw1] at hu; norm_num at hu
  }
  have hzero_gap : thermalDualObj 0 2 w cert =
      peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh := by
    refine thermal_kkt_zero_duality_gap (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (1 : ℝ) < 2) allocTh ?_ ?_ cert ?_ ?_ ?_
    · intro j u; fin_cases u <;> simp [allocTh]
    · intro j; rw [Fin.sum_univ_two]; simp [allocTh, w]; norm_num
    · intro k hk
      fin_cases k
      · simp [cert, η] at hk
      · change slotTemp 0 (3 / 4) 2 sTh 1 = peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 sTh
        rw [hTTh1, hpeakTh]
    · intro _ _ _; rfl
    · intro u
      have hr1 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hr1, Real.rpow_one]
      fin_cases u
      · change (6 : ℝ) = cooledWeight (3 / 4) η 0 * 2 * sTh 0
        rw [hcw0, hsTh0]; norm_num
      · change (6 : ℝ) = cooledWeight (3 / 4) η 1 * 2 * sTh 1
        rw [hcw1, hsTh1]; norm_num
  refine ⟨hEYDS, hETh, ?_, hpeakYDS, hpeakTh, ?_, ⟨cert, hzero_gap⟩⟩
  · rw [hEYDS, hETh]; norm_num
  · rw [hpeakTh, hpeakYDS]; norm_num

/-! ## Section 6: Master Bundled Summary Theorem -/

/-- **Master `BKP '07` Optimal Available, `BKP` Competitive Ratio & Thermal Duality Theorem:**
Bundles all six core pillars of this module:
1. Universal `α ^ α` competitive upper bound for `OA` across all online traces (`α > 1`).
2. Asymptotic `α ^ α` tightness of `OA` for every `α > 1`, plus concrete rational witnesses
   `3.8984 → 4 = 2^2` (`α = 2`) and `25.5715 → 27 = 3^3` (`α = 3`).
3. Continuous `BKP` feasibility kernel `∫_r^{d - (d - r)/e} 1/(d - t) dt = 1` and exact sharpness
   yielding the unscaled `c = 9/10 < 1` deadline-miss counterexample.
4. `BKP '07` online competitive ratio `2 (α / (α - 1)) ^ α e ^ α` beating `OA` by `> 75,000×`
   at `α = 10`.
5. Continuous Newtonian cooling ODE `dT / dt = P(t) - b T(t)` with equilibrium `P / b`.
6. Discrete thermal minimax duality and concrete 2-slot Energy-vs-Temperature Pareto separation
   (`E_YDS = 49/2 < 25 = E_th` vs `T_th = Dual = 21 < 343/16 = T_YDS`). -/
theorem bkp_oa_thermal_core_master :
    (∀ {m n N : ℕ} {α : ℝ}, 1 < α → ∀ tr : OAOnlineTrace m n N α,
      (∑ t : Fin N, tr.energyOA t) ≤ oaCompetitiveRatio α * ∑ t : Fin N, tr.energyOPT t) ∧
    (∀ {α ε : ℝ}, 1 < α → 0 < ε → ∃ (x : ℝ) (n : ℕ), 1 < x ∧ 0 < n ∧
      (oaCompetitiveRatio α - ε) * oaStaircaseOptEnergy α x n <
        oaStaircaseOAEnergy α x n) ∧
    ((38984 / 10000 : ℝ) * oaStaircaseOptEnergy 2 (201 / 200) 20000 <
        oaStaircaseOAEnergy 2 (201 / 200) 20000 ∧
      (255715 / 10000 : ℝ) * oaStaircaseOptEnergy 3 (201 / 200) 20000 <
        oaStaircaseOAEnergy 3 (201 / 200) 20000) ∧
    (75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10) ∧
    ((∫ t in (0 : ℝ)..(1 - 1 / Real.exp 1), ((9 / 10 : ℝ) * (t / (1 - t)))) +
      (∫ _t in (1 - 1 / Real.exp 1)..(1 : ℝ), ((9 / 10 : ℝ) * (Real.exp 1 - 1))) = 9 / 10 ∧
      (9 / 10 : ℝ) < 1) ∧
    (∀ (T₀ b : ℝ) (p : ℝ → ℝ), Continuous p → ∀ t : ℝ,
      HasDerivAt (thermalResponse T₀ b p) (p t - b * thermalResponse T₀ b p t) t) ∧
    (peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 (fun u => if u.val = 0 then 4 else 3) = 21 ∧
      peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 (fun _ => 7 / 2) = 343 / 16) := by
  refine ⟨fun hα tr => oa_online_competitive_upper_bound hα tr,
    fun hα hε => oa_competitive_ratio_tight_all_alpha hα hε,
    ⟨oa_lower_bound_alpha2_38984.1, oa_lower_bound_alpha3_255715.1⟩,
    bkp_beats_oa_at_ten.1,
    ⟨bkp_unscaled_nine_tenths_deadline_miss.1, bkp_unscaled_nine_tenths_deadline_miss.2.1⟩,
    fun T₀ b _ hp t => (newtonian_cooling_duhamel_ode T₀ b hp t).2, ?_⟩
  have hsep := energy_vs_temperature_pareto_separation
  refine ⟨?_, ?_⟩
  · simpa using hsep.2.2.2.2.1
  · simpa using hsep.2.2.2.1

end PNP.BKPOptimalAvailableAndThermalDualityCore
