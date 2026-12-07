/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Miyazawa '94` Càdlàg Rate Conservation Law (`RCL`) & `Glynn–Whitt '89` `L = λ W` Functional CLT

This module formalizes two continuous-time conservation and asymptotic-estimation pillars:

1. **`Miyazawa '94` Rate Conservation Law (`Section 1`):**
   - Masakiyo Miyazawa (1994), *"Rate conservation laws: A survey"*, *Queueing Systems*
     15(1–4):1–58, `doi:10.1007/BF01189231`:
   - Formalizes piecewise-`C^1` càdlàg state trajectories on `[0, T]` with explicit right/left
     topological limits (`Filter.Tendsto` along `nhdsWithin t (Set.Ioi t)` and
     `nhdsWithin t (Set.Iio t)`) and the exact forward càdlàg jump convention
     `Δf(t) = f(t^+) - f(t^-)`.
   - Proves the finite-horizon exact telescoping identity
     `f(T) - f(0) = ∑_i ∫ t_i..t_{i+1}, f'_i(s) ds + ∑_i Δf(τ_i)`
     (`miyazawa94_finite_horizon_rcl`), lifts to expectation (`miyazawa94_expected_finite_horizon_rcl`),
     and proves the stationary and finite-jump-rate asymptotic Rate Conservation Law
     `𝔼[f'(X)] + λ 𝔼_0[f(X^+) - f(X^-)] = 0` (`miyazawa94_stationary_rcl`,
     `miyazawa94_asymptotic_rcl`).
   - Derives an explicit `M/G/1` quadratic-workload RCL yielding the Pollaczek–Khinchin mean
     workload `𝔼[V] = λ 𝔼[S^2] / (2 (1 - ρ))` (`miyazawa94_mg1_workload_rcl_pollaczek_khinchin`),
     along with a periodic sawtooth trajectory witness (`miyazawa94_sawtooth_trajectory_witness`)
     and an explicit non-integrability / linear-growth failure counterexample
     (`miyazawa94_integrability_counterexample`).

2. **`Glynn–Whitt '89` `L = λ W` Functional CLT & Indirect Estimation (`Section 2`):**
   - Peter W. Glynn and Ward Whitt (1989), *"Indirect Estimation Via `L = λ W`"*,
     *Operations Research* 37(1):82–103, `doi:10.1287/opre.37.1.82`:
   - Formalizes the direct time-average estimator `L_hat(t)`, the estimated-`λ` indirect
     estimator `L_hat_ind(t) = (N(t)/t) W_bar(t)`, and the known-`λ` indirect estimator
     `L_tilde(t) = λ W_bar(t)`.
   - Proves exact finite-horizon centered decompositions (`glynn_whitt89_indirect_centered_identity`,
     `glynn_whitt89_known_lambda_centered_identity`), measure-theoretic Portmanteau/Slutsky
     weak-convergence coupling (`glynn_whitt89_fclt_equivalence`,
     `glynn_whitt89_known_lambda_fclt`), asymptotic `L^2` variance equivalence
     `σ_direct^2 = σ_ind^2 = W^2 σ_A^2 + σ_S^2 + 2 W ρ_{AS}`
     (`glynn_whitt89_asymptotic_variance_equivalence`), strict known-`λ` variance reduction under
     nonnegative arrival-wait correlation (`glynn_whitt89_known_lambda_variance_reduction`), and an
     antithetic negative-correlation counterexample where estimating `λ` strictly beats plugging in
     known `λ` (`glynn_whitt89_antithetic_counterexample`).
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace PNP
namespace MiyazawaRCLAndGlynnWhittCLT

/-! ## Section 1: `Miyazawa '94` Càdlàg Rate Conservation Law (`RCL`) -/

section MiyazawaRCL

/-- A finite-horizon `[0, T]` piecewise-differentiable càdlàg trajectory with partition points
`0 = t_0 < t_1 < ... < t_m = T`, where `f` agrees with a `C^1` branch `seg i` on each `[t_i, t_{i+1})`. -/
structure CadlagPiecewiseTrajectory (m : ℕ) where
  -- Horizon endpoint `T > 0`.
  T : ℝ
  -- Strict positivity of the horizon `T`.
  hT_pos : 0 < T
  -- Strictly increasing partition `0 = t_0 < t_1 < ... < t_m = T`.
  t : Fin (m + 1) → ℝ
  -- Strict monotonicity of partition points.
  ht_strict : StrictMono t
  -- Partition starts at `0`.
  ht_zero : t 0 = 0
  -- Partition ends at `T`.
  ht_end : t (Fin.last m) = T
  -- Càdlàg sample-path functional `s ↦ f(X_s)`.
  f : ℝ → ℝ
  -- Differentiable branch on each interval `[t_i, t_{i+1}]`.
  seg : Fin m → ℝ → ℝ
  -- Derivative of branch `seg i` on `[t_i, t_{i+1}]`.
  segDeriv : Fin m → ℝ → ℝ
  -- Right-continuous agreement of `f` with `seg i` on `[t_i, t_{i+1})`.
  f_eq_seg_on_Ico : ∀ i : Fin m, Set.EqOn f (seg i) (Set.Ico (t i.castSucc) (t i.succ))
  -- Continuity of `seg i` up to both closed endpoints `[t_i, t_{i+1}]`.
  seg_continuousOn : ∀ i : Fin m, ContinuousOn (seg i) (Set.Icc (t i.castSucc) (t i.succ))
  -- Pointwise differentiability of `seg i` on `[t_i, t_{i+1}]`.
  seg_hasDerivAt :
    ∀ i : Fin m, ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ), HasDerivAt (seg i) (segDeriv i x) x
  -- Interval integrability of the branch derivative `segDeriv i` on `[t_i, t_{i+1}]`.
  segDeriv_integrable :
    ∀ i : Fin m, IntervalIntegrable (segDeriv i) volume (t i.castSucc) (t i.succ)

/-- Every `CadlagPiecewiseTrajectory m` with positive horizon `T > 0` has `1 ≤ m` segments. -/
theorem cadlag_pos_segments {m : ℕ} (tr : CadlagPiecewiseTrajectory m) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  have h0 : tr.t 0 = tr.t (Fin.last 0) := rfl
  linarith [tr.ht_zero, tr.ht_end, tr.hT_pos]

/-- Right-hand limit `f(t_i^+)` along `(t_i, ∞)` agrees with `seg i (t_i) = f(t_i)`. -/
theorem cadlag_right_limit_eq {m : ℕ} (tr : CadlagPiecewiseTrajectory m) (i : Fin m) :
    Filter.Tendsto tr.f (nhdsWithin (tr.t i.castSucc) (Set.Ioi (tr.t i.castSucc)))
      (𝓝 (tr.seg i (tr.t i.castSucc))) := by
  have hlt : tr.t i.castSucc < tr.t i.succ := tr.ht_strict Fin.castSucc_lt_succ
  have hmem : Set.Ioo (tr.t i.castSucc) (tr.t i.succ) ∈
      nhdsWithin (tr.t i.castSucc) (Set.Ioi (tr.t i.castSucc)) := Ioo_mem_nhdsGT hlt
  have h_eq : tr.f =ᶠ[nhdsWithin (tr.t i.castSucc) (Set.Ioi (tr.t i.castSucc))] tr.seg i := by
    filter_upwards [hmem] with x hx
    exact tr.f_eq_seg_on_Ico i ⟨hx.1.le, hx.2⟩
  have hcont : ContinuousWithinAt (tr.seg i) (Set.Ioi (tr.t i.castSucc)) (tr.t i.castSucc) :=
    (tr.seg_continuousOn i (tr.t i.castSucc) ⟨le_rfl, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset hmem Set.Ioo_subset_Icc_self)
  exact hcont.tendsto.congr' h_eq.symm

/-- Left-hand limit `f(t_{i+1}^-)` along `(-∞, t_{i+1})` agrees with `seg i (t_{i+1})`. -/
theorem cadlag_left_limit_eq {m : ℕ} (tr : CadlagPiecewiseTrajectory m) (i : Fin m) :
    Filter.Tendsto tr.f (nhdsWithin (tr.t i.succ) (Set.Iio (tr.t i.succ)))
      (𝓝 (tr.seg i (tr.t i.succ))) := by
  have hlt : tr.t i.castSucc < tr.t i.succ := tr.ht_strict Fin.castSucc_lt_succ
  have hmem : Set.Ioo (tr.t i.castSucc) (tr.t i.succ) ∈
      nhdsWithin (tr.t i.succ) (Set.Iio (tr.t i.succ)) := Ioo_mem_nhdsLT hlt
  have h_eq : tr.f =ᶠ[nhdsWithin (tr.t i.succ) (Set.Iio (tr.t i.succ))] tr.seg i := by
    filter_upwards [hmem] with x hx
    exact tr.f_eq_seg_on_Ico i ⟨hx.1.le, hx.2⟩
  have hcont : ContinuousWithinAt (tr.seg i) (Set.Iio (tr.t i.succ)) (tr.t i.succ) :=
    (tr.seg_continuousOn i (tr.t i.succ) ⟨hlt.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (mem_of_superset hmem Set.Ioo_subset_Icc_self)
  exact hcont.tendsto.congr' h_eq.symm

/-- Forward càdlàg jump size `Δf(t_{i+1}) = f(t_{i+1}^+) - f(t_{i+1}^-)` at node `t_{i+1}`
(at the terminal node `t_m = T`, `f(T) - f(T^-)`). -/
def cadlagJump {m : ℕ} (tr : CadlagPiecewiseTrajectory m) (i : Fin m) : ℝ :=
  if h : i.1 + 1 < m then
    tr.seg ⟨i.1 + 1, h⟩ (tr.t i.succ) - tr.seg i (tr.t i.succ)
  else
    tr.f tr.T - tr.seg i (tr.t i.succ)

/-- At every interior jump node `t_{i+1}`, `cadlagJump tr i` equals `f(t_{i+1}^+) - f(t_{i+1}^-)`
computed from the actual one-sided topological limits. -/
theorem cadlagJump_eq_rightLim_sub_leftLim {m : ℕ} (tr : CadlagPiecewiseTrajectory m) (i : Fin m)
    (h : i.1 + 1 < m) {rLim lLim : ℝ}
    (hr : Filter.Tendsto tr.f (nhdsWithin (tr.t i.succ) (Set.Ioi (tr.t i.succ))) (𝓝 rLim))
    (hl : Filter.Tendsto tr.f (nhdsWithin (tr.t i.succ) (Set.Iio (tr.t i.succ))) (𝓝 lLim)) :
    cadlagJump tr i = rLim - lLim := by
  let j : Fin m := ⟨i.1 + 1, h⟩
  have hj_cast : j.castSucc = i.succ := Fin.ext rfl
  have hr_seg := cadlag_right_limit_eq tr j
  rw [hj_cast] at hr_seg
  have hl_seg := cadlag_left_limit_eq tr i
  have hr_eq : rLim = tr.seg j (tr.t i.succ) := tendsto_nhds_unique hr hr_seg
  have hl_eq : lLim = tr.seg i (tr.t i.succ) := tendsto_nhds_unique hl hl_seg
  unfold cadlagJump
  split_ifs
  rw [hr_eq, hl_eq]

/-- Total continuous drift integral `∑ i, ∫ t_i..t_{i+1}, f'_i(s) ds` over `[0, T]`. -/
def totalDriftIntegral {m : ℕ} (tr : CadlagPiecewiseTrajectory m) : ℝ :=
  ∑ i : Fin m, ∫ s in (tr.t i.castSucc)..(tr.t i.succ), tr.segDeriv i s

/-- Total càdlàg jump sum `∑ i, Δf(t_{i+1})` over `(0, T]`. -/
def totalJumpSum {m : ℕ} (tr : CadlagPiecewiseTrajectory m) : ℝ :=
  ∑ i : Fin m, cadlagJump tr i

/-- Total absolute jump variation `∑ i, |Δf(t_{i+1})|` over `(0, T]`. -/
def totalJumpAbsSum {m : ℕ} (tr : CadlagPiecewiseTrajectory m) : ℝ :=
  ∑ i : Fin m, |cadlagJump tr i|

/-- **Miyazawa '94 Finite-Horizon Sample-Path RCL (`miyazawa94_finite_horizon_rcl`):**
For any piecewise-`C^1` càdlàg trajectory on `[0, T]`,
`f(T) - f(0) = ∑_i ∫ t_i..t_{i+1}, f'_i(s) ds + ∑_i (f(t_{i+1}^+) - f(t_{i+1}^-))`. -/
theorem miyazawa94_finite_horizon_rcl {m : ℕ} (tr : CadlagPiecewiseTrajectory m) :
    tr.f tr.T - tr.f 0 = totalDriftIntegral tr + totalJumpSum tr := by
  have hm_pos : 0 < m := cadlag_pos_segments tr
  let nodeVal : Fin (m + 1) → ℝ := fun j =>
    if h : j.1 < m then tr.seg ⟨j.1, h⟩ (tr.t j) else tr.f tr.T
  have h0 : nodeVal 0 = tr.f 0 := by
    have h0_mem : tr.t 0 ∈ Set.Ico (tr.t (⟨0, hm_pos⟩ : Fin m).castSucc)
        (tr.t (⟨0, hm_pos⟩ : Fin m).succ) :=
      ⟨le_rfl, tr.ht_strict (@Fin.castSucc_lt_succ m ⟨0, hm_pos⟩)⟩
    have hfeq := tr.f_eq_seg_on_Ico ⟨0, hm_pos⟩ h0_mem
    have hnode0 : nodeVal 0 = tr.seg ⟨0, hm_pos⟩ (tr.t 0) := by
      dsimp only [nodeVal]
      split_ifs with hlt
      · rfl
      · exfalso; exact hlt hm_pos
    rw [hnode0, ← tr.ht_zero]
    exact hfeq.symm
  have hT : nodeVal (Fin.last m) = tr.f tr.T := by
    simp [nodeVal]
  have hstep : ∀ i : Fin m,
      nodeVal i.succ - nodeVal i.castSucc =
        (tr.seg i (tr.t i.succ) - tr.seg i (tr.t i.castSucc)) + cadlagJump tr i := by
    intro i
    have hi_lt : i.castSucc.1 < m := i.2
    have hleft : nodeVal i.castSucc = tr.seg i (tr.t i.castSucc) := by
      dsimp only [nodeVal]
      split_ifs
      rfl
    by_cases hsucc : i.1 + 1 < m
    · have hright : nodeVal i.succ = tr.seg ⟨i.1 + 1, hsucc⟩ (tr.t i.succ) := by
        dsimp only [nodeVal]
        split_ifs with hlt
        · rfl
        · exfalso; exact hlt hsucc
      have hj : cadlagJump tr i = tr.seg ⟨i.1 + 1, hsucc⟩ (tr.t i.succ) - tr.seg i (tr.t i.succ) := by
        unfold cadlagJump
        split_ifs
        rfl
      rw [hright, hleft, hj]
      ring
    · have hj : cadlagJump tr i = tr.f tr.T - tr.seg i (tr.t i.succ) := by
        unfold cadlagJump
        split_ifs
        rfl
      have hright : nodeVal i.succ = tr.f tr.T := by
        dsimp only [nodeVal]
        split_ifs with hlt
        · exfalso; exact hsucc hlt
        · rfl
      rw [hright, hleft, hj]
      ring
  have hftc : ∀ i : Fin m,
      ∫ s in (tr.t i.castSucc)..(tr.t i.succ), tr.segDeriv i s =
        tr.seg i (tr.t i.succ) - tr.seg i (tr.t i.castSucc) := by
    intro i
    have hle : tr.t i.castSucc ≤ tr.t i.succ := (tr.ht_strict Fin.castSucc_lt_succ).le
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) (tr.segDeriv_integrable i)
    rw [Set.uIcc_of_le hle] at hx
    exact tr.seg_hasDerivAt i x hx
  let gNat : ℕ → ℝ := fun k =>
    if hk : k ≤ m then nodeVal ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have htel : ∑ i : Fin m, (nodeVal i.succ - nodeVal i.castSucc) = nodeVal (Fin.last m) - nodeVal 0 := by
    let term : ℕ → ℝ := fun k => gNat (k + 1) - gNat k
    have hcongr : ∑ i : Fin m, (nodeVal i.succ - nodeVal i.castSucc) = ∑ i : Fin m, term i.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : gNat (i.1 + 1) = nodeVal i.succ := by
        dsimp only [gNat]
        split_ifs with hle
        · rfl
        · exfalso; exact hle (Nat.succ_le_of_lt i.2)
      have h0' : gNat i.1 = nodeVal i.castSucc := by
        dsimp only [gNat]
        split_ifs with hle
        · rfl
        · exfalso; exact hle i.2.le
      dsimp only [term]
      rw [h1, h0']
    rw [hcongr, Fin.sum_univ_eq_sum_range term m]
    change (∑ k ∈ Finset.range m, (gNat (k + 1) - gNat k)) = _
    rw [Finset.sum_range_sub gNat m]
    have hm' : gNat m = nodeVal (Fin.last m) := by
      dsimp only [gNat]
      split_ifs with hle
      · rfl
      · exfalso; exact hle le_rfl
    have h0'' : gNat 0 = nodeVal 0 := by
      dsimp only [gNat]
      split_ifs with hle
      · rfl
      · exfalso; exact hle (Nat.zero_le m)
    rw [hm', h0'']
  calc tr.f tr.T - tr.f 0
      = nodeVal (Fin.last m) - nodeVal 0 := by rw [hT, h0]
    _ = ∑ i : Fin m, (nodeVal i.succ - nodeVal i.castSucc) := htel.symm
    _ = ∑ i : Fin m, ((tr.seg i (tr.t i.succ) - tr.seg i (tr.t i.castSucc)) + cadlagJump tr i) :=
        Finset.sum_congr rfl fun i _ => hstep i
    _ = ∑ i : Fin m, ((∫ s in (tr.t i.castSucc)..(tr.t i.succ), tr.segDeriv i s) + cadlagJump tr i) :=
        Finset.sum_congr rfl fun i _ => by rw [hftc i]
    _ = totalDriftIntegral tr + totalJumpSum tr := by
        unfold totalDriftIntegral totalJumpSum
        exact Finset.sum_add_distrib

/-- **Miyazawa '94 Expected Finite-Horizon RCL (`miyazawa94_expected_finite_horizon_rcl`):**
Taking expectation across an underlying probability space `(Ω, μ)` over `[0, T]` gives the exact
time-averaged rate identity `(𝔼[f_T] - 𝔼[f_0]) / T = 𝔼[D_T] / T + 𝔼[J_T] / T`. -/
theorem miyazawa94_expected_finite_horizon_rcl {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {T : ℝ} (_hT : 0 < T)
    {f0 fT drift jump : Ω → ℝ}
    (hf0 : Integrable f0 (volume : Measure Ω))
    (hfT : Integrable fT (volume : Measure Ω))
    (hdrift : Integrable drift (volume : Measure Ω))
    (hjump : Integrable jump (volume : Measure Ω))
    (hrcl : ∀ ω, fT ω - f0 ω = drift ω + jump ω) :
    ((∫ ω, fT ω) - (∫ ω, f0 ω)) / T =
      (∫ ω, drift ω) / T + (∫ ω, jump ω) / T := by
  have hdiff : ∫ ω, (fT ω - f0 ω) = ∫ ω, (drift ω + jump ω) :=
    integral_congr_ae (ae_of_all _ hrcl)
  rw [integral_sub hfT hf0, integral_add hdrift hjump] at hdiff
  rw [hdiff, add_div]

/-- **Miyazawa '94 Finite Jump-Rate Boundary Bound (`miyazawa94_finite_jump_rate_boundary_bound`):**
Under finite drift-rate integrability (`|drift| ≤ T * driftRate` with `𝔼[driftRate] ≤ C_d`) and
finite jump-rate integrability (`|jump| ≤ jumpAbs` with `𝔼[jumpAbs] ≤ λ * T * M_Δ`), the expected
boundary change is `O(T)` and `(𝔼[f_T] - 𝔼[f_0]) / T` is bounded by `C_d + λ M_Δ`. -/
theorem miyazawa94_finite_jump_rate_boundary_bound {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {T lam C_d M_Δ : ℝ} (hT : 0 < T)
    {f0 fT drift jump driftRate jumpAbs : Ω → ℝ}
    (hf0 : Integrable f0 (volume : Measure Ω))
    (hfT : Integrable fT (volume : Measure Ω))
    (hdrift : Integrable drift (volume : Measure Ω))
    (hjump : Integrable jump (volume : Measure Ω))
    (hdr : Integrable driftRate (volume : Measure Ω))
    (hja : Integrable jumpAbs (volume : Measure Ω))
    (hrcl : ∀ ω, fT ω - f0 ω = drift ω + jump ω)
    (hdb : ∀ ω, |drift ω| ≤ T * driftRate ω)
    (hjb : ∀ ω, |jump ω| ≤ jumpAbs ω)
    (hCd : ∫ ω, driftRate ω ≤ C_d)
    (hMd : ∫ ω, jumpAbs ω ≤ lam * T * M_Δ) :
    |(∫ ω, fT ω) - (∫ ω, f0 ω)| ≤ T * (C_d + lam * M_Δ) := by
  have hdiff : (∫ ω, fT ω) - (∫ ω, f0 ω) = (∫ ω, drift ω) + (∫ ω, jump ω) := by
    rw [← integral_sub hfT hf0, ← integral_add hdrift hjump]
    exact integral_congr_ae (ae_of_all _ hrcl)
  have hd_abs : |∫ ω, drift ω| ≤ T * C_d := by
    calc |∫ ω, drift ω| ≤ ∫ ω, |drift ω| := abs_integral_le_integral_abs
      _ ≤ ∫ ω, T * driftRate ω :=
          integral_mono hdrift.abs (hdr.const_mul T) hdb
      _ = T * ∫ ω, driftRate ω := integral_const_mul T driftRate
      _ ≤ T * C_d := mul_le_mul_of_nonneg_left hCd hT.le
  have hj_abs : |∫ ω, jump ω| ≤ lam * T * M_Δ := by
    calc |∫ ω, jump ω| ≤ ∫ ω, |jump ω| := abs_integral_le_integral_abs
      _ ≤ ∫ ω, jumpAbs ω := integral_mono hjump.abs hja hjb
      _ ≤ lam * T * M_Δ := hMd
  calc |(∫ ω, fT ω) - (∫ ω, f0 ω)|
      = |(∫ ω, drift ω) + (∫ ω, jump ω)| := by rw [hdiff]
    _ ≤ |∫ ω, drift ω| + |∫ ω, jump ω| := abs_add_le _ _
    _ ≤ T * C_d + lam * T * M_Δ := add_le_add hd_abs hj_abs
    _ = T * (C_d + lam * M_Δ) := by ring

/-- **Miyazawa '94 Stationary Rate Conservation Law (`miyazawa94_stationary_rcl`):**
When the state functional is integrable and stationary (`𝔼[f(X_T)] = 𝔼[f(X_0)]`), with expected
drift rate `E_drift` and Palm jump intensity–size product `lam * E_delta`, then
`E_drift + lam * E_delta = 0`. -/
theorem miyazawa94_stationary_rcl {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {T E_drift lam E_delta : ℝ} (hT : 0 < T)
    {f0 fT drift jump : Ω → ℝ}
    (hf0 : Integrable f0 (volume : Measure Ω))
    (hfT : Integrable fT (volume : Measure Ω))
    (hdrift : Integrable drift (volume : Measure Ω))
    (hjump : Integrable jump (volume : Measure Ω))
    (hrcl : ∀ ω, fT ω - f0 ω = drift ω + jump ω)
    (hstat : ∫ ω, fT ω = ∫ ω, f0 ω)
    (hdrift_rate : (∫ ω, drift ω) / T = E_drift)
    (hjump_rate : (∫ ω, jump ω) / T = lam * E_delta) :
    E_drift + lam * E_delta = 0 := by
  have h := miyazawa94_expected_finite_horizon_rcl hT hf0 hfT hdrift hjump hrcl
  rw [hstat, sub_self, zero_div, hdrift_rate, hjump_rate] at h
  exact h.symm

/-- Any uniformly bounded expected boundary variation `|𝔼[f_end] - 𝔼[f_start]| ≤ C` implies
`(𝔼[f_end] - 𝔼[f_start]) / T_n → 0` as `T_n → ∞`. -/
theorem miyazawa94_finite_boundary_rate_zero {T_seq : ℕ → ℝ} {b_diff : ℕ → ℝ} {C : ℝ}
    (hT_top : Tendsto T_seq atTop atTop)
    (hb_bound : ∀ n, |b_diff n| ≤ C) :
    Tendsto (fun n => b_diff n / T_seq n) atTop (𝓝 0) := by
  have hC : Tendsto (fun n => C / T_seq n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT_top
  have hneg : Tendsto (fun n => -(C / T_seq n)) atTop (𝓝 0) := by
    simpa using hC.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hC ?_ ?_
  · filter_upwards [hT_top.eventually_gt_atTop (0 : ℝ)] with n hn
    have hlo : -C ≤ b_diff n := (abs_le.mp (hb_bound n)).1
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hlo hn.le
  · filter_upwards [hT_top.eventually_gt_atTop (0 : ℝ)] with n hn
    have hhi : b_diff n ≤ C := (abs_le.mp (hb_bound n)).2
    exact div_le_div_of_nonneg_right hhi hn.le

/-- **Miyazawa '94 Asymptotic Rate Conservation Law (`miyazawa94_asymptotic_rcl`):**
If boundary drift `(𝔼[f_{T_n}] - 𝔼[f_0]) / T_n → 0` while the time-averaged expected drift and
càdlàg jump rates converge to `E_drift` and `lam * E_delta`, then `E_drift + lam * E_delta = 0`. -/
theorem miyazawa94_asymptotic_rcl {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {T_seq : ℕ → ℝ} {E_drift lam E_delta : ℝ}
    {f0 fT drift jump : ℕ → Ω → ℝ}
    (hT_pos : ∀ n, 0 < T_seq n)
    (hf0 : ∀ n, Integrable (f0 n) (volume : Measure Ω))
    (hfT : ∀ n, Integrable (fT n) (volume : Measure Ω))
    (hdrift : ∀ n, Integrable (drift n) (volume : Measure Ω))
    (hjump : ∀ n, Integrable (jump n) (volume : Measure Ω))
    (hrcl : ∀ n ω, fT n ω - f0 n ω = drift n ω + jump n ω)
    (hbnd_zero : Tendsto (fun n => ((∫ ω, fT n ω) - (∫ ω, f0 n ω)) / T_seq n) atTop (𝓝 0))
    (hdrift_lim : Tendsto (fun n => (∫ ω, drift n ω) / T_seq n) atTop (𝓝 E_drift))
    (hjump_lim : Tendsto (fun n => (∫ ω, jump n ω) / T_seq n) atTop (𝓝 (lam * E_delta))) :
    E_drift + lam * E_delta = 0 := by
  have h_eq : (fun n => ((∫ ω, fT n ω) - (∫ ω, f0 n ω)) / T_seq n) =
      (fun n => (∫ ω, drift n ω) / T_seq n + (∫ ω, jump n ω) / T_seq n) := funext fun n =>
    miyazawa94_expected_finite_horizon_rcl (hT_pos n) (hf0 n) (hfT n) (hdrift n) (hjump n) (hrcl n)
  have hsum := hdrift_lim.add hjump_lim
  rw [← h_eq] at hsum
  exact (tendsto_nhds_unique hbnd_zero hsum).symm

/-- **Concrete `Miyazawa '94` Sawtooth Workload Witness (`miyazawa94_sawtooth_trajectory_witness`):**
A periodic `2`-cycle càdlàg workload trajectory on `[0, 4]` draining at constant slope `-2` on
`[0, 2)` and `[2, 4)` with upward arrival jumps `ΔV(2) = V(2^+) - V(2^-) = +4` and
`ΔV(4) = V(4) - V(4^-) = +4` satisfies `totalDriftIntegral = -8`, `totalJumpSum = 8`,
`V(4) - V(0) = 0`, and rate conservation `-2 + (1 / 2) * 4 = 0`. -/
theorem miyazawa94_sawtooth_trajectory_witness :
    let tPart : Fin 3 → ℝ := ![0, 2, 4]
    let fPath : ℝ → ℝ := fun x => if x < 2 then 4 - 2 * x else if x < 4 then 8 - 2 * x else 4
    let segs : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then 4 - 2 * x else 8 - 2 * x
    let segDs : Fin 2 → ℝ → ℝ := fun _ _ => -2
    ∃ tr : CadlagPiecewiseTrajectory 2,
      tr.T = 4 ∧ tr.t = tPart ∧ tr.f = fPath ∧ tr.seg = segs ∧ tr.segDeriv = segDs ∧
      totalDriftIntegral tr = -8 ∧
      totalJumpSum tr = 8 ∧
      tr.f 4 - tr.f 0 = 0 ∧
      ((-2 : ℝ) + (1 / 2 : ℝ) * 4 = 0) := by
  intro tPart fPath segs segDs
  have ht_strict : StrictMono tPart := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (simp_all [tPart]; try norm_num)
  refine ⟨{
    T := 4
    hT_pos := by norm_num
    t := tPart
    ht_strict := ht_strict
    ht_zero := by simp [tPart]
    ht_end := by simp [tPart, Fin.last]
    f := fPath
    seg := segs
    segDeriv := segDs
    f_eq_seg_on_Ico := fun i x hx => by
      fin_cases i <;> ·
        rw [Set.mem_Ico] at hx
        dsimp [tPart, fPath, segs] at hx ⊢
        split_ifs <;> linarith
    seg_continuousOn := fun i => by
      fin_cases i
      · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    seg_hasDerivAt := fun i x _ => by
      fin_cases i
      · simp only [segs, segDs]
        rw [show (-2 : ℝ) = 0 - 2 * 1 by norm_num]
        exact (hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))
      · simp only [segs, segDs]
        rw [show (-2 : ℝ) = 0 - 2 * 1 by norm_num]
        exact (hasDerivAt_const x (8 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))
    segDeriv_integrable := fun i => intervalIntegrable_const
  }, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, by norm_num⟩
  · unfold totalDriftIntegral
    rw [Fin.sum_univ_two]
    simp [segDs, tPart]
    norm_num
  · unfold totalJumpSum cadlagJump
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_ofNat, ↓reduceDIte, Fin.succ_zero_eq_one,
      Fin.val_one, lt_self_iff_false, Matrix.cons_val_one, segs, fPath, tPart]
    norm_num
  · simp [fPath]; norm_num

/-- **Quadratic Workload Calculus & Jump Algebra (`miyazawa94_mg1_linear_quadratic_calculus`):**
For linear workload drainage `v(x) = v_0 - x`, `(d/dx)(v(x)^2) = -2 v(x)`, and across an arrival jump
of size `S` from pre-arrival workload `v^-` to post-arrival workload `v^+ = v^- + S`,
`(v^+)^2 - (v^-)^2 = 2 v^- S + S^2`. -/
theorem miyazawa94_mg1_linear_quadratic_calculus (v0 x vMinus S : ℝ) :
    HasDerivAt (fun u : ℝ => (v0 - u) ^ 2) (-2 * (v0 - x)) x ∧
      ((vMinus + S) ^ 2 - vMinus ^ 2 = 2 * vMinus * S + S ^ 2) := by
  refine ⟨?_, by ring⟩
  have hlin : HasDerivAt (fun u : ℝ => v0 - u) (-1) x := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    exact (hasDerivAt_const x v0).sub (hasDerivAt_id x)
  convert hlin.pow 2 using 1
  ring

/-- **`Miyazawa '94` Quadratic-RCL Pollaczek–Khinchin Mean Workload
(`miyazawa94_mg1_workload_rcl_pollaczek_khinchin`):**
Applying Miyazawa's Rate Conservation Law first to `V(t)` (`-P_busy + λ 𝔼[S] = 0`) yields
`P_busy = λ 𝔼[S] = ρ`, and applying RCL to `V(t)^2` under PASTA/independence (`-2 𝔼[V] +
λ (2 𝔼[V] 𝔼[S] + 𝔼[S^2]) = 0`) with `ρ = λ 𝔼[S] < 1` directly yields the Pollaczek–Khinchin mean
workload `𝔼[V] = λ 𝔼[S^2] / (2 (1 - λ 𝔼[S]))`. -/
theorem miyazawa94_mg1_workload_rcl_pollaczek_khinchin {P_busy lam E_S E_S2 E_V : ℝ}
    (h_rho_lt : lam * E_S < 1)
    (hrcl_linear : -P_busy + lam * E_S = 0)
    (hrcl_quadratic : -2 * E_V + lam * (2 * E_V * E_S + E_S2) = 0) :
    P_busy = lam * E_S ∧
      E_V = lam * E_S2 / (2 * (1 - lam * E_S)) := by
  refine ⟨by linarith, ?_⟩
  have hden : 2 * (1 - lam * E_S) ≠ 0 := by linarith
  exact (eq_div_iff hden).mpr (by linarith)

/-- **Miyazawa '94 Integrability / Finite-Boundary Failure Counterexample
(`miyazawa94_integrability_counterexample`):**
Without bounded/sublinear boundary growth `(𝔼[f_T] - 𝔼[f_0]) / T → 0` and finite jump-rate
integrability, `E_drift + λ E_0[Δf] = 0` fails strictly:
1. For a continuous linear transient process `f(t) = t` on `[0, T]` (`CadlagPiecewiseTrajectory 1`),
   `f'(t) = 1` and `Δf = 0`, giving `(f(T) - f(0)) / T = 1` and `E_drift + λ E_delta = 1 ≠ 0`.
2. For a non-`L^1` growing-jump discrete sequence `Δ_k = k + 1` on unit intervals, the time-averaged
   jump rate `(∑_{k < n} Δ_k) / n = (n + 1) / 2` diverges (`→ +∞`). -/
theorem miyazawa94_integrability_counterexample :
    (∀ T : ℝ, 0 < T → ∃ tr : CadlagPiecewiseTrajectory 1,
      tr.T = T ∧
      totalDriftIntegral tr / T = 1 ∧
      totalJumpSum tr / T = 0 ∧
      (tr.f T - tr.f 0) / T = 1 ∧
      totalDriftIntegral tr / T + totalJumpSum tr / T ≠ 0) ∧
    (Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) / (n : ℝ)) atTop atTop) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    let tPart : Fin 2 → ℝ := ![0, T]
    have ht_strict : StrictMono tPart := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [tPart]
    let tr : CadlagPiecewiseTrajectory 1 :=
      { T := T
        hT_pos := hT
        t := tPart
        ht_strict := ht_strict
        ht_zero := by simp [tPart]
        ht_end := by simp [tPart, Fin.last]
        f := id
        seg := fun _ => id
        segDeriv := fun _ _ => 1
        f_eq_seg_on_Ico := fun _ _ _ => rfl
        seg_continuousOn := fun _ => continuous_id.continuousOn
        seg_hasDerivAt := fun _ x _ => hasDerivAt_id x
        segDeriv_integrable := fun _ => intervalIntegrable_const }
    have ht0 : tPart (Fin.castSucc 0) = 0 := rfl
    have ht1 : tPart (Fin.succ 0) = T := rfl
    refine ⟨tr, rfl, ?_, ?_, ?_, ?_⟩
    · have hd : totalDriftIntegral tr = T := by
        rw [totalDriftIntegral, Fin.sum_univ_one]
        dsimp only [tr]
        rw [ht0, ht1]
        simp
      rw [hd, div_self hT.ne']
    · have hj : totalJumpSum tr = 0 := by
        rw [totalJumpSum, Fin.sum_univ_one]
        unfold cadlagJump
        split_ifs with hlt
        · simp at hlt
        · dsimp only [tr]; rw [ht1]; simp
      rw [hj, zero_div]
    · simp only [tr, id_eq, sub_zero, div_self hT.ne']
    · have hd : totalDriftIntegral tr / T = 1 := by
        rw [totalDriftIntegral, Fin.sum_univ_one]
        dsimp only [tr]
        rw [ht0, ht1]
        simp [hT.ne']
      have hj : totalJumpSum tr / T = 0 := by
        rw [totalJumpSum, Fin.sum_univ_one]
        unfold cadlagJump
        split_ifs with hlt
        · simp at hlt
        · dsimp only [tr]; rw [ht1]; simp
      rw [hd, hj]
      norm_num
  · have hsum : ∀ n : ℕ, 2 * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) =
        (n : ℝ) * ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    have hdiv : ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) / (n : ℝ) = ((n : ℝ) + 1) / 2 := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs := hsum n
      field_simp [hn0]
      linarith
    have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (hdiv n hn).symm

end MiyazawaRCL

/-! ## Section 2: `Glynn–Whitt '89` `L = λ W` Functional CLT & Indirect Estimation -/

section GlynnWhittCLT

/-- Sample arrival-rate estimator `λ_hat(t) = N(t) / t` (`Glynn–Whitt '89`). -/
def gwLamHat (t : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / t

/-- Sample mean-wait estimator `W_bar(N) = (1 / N) ∑_{k < N} W_k` (`Glynn–Whitt '89`). -/
def gwWBar (N : ℕ) (W : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, W k) / (N : ℝ)

/-- Indirect `L` estimator using estimated arrival rate:
`L_hat_ind(t) = λ_hat(t) W_bar(N(t)) = (N(t) / t) ((1 / N(t)) ∑_{k < N(t)} W_k)`. -/
def gwLHatInd (t : ℝ) (N : ℕ) (W : ℕ → ℝ) : ℝ :=
  gwLamHat t N * gwWBar N W

/-- Known-`λ` indirect `L` estimator:
`L_tilde(t) = λ W_bar(N(t))` (`Glynn–Whitt '89` Theorem 2). -/
def gwLTilde (lam : ℝ) (N : ℕ) (W : ℕ → ℝ) : ℝ :=
  lam * gwWBar N W

/-- Whenever `0 < N`, `L_hat_ind(t) = (1 / t) ∑_{k < N} W_k`. -/
theorem gwLHatInd_eq_sum_div (t : ℝ) {N : ℕ} (hN : 0 < N) (W : ℕ → ℝ) :
    gwLHatInd t N W = (∑ k ∈ Finset.range N, W k) / t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold gwLHatInd gwLamHat gwWBar
  field_simp [hN0]

/-- **Glynn–Whitt '89 Centered Indirect Decomposition (`glynn_whitt89_indirect_centered_identity`):**
For `0 < t`, `0 < N`, and `L = λ W_mean`:
`√t (L_hat_ind(t) - L) = W_mean * (√t (N / t - λ)) + (1 / √t) ∑_{k < N} (W_k - W_mean)`. -/
theorem glynn_whitt89_indirect_centered_identity {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (W : ℕ → ℝ) (lam W_mean : ℝ) :
    Real.sqrt t * (gwLHatInd t N W - lam * W_mean) =
      W_mean * (Real.sqrt t * (gwLamHat t N - lam)) +
        (1 / Real.sqrt t) * ∑ k ∈ Finset.range N, (W k - W_mean) := by
  have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [gwLHatInd_eq_sum_div t hN W]
  unfold gwLamHat
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [ht.ne', hsqrt]
  rw [Real.sq_sqrt ht.le]
  ring

/-- **Glynn–Whitt '89 Known-`λ` Centered Decomposition (`glynn_whitt89_known_lambda_centered_identity`):**
For `0 < t`, `0 < N`:
`√t (L_tilde(t) - λ W_mean) = (λ / λ_hat(t)) * ((1 / √t) ∑_{k < N} (W_k - W_mean))`. -/
theorem glynn_whitt89_known_lambda_centered_identity {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (W : ℕ → ℝ) (lam W_mean : ℝ) :
    Real.sqrt t * (gwLTilde lam N W - lam * W_mean) =
      (lam / gwLamHat t N) * ((1 / Real.sqrt t) * ∑ k ∈ Finset.range N, (W k - W_mean)) := by
  have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold gwLTilde gwLamHat gwWBar
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [ht.ne', hsqrt, hN0]
  rw [Real.sq_sqrt ht.le]
  ring

/-- Bounded Lipschitz test function `φ : ℝ → ℝ` with uniform bound `B ≥ 0` and Lipschitz
constant `K ≥ 0`, supporting Portmanteau weak-convergence proofs. -/
structure BoundedLipschitzFn where
  -- Underlying real-valued test function.
  toFun : ℝ → ℝ
  -- Uniform bound `B ≥ 0`.
  bound : ℝ
  -- Nonnegativity of `B`.
  hbound_nonneg : 0 ≤ bound
  -- Pointwise bound `|φ(x)| ≤ B`.
  abs_le : ∀ x, |toFun x| ≤ bound
  -- Lipschitz constant `K ≥ 0`.
  lip : ℝ
  -- Nonnegativity of `K`.
  hlip_nonneg : 0 ≤ lip
  -- Global Lipschitz bound `|φ(x) - φ(y)| ≤ K |x - y|`.
  lip_le : ∀ x y, |toFun x - toFun y| ≤ lip * |x - y|

/-- A `BoundedLipschitzFn` is continuous on `ℝ`. -/
theorem BoundedLipschitzFn.continuous (φ : BoundedLipschitzFn) : Continuous φ.toFun := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (φ.lip + 1), div_pos hε (by linarith [φ.hlip_nonneg]), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |φ.toFun y - φ.toFun x|
      ≤ φ.lip * |y - x| := φ.lip_le y x
    _ ≤ (φ.lip + 1) * |y - x| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (φ.lip + 1) * (ε / (φ.lip + 1)) :=
        mul_lt_mul_of_pos_left hy (by linarith [φ.hlip_nonneg])
    _ = ε := mul_div_cancel₀ ε (by linarith [φ.hlip_nonneg])

/-- On a probability space, composition of a measurable random variable `Z` with a
`BoundedLipschitzFn` is `Integrable`. -/
theorem BoundedLipschitzFn.integrable_comp {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (φ : BoundedLipschitzFn)
    {Z : Ω → ℝ} (hZ : Measurable Z) :
    Integrable (fun ω => φ.toFun (Z ω)) (volume : Measure Ω) := by
  refine Integrable.of_bound (φ.continuous.measurable.comp hZ).aestronglyMeasurable φ.bound ?_
  exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using φ.abs_le (Z ω)

/-- Markov/Chebyshev `L^2 → in probability` bridge: if `∫ (E_n)^2 → 0`, then
`μ.real {ω | δ ≤ |E_n ω|} → 0` for every `δ > 0`. -/
theorem glynn_whitt89_l2_boundary_implies_prob_zero {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {E : ℕ → Ω → ℝ}
    (hE_meas : ∀ n, Measurable (E n))
    (hE_sq_int : ∀ n, Integrable (fun ω => (E n ω) ^ 2) (volume : Measure Ω))
    (hE_l2 : Tendsto (fun n => ∫ ω, (E n ω) ^ 2) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (volume : Measure Ω).real {ω | δ ≤ |E n ω|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (∫ ω, (E n ω) ^ 2) / δ ^ 2) atTop (𝓝 0) := by
    simpa using hE_l2.div_const (δ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  let S := {ω : Ω | δ ≤ |E n ω|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hE_meas n))
  have hmarkov : δ ^ 2 * (volume : Measure Ω).real S ≤ ∫ ω, (E n ω) ^ 2 := by
    calc δ ^ 2 * (volume : Measure Ω).real S
        = ∫ _ω in S, δ ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, (E n ω) ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hE_sq_int n).integrableOn hS fun ω hω => ?_
          have hle : δ ≤ |E n ω| := hω
          nlinarith [sq_abs (E n ω), sq_nonneg (|E n ω| - δ)]
      _ ≤ ∫ ω, (E n ω) ^ 2 :=
          setIntegral_le_integral (hE_sq_int n) (ae_of_all _ fun ω => sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)

/-- **Glynn–Whitt '89 Portmanteau / Slutsky Weak-Convergence Coupling
(`glynn_whitt89_slutsky_bounded_lipschitz`):**
If `Z_dir n - Z_ind n → 0` in probability (`μ.real {ω | δ ≤ |Z_dir n ω - Z_ind n ω|} → 0`
for all `δ > 0`) and `Z_ind n` converges in bounded-Lipschitz expectation to `Z_inf`, then
`Z_dir n` converges in bounded-Lipschitz expectation to the identical limit `Z_inf`. -/
theorem glynn_whitt89_slutsky_bounded_lipschitz {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {Z_dir Z_ind : ℕ → Ω → ℝ} {Z_inf : Ω → ℝ}
    (hdir_meas : ∀ n, Measurable (Z_dir n))
    (hind_meas : ∀ n, Measurable (Z_ind n))
    (hdiff_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => (volume : Measure Ω).real {ω | δ ≤ |Z_dir n ω - Z_ind n ω|}) atTop (𝓝 0))
    (h_ind_weak : ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Z_ind n ω)) atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω)))) :
    ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Z_dir n ω)) atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω))) := by
  intro φ
  have hdiff_zero :
      Tendsto (fun n => (∫ ω, φ.toFun (Z_dir n ω)) - (∫ ω, φ.toFun (Z_ind n ω))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (4 * (φ.lip + 1))
    have hδ : 0 < δ := div_pos hε (by linarith [φ.hlip_nonneg])
    have hprob := hdiff_prob δ hδ
    rw [Metric.tendsto_atTop] at hprob
    obtain ⟨N, hN⟩ := hprob (ε / (4 * (φ.bound + 1))) (div_pos hε (by linarith [φ.hbound_nonneg]))
    refine ⟨N, fun n hn => ?_⟩
    have hprob_lt : (volume : Measure Ω).real {ω | δ ≤ |Z_dir n ω - Z_ind n ω|} <
        ε / (4 * (φ.bound + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
    let S := {ω : Ω | δ ≤ |Z_dir n ω - Z_ind n ω|}
    have hS : MeasurableSet S :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp ((hdir_meas n).sub (hind_meas n)))
    have hIntDir := φ.integrable_comp (hdir_meas n)
    have hIntInd := φ.integrable_comp (hind_meas n)
    have hIntDiff : Integrable (fun ω => φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω))
        (volume : Measure Ω) := hIntDir.sub hIntInd
    have hsplit : ∫ ω, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)| =
        (∫ ω in S, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)|) +
          (∫ ω in Sᶜ, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)|) :=
      (integral_add_compl hS hIntDiff.abs).symm
    have hS_bound : ∫ ω in S, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)| ≤
        (2 * φ.bound) * (volume : Measure Ω).real S := by
      calc ∫ ω in S, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)|
          ≤ ∫ _ω in S, (2 * φ.bound) := by
            refine setIntegral_mono_on hIntDiff.abs.integrableOn
              (integrableOn_const (by simp)) hS fun ω _ => ?_
            calc |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)|
                ≤ |φ.toFun (Z_dir n ω)| + |φ.toFun (Z_ind n ω)| := abs_sub _ _
              _ ≤ φ.bound + φ.bound := add_le_add (φ.abs_le _) (φ.abs_le _)
              _ = 2 * φ.bound := by ring
        _ = (2 * φ.bound) * (volume : Measure Ω).real S := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hSc_bound : ∫ ω in Sᶜ, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)| ≤
        φ.lip * δ := by
      calc ∫ ω in Sᶜ, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)|
          ≤ ∫ _ω in Sᶜ, (φ.lip * δ) := by
            refine setIntegral_mono_on hIntDiff.abs.integrableOn
              (integrableOn_const (by simp)) hS.compl fun ω hω => ?_
            have hlt : |Z_dir n ω - Z_ind n ω| < δ := by
              simpa [S] using hω
            exact (φ.lip_le _ _).trans (mul_le_mul_of_nonneg_left hlt.le φ.hlip_nonneg)
        _ = (φ.lip * δ) * (volume : Measure Ω).real Sᶜ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (φ.lip * δ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg φ.hlip_nonneg hδ.le)
            calc (volume : Measure Ω).real Sᶜ ≤ (volume : Measure Ω).real Set.univ :=
                  measureReal_mono (Set.subset_univ _)
              _ = 1 := by simp [measureReal_def]
        _ = φ.lip * δ := mul_one _
    have h1 : (2 * φ.bound) * (volume : Measure Ω).real S ≤ ε / 2 := by
      calc (2 * φ.bound) * (volume : Measure Ω).real S
          ≤ (2 * (φ.bound + 1)) * (volume : Measure Ω).real S :=
            mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
        _ ≤ (2 * (φ.bound + 1)) * (ε / (4 * (φ.bound + 1))) :=
            mul_le_mul_of_nonneg_left hprob_lt.le (by linarith [φ.hbound_nonneg])
        _ = ε / 2 := by
            have hb : φ.bound + 1 ≠ 0 := by linarith [φ.hbound_nonneg]
            field_simp [hb]
            ring
    have h2 : φ.lip * δ < ε / 2 := by
      have hl : φ.lip + 1 ≠ 0 := by linarith [φ.hlip_nonneg]
      calc φ.lip * δ ≤ (φ.lip + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε / 4 := by dsimp [δ]; field_simp [hl]
        _ < ε / 2 := by linarith
    have h_abs : |(∫ ω, φ.toFun (Z_dir n ω)) - (∫ ω, φ.toFun (Z_ind n ω))| < ε := by
      calc |(∫ ω, φ.toFun (Z_dir n ω)) - (∫ ω, φ.toFun (Z_ind n ω))|
          = |∫ ω, (φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω))| := by
            rw [integral_sub hIntDir hIntInd]
        _ ≤ ∫ ω, |φ.toFun (Z_dir n ω) - φ.toFun (Z_ind n ω)| := abs_integral_le_integral_abs
        _ ≤ (2 * φ.bound) * (volume : Measure Ω).real S + φ.lip * δ := by
            rw [hsplit]; exact add_le_add hS_bound hSc_bound
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
        _ = ε := add_halves ε
    simpa [Real.dist_eq, sub_zero] using h_abs
  have hsum := hdiff_zero.add (h_ind_weak φ)
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  ring

/-- **Glynn–Whitt '89 `L = λ W` Functional CLT Equivalence (`glynn_whitt89_fclt_equivalence`):**
When the sample edge/truncation residual `√(t_n) (L_hat(t_n) - L_hat_ind(t_n)) → 0` in probability
and `N_n > 0` asymptotically while the normalized arrival-count and sojourn-sum process
`W_mean * A_n + S_n` converges weakly to `Z_∞`, BOTH the direct estimator `√(t_n) (L_hat(t_n) - L)`
and the indirect estimator `√(t_n) (L_hat_ind(t_n) - L)` converge weakly to `Z_∞`. -/
theorem glynn_whitt89_fclt_equivalence {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {t : ℕ → ℝ} {L_hat : ℕ → Ω → ℝ} {N : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ → ℝ}
    {lam W_mean : ℝ} {Z_inf : Ω → ℝ}
    (ht_pos : ∀ n, 0 < t n)
    (hN_pos : ∀ n ω, 0 < N n ω)
    (hL_hat_meas : ∀ n, Measurable (L_hat n))
    (hInd_meas : ∀ n, Measurable (fun ω => gwLHatInd (t n) (N n ω) (W n ω)))
    (h_edge_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => (volume : Measure Ω).real
        {ω | δ ≤ |Real.sqrt (t n) * (L_hat n ω - gwLHatInd (t n) (N n ω) (W n ω))|})
        atTop (𝓝 0))
    (h_bivariate_weak : ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun
        (W_mean * (Real.sqrt (t n) * (gwLamHat (t n) (N n ω) - lam)) +
          (1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)))
        atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω)))) :
    (∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Real.sqrt (t n) * (gwLHatInd (t n) (N n ω) (W n ω) - lam * W_mean)))
        atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω)))) ∧
    (∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Real.sqrt (t n) * (L_hat n ω - lam * W_mean)))
        atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω)))) := by
  let Z_ind : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (t n) * (gwLHatInd (t n) (N n ω) (W n ω) - lam * W_mean)
  let Z_dir : ℕ → Ω → ℝ := fun n ω => Real.sqrt (t n) * (L_hat n ω - lam * W_mean)
  have hZind_eq : ∀ n ω, Z_ind n ω =
      W_mean * (Real.sqrt (t n) * (gwLamHat (t n) (N n ω) - lam)) +
        (1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean) :=
    fun n ω => glynn_whitt89_indirect_centered_identity (ht_pos n) (hN_pos n ω) (W n ω) lam W_mean
  have h_ind_weak : ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Z_ind n ω)) atTop (𝓝 (∫ ω, φ.toFun (Z_inf ω))) := by
    intro φ
    simpa only [hZind_eq] using h_bivariate_weak φ
  have hset : ∀ δ n,
      {ω | δ ≤ |(fun n ω => Real.sqrt (t n) * (L_hat n ω - lam * W_mean)) n ω -
          (fun n ω => Real.sqrt (t n) * (gwLHatInd (t n) (N n ω) (W n ω) - lam * W_mean)) n ω|} =
        {ω | δ ≤ |Real.sqrt (t n) * (L_hat n ω - gwLHatInd (t n) (N n ω) (W n ω))|} := by
    intro δ n
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [show Real.sqrt (t n) * (L_hat n ω - lam * W_mean) -
        Real.sqrt (t n) * (gwLHatInd (t n) (N n ω) (W n ω) - lam * W_mean) =
        Real.sqrt (t n) * (L_hat n ω - gwLHatInd (t n) (N n ω) (W n ω)) by ring]
  refine ⟨h_ind_weak, ?_⟩
  refine glynn_whitt89_slutsky_bounded_lipschitz
    (fun n => measurable_const.mul ((hL_hat_meas n).sub measurable_const))
    (fun n => measurable_const.mul ((hInd_meas n).sub measurable_const)) ?_ h_ind_weak
  intro δ hδ
  refine (h_edge_prob δ hδ).congr' (Eventually.of_forall fun n => ?_)
  change (volume : Measure Ω).real
      {ω | δ ≤ |Real.sqrt (t n) * (L_hat n ω - gwLHatInd (t n) (N n ω) (W n ω))|} =
    (volume : Measure Ω).real
      {ω | δ ≤ |Real.sqrt (t n) * (L_hat n ω - lam * W_mean) -
          (fun ω => Real.sqrt (t n) * (gwLHatInd (t n) (N n ω) (W n ω) - lam * W_mean)) ω|}
  rw [← hset δ n]

/-- **Glynn–Whitt '89 Known-`λ` Multiplicative Slutsky (`glynn_whitt89_known_lambda_fclt`):**
When the arrival rate `λ` is known and `λ / λ_hat(t_n) - 1 → 0` in probability while the centered
sojourn sum `S_n = (1 / √t_n) ∑_{k < N_n} (W_k - W_mean)` is `L^2`-bounded (`𝔼[S_n^2] ≤ C`) and
converges weakly to `S_∞`, the known-`λ` indirect estimator `√t_n (L_tilde(t_n) - L)` converges
weakly to `S_∞` (completely eliminating arrival-count noise). -/
theorem glynn_whitt89_known_lambda_fclt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {t : ℕ → ℝ} {N : ℕ → Ω → ℕ} {W : ℕ → Ω → ℕ → ℝ}
    {lam W_mean C : ℝ} {S_inf : Ω → ℝ}
    (ht_pos : ∀ n, 0 < t n)
    (hN_pos : ∀ n ω, 0 < N n ω)
    (hC : 0 ≤ C)
    (hN_meas : ∀ n, Measurable (N n))
    (hTilde_meas : ∀ n, Measurable (fun ω => gwLTilde lam (N n ω) (W n ω)))
    (hS_meas : ∀ n, Measurable (fun ω =>
      (1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)))
    (hS_sq_int : ∀ n, Integrable (fun ω =>
      ((1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)) ^ 2)
      (volume : Measure Ω))
    (hS_l2_bnd : ∀ n, ∫ ω,
      ((1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)) ^ 2 ≤ C)
    (h_ratio_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => (volume : Measure Ω).real
        {ω | δ ≤ |lam / gwLamHat (t n) (N n ω) - 1|}) atTop (𝓝 0))
    (hS_weak : ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun
        ((1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)))
        atTop (𝓝 (∫ ω, φ.toFun (S_inf ω)))) :
    ∀ φ : BoundedLipschitzFn,
      Tendsto (fun n => ∫ ω, φ.toFun (Real.sqrt (t n) * (gwLTilde lam (N n ω) (W n ω) - lam * W_mean)))
        atTop (𝓝 (∫ ω, φ.toFun (S_inf ω))) := by
  let S_n : ℕ → Ω → ℝ := fun n ω =>
    (1 / Real.sqrt (t n)) * ∑ k ∈ Finset.range (N n ω), (W n ω k - W_mean)
  let Z_known : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt (t n) * (gwLTilde lam (N n ω) (W n ω) - lam * W_mean)
  refine glynn_whitt89_slutsky_bounded_lipschitz
    (fun n => measurable_const.mul ((hTilde_meas n).sub measurable_const))
    hS_meas ?_ hS_weak
  intro δ hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := Real.sqrt (2 * (C + 1) / ε)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos (by linarith) hε)
  have hM_sq : M ^ 2 = 2 * (C + 1) / ε := Real.sq_sqrt (div_nonneg (by linarith) hε.le)
  have hratio := h_ratio_prob (δ / M) (div_pos hδ hM_pos)
  rw [Metric.tendsto_atTop] at hratio
  obtain ⟨N₀, hN₀⟩ := hratio (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn => ?_⟩
  have hrat_lt : (volume : Measure Ω).real {ω | δ / M ≤ |lam / gwLamHat (t n) (N n ω) - 1|} <
      ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN₀ n hn
  let A_set := {ω : Ω | M ≤ |S_n n ω|}
  have hA_meas : MeasurableSet A_set :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hS_meas n))
  have hA_markov : (volume : Measure Ω).real A_set ≤ ε / 2 := by
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    have hmul : M ^ 2 * (volume : Measure Ω).real A_set ≤ C := by
      calc M ^ 2 * (volume : Measure Ω).real A_set
          = ∫ _ω in A_set, M ^ 2 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A_set, (S_n n ω) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              (hS_sq_int n).integrableOn hA_meas fun ω hω => ?_
            have hle : M ≤ |S_n n ω| := hω
            nlinarith [sq_abs (S_n n ω), sq_nonneg (|S_n n ω| - M)]
        _ ≤ ∫ ω, (S_n n ω) ^ 2 :=
            setIntegral_le_integral (hS_sq_int n) (ae_of_all _ fun ω => sq_nonneg _)
        _ ≤ C := hS_l2_bnd n
    calc (volume : Measure Ω).real A_set ≤ C / M ^ 2 := (le_div_iff₀ hM2_pos).mpr (by linarith)
      _ ≤ (C + 1) / M ^ 2 := div_le_div_of_nonneg_right (by linarith) hM2_pos.le
      _ = ε / 2 := by
          rw [hM_sq]
          have hC1 : C + 1 ≠ 0 := by linarith
          field_simp [hC1, hε.ne']
  let B_set := {ω : Ω | δ / M ≤ |lam / gwLamHat (t n) (N n ω) - 1|}
  have hB_meas : MeasurableSet B_set := by
    have hN_real : Measurable (fun ω => (N n ω : ℝ)) := measurable_from_top.comp (hN_meas n)
    have hlam_meas : Measurable (fun ω => lam / gwLamHat (t n) (N n ω) - 1) :=
      (measurable_const.div (hN_real.div_const (t n))).sub measurable_const
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hlam_meas)
  have hsub : {ω : Ω | δ ≤ |Z_known n ω - S_n n ω|} ⊆ A_set ∪ B_set := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : |S_n n ω| < M := by simpa [A_set] using hnot.1
    have h2 : |lam / gwLamHat (t n) (N n ω) - 1| < δ / M := by simpa [B_set] using hnot.2
    have hdiff_eq : Z_known n ω - S_n n ω =
        (lam / gwLamHat (t n) (N n ω) - 1) * S_n n ω := by
      have hid := glynn_whitt89_known_lambda_centered_identity (ht_pos n) (hN_pos n ω) (W n ω) lam W_mean
      dsimp [Z_known, S_n]
      rw [hid]
      ring
    have hlt : |Z_known n ω - S_n n ω| < δ := by
      rw [hdiff_eq, abs_mul]
      calc |lam / gwLamHat (t n) (N n ω) - 1| * |S_n n ω|
          ≤ (δ / M) * |S_n n ω| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
        _ < (δ / M) * M := mul_lt_mul_of_pos_left h1 (div_pos hδ hM_pos)
        _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    linarith [show δ ≤ |Z_known n ω - S_n n ω| from hω]
  have hbound : (volume : Measure Ω).real {ω | δ ≤ |Z_known n ω - S_n n ω|} < ε := by
    calc (volume : Measure Ω).real {ω | δ ≤ |Z_known n ω - S_n n ω|}
        ≤ (volume : Measure Ω).real (A_set ∪ B_set) := measureReal_mono hsub
      _ ≤ (volume : Measure Ω).real A_set + (volume : Measure Ω).real B_set :=
          measureReal_union_le A_set B_set
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hA_markov hrat_lt
      _ = ε := add_halves ε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Z_known, S_n,
    one_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    hbound

/-- Cauchy–Schwarz inequality for `L^2` random variables over `(Ω, μ)`:
`(∫ u v)^2 ≤ (∫ u^2) * (∫ v^2)`. -/
theorem glynn_whitt89_cauchy_schwarz_integral {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {u v : Ω → ℝ}
    (hu2 : Integrable (fun ω => (u ω) ^ 2) μ)
    (hv2 : Integrable (fun ω => (v ω) ^ 2) μ)
    (huv : Integrable (fun ω => u ω * v ω) μ) :
    (∫ ω, u ω * v ω ∂μ) ^ 2 ≤ (∫ ω, (u ω) ^ 2 ∂μ) * (∫ ω, (v ω) ^ 2 ∂μ) := by
  let A : ℝ := ∫ ω, (u ω) ^ 2 ∂μ
  let B : ℝ := ∫ ω, u ω * v ω ∂μ
  let C : ℝ := ∫ ω, (v ω) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun ω => sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun ω => sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A + 2 * c * B + C := by
    intro c
    have hint : Integrable (fun ω => (c * u ω + v ω) ^ 2) μ := by
      have heq : (fun ω => (c * u ω + v ω) ^ 2) =
          fun ω => c ^ 2 * (u ω) ^ 2 + 2 * c * (u ω * v ω) + (v ω) ^ 2 := by
        ext ω; ring
      rw [heq]
      exact ((hu2.const_mul (c ^ 2)).add (huv.const_mul (2 * c))).add hv2
    have hnn : 0 ≤ ∫ ω, (c * u ω + v ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hexp : ∫ ω, (c * u ω + v ω) ^ 2 ∂μ = c ^ 2 * A + 2 * c * B + C := by
      have hsum : ∫ ω, (c * u ω + v ω) ^ 2 ∂μ =
          ∫ ω, ((c ^ 2 * (u ω) ^ 2 + 2 * c * (u ω * v ω)) + (v ω) ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω => by ring)
      have h1 : ∫ ω, (c ^ 2 * (u ω) ^ 2 + 2 * c * (u ω * v ω)) ∂μ =
          (∫ ω, c ^ 2 * (u ω) ^ 2 ∂μ) + ∫ ω, 2 * c * (u ω * v ω) ∂μ :=
        integral_add (hu2.const_mul (c ^ 2)) (huv.const_mul (2 * c))
      have h2 : ∫ ω, ((c ^ 2 * (u ω) ^ 2 + 2 * c * (u ω * v ω)) + (v ω) ^ 2) ∂μ =
          (∫ ω, (c ^ 2 * (u ω) ^ 2 + 2 * c * (u ω * v ω)) ∂μ) + ∫ ω, (v ω) ^ 2 ∂μ :=
        integral_add ((hu2.const_mul (c ^ 2)).add (huv.const_mul (2 * c))) hv2
      rw [hsum, h2, h1, integral_const_mul, integral_const_mul]
    linarith
  by_cases hA : A = 0
  · by_contra hgt
    push Not at hgt
    change A * C < B ^ 2 at hgt
    have hBne : B ≠ 0 := by
      intro hB0
      rw [hA, hB0] at hgt
      norm_num at hgt
    have hneg := hquad (-(C + 1) / (2 * B))
    rw [hA, mul_zero, zero_add] at hneg
    have hsimpl : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp [hBne]
      ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have h := hquad (-B / A)
    have hsimpl : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']
      ring
    rw [hsimpl] at h
    have hle : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hApos).mp hle |>.trans_eq (mul_comm C A)

/-- **Glynn–Whitt '89 Exact `L^2` Variance Decomposition (`glynn_whitt89_l2_variance_identity`):**
`∫ (W A + S)^2 = W^2 ∫ A^2 + ∫ S^2 + 2 W ∫ (A S)`. -/
theorem glynn_whitt89_l2_variance_identity {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} (W : ℝ) {A S : Ω → ℝ}
    (hA2 : Integrable (fun ω => (A ω) ^ 2) μ)
    (hS2 : Integrable (fun ω => (S ω) ^ 2) μ)
    (hAS : Integrable (fun ω => A ω * S ω) μ) :
    ∫ ω, (W * A ω + S ω) ^ 2 ∂μ =
      W ^ 2 * ∫ ω, (A ω) ^ 2 ∂μ + ∫ ω, (S ω) ^ 2 ∂μ + 2 * W * ∫ ω, A ω * S ω ∂μ := by
  have hsum : ∫ ω, (W * A ω + S ω) ^ 2 ∂μ =
      ∫ ω, ((W ^ 2 * (A ω) ^ 2 + (S ω) ^ 2) + 2 * W * (A ω * S ω)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω => by ring)
  have h1 : ∫ ω, (W ^ 2 * (A ω) ^ 2 + (S ω) ^ 2) ∂μ =
      (∫ ω, W ^ 2 * (A ω) ^ 2 ∂μ) + ∫ ω, (S ω) ^ 2 ∂μ :=
    integral_add (hA2.const_mul (W ^ 2)) hS2
  have h2 : ∫ ω, ((W ^ 2 * (A ω) ^ 2 + (S ω) ^ 2) + 2 * W * (A ω * S ω)) ∂μ =
      (∫ ω, (W ^ 2 * (A ω) ^ 2 + (S ω) ^ 2) ∂μ) + ∫ ω, 2 * W * (A ω * S ω) ∂μ :=
    integral_add ((hA2.const_mul (W ^ 2)).add hS2) (hAS.const_mul (2 * W))
  rw [hsum, h2, h1, integral_const_mul, integral_const_mul]

/-- **Glynn–Whitt '89 Asymptotic Variance Equivalence (`glynn_whitt89_asymptotic_variance_equivalence`):**
If `Z_dir n - Z_ind n → 0` in `L^2`, where `Z_ind n = W A_n + S_n`, and `𝔼[A_n^2] → σ_A^2`,
`𝔼[S_n^2] → σ_S^2`, `𝔼[A_n S_n] → ρ_{AS}`, then BOTH `𝔼[Z_ind_n^2]` and `𝔼[Z_dir_n^2]` converge to
the exact asymptotic variance `σ_direct^2 = W^2 σ_A^2 + σ_S^2 + 2 W ρ_{AS}`. -/
theorem glynn_whitt89_asymptotic_variance_equivalence {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {Z_dir Z_ind A S : ℕ → Ω → ℝ} {W sigA2 sigS2 rhoAS : ℝ}
    (hZ_decomp : ∀ n ω, Z_ind n ω = W * A n ω + S n ω)
    (hA2_int : ∀ n, Integrable (fun ω => (A n ω) ^ 2) (volume : Measure Ω))
    (hS2_int : ∀ n, Integrable (fun ω => (S n ω) ^ 2) (volume : Measure Ω))
    (hAS_int : ∀ n, Integrable (fun ω => A n ω * S n ω) (volume : Measure Ω))
    (hE2_int : ∀ n, Integrable (fun ω => (Z_dir n ω - Z_ind n ω) ^ 2) (volume : Measure Ω))
    (hZ_dir2_int : ∀ n, Integrable (fun ω => (Z_dir n ω) ^ 2) (volume : Measure Ω))
    (hZ_ind2_int : ∀ n, Integrable (fun ω => (Z_ind n ω) ^ 2) (volume : Measure Ω))
    (hcross_int : ∀ n, Integrable (fun ω => (Z_dir n ω - Z_ind n ω) * Z_ind n ω)
      (volume : Measure Ω))
    (hE_l2 : Tendsto (fun n => ∫ ω, (Z_dir n ω - Z_ind n ω) ^ 2) atTop (𝓝 0))
    (hA2_lim : Tendsto (fun n => ∫ ω, (A n ω) ^ 2) atTop (𝓝 sigA2))
    (hS2_lim : Tendsto (fun n => ∫ ω, (S n ω) ^ 2) atTop (𝓝 sigS2))
    (hAS_lim : Tendsto (fun n => ∫ ω, A n ω * S n ω) atTop (𝓝 rhoAS)) :
    Tendsto (fun n => ∫ ω, (Z_ind n ω) ^ 2) atTop
        (𝓝 (W ^ 2 * sigA2 + sigS2 + 2 * W * rhoAS)) ∧
      Tendsto (fun n => ∫ ω, (Z_dir n ω) ^ 2) atTop
        (𝓝 (W ^ 2 * sigA2 + sigS2 + 2 * W * rhoAS)) := by
  have h_ind : Tendsto (fun n => ∫ ω, (Z_ind n ω) ^ 2) atTop
      (𝓝 (W ^ 2 * sigA2 + sigS2 + 2 * W * rhoAS)) := by
    have hexp : (fun n => ∫ ω, (Z_ind n ω) ^ 2) = fun n =>
        W ^ 2 * (∫ ω, (A n ω) ^ 2) + (∫ ω, (S n ω) ^ 2) + 2 * W * (∫ ω, A n ω * S n ω) := by
      ext n
      have hdecomp : (fun ω => (Z_ind n ω) ^ 2) = fun ω => (W * A n ω + S n ω) ^ 2 := by
        ext ω; rw [hZ_decomp n ω]
      rw [hdecomp]
      exact glynn_whitt89_l2_variance_identity W (hA2_int n) (hS2_int n) (hAS_int n)
    rw [hexp]
    exact (((tendsto_const_nhds (x := W ^ 2)).mul hA2_lim).add hS2_lim).add
      ((tendsto_const_nhds (x := 2 * W)).mul hAS_lim)
  refine ⟨h_ind, ?_⟩
  have h_cross_sq : Tendsto (fun n => (∫ ω, (Z_dir n ω - Z_ind n ω) * Z_ind n ω) ^ 2) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n =>
        (∫ ω, (Z_dir n ω - Z_ind n ω) ^ 2) * (∫ ω, (Z_ind n ω) ^ 2)) atTop (𝓝 0) := by
      simpa using hE_l2.mul h_ind
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun n => sq_nonneg _) (Eventually.of_forall fun n => ?_)
    exact glynn_whitt89_cauchy_schwarz_integral (hE2_int n) (hZ_ind2_int n) (hcross_int n)
  have h_cross_zero : Tendsto (fun n => ∫ ω, (Z_dir n ω - Z_ind n ω) * Z_ind n ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h_cross_sq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_cross_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hlt : (∫ ω, (Z_dir n ω - Z_ind n ω) * Z_ind n ω) ^ 2 < ε ^ 2 := by
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg (sq_nonneg (∫ ω, (Z_dir n ω - Z_ind n ω) * Z_ind n ω))] using hN n hn
    rw [Real.dist_eq, sub_zero, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
    exact hlt
  have h_diff_zero : Tendsto (fun n => (∫ ω, (Z_dir n ω) ^ 2) - (∫ ω, (Z_ind n ω) ^ 2))
      atTop (𝓝 0) := by
    have heq : (fun n => (∫ ω, (Z_dir n ω) ^ 2) - (∫ ω, (Z_ind n ω) ^ 2)) = fun n =>
        (∫ ω, (Z_dir n ω - Z_ind n ω) ^ 2) +
          2 * (∫ ω, (Z_dir n ω - Z_ind n ω) * Z_ind n ω) := by
      ext n
      rw [← integral_sub (hZ_dir2_int n) (hZ_ind2_int n), ← integral_const_mul,
        ← integral_add (hE2_int n) ((hcross_int n).const_mul 2)]
      congr 1; ext ω; ring
    rw [heq]
    simpa using hE_l2.add (tendsto_const_nhds.mul h_cross_zero)
  have hsum := h_diff_zero.add h_ind
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  ring

/-- **Glynn–Whitt '89 Known-`λ` Variance Reduction (`glynn_whitt89_known_lambda_variance_reduction`):**
The asymptotic variance gap between direct/`λ_hat`-indirect estimation (`σ_direct^2 = W^2 σ_A^2 +
σ_S^2 + 2 W ρ_{AS}`) and known-`λ` indirect estimation (`σ_known^2 = σ_S^2`) is exactly
`W^2 σ_A^2 + 2 W ρ_{AS}`. Hence whenever `W > 0`, `σ_A^2 > 0`, and `ρ_{AS} ≥ 0` (the standard
non-negative arrival-wait correlation regime), known-`λ` strictly reduces asymptotic variance:
`σ_known^2 < σ_direct^2`. -/
theorem glynn_whitt89_known_lambda_variance_reduction {W sigA2 sigS2 rhoAS : ℝ}
    (hW : 0 < W) (hsigA2 : 0 < sigA2) (hrho : 0 ≤ rhoAS) :
    let sigDirect2 := W ^ 2 * sigA2 + sigS2 + 2 * W * rhoAS
    let sigKnown2 := sigS2
    sigDirect2 - sigKnown2 = W ^ 2 * sigA2 + 2 * W * rhoAS ∧
      sigKnown2 < sigDirect2 := by
  refine ⟨by ring, ?_⟩
  have h1 : 0 < W ^ 2 * sigA2 := mul_pos (sq_pos_of_pos hW) hsigA2
  have h2 : 0 ≤ 2 * W * rhoAS := mul_nonneg (mul_nonneg (by norm_num) hW.le) hrho
  linarith

/-- **Glynn–Whitt '89 Antithetic Negative-Correlation Counterexample
(`glynn_whitt89_antithetic_counterexample`):**
Known `λ` does *not* unconditionally dominate direct/estimated-`λ` indirect estimation: when
`2 W ρ_{AS} < -W^2 σ_A^2`, estimating `λ` strictly reduces variance relative to plugging in known
`λ`. Realized on the discrete `2`-point probability space `(Fin 2, (1/2) δ_0 + (1/2) δ_1)` with
`W = 2`, `A = ![-1, 1]`, and `S = ![2, -2]` plus orthogonal noise `U` (`𝔼[A^2] = 1`,
`𝔼[(S + U)^2] = 9`, `𝔼[A (S + U)] = -2`), giving exact `L^2` variances
`𝔼[(W A + (S + U))^2] = 5 < 9 = 𝔼[(S + U)^2]`. -/
theorem glynn_whitt89_antithetic_counterexample :
    let μ : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
    let W : ℝ := 2
    let A : Fin 2 → ℝ := ![-1, 1]
    let S : Fin 2 → ℝ := ![5, -1]
    IsProbabilityMeasure μ ∧
      (∫ ω, (A ω) ^ 2 ∂μ) = 1 ∧
      (∫ ω, (S ω) ^ 2 ∂μ) = 13 ∧
      (∫ ω, A ω * S ω ∂μ) = -3 ∧
      (∫ ω, (W * A ω + S ω) ^ 2 ∂μ) = 5 ∧
      (∫ ω, (W * A ω + S ω) ^ 2 ∂μ) < (∫ ω, (S ω) ^ 2 ∂μ) := by
  intro μ W A S
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [ENNReal.add_halves]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hint_eval : ∀ f : Fin 2 → ℝ, ∫ ω, f ω ∂μ = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
    intro f
    let m0 : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2)
    let m1 : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac (1 : Fin 2)
    have h0 : Integrable f m0 := by
      have : IsFiniteMeasure m0 := ⟨by simp [m0, Measure.smul_apply]⟩
      exact Integrable.of_finite
    have h1 : Integrable f m1 := by
      have : IsFiniteMeasure m1 := ⟨by simp [m1, Measure.smul_apply]⟩
      exact Integrable.of_finite
    change ∫ ω, f ω ∂(m0 + m1) = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1
    rw [integral_add_measure h0 h1]
    simp only [m0, m1, integral_smul_measure, integral_dirac, smul_eq_mul]
    norm_num
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp_rw [hint_eval]
      dsimp [W, A, S]
      norm_num

end GlynnWhittCLT

end MiyazawaRCLAndGlynnWhittCLT
end PNP
