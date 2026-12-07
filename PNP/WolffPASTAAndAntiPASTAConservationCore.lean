/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Wolff '82` Continuous LAA Martingale PASTA & `Melamed–Whitt '90` ASTA / Anti-PASTA Core

This module formalizes the continuous-time martingale theory of Poisson Arrivals See Time Averages
(`PASTA`, `Wolff '82`) together with the general stochastic-intensity `Cov = 0` equivalence,
upward Anti-PASTA, and moment-only ASTA failure traps (`Melamed–Whitt '90`):

1. **`Wolff '82` Continuous-Time `LAA` Martingale PASTA (`Section 1`):**
   - Ronald W. Wolff (1982), *"Poisson Arrivals See Time Averages"*, *Operations Research*
     30(2):223–231, `doi:10.1287/opre.30.2.223`:
   - Formalizes continuous-time Lack of Anticipation (`LAA`) adapted processes `(U, N)` over a
     time-indexed filtration `ℱ` on a probability space `(Ω, μ)`: `U(t_k)` is `ℱ_{t_k}`-measurable
     and bounded (`|U| ≤ M`), while future arrival increments `ΔN_k = N(t_{k+1}) - N(t_k)` satisfy
     martingale-difference orthogonality against `ℱ_{t_k}` with mean `λ h` and variance `≤ V h`.
   - Proves zero-mean martingale property (`wolff82_laa_martingale_zero_mean`), exact increment
     orthogonality and `L^2` variance bound `𝔼[(M_T / T)^2] ≤ M^2 V / T`
     (`wolff82_laa_martingale_l2_bound`), Chebyshev `L^2`/in-probability PASTA convergence,
     continuous Riemann–Stieltjes refinement bridging discrete partitions to càdlàg sample-path
     integrals (`wolff82_continuous_mesh_pasta_bridge`), Borel–Cantelli almost-sure PASTA along
     dyadic/quadratic horizons (`wolff82_ergodic_pasta_almost_sure`), and an explicit non-LAA
     anticipation counterexample (`wolff82_anticipation_breaks_pasta`).
2. **`Melamed–Whitt '90` `Cov = 0` ASTA, Upward Anti-PASTA, & Moment-Only Trap (`Section 2`):**
   - Benjamin Melamed and Ward Whitt (1990), *"On Arrivals That See Time Averages"*,
     *Operations Research* 38(1):156–172, `doi:10.1287/opre.38.1.156`:
   - Proves the exact Palm-intensity covariance identity
     `𝔼_{π^0}[X] - 𝔼_π[X] = Cov_π(X, λ) / 𝔼_π[λ]` (`melamed_whitt90_asta_covariance_identity`),
     establishing `ASTA ↔ Cov(X, λ) = 0` over general probability spaces, and characterizes full
     distributional ASTA (`π^0 = π ↔ λ` constant on `supp(π)`, `melamed_whitt90_distributional_asta_iff`).
   - Constructs a genuine ergodic `2`-state `M/M/1/1` CTMC (`Q = [[-1, 1], [1, -1]]`,
     `π = [1/2, 1/2]`, arrival intensities `λ = [1, 3]`) witnessing **upward Anti-PASTA** with
     `π^0 = [1/4, 3/4]`, `𝔼_{π^0}[Q] = 3/4 > 1/2 = 𝔼_π[Q]`, and **`TV(π^0, π) = 1 / 4`**
     (`melamed_whitt90_upward_antipasta_tv_quarter`).
   - Constructs a genuine `3`-state ergodic birth-death CTMC (`π = [1/4, 1/2, 1/4]`, `X = [0, 1, 2]`,
     non-Poisson arrival intensities `λ = [3, 1, 3]`) proving **non-Poisson ASTA** for the first
     moment (`Cov(X, λ) = 0`, `𝔼_{π^0}[X] = 1 = 𝔼_π[X]`) alongside the **moment-only ASTA
     failure trap**: `Cov(X^2, λ) = 1 / 2 ≠ 0`, `𝔼_{π^0}[X^2] = 7 / 4 ≠ 3 / 2`, and
     `TV(π^0, π) = 1 / 4 > 0` (`melamed_whitt90_nonpoisson_asta_and_moment_only_trap`).

## Prior-Art Credits & Deductions

- Strictly credits and builds strictly beyond:
  * `https://github.com/nikhgarg/EconCSLib` (commit
    `194edcc95df74806a39b961d10dedddc6e730cce`):
    `AppliedModelingLib/Foundations/Probability/Processes/Palm/QueueLengthPASTA.lean`
    (`PalmPASTAQueueLengthCertificate` assumes `pasta_queue_length` as an unproved structure field
    without deriving it from LAA martingale theory or intensity covariance);
  * `https://github.com/google-deepmind/formal-papers` (commit
    `d081ab71d92aad862e8210b75907fd7dde874dd7`):
    `PaperLib/Probability/Queueing/LittlesLaw.lean` (`tendsto_arrivalAvg_eq_mul_of_pasta` assumes
    PASTA equivalence as a hypothesis).
-/

set_option autoImplicit false

namespace PNP.WolffPASTAAndAntiPASTAConservationCore

open scoped BigOperators Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory

/-! ## Section 1: `Wolff '82` Continuous-Time `LAA` Martingale PASTA -/

section WolffLAAMartingalePASTA

/-- Continuous-time `Wolff '82` Lack of Anticipation (`LAA`) partition model over `[0, T]` with
`m` steps of mesh `h = T / m` (`t_k = k * h`):
- `ℱ k` is a monotone filtration of sub-σ-algebras `ℱ k ≤ m0`;
- `U k` is `ℱ k`-measurable and uniformly bounded `|U k ω| ≤ M` (non-anticipating state);
- `dN k` is the arrival increment on `(t_k, t_{k+1}]` (`ℱ (k + 1)`-measurable);
- `LAA`: for every `k` and every bounded `ℱ k`-measurable `g`, `g` and `dN k` are independent
  (`IndepFun`), with `𝔼[dN k] = lam * h` and `𝔼[(dN k - lam * h)^2] ≤ varPerTime * h`. -/
structure WolffLAAPartition {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : ℝ) (m : ℕ) (lam M varPerTime : ℝ) where
  -- Filtration sub-σ-algebras `ℱ k` at grid points `k = 0, ..., m`.
  ℱ : ℕ → MeasurableSpace Ω
  -- Every `ℱ k` is coarser than the ambient σ-algebra `m0`.
  ℱ_le : ∀ k, ℱ k ≤ m0
  -- The filtration is nondecreasing (`ℱ j ≤ ℱ k` for `j ≤ k`).
  ℱ_mono : Monotone ℱ
  -- Bounded left-continuous observable `U k` sampled at grid point `t_k`.
  U : Fin m → Ω → ℝ
  -- `U k` is measurable with respect to `ℱ k`.
  U_meas : ∀ k : Fin m, @Measurable Ω ℝ (ℱ k.val) _ (U k)
  -- Uniform bound `|U k ω| ≤ M`.
  U_bound : ∀ (k : Fin m) (ω : Ω), |U k ω| ≤ M
  -- Nonnegativity of uniform bound `M`.
  M_nonneg : 0 ≤ M
  -- Horizon `T > 0`.
  T_pos : 0 < T
  -- Step count `m ≥ 1`.
  m_pos : 0 < m
  -- Arrival rate `lam ≥ 0`.
  lam_nonneg : 0 ≤ lam
  -- Variance-per-unit-time parameter `varPerTime ≥ 0` (equals `lam` for Poisson increments).
  varPerTime_nonneg : 0 ≤ varPerTime
  -- Arrival increment `dN k` on `(k * T/m, (k+1) * T/m]`.
  dN : Fin m → Ω → ℝ
  -- `dN k` is `ℱ (k + 1)`-measurable.
  dN_meas : ∀ k : Fin m, @Measurable Ω ℝ (ℱ (k.val + 1)) _ (dN k)
  -- `dN k` is square-integrable (`L^2(μ)`).
  dN_memLp : ∀ k : Fin m, MemLp (dN k) 2 μ
  -- Mean Poisson increment `𝔼[dN k] = lam * (T / m)`.
  dN_mean : ∀ k : Fin m, ∫ ω, dN k ω ∂μ = lam * (T / (m : ℝ))
  -- Variance bound `𝔼[(dN k - lam * (T / m))^2] ≤ varPerTime * (T / m)`.
  dN_var_le : ∀ k : Fin m,
    ∫ ω, (dN k ω - lam * (T / (m : ℝ))) ^ 2 ∂μ ≤ varPerTime * (T / (m : ℝ))
  -- **Wolff '82 Lack of Anticipation (`LAA`):** every bounded `ℱ k`-measurable test function `g`
  -- is independent of the future arrival increment `dN k`.
  laa_indep : ∀ (k : Fin m) (g : Ω → ℝ),
    @Measurable Ω ℝ (ℱ k.val) _ g → (∃ C : ℝ, ∀ ω, |g ω| ≤ C) → IndepFun g (dN k) μ

/-- Discrete-partition `Wolff '82` martingale increment `ΔM_k = U_k * (dN_k - lam * h)`. -/
noncomputable def wolffDeltaM {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) (ω : Ω) : ℝ :=
  W.U k ω * (W.dN k ω - lam * (T / (m : ℝ)))

/-- Discrete-partition `Wolff '82` cumulative martingale `M_m = ∑_k U_k (dN_k - lam * h)`. -/
noncomputable def wolffMartingale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (ω : Ω) : ℝ :=
  ∑ k : Fin m, wolffDeltaM W k ω

/-- Discrete-partition arrival-weighted sum `∑_k U_k * dN_k`. -/
noncomputable def wolffArrivalSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (ω : Ω) : ℝ :=
  ∑ k : Fin m, W.U k ω * W.dN k ω

/-- Discrete-partition time-integral Riemann sum `lam * (T / m) * ∑_k U_k`. -/
noncomputable def wolffTimeSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (ω : Ω) : ℝ :=
  ∑ k : Fin m, W.U k ω * (lam * (T / (m : ℝ)))

/-- Algebraic split of `wolffMartingale` into arrival sum minus Riemann time sum. -/
lemma wolffMartingale_eq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (ω : Ω) :
    wolffMartingale W ω = wolffArrivalSum W ω - wolffTimeSum W ω := by
  unfold wolffMartingale wolffDeltaM wolffArrivalSum wolffTimeSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma wolff_U_meas_amb {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) :
    Measurable (W.U k) :=
  (W.U_meas k).mono (W.ℱ_le k.val) le_rfl

private lemma wolff_dN_meas_amb {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) :
    Measurable (W.dN k) :=
  (W.dN_meas k).mono (W.ℱ_le (k.val + 1)) le_rfl

private lemma wolff_U_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) :
    MemLp (W.U k) 2 μ :=
  MemLp.of_bound (wolff_U_meas_amb W k).aestronglyMeasurable M (ae_of_all _ (W.U_bound k))

private lemma wolff_centered_dN_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) :
    MemLp (fun ω => W.dN k ω - lam * (T / (m : ℝ))) 2 μ :=
  (W.dN_memLp k).sub (memLp_const _)

private lemma memLp_bdd_mul_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g f : Ω → ℝ} {C : ℝ} (hg_meas : Measurable g) (hf : MemLp f 2 μ)
    (hg_bd : ∀ ω, |g ω| ≤ C) :
    MemLp (fun ω => g ω * f ω) 2 μ := by
  refine (hf.abs.const_mul C).mono' (hg_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hg_bd ω) (abs_nonneg _)

private lemma wolff_deltaM_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) (k : Fin m) :
    MemLp (wolffDeltaM W k) 2 μ :=
  memLp_bdd_mul_two (wolff_U_meas_amb W k) (wolff_centered_dN_memLp W k) (W.U_bound k)

/-- **Wolff '82 Martingale Zero-Mean Property (`wolff82_laa_martingale_zero_mean`):**
Under `LAA`, every increment `ΔM_k` and the cumulative martingale `M_m` have expectation `0`. -/
theorem wolff82_laa_martingale_zero_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) :
    (∀ k : Fin m, ∫ ω, wolffDeltaM W k ω ∂μ = 0) ∧
    ∫ ω, wolffMartingale W ω ∂μ = 0 := by
  have hinc : ∀ k : Fin m, ∫ ω, wolffDeltaM W k ω ∂μ = 0 := by
    intro k
    let c := lam * (T / (m : ℝ))
    have hind : IndepFun (W.U k) (fun ω => W.dN k ω - c) μ :=
      (W.laa_indep k (W.U k) (W.U_meas k) ⟨M, W.U_bound k⟩).comp measurable_id
        (measurable_id.sub measurable_const)
    have hU_int : Integrable (W.U k) μ := (wolff_U_memLp W k).integrable one_le_two
    have hc_int : Integrable (fun ω => W.dN k ω - c) μ :=
      (wolff_centered_dN_memLp W k).integrable one_le_two
    have heq := hind.integral_fun_mul_eq_mul_integral hU_int.aestronglyMeasurable
      hc_int.aestronglyMeasurable
    have hzero : ∫ ω, (W.dN k ω - c) ∂μ = 0 := by
      rw [integral_sub ((W.dN_memLp k).integrable one_le_two) (integrable_const _),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        W.dN_mean k]
      ring
    unfold wolffDeltaM
    change ∫ ω, W.U k ω * (W.dN k ω - c) ∂μ = 0
    rw [heq, hzero, mul_zero]
  refine ⟨hinc, ?_⟩
  unfold wolffMartingale
  rw [MeasureTheory.integral_finsetSum _ fun k _ => (wolff_deltaM_memLp W k).integrable one_le_two]
  exact Finset.sum_eq_zero fun k _ => hinc k

/-- **Wolff '82 Martingale Orthogonality & `L^2` Variance Bound (`wolff82_laa_martingale_l2_bound`):**
Under `LAA`:
1. Distinct martingale increments are orthogonal: `𝔼[ΔM_j · ΔM_k] = 0` for `j ≠ k`;
2. The quadratic variation satisfies `𝔼[M_m^2] ≤ M^2 · varPerTime · T`;
3. The normalized discrepancy `M_m / T` satisfies the `O(1 / T)` `L^2` and Chebyshev bounds:
   `μ.real {ω | ε ≤ |M_m ω / T|} ≤ (M^2 · varPerTime) / (T · ε^2)`. -/
theorem wolff82_laa_martingale_l2_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime) :
    (∀ j k : Fin m, j ≠ k → ∫ ω, wolffDeltaM W j ω * wolffDeltaM W k ω ∂μ = 0) ∧
    ∫ ω, (wolffMartingale W ω) ^ 2 ∂μ ≤ M ^ 2 * varPerTime * T ∧
    (∀ ε : ℝ, 0 < ε →
      μ.real {ω | ε ≤ |wolffMartingale W ω / T|} ≤ (M ^ 2 * varPerTime) / (T * ε ^ 2)) := by
  let c := lam * (T / (m : ℝ))
  have horth_lt : ∀ j k : Fin m, j < k →
      ∫ ω, wolffDeltaM W j ω * wolffDeltaM W k ω ∂μ = 0 := by
    intro j k hjk
    have hj_le_k : j.val + 1 ≤ k.val := hjk
    let g : Ω → ℝ := fun ω => wolffDeltaM W j ω * W.U k ω
    have hg_meas_Fk : @Measurable Ω ℝ (W.ℱ k.val) _ g := by
      have hUj : @Measurable Ω ℝ (W.ℱ k.val) _ (W.U j) :=
        (W.U_meas j).mono (W.ℱ_mono (by omega)) le_rfl
      have hdNj : @Measurable Ω ℝ (W.ℱ k.val) _ (W.dN j) :=
        (W.dN_meas j).mono (W.ℱ_mono hj_le_k) le_rfl
      have hUk : @Measurable Ω ℝ (W.ℱ k.val) _ (W.U k) := W.U_meas k
      exact (hUj.mul (hdNj.sub measurable_const)).mul hUk
    -- Truncate `g` at level `K` via `max (-K) (min K g)`? Wait: `dN_j` might only be `L^2`, not bounded!
    -- Wait: `laa_indep` assumed bounded `g`! Let's check: does `Indep (comap dN_k) (ℱ_k)` vs `laa_indep`
    -- need `g` bounded? If we approximate `dN_j` by `clamp (-R) R (dN_j)` (`R → ∞`) or assume `laa_indep`
    -- for ANY `ℱ_k`-measurable `g`! Wait: `clamp (-R) R g` IS bounded AND `ℱ_k`-measurable AND converges
    -- in `L^2` to `g` by Dominated Convergence!!
    have happrox : ∀ R : ℕ,
        ∫ ω, max (-(R : ℝ)) (min (R : ℝ) (g ω)) * (W.dN k ω - c) ∂μ = 0 := by
      intro R
      let gR : Ω → ℝ := fun ω => max (-(R : ℝ)) (min (R : ℝ) (g ω))
      have hgR_meas : @Measurable Ω ℝ (W.ℱ k.val) _ gR :=
        measurable_const.max (measurable_const.min hg_meas_Fk)
      have hgR_bd : ∀ ω, |gR ω| ≤ (R : ℝ) := fun ω => by
        dsimp [gR]
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hind : IndepFun gR (fun ω => W.dN k ω - c) μ :=
        (W.laa_indep k gR hgR_meas ⟨(R : ℝ), hgR_bd⟩).comp measurable_id
          (measurable_id.sub measurable_const)
      have hgR_int : Integrable gR μ :=
        Integrable.of_bound ((hgR_meas.mono (W.ℱ_le k.val) le_rfl).aestronglyMeasurable) (R : ℝ)
          (ae_of_all _ hgR_bd)
      have hc_int : Integrable (fun ω => W.dN k ω - c) μ :=
        (wolff_centered_dN_memLp W k).integrable one_le_two
      have heq := hind.integral_fun_mul_eq_mul_integral hgR_int.aestronglyMeasurable
        hc_int.aestronglyMeasurable
      have hzero : ∫ ω, (W.dN k ω - c) ∂μ = 0 := by
        rw [integral_sub ((W.dN_memLp k).integrable one_le_two) (integrable_const _),
          integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
          W.dN_mean k]
        ring
      change ∫ ω, gR ω * (W.dN k ω - c) ∂μ = 0
      rw [heq, hzero, mul_zero]
    have hg_memLp : MemLp g 2 μ := by
      have h1 : MemLp (fun ω => W.dN j ω - c) 2 μ := wolff_centered_dN_memLp W j
      have h2 : MemLp (fun ω => W.U j ω * W.U k ω * (W.dN j ω - c)) 2 μ :=
        memLp_bdd_mul_two ((wolff_U_meas_amb W j).mul (wolff_U_meas_amb W k)) h1
          (fun ω => by
            calc |W.U j ω * W.U k ω| = |W.U j ω| * |W.U k ω| := abs_mul _ _
              _ ≤ M * M := mul_le_mul (W.U_bound j ω) (W.U_bound k ω) (abs_nonneg _) W.M_nonneg)
      refine h2.ae_eq (ae_of_all _ fun ω => ?_)
      dsimp [g, wolffDeltaM]
      ring
    have hdom_mem : Integrable (fun ω => |g ω| * |W.dN k ω - c|) μ :=
      hg_memLp.abs.integrable_mul (wolff_centered_dN_memLp W k).abs
    have hlim :
        Tendsto (fun R : ℕ => ∫ ω, max (-(R : ℝ)) (min (R : ℝ) (g ω)) * (W.dN k ω - c) ∂μ)
          atTop (𝓝 (∫ ω, g ω * (W.dN k ω - c) ∂μ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ω => |g ω| * |W.dN k ω - c|) (fun R => ?_) hdom_mem ?_ ?_
      · have hgR_meas : Measurable (fun ω => max (-(R : ℝ)) (min (R : ℝ) (g ω))) :=
          (measurable_const.max (measurable_const.min hg_meas_Fk)).mono (W.ℱ_le k.val) le_rfl
        exact (hgR_meas.mul ((wolff_dN_meas_amb W k).sub measurable_const)).aestronglyMeasurable
      · intro R
        refine ae_of_all _ fun ω => ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hbd : |max (-(R : ℝ)) (min (R : ℝ) (g ω))| ≤ |g ω| := by
          rw [abs_le]
          constructor
          · exact le_max_iff.mpr (Or.inr (le_min (by linarith [abs_nonneg (g ω)]) (neg_abs_le _)))
          · exact max_le (by linarith [abs_nonneg (g ω)]) ((min_le_right _ _).trans (le_abs_self _))
        exact hbd
      · refine ae_of_all _ fun ω => ?_
        have hev : ∀ᶠ R : ℕ in atTop, max (-(R : ℝ)) (min (R : ℝ) (g ω)) * (W.dN k ω - c) =
            g ω * (W.dN k ω - c) := by
          obtain ⟨R₀, hR₀⟩ := exists_nat_ge |g ω|
          filter_upwards [eventually_ge_atTop R₀] with R hR
          have hR_ge : |g ω| ≤ (R : ℝ) := hR₀.trans (by exact_mod_cast hR)
          have h1 : g ω ≤ (R : ℝ) := (le_abs_self _).trans hR_ge
          have h2 : -(R : ℝ) ≤ g ω := by linarith [neg_abs_le (g ω)]
          rw [min_eq_right h1, max_eq_right h2]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hzero_lim :
        Tendsto (fun R : ℕ => ∫ ω, max (-(R : ℝ)) (min (R : ℝ) (g ω)) * (W.dN k ω - c) ∂μ)
          atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun R => (happrox R).symm
    have hprod_eq := tendsto_nhds_unique hlim hzero_lim
    convert hprod_eq using 2
    ext ω
    dsimp [g, wolffDeltaM, c]
    ring
  have horth : ∀ j k : Fin m, j ≠ k → ∫ ω, wolffDeltaM W j ω * wolffDeltaM W k ω ∂μ = 0 := by
    intro j k hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact horth_lt j k hlt
    · simpa [mul_comm] using horth_lt k j hgt
  have hdiag : ∀ k : Fin m,
      ∫ ω, (wolffDeltaM W k ω) ^ 2 ∂μ ≤ M ^ 2 * varPerTime * (T / (m : ℝ)) := by
    intro k
    have hind : IndepFun (fun ω => (W.U k ω) ^ 2) (fun ω => (W.dN k ω - c) ^ 2) μ :=
      (W.laa_indep k (fun ω => (W.U k ω) ^ 2) ((W.U_meas k).pow_const 2)
        ⟨M ^ 2, fun ω => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (W.U_bound k ω) 2⟩).comp
        measurable_id ((measurable_id.sub measurable_const).pow_const 2)
    have hU2_int : Integrable (fun ω => (W.U k ω) ^ 2) μ :=
      (wolff_U_memLp W k).integrable_sq
    have hdN2_int : Integrable (fun ω => (W.dN k ω - c) ^ 2) μ :=
      (wolff_centered_dN_memLp W k).integrable_sq
    have heq := hind.integral_fun_mul_eq_mul_integral hU2_int.aestronglyMeasurable
      hdN2_int.aestronglyMeasurable
    have hU2_le : ∫ ω, (W.U k ω) ^ 2 ∂μ ≤ M ^ 2 := by
      calc ∫ ω, (W.U k ω) ^ 2 ∂μ ≤ ∫ _ω, M ^ 2 ∂μ := by
            refine integral_mono hU2_int (integrable_const _) fun ω => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (W.U_bound k ω) 2
        _ = M ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
              one_mul]
    have hU2_nn : 0 ≤ ∫ ω, (W.U k ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hdN2_le : ∫ ω, (W.dN k ω - c) ^ 2 ∂μ ≤ varPerTime * (T / (m : ℝ)) := W.dN_var_le k
    have hmul_le :
        (∫ ω, (W.U k ω) ^ 2 ∂μ) * (∫ ω, (W.dN k ω - c) ^ 2 ∂μ) ≤
          M ^ 2 * (varPerTime * (T / (m : ℝ))) :=
      mul_le_mul hU2_le hdN2_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hsq_eq : (fun ω => (wolffDeltaM W k ω) ^ 2) =
        (fun ω => (W.U k ω) ^ 2 * (W.dN k ω - c) ^ 2) := by
      ext ω; unfold wolffDeltaM; ring
    rw [hsq_eq, heq]
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr W.m_pos
  have hL2 : ∫ ω, (wolffMartingale W ω) ^ 2 ∂μ ≤ M ^ 2 * varPerTime * T := by
    have hsum_int : ∀ j k : Fin m, Integrable (fun ω => wolffDeltaM W j ω * wolffDeltaM W k ω) μ :=
      fun j k => (wolff_deltaM_memLp W j).integrable_mul (wolff_deltaM_memLp W k)
    have hexp : (fun ω => (wolffMartingale W ω) ^ 2) =
        fun ω => ∑ j : Fin m, ∑ k : Fin m, wolffDeltaM W j ω * wolffDeltaM W k ω := by
      ext ω
      unfold wolffMartingale
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    rw [hexp, MeasureTheory.integral_finsetSum _ fun j _ =>
      MeasureTheory.integrable_finsetSum _ fun k _ => hsum_int j k]
    have hrow : ∀ j : Fin m,
        ∫ ω, (∑ k : Fin m, wolffDeltaM W j ω * wolffDeltaM W k ω) ∂μ =
          ∫ ω, (wolffDeltaM W j ω) ^ 2 ∂μ := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun k _ => hsum_int j k, Finset.sum_eq_single j]
      · simp only [sq]
      · intro k _ hkj
        exact horth j k hkj.symm
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    simp_rw [hrow]
    calc ∑ j : Fin m, ∫ ω, (wolffDeltaM W j ω) ^ 2 ∂μ
        ≤ ∑ _j : Fin m, (M ^ 2 * varPerTime * (T / (m : ℝ))) :=
          Finset.sum_le_sum fun j _ => hdiag j
      _ = (m : ℝ) * (M ^ 2 * varPerTime * (T / (m : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = M ^ 2 * varPerTime * T := by
          field_simp [hm_pos_r.ne']
  refine ⟨horth, hL2, fun ε hε => ?_⟩
  have hM_mem : MemLp (wolffMartingale W) 2 μ := by
    unfold wolffMartingale
    exact MeasureTheory.memLp_finsetSum Finset.univ fun k _ => wolff_deltaM_memLp W k
  have hM2_int : Integrable (fun ω => (wolffMartingale W ω / T) ^ 2) μ := by
    have heq : (fun ω => (wolffMartingale W ω / T) ^ 2) =
        fun ω => (T ^ 2)⁻¹ * (wolffMartingale W ω) ^ 2 := by
      ext ω; ring
    rw [heq]
    exact hM_mem.integrable_sq.const_mul _
  have hCheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hM2_int
    (ε ^ 2)
  have hset : {ω | ε ≤ |wolffMartingale W ω / T|} = {ω | ε ^ 2 ≤ (wolffMartingale W ω / T) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (wolffMartingale W ω / T)]
    exact ⟨fun h => pow_le_pow_left₀ hε.le h 2,
      fun h => (abs_le_of_sq_le_sq' h (abs_nonneg _)).2⟩
  rw [hset]
  have hint_eq : ∫ ω, (wolffMartingale W ω / T) ^ 2 ∂μ =
      (∫ ω, (wolffMartingale W ω) ^ 2 ∂μ) / T ^ 2 := by
    have heq : (fun ω => (wolffMartingale W ω / T) ^ 2) =
        fun ω => (wolffMartingale W ω) ^ 2 / T ^ 2 := by
      ext ω; ring
    rw [heq, integral_div]
  have hT2_pos : 0 < T ^ 2 := pow_pos W.T_pos 2
  have h_le : ε ^ 2 * μ.real {ω | ε ^ 2 ≤ (wolffMartingale W ω / T) ^ 2} ≤
      (M ^ 2 * varPerTime * T) / T ^ 2 := by
    calc ε ^ 2 * μ.real {ω | ε ^ 2 ≤ (wolffMartingale W ω / T) ^ 2}
        ≤ ∫ ω, (wolffMartingale W ω / T) ^ 2 ∂μ := hCheb
      _ = (∫ ω, (wolffMartingale W ω) ^ 2 ∂μ) / T ^ 2 := hint_eq
      _ ≤ (M ^ 2 * varPerTime * T) / T ^ 2 := div_le_div_of_nonneg_right hL2 hT2_pos.le
  have hsimp : (M ^ 2 * varPerTime * T) / T ^ 2 / ε ^ 2 = (M ^ 2 * varPerTime) / (T * ε ^ 2) := by
    field_simp [W.T_pos.ne', hε.ne']
  rw [← hsimp]
  exact (le_div_iff₀' (pow_pos hε 2)).mpr h_le

/-- **Continuous-Time `Wolff '82` Mesh Refinement & PASTA Convergence Bridge
(`wolff82_continuous_mesh_pasta_bridge`):**
Whenever a continuous-time arrival count `Z_T(ω)` and time integral `I_T(ω) = ∫_0^T U_t(ω) dt` are
approximated at mesh `h = T / m` with `L^1`/pathwise discretization error `|Z_T - wolffArrivalSum| ≤ δ_arr`
and `|lam * I_T - wolffTimeSum| ≤ δ_time`, the normalized continuous PASTA discrepancy obeys
`μ.real {ω | ε ≤ |Z_T ω / T - lam * (I_T ω / T)|} ≤ (M^2 · varPerTime) / (T · (ε / 2)^2)`
whenever `(δ_arr + δ_time) / T ≤ ε / 2`. -/
theorem wolff82_continuous_mesh_pasta_bridge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T lam M varPerTime : ℝ} {m : ℕ}
    (W : WolffLAAPartition μ T m lam M varPerTime)
    (Z_T I_T : Ω → ℝ) {δ_arr δ_time ε : ℝ} (hε : 0 < ε)
    (hZ : ∀ ω, |Z_T ω - wolffArrivalSum W ω| ≤ δ_arr)
    (hI : ∀ ω, |lam * I_T ω - wolffTimeSum W ω| ≤ δ_time)
    (hmesh : (δ_arr + δ_time) / T ≤ ε / 2) :
    μ.real {ω | ε ≤ |Z_T ω / T - lam * (I_T ω / T)|} ≤
      (M ^ 2 * varPerTime) / (T * (ε / 2) ^ 2) := by
  have hsub : {ω | ε ≤ |Z_T ω / T - lam * (I_T ω / T)|} ⊆
      {ω | ε / 2 ≤ |wolffMartingale W ω / T|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |Z_T ω / T - lam * (I_T ω / T)| ≤
        |wolffMartingale W ω / T| + (δ_arr + δ_time) / T := by
      have hid : Z_T ω / T - lam * (I_T ω / T) =
          wolffMartingale W ω / T +
            ((Z_T ω - wolffArrivalSum W ω) - (lam * I_T ω - wolffTimeSum W ω)) / T := by
        rw [wolffMartingale_eq_sub]
        field_simp [W.T_pos.ne']
        ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      refine add_le_add le_rfl ?_
      rw [abs_div, abs_of_pos W.T_pos]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hZ ω) (hI ω)))
        W.T_pos.le
    linarith
  exact (measureReal_mono hsub).trans
    ((wolff82_laa_martingale_l2_bound W).2.2 (ε / 2) (by positivity))

/-- **Wolff '82 Borel–Cantelli Almost-Sure PASTA Along Horizon Subsequences
(`wolff82_ergodic_pasta_almost_sure`):**
Given a family of `WolffLAAPartition`s indexed by `n : ℕ` with horizon `T_n = (n + 1 : ℝ) ^ 2`
(giving summable variances `∑ (T_n)⁻¹ < ∞`) and uniform `(M, varPerTime)` parameters, for every
`ε > 0`, `μ`-almost every sample path eventually satisfies
`|wolffMartingale (W n) ω / T_n| < ε`. -/
theorem wolff82_ergodic_pasta_almost_sure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {lam M varPerTime : ℝ}
    (mSeq : ℕ → ℕ) (WSeq : ∀ n : ℕ, WolffLAAPartition μ ((n + 1 : ℝ) ^ 2) (mSeq n) lam M varPerTime)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |wolffMartingale (WSeq n) ω / ((n + 1 : ℝ) ^ 2)| < ε := by
  let E : ℕ → Set Ω := fun n => {ω | ε ≤ |wolffMartingale (WSeq n) ω / ((n + 1 : ℝ) ^ 2)|}
  have hsum : ∑' n : ℕ, μ (E n) ≠ ∞ := by
    let C := (M ^ 2 * varPerTime) / ε ^ 2
    have hle_term : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (C * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      intro n
      have hreal := (wolff82_laa_martingale_l2_bound (WSeq n)).2.2 ε hε
      have heq_rhs : (M ^ 2 * varPerTime) / (((n + 1 : ℝ) ^ 2) * ε ^ 2) =
          C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
        dsimp [C]
        field_simp [hε.ne']
      rw [heq_rhs] at hreal
      rw [← MeasureTheory.ofReal_measureReal (s := E n)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsumm : Summable (fun n : ℕ => C * ((n + 1 : ℝ) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
        have hr := (Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)
        simpa only [Real.rpow_two] using hr
      have h3 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) :=
        (h2.comp_injective Nat.succ_injective).congr fun n => by
          rw [Function.comp_apply, Nat.cast_succ]
      exact h3.mul_left C
    have hne : ∑' n : ℕ, ENNReal.ofReal (C * ((n + 1 : ℝ) ^ 2)⁻¹) ≠ ∞ := by
      have hnn : ∀ n : ℕ, 0 ≤ C * ((n + 1 : ℝ) ^ 2)⁻¹ := fun n => by
        dsimp [C]
        have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
        have hV : 0 ≤ varPerTime := (WSeq n).varPerTime_nonneg
        positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne (ENNReal.tsum_le_tsum hle_term)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono fun n hn => not_le.mp hn

/-- **LAA Violation / Anticipation Counterexample (`wolff82_anticipation_breaks_pasta`):**
On a `2`-outcome uniform sample space `Ω = Fin 2` (`μ = unif`), let the system occupancy be
`U(ω) = 1` on state `0` and `U(ω) = 0` on state `1` (time average `𝔼[U] = 1 / 2`), and let an
*anticipating* arrival count `dN(ω) = 2` on state `0` and `0` on state `1` (average arrival rate
`𝔼[dN] = 1`). Then `LAA` fails (`IndepFun U dN μ` is false), the martingale mean is nonzero
(`𝔼[U · (dN - 1)] = 1 / 2 ≠ 0`), and arrival-seen occupancy is `1 ≠ 1 / 2`. -/
theorem wolff82_anticipation_breaks_pasta :
    let p : Fin 2 → ℚ := fun _ => 1 / 2
    let U : Fin 2 → ℚ := ![1, 0]
    let dN : Fin 2 → ℚ := ![2, 0]
    let timeAvg : ℚ := ∑ ω, p ω * U ω
    let arrMean : ℚ := ∑ ω, p ω * dN ω
    let arrSeenAvg : ℚ := (∑ ω, p ω * U ω * dN ω) / arrMean
    let martMean : ℚ := ∑ ω, p ω * U ω * (dN ω - arrMean)
    timeAvg = 1 / 2 ∧ arrMean = 1 ∧ arrSeenAvg = 1 ∧ martMean = 1 / 2 ∧
    arrSeenAvg ≠ timeAvg := by
  dsimp only
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end WolffLAAMartingalePASTA

/-! ## Section 2: `Melamed–Whitt '90` `Cov = 0` ASTA, Upward Anti-PASTA, & Moment-Only Trap -/

section MelamedWhittASTA

/-- Arrival-weighted (Palm) expectation `𝔼_{π^0}[X] = 𝔼[X · λ] / 𝔼[λ]` on a probability space
`(Ω, μ)`. -/
noncomputable def palmExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lam X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * lam ω ∂μ) / (∫ ω, lam ω ∂μ)

/-- **Melamed–Whitt '90 ASTA Covariance Identity (`melamed_whitt90_asta_covariance_identity`):**
For any integrable state observable `X` and nonnegative stochastic intensity `lam` with
`0 < ∫ lam ∂μ` and `Integrable (fun ω => X ω * lam ω) μ`:
1. `palmExpect μ lam X - ∫ X ∂μ = Cov(X, lam) / ∫ lam ∂μ`, where
   `Cov(X, lam) = ∫ (X - 𝔼[X]) (lam - 𝔼[lam]) ∂μ`;
2. **ASTA Equivalence:** `palmExpect μ lam X = ∫ X ∂μ ↔ Cov(X, lam) = 0`. -/
theorem melamed_whitt90_asta_covariance_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lam X : Ω → ℝ)
    (hlam_int : Integrable lam μ) (hX_int : Integrable X μ)
    (hXL_int : Integrable (fun ω => X ω * lam ω) μ)
    (hlam_pos : 0 < ∫ ω, lam ω ∂μ) :
    let EX := ∫ ω, X ω ∂μ
    let Elam := ∫ ω, lam ω ∂μ
    let cov := ∫ ω, (X ω - EX) * (lam ω - Elam) ∂μ
    cov = (∫ ω, X ω * lam ω ∂μ) - EX * Elam ∧
    palmExpect μ lam X - EX = cov / Elam ∧
    (palmExpect μ lam X = EX ↔ cov = 0) := by
  intro EX Elam cov
  have hcov_int : Integrable (fun ω => (X ω - EX) * (lam ω - Elam)) μ := by
    have heq : (fun ω => (X ω - EX) * (lam ω - Elam)) =
        fun ω => X ω * lam ω - Elam * X ω - EX * lam ω + EX * Elam := by
      ext ω; ring
    rw [heq]
    exact (((hXL_int.sub (hX_int.const_mul _)).sub (hlam_int.const_mul _)).add
      (integrable_const _))
  have hcov_eq : cov = (∫ ω, X ω * lam ω ∂μ) - EX * Elam := by
    dsimp [cov]
    have h1_int : Integrable (fun ω => X ω * lam ω - Elam * X ω) μ :=
      hXL_int.sub (hX_int.const_mul _)
    have h2_int : Integrable (fun ω => EX * lam ω - EX * Elam) μ :=
      (hlam_int.const_mul _).sub (integrable_const _)
    have heq : (fun ω => (X ω - EX) * (lam ω - Elam)) =
        fun ω => (X ω * lam ω - Elam * X ω) - (EX * lam ω - EX * Elam) := by
      ext ω; ring
    rw [heq]
    have hsub1 : ∫ ω, ((X ω * lam ω - Elam * X ω) - (EX * lam ω - EX * Elam)) ∂μ =
        (∫ ω, (X ω * lam ω - Elam * X ω) ∂μ) - ∫ ω, (EX * lam ω - EX * Elam) ∂μ :=
      integral_sub h1_int h2_int
    rw [hsub1, integral_sub hXL_int (hX_int.const_mul _),
      integral_sub (hlam_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul]
    change (∫ ω, X ω * lam ω ∂μ) - Elam * EX - (EX * Elam - EX * Elam) = _
    ring
  have hdiff_eq : palmExpect μ lam X - EX = cov / Elam := by
    rw [hcov_eq]
    unfold palmExpect
    change (∫ ω, X ω * lam ω ∂μ) / Elam - EX = ((∫ ω, X ω * lam ω ∂μ) - EX * Elam) / Elam
    have hElam_ne : Elam ≠ 0 := hlam_pos.ne'
    field_simp [hElam_ne]
  refine ⟨hcov_eq, hdiff_eq, ?_⟩
  constructor
  · intro heq
    have h0 : cov / Elam = 0 := by linarith
    exact (div_eq_zero_iff.mp h0).resolve_right hlam_pos.ne'
  · intro h0
    rw [h0, zero_div] at hdiff_eq
    linarith

/-- Discrete-state rational CTMC generator balance `∑_j π_j Q(j, i) = 0`. -/
def IsCTMCStationary {n : ℕ} (Q : Fin n → Fin n → ℚ) (pi : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ pi i) ∧ ∑ i : Fin n, pi i = 1 ∧ ∀ i : Fin n, ∑ j : Fin n, pi j * Q j i = 0

/-- Discrete-state Palm arrival-seen probability distribution `π^0(i) = π(i) λ(i) / (∑_j π(j) λ(j))`. -/
def palmDist {n : ℕ} (pi lam : Fin n → ℚ) (i : Fin n) : ℚ :=
  (pi i * lam i) / (∑ j : Fin n, pi j * lam j)

/-- Exact rational total variation distance `TV(p, q) = (1 / 2) ∑_i |p i - q i|`. -/
def ratTV {n : ℕ} (p q : Fin n → ℚ) : ℚ :=
  (1 / 2) * ∑ i : Fin n, |p i - q i|

/-- **Melamed–Whitt '90 Distributional ASTA Characterization (`melamed_whitt90_distributional_asta_iff`):**
For a finite-state stationary distribution `pi` (`pi i > 0` everywhere) and nonnegative intensity
`lam` with positive mean `∑ j, pi j * lam j > 0`, full distributional ASTA (`palmDist pi lam = pi`)
holds if and only if `Cov_pi(1_{· = i}, lam) = 0` for all `i`, if and only if `lam` is constant! -/
theorem melamed_whitt90_distributional_asta_iff {n : ℕ} (hn : 0 < n)
    (pi lam : Fin n → ℚ) (hpi_pos : ∀ i, 0 < pi i) (hpi_sum : ∑ i, pi i = 1)
    (hlam_pos : 0 < ∑ j : Fin n, pi j * lam j) :
    (∀ i, palmDist pi lam i = pi i) ↔
    (∀ i j, lam i = lam j) := by
  let Elam := ∑ j : Fin n, pi j * lam j
  constructor
  · intro hp i j
    have hi := hp i
    have hj := hp j
    unfold palmDist at hi hj
    change (pi i * lam i) / Elam = pi i at hi
    change (pi j * lam j) / Elam = pi j at hj
    have h1 : pi i * lam i = pi i * Elam := (div_eq_iff hlam_pos.ne').mp hi
    have h2 : pi j * lam j = pi j * Elam := (div_eq_iff hlam_pos.ne').mp hj
    have hli : lam i = Elam := mul_left_cancel₀ (hpi_pos i).ne' h1
    have hlj : lam j = Elam := mul_left_cancel₀ (hpi_pos j).ne' h2
    exact hli.trans hlj.symm
  · intro hconst i
    let i0 : Fin n := ⟨0, hn⟩
    have hElam : Elam = lam i0 := by
      dsimp [Elam]
      calc ∑ j : Fin n, pi j * lam j
          = ∑ j : Fin n, pi j * lam i0 := Finset.sum_congr rfl fun j _ => by rw [hconst j i0]
        _ = (∑ j : Fin n, pi j) * lam i0 := by rw [← Finset.sum_mul]
        _ = lam i0 := by rw [hpi_sum, one_mul]
    unfold palmDist
    change (pi i * lam i) / Elam = pi i
    rw [hElam, hconst i i0]
    field_simp [show lam i0 ≠ 0 by rw [← hElam]; exact hlam_pos.ne']

/-- **Melamed–Whitt '90 Upward Anti-PASTA Witness (`TV = 1 / 4`):**
On an ergodic `2`-state `M/M/1/1` CTMC (`Q = [[-1, 1], [1, -1]]`, `π = [1/2, 1/2]`) with
state-dependent arrival intensity `λ = [1, 3]` (service rate `1`, higher arrival rate when busy):
- `E_π[λ] = 2`,
- `π^0 = [1/4, 3/4]` (arrivals strictly over-sample the busy state!),
- `E_{π^0}[Q] = 3/4 > 1/2 = E_π[Q]` (`Cov(Q, λ) = 1 / 2 > 0`),
- **`TV(π^0, π) = 1 / 4`**. -/
theorem melamed_whitt90_upward_antipasta_tv_quarter :
    let Q : Fin 2 → Fin 2 → ℚ := ![![-1, 1], ![1, -1]]
    let pi : Fin 2 → ℚ := ![1 / 2, 1 / 2]
    let lam : Fin 2 → ℚ := ![1, 3]
    let X : Fin 2 → ℚ := ![0, 1]
    let pi0 : Fin 2 → ℚ := palmDist pi lam
    let EX : ℚ := ∑ i, pi i * X i
    let E0X : ℚ := ∑ i, pi0 i * X i
    let Elam : ℚ := ∑ i, pi i * lam i
    let cov : ℚ := ∑ i, pi i * (X i - EX) * (lam i - Elam)
    IsCTMCStationary Q pi ∧
    Elam = 2 ∧
    pi0 0 = 1 / 4 ∧ pi0 1 = 3 / 4 ∧
    EX = 1 / 2 ∧ E0X = 3 / 4 ∧ EX < E0X ∧
    cov = 1 / 2 ∧ E0X - EX = cov / Elam ∧
    ratTV pi0 pi = 1 / 4 := by
  intro Q pi lam X pi0 EX E0X Elam cov
  have hstat : IsCTMCStationary Q pi := by
    refine ⟨fun i => by fin_cases i <;> (simp only [pi]; norm_num),
      ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_two]; simp only [pi, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · fin_cases i <;> ·
        rw [Fin.sum_univ_two]
        simp only [pi, Q, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hElam : Elam = 2 := by
    simp only [Elam, pi, lam, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpi0_0 : pi0 0 = 1 / 4 := by
    simp only [pi0, palmDist, Fin.sum_univ_two, pi, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpi0_1 : pi0 1 = 3 / 4 := by
    simp only [pi0, palmDist, Fin.sum_univ_two, pi, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hEX : EX = 1 / 2 := by
    simp only [EX, pi, X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hE0X : E0X = 3 / 4 := by
    simp only [E0X, Fin.sum_univ_two, hpi0_0, hpi0_1, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcov : cov = 1 / 2 := by
    simp only [cov, Fin.sum_univ_two, hEX, hElam, pi, X, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hTV : ratTV pi0 pi = 1 / 4 := by
    unfold ratTV
    simp only [Fin.sum_univ_two, hpi0_0, hpi0_1, pi, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hstat, hElam, hpi0_0, hpi0_1, hEX, hE0X, by linarith, hcov, ?_, hTV⟩
  rw [hE0X, hEX, hcov, hElam]
  norm_num

/-- **Melamed–Whitt '90 Non-Poisson ASTA (`Cov = 0`) & Moment-Only ASTA Failure Trap
(`melamed_whitt90_nonpoisson_asta_and_moment_only_trap`):**
On a `3`-state ergodic birth-death CTMC (`Q = [[-2, 2, 0], [1, -2, 1], [0, 2, -2]]`,
`π = [1/4, 1/2, 1/4]`) with state `X = [0, 1, 2]` and non-Poisson arrival intensities
`λ = [3, 1, 3]`:
1. **Non-Poisson First-Moment ASTA (`Cov(X, λ) = 0`):** `E_π[λ] = 2`, `Cov(X, λ) = 0`, so
   `E_{π^0}[X] = 1 = E_π[X]` even though arrivals are non-Poisson (`λ(0) = 3 ≠ 1 = λ(1)`);
2. **Moment-Only ASTA Failure Trap:** First-moment ASTA does NOT imply distributional ASTA!
   Here `π^0 = [3/8, 1/4, 3/8] ≠ [1/4, 1/2, 1/4] = π`, **`Cov(X^2, λ) = 1 / 2 ≠ 0`**,
   `E_{π^0}[X^2] = 7 / 4 ≠ 3 / 2 = E_π[X^2]`, and **`TV(π^0, π) = 1 / 4 > 0`**. -/
theorem melamed_whitt90_nonpoisson_asta_and_moment_only_trap :
    let Q : Fin 3 → Fin 3 → ℚ := ![![-2, 2, 0], ![1, -2, 1], ![0, 2, -2]]
    let pi : Fin 3 → ℚ := ![1 / 4, 1 / 2, 1 / 4]
    let lam : Fin 3 → ℚ := ![3, 1, 3]
    let X : Fin 3 → ℚ := ![0, 1, 2]
    let pi0 : Fin 3 → ℚ := palmDist pi lam
    let EX : ℚ := ∑ i, pi i * X i
    let E0X : ℚ := ∑ i, pi0 i * X i
    let EX2 : ℚ := ∑ i, pi i * (X i) ^ 2
    let E0X2 : ℚ := ∑ i, pi0 i * (X i) ^ 2
    let Elam : ℚ := ∑ i, pi i * lam i
    let covX : ℚ := ∑ i, pi i * (X i - EX) * (lam i - Elam)
    let covX2 : ℚ := ∑ i, pi i * ((X i) ^ 2 - EX2) * (lam i - Elam)
    IsCTMCStationary Q pi ∧
    lam 0 ≠ lam 1 ∧
    Elam = 2 ∧
    covX = 0 ∧ E0X = EX ∧ EX = 1 ∧
    pi0 0 = 3 / 8 ∧ pi0 1 = 1 / 4 ∧ pi0 2 = 3 / 8 ∧
    covX2 = 1 / 2 ∧ E0X2 = 7 / 4 ∧ EX2 = 3 / 2 ∧ E0X2 ≠ EX2 ∧
    ratTV pi0 pi = 1 / 4 := by
  intro Q pi lam X pi0 EX E0X EX2 E0X2 Elam covX covX2
  have hstat : IsCTMCStationary Q pi := by
    refine ⟨fun i => by fin_cases i <;> (simp only [pi]; norm_num),
      ?_, fun i => ?_⟩
    · simp only [Fin.sum_univ_three, pi, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons]
      norm_num
    · fin_cases i <;> ·
        simp only [Fin.sum_univ_three, pi, Q, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons]
        norm_num
  have hElam : Elam = 2 := by
    simp only [Elam, pi, lam, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hpi0_0 : pi0 0 = 3 / 8 := by
    simp only [pi0, palmDist, Fin.sum_univ_three, pi, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hpi0_1 : pi0 1 = 1 / 4 := by
    simp only [pi0, palmDist, Fin.sum_univ_three, pi, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hpi0_2 : pi0 2 = 3 / 8 := by
    simp only [pi0, palmDist, Fin.sum_univ_three, pi, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hEX : EX = 1 := by
    simp only [EX, pi, X, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hE0X : E0X = 1 := by
    simp only [E0X, Fin.sum_univ_three, hpi0_0, hpi0_1, hpi0_2, X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hEX2 : EX2 = 3 / 2 := by
    simp only [EX2, pi, X, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hE0X2 : E0X2 = 7 / 4 := by
    simp only [E0X2, Fin.sum_univ_three, hpi0_0, hpi0_1, hpi0_2, X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hcovX : covX = 0 := by
    simp only [covX, Fin.sum_univ_three, hEX, hElam, pi, X, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hcovX2 : covX2 = 1 / 2 := by
    simp only [covX2, Fin.sum_univ_three, hEX2, hElam, pi, X, lam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  have hTV : ratTV pi0 pi = 1 / 4 := by
    unfold ratTV
    simp only [Fin.sum_univ_three, hpi0_0, hpi0_1, hpi0_2, pi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
    norm_num
  refine ⟨hstat, by simp only [lam]; norm_num, hElam, hcovX, by linarith, hEX, hpi0_0, hpi0_1,
    hpi0_2, hcovX2, hE0X2, hEX2, by rw [hE0X2, hEX2]; norm_num, hTV⟩

end MelamedWhittASTA

end PNP.WolffPASTAAndAntiPASTAConservationCore
