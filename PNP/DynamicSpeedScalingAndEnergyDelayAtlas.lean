/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.YDSCriticalIntervalSpeedScalingCore
import PNP.BKPOptimalAvailableAndThermalDualityCore
import PNP.EnergyPlusFlowTimeAmortizedCore
import PNP.Murota98DiscreteConvexFenchelCore
import PNP.ConvexRecoveryPhaseTransitionAtlas
import PNP.CatalyticNondetLossyAndAmortizedAtlas
import PNP.GraphBalancingAndSchedulingHardnessAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Speed Scaling, Thermal Duality & Energy-Delay Tradeoff Atlas

This synthesis atlas unites the continuous dynamic speed-scaling, thermal management, and
energy-plus-flow-time theory formalized across three self-contained core modules with eight
repository-wide duality, scheduling-hardness, catalytic-amortization, and complexity-barrier
anchors — using **zero direct `Mathlib.*` imports**.

## Core Speed-Scaling Triad (`7` Verified Crossref DOIs)

1. **`PNP.YDSCriticalIntervalSpeedScalingCore`:**
   - Yao, Demers, and Shenker (`YDS '95`, `doi:10.1109/sfcs.1995.492493`): strict Jensen convexity
     of `P(s) = s^α` (`α > 1`), iterative maximum-density critical-interval extraction &
     contraction with exact `0` KKT / Legendre–Fenchel duality gap
     `P^*(λ) = (α - 1)(λ / α)^{α / (α - 1)}` (`E(YDS) = Dual = 10` for `α = 2`, `18` for `α = 3`;
     `E(AVR) = 13` for `α = 2`), `AVR` `2^{α-1} α^α` online ratio, and concave `α = 1/2`
     bang-bang counterexample (`2 < 4`) proving strict convexity `α > 1` necessity.
   - Albers, Müller, and Schmelzer (`AMS '14`, `doi:10.1007/s00453-012-9678-7`): parallel-processor
     migratory vs. non-migratory speed-scaling separation (`2 (3/2)^α < 2^α + 1`, `9/2 < 5` at
     `α = 2`).
2. **`PNP.BKPOptimalAvailableAndThermalDualityCore`:**
   - Bansal, Kimbrel, and Pruhs (`BKP '07`, `doi:10.1145/1206035.1206038`): exact tight `α^α`
     characterization of Optimal Available (`OA`) (`3.8984 → 4 = 2^2` at `α = 2`, `25.5715 → 27 = 3^3`
     at `α = 3`), `BKP '07` competitive ratio `2 (α / (α - 1))^α e^α` beating `OA` by `> 75,000×`
     at `α = 10`, unscaled density `c = 9/10 < 1` deadline-miss counterexample, Newtonian cooling
     ODE `dT/dt = P(s) - b T`, and discrete thermal-energy minimax duality with concrete Pareto
     separation (`E_YDS = 49/2 < 25 = E_th` vs `T_th = Dual = 21 < 343/16 = T_YDS`).
3. **`PNP.EnergyPlusFlowTimeAmortizedCore`:**
   - Albers and Fujiwara (`AF '07`, `doi:10.1145/1290672.1290686`): marginal equilibrium
     `P(s) = W_a` and general Fenchel-equilibrium optimality.
   - Bansal, Pruhs, and Stein (`BPS '10`, `doi:10.1137/08072125x`) and Bansal, Chan, and Pruhs
     (`BCP '13`, `doi:10.1145/2438645.2438650`): arbitrary-convex Fenchel-conjugate horizontal
     layer-cake potential achieving `2`-competitiveness for fractional weighted flow+energy,
     exact quadratic sum-of-squares witness `2(s_o^2 + O) - [2(O + z^2) + 4 z (s_o - z)] = 2(z - s_o)^2`,
     unconditional `OPT_solo` lower bound, `(3 + ε)` integral `HDF`, `BPS '10` preemptive
     `(1 + δ)`-speedup `W_A^{int} ≤ (1 + 1/δ) W_B^{frac}`, and fixed-speed `Ω(√w)` blowup
     (`401 / 40 > 10×`).
   - Andrew, Lin, and Wierman (`ALW '10`, `doi:10.1145/1811039.1811044`): Optimality–Fairness–
     Robustness trilemma with global `SRPT` flow optimality (`2 k + L`) vs. unbounded slowdown
     (`11` at `L = 10, k = 100`) and `FIFO` slowdown `1` vs. unbounded flow (`1,110 / 210 > 5×`).

## Cross-Domain Bridges (`8` Repository Anchor Modules)

- `PNP.Murota98DiscreteConvexFenchelCore`: continuous zero-gap strict-convex Legendre–Fenchel
  duality vs. discrete `M♮`-convex integer Fenchel strong duality and non-integral `1/2` gap.
- `PNP.ConvexRecoveryPhaseTransitionAtlas`: continuous convex duality & Newtonian thermal
  smoothing vs. `CRPW` descent-cone recovery and `AR '05` Fourier lattice smoothing.
- `PNP.GraphBalancingAndSchedulingHardnessAtlas`: polynomial-time continuous convex speed scaling
  vs. discrete `ConfigLP` integrality gaps (`Santa Claus`, makespan, Graph Balancing) and `3-SAT`
  NP-completeness.
- `PNP.CatalyticNondetLossyAndAmortizedAtlas`: continuous amortized Fenchel-conjugate potentials
  vs. amortized catalytic space & unconditional `CL = CUL = CNL = CPrL` collapse.
- `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, and
  `PNP.GrandBarrierSynthesis`: unconditional constructive separations, seven-way `¬InP satWord`
  equivalences, three/four complexity barriers, and `V⁰`/`VTC⁰`/`VNC¹` witnessing contrasts
  (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
  final optional capstone).

## Prior-Art Credit & Scope Distinction

All continuous-speed theorems (`s ∈ ℝ≥0`, strictly convex `P(s)`, Newtonian cooling ODE) are
distinct from and explicitly credit prior Lean formalizations of discrete-slot binary on/off
sleep-state power-down scheduling in `https://github.com/gbid/power-down-scheduling`
(`47eaa7460f3726879d6eef91f77db179ba0de3a9`) and `L_2`-norm parallel makespan barriers in
`joangorting/ainders-l2-makespan-barrier` (`ffcf6a8ed06aa9e678f9b95252a6f0efa9511e3b`).
-/

namespace PNP.DynamicSpeedScalingAndEnergyDelayAtlas

open scoped BigOperators
open PNP.YDSCriticalIntervalSpeedScalingCore
open PNP.BKPOptimalAvailableAndThermalDualityCore
open PNP.EnergyPlusFlowTimeAmortizedCore

/-! ## Section 1: Unified Continuous Speed-Scaling Triad & Quantitative Ratio Hierarchy -/

/-- **Continuous Speed-Scaling Triad Unification (`YDS '95` + `AMS '14` + `BKP '07` + `AF '07` +
`BPS '10` + `BCP '13` + `ALW '10`):**
Unites the master theorems of all three continuous speed-scaling core modules into a single
unconditional theorem covering offline KKT optimality, parallel migratory separation, online
`AVR`/`OA`/`BKP` competitive bounds, Newtonian thermal duality, arbitrary-convex energy+flow
amortized potentials, fixed-speed blowup, and the `SRPT`/`FIFO` fairness trilemma. -/
theorem speed_scaling_triad_unification :
    -- (1) `YDS '95` & `AMS '14` core:
    ((∀ {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ}, 1 < α →
        ∃ (sched : FeasibleSchedule inst) (cert : DualCert inst),
          scheduleEnergy inst α sched = dualObjective inst α cert ∧
          (∀ sched' : FeasibleSchedule inst,
            scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched')) ∧
      (scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
        dualObjective ydsBenchmarkInst 2 (ydsBenchmarkDual 2 (by norm_num)) = 10 ∧
        scheduleEnergy ydsBenchmarkInst 3 ydsBenchmarkSched = 18 ∧
        dualObjective ydsBenchmarkInst 3 (ydsBenchmarkDual 3 (by norm_num)) = 18 ∧
        scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst) = 13) ∧
      (∀ {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ}, 1 < α →
        ∀ sched : FeasibleSchedule inst,
          scheduleEnergy inst α (avrSchedule inst) ≤
            2 ^ (α - 1) * α ^ α * scheduleEnergy inst α sched) ∧
      (∀ {α : ℝ}, 1 < α → 2 * powerFn α ((3 : ℝ) / 2) < powerFn α 2 + powerFn α 1) ∧
      (scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched = 2 ∧
        scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched = 4)) ∧
    -- (2) `BKP '07` `OA`, `BKP` competitive ratio & Newtonian thermal duality core:
    ((∀ {m n N : ℕ} {α : ℝ}, 1 < α → ∀ tr : OAOnlineTrace m n N α,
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
        peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 (fun _ => 7 / 2) = 343 / 16)) ∧
    -- (3) `AF '07`, `BPS '10`, `BCP '13` & `ALW '10` energy+flow amortized core:
    ((∀ {p w s : ℝ}, 0 ≤ p → 0 < w → 0 < s →
        quadPower.P (Real.sqrt w) = w ∧ 2 * p * Real.sqrt w ≤ soloCost quadPower p w s) ∧
      (∀ (cp : ConvexPower) {A O Z0 s_o : ℝ},
        0 ≤ A → 0 ≤ Z0 → A - O ≤ Z0 → Z0 ≤ A → 0 ≤ s_o →
        cp.P (cp.Pinv A) + A + 2 * cp.P' (cp.Pinv Z0) * (s_o - cp.Pinv A) ≤ 2 * (cp.P s_o + O)) ∧
      (∀ s_o O z : ℝ,
        2 * (s_o ^ 2 + O) - (2 * (O + z ^ 2) + 4 * z * (s_o - z)) = 2 * (z - s_o) ^ 2) ∧
      (∀ {N : ℕ} (tr : AmortizedTrajectory N 2),
        (∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateA k u) ≤
          2 * ∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateO k u) ∧
      (∀ {ε E_A F_A_frac F_A_int E_O F_O_frac F_O_int soloSum : ℝ},
        0 < ε → E_A + F_A_frac ≤ (2 + ε / 2) * (E_O + F_O_frac) → F_O_frac ≤ F_O_int →
        soloSum ≤ E_O + F_O_int → F_A_int - F_A_frac ≤ (1 + ε / 2) * soloSum →
        E_A + F_A_int ≤ (3 + ε) * (E_O + F_O_int)) ∧
      (soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400) = 401 / 40 ∧
        (10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400)) ∧
      (srptStreamFlow 10 100 = 210 ∧ srptLargeJobSlowdown 10 100 = 11 ∧
        fifoStreamFlow 10 100 = 1110 ∧ (5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100)) :=
  ⟨yds_speed_scaling_core_master, bkp_oa_thermal_core_master, energy_flow_amortized_core_master⟩

/-- **Quantitative Online Speed-Scaling Ratio & Witness Hierarchy:**
Collects the exact quantitative separations across all four regimes:
1. `OA` strictly dominates `AVR`'s upper bound for every `α > 1` (`α^α < 2^{α-1} α^α`), while
   `BKP '07` strictly dominates `OA` by more than `75,000×` at `α = 10`;
2. `OA`'s exact lower-bound witnesses certify `> 3.8984` (`→ 4 = 2^2`) at `α = 2` and `> 25.5715`
   (`→ 27 = 3^3`) at `α = 3`;
3. `YDS` (`10`) strictly beats `AVR` (`13`) on the `α = 2` benchmark, and migratory parallel
   scaling (`9/2`) strictly beats non-migratory (`5`) at `α = 2`;
4. Fixed-speed scheduling blows up by `401 / 40 > 10×`, and `FIFO` blows up total flow by
   `1,110 / 210 > 5×` over flow-optimal `SRPT` (whose large-job slowdown hits `11`). -/
theorem speed_scaling_quantitative_hierarchy :
    (∀ {α : ℝ}, 1 < α → oaCompetitiveRatio α < 2 ^ (α - 1) * oaCompetitiveRatio α) ∧
    (75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10) ∧
    (oaCompetitiveRatio 2 = 4 ∧ oaCompetitiveRatio 3 = 27) ∧
    (scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched <
        scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst)) ∧
    (2 * powerFn 2 ((3 : ℝ) / 2) = 9 / 2 ∧ powerFn 2 2 + powerFn 2 1 = 5) ∧
    ((10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400)) ∧
    ((5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100) := by
  refine ⟨fun {α} hα => ?_, bkp_beats_oa_at_ten.1,
    ⟨oa_lower_bound_alpha2_38984.2, oa_lower_bound_alpha3_255715.2⟩,
    ?_, (ams14_migratory_vs_nonmigratory_gap (by norm_num : (1 : ℝ) < 2)).2.2,
    fixed_speed_blowup_401_over_40.2.2.2, alw10_trilemma_concrete_witness.2.2.2.2⟩
  · unfold oaCompetitiveRatio
    have hα0 : 0 < α := by linarith
    have hpow_pos : 0 < α ^ α := Real.rpow_pos_of_pos hα0 α
    have h2gt : (1 : ℝ) < 2 ^ (α - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
    nlinarith
  · rw [yds_benchmark_exact_alpha2_alpha3.1, yds_benchmark_exact_alpha2_alpha3.2.2.2.2]
    norm_num

/-! ## Section 2: Continuous vs. Discrete Fenchel Duality & Convex Smoothing Bridges -/

/-- **Bridge 1: Continuous Strictly Convex Fenchel Duality (`YDS`/`BKP`/`BCP`) vs. Murota '98
Discrete `M♮`-Convex Integer Fenchel Duality:**
Contrasts the continuous speed-scaling Legendre–Fenchel regime — where smooth convexity `α > 1`
ensures zero duality gap for both energy (`YDS`) and minimax temperature (`BKP '07`), unique
optimal speed profiles, and universal Fenchel-conjugate amortized potentials (`BCP '13`), whereas
concavity `α = 1/2` breaks convexity (`2 < 4`) — against `PNP.Murota98DiscreteConvexFenchelCore`,
where discrete integer-valued `M♮`-convex functions achieve exact integer-dual strong duality
(`murota_discrete_fenchel_strong_duality_int`), while dropping integrality produces a strict `1/2`
integer-dual gap (`fenchel_non_integral_strict_gap`). -/
theorem continuous_vs_murota_discrete_fenchel_bridge :
    -- (1) Continuous strictly convex zero-gap Fenchel strong duality (`YDS '95`) & concave break:
    ((∀ {T n : ℕ} (inst : SpeedInstance T n) {α : ℝ}, 1 < α →
        ∃ (sched : FeasibleSchedule inst) (cert : DualCert inst),
          scheduleEnergy inst α sched = dualObjective inst α cert ∧
          (∀ sched' : FeasibleSchedule inst,
            scheduleEnergy inst α sched ≤ scheduleEnergy inst α sched')) ∧
      (scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched <
        scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched)) ∧
    -- (2) Continuous thermal minimax zero-gap KKT duality (`BKP '07`) & arbitrary-convex `BCP '13`:
    ((peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 (fun u => if u.val = 0 then 4 else 3) = 21 ∧
        peakTemp (by norm_num : 0 < 2) 0 (3 / 4) 2 (fun _ => 7 / 2) = 343 / 16) ∧
      (∀ (cp : ConvexPower) {A O Z0 s_o : ℝ},
        0 ≤ A → 0 ≤ Z0 → A - O ≤ Z0 → Z0 ≤ A → 0 ≤ s_o →
        cp.P (cp.Pinv A) + A + 2 * cp.P' (cp.Pinv Z0) * (s_o - cp.Pinv A) ≤ 2 * (cp.P s_o + O))) ∧
    -- (3) Discrete `M♮`-convex integer Fenchel strong duality (`Murota '98`):
    (∀ {n : Nat} {f h : (Fin n → ℤ) → WithTop ℤ},
      PNP.Murota98DiscreteConvexFenchelCore.IsMNatConvex f →
      PNP.Murota98DiscreteConvexFenchelCore.IsMNatConvex h →
      ∀ {xstar : Fin n → ℤ} {fx hx : ℤ},
        f xstar = ↑fx → h xstar = ↑hx →
        (∀ x : Fin n → ℤ, f xstar + h xstar ≤ f x + h x) →
        ∃ p : Fin n → ℤ,
          PNP.Murota98DiscreteConvexFenchelCore.FenchelConjEq f p
            (PNP.Murota98DiscreteConvexFenchelCore.linDot p xstar - fx) ∧
          PNP.Murota98DiscreteConvexFenchelCore.FenchelConjEq h (fun i => -p i)
            (-PNP.Murota98DiscreteConvexFenchelCore.linDot p xstar - hx) ∧
          -(PNP.Murota98DiscreteConvexFenchelCore.linDot p xstar - fx) -
            (-PNP.Murota98DiscreteConvexFenchelCore.linDot p xstar - hx) = fx + hx) ∧
    -- (4) Discrete non-integral strict `1/2` Fenchel duality gap (`Murota '98`):
    ((∀ p : Fin 1 → ℤ, ∀ a b : ℚ,
        PNP.Murota98DiscreteConvexFenchelCore.FenchelConjLE
          PNP.Murota98DiscreteConvexFenchelCore.halfPos (fun i => (p i : ℚ)) a →
        PNP.Murota98DiscreteConvexFenchelCore.FenchelConjLE
          PNP.Murota98DiscreteConvexFenchelCore.halfNeg (fun i => -(p i : ℚ)) b →
        -a - b ≤ -(1 / 2 : ℚ)) ∧
      (PNP.Murota98DiscreteConvexFenchelCore.halfPos (fun _ => 0) +
        PNP.Murota98DiscreteConvexFenchelCore.halfNeg (fun _ => 0) = ((0 : ℚ) : WithTop ℚ))) :=
  ⟨⟨yds_speed_scaling_core_master.1, concave_half_bang_bang_and_linear_nonuniqueness.2.2.1⟩,
   ⟨bkp_oa_thermal_core_master.2.2.2.2.2.2,
    fun cp {_ _ _ _} hA hZ0 hlb hub hso => bcp13_pointwise_amortized_ineq cp hA hZ0 hlb hub hso⟩,
   fun {_ _ _} hf hh {_ _ _} hfx hhx hmin =>
     PNP.Murota98DiscreteConvexFenchelCore.murota_discrete_fenchel_strong_duality_int
       hf hh hfx hhx hmin,
   ⟨PNP.Murota98DiscreteConvexFenchelCore.fenchel_non_integral_strict_gap.2.2.2.2.2.2.2.1,
    PNP.Murota98DiscreteConvexFenchelCore.fenchel_non_integral_strict_gap.2.2.2.2.2.1⟩⟩

/-- **Bridge 2: Continuous Speed-Scaling Duality & Thermal Smoothing ↔ `CRPW`/`AR '05` Convex
Recovery & Fourier Lattice Smoothing:**
Connects the continuous Legendre–Fenchel duality and Newtonian cooling Duhamel kernel
(`thermalResponse`) with `PNP.ConvexRecoveryPhaseTransitionAtlas.ar05_crpw_dual_smoothing_bridge`
(`CRPW` unique convex minimizer characterization, polar-cone Gaussian width bound, and `AR '05`
Fourier lattice smoothing). -/
theorem speed_scaling_and_convex_recovery_smoothing_bridge
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Set E} (hAbs : Absorbent ℝ (PNP.CRPWAtomicDescentConeWidthCore.atomicBody A))
    (x₀ : E) (Φ : E →L[ℝ] F) (C : ProperCone ℝ E)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) {τ σ : ℝ} (hτ : τ ≤ 1) (hσ : 0 < σ)
    (w xPt : Fin n → ℝ) :
    -- (1) Continuous speed-scaling Fenchel duality & Newtonian cooling Duhamel smoothing:
    ((∀ {T m : ℕ} (inst : SpeedInstance T m) {α : ℝ}, 1 < α →
        ∃ (sched : FeasibleSchedule inst) (cert : DualCert inst),
          scheduleEnergy inst α sched = dualObjective inst α cert) ∧
      (∀ (T₀ b : ℝ) (p : ℝ → ℝ), Continuous p → ∀ t : ℝ,
        HasDerivAt (thermalResponse T₀ b p) (p t - b * thermalResponse T₀ b p t) t)) ∧
    -- (2) `CRPW` unique convex minimizer & polar-cone Gaussian width + `AR '05` Gaussian smoothing:
    ((PNP.CRPWAtomicDescentConeWidthCore.IsUniqueConvexMinimizer Φ.toLinearMap
        (PNP.CRPWAtomicDescentConeWidthCore.atomicGauge A) x₀ ↔
      LinearMap.ker Φ.toLinearMap ⊓
          Submodule.span ℝ (PNP.CRPWAtomicDescentConeWidthCore.atomicTangentCone hAbs x₀ : Set E) = ⊥ ∨
        (∀ d : E, Φ d = 0 → d ∈ PNP.CRPWAtomicDescentConeWidthCore.descentCone
          (PNP.CRPWAtomicDescentConeWidthCore.atomicGauge A) x₀ → d = 0)) ∧
      (∀ y : E, y ∈ PNP.CRPWAtomicDescentConeWidthCore.polarCone (C : Set E) →
        PNP.CRPWAtomicDescentConeWidthCore.conicGaussianWidth C ≤
          ∫ g : E, ‖g - y‖ ∂(ProbabilityTheory.stdGaussian E)) ∧
      (((Real.sqrt (2 * Real.pi) * σ) ^ n)⁻¹ *
          (∫ z : Fin n → ℝ,
            Real.exp (-PNP.AR05FourierLatticeSmoothingCore.normSq z / (2 * σ ^ 2)) *
              Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w (xPt + z))) =
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 *
            PNP.AR05FourierLatticeSmoothingCore.normSq w) *
          Real.cos (2 * Real.pi * PNP.AR05FourierLatticeSmoothingCore.dot w xPt))) := by
  have har :=
    PNP.ConvexRecoveryPhaseTransitionAtlas.ar05_crpw_dual_smoothing_bridge
      hAbs x₀ Φ C hn hN hτ hσ w xPt
  refine ⟨⟨fun {_ _} inst {_} hα =>
      let ⟨s, c, heq, _⟩ := yds_speed_scaling_core_master.1 inst hα; ⟨s, c, heq⟩,
      bkp_oa_thermal_core_master.2.2.2.2.2.1⟩,
    ⟨har.1, har.2.1, har.2.2.2.1⟩⟩

/-! ## Section 3: Discrete Scheduling Hardness & Catalytic Amortized Bridges -/

/-- **Bridge 3: Continuous Convex Speed Scaling vs. Discrete Combinatorial Scheduling Hardness
(`Santa Claus`, Unrelated Makespan & Graph Balancing):**
Contrasts the continuous speed-scaling tractability landscape — exact zero-gap `YDS '95`
optimality, constant-factor `BCP '13` `2`-competitive fractional / `(3 + ε)` integral `HDF`, and
`BKP '07` `O(e^α)` online ratio — against discrete machine-assignment hardness in
`PNP.GraphBalancingAndSchedulingHardnessAtlas.santaclaus_configlp_and_scheduling_atlas`
(`BS '06` Santa Claus `ConfigLP` integrality gap, `AFS '12` local-search augmentation, `AKS '17`
`493/40 < 13`, restricted makespan `3/2 < 7/4 < 11/6 < 33/17 < 2`, Graph Balancing `3/2` gap,
and `3-SAT` NP-completeness reductions). -/
theorem speed_scaling_vs_discrete_scheduling_hardness_bridge :
    -- (1) Continuous speed-scaling zero-gap optimality & `2` / `(3 + ε)` online competitiveness:
    ((scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
        dualObjective ydsBenchmarkInst 2 (ydsBenchmarkDual 2 (by norm_num)) = 10) ∧
      (75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10) ∧
      (∀ {N : ℕ} (tr : AmortizedTrajectory N 2),
        (∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateA k u) ≤
          2 * ∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateO k u)) ∧
    -- (2) Discrete `ConfigLP` integrality gaps & `3-SAT` NP-completeness of discrete scheduling:
    ((∀ m, 2 ≤ m →
        PNP.SantaClausConfigLPAndBasicGapCore.BasicLPFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) m ∧
        PNP.SantaClausConfigLPAndBasicGapCore.SCFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) 1 ∧
        ¬ PNP.SantaClausConfigLPAndBasicGapCore.ConfigLPFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) 2) ∧
      (PNP.HypergraphAlternatingTreeSantaClausCore.aks17RatioFn (5 / 8) = 493 / 40 ∧
        (493 : ℚ) / 40 < 13) ∧
      ((3 : ℚ) / 2 < 7 / 4 ∧ (7 : ℚ) / 4 < 11 / 6 ∧
        (11 : ℚ) / 6 < 33 / 17 ∧ (33 : ℚ) / 17 < 2) ∧
      (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        (PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          PNP.SantaClausConfigLPAndBasicGapCore.SCFeasible
            (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToSantaClaus φ)
            (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToSantaClausTarget φ)) ∧
        (PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          PNP.GraphBalancingAndSchedulingHardnessAtlas.UnrelatedFeasible
            (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToUnrelated2 φ).2.2 2) ∧
        (PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          PNP.GraphBalancingAndSchedulingHardnessAtlas.GBFeasible
            (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToGB2 φ).2 2))) := by
  have hsc := PNP.GraphBalancingAndSchedulingHardnessAtlas.santaclaus_configlp_and_scheduling_atlas
  exact ⟨⟨⟨yds_benchmark_exact_alpha2_alpha3.1, yds_benchmark_exact_alpha2_alpha3.2.1⟩,
      bkp_beats_oa_at_ten.1, fun {_} tr => bcp13_amortized_trajectory_competitive tr⟩,
    ⟨hsc.1, hsc.2.2.2.1, hsc.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2⟩⟩

/-- **Bridge 4: Continuous Amortized Potential Methods (`OA`/`BCP`/`BPS`) ↔ Catalytic Space
Collapse & Amortized Compression (Peano-Free):**
Connects continuous amortized potential competitiveness (`oa_online_competitive_upper_bound`,
`bcp13_amortized_trajectory_competitive`, `bps10_hdf_speedup_frac_to_int`) with the unconditional
Peano-free catalytic determinism, lossy compression, and `CL = CUL = CNL = CPrL` collapse bridge
in `PNP.CatalyticNondetLossyAndAmortizedAtlas.catalytic_determinism_lossy_and_collapse_bridge`. -/
theorem amortized_potential_and_catalytic_collapse_bridge :
    -- (1) Continuous amortized speed-scaling potentials (`OA`, `BCP '13`, `BPS '10`):
    ((∀ {m n N : ℕ} {α : ℝ}, 1 < α → ∀ tr : OAOnlineTrace m n N α,
        (∑ t : Fin N, tr.energyOA t) ≤ oaCompetitiveRatio α * ∑ t : Fin N, tr.energyOPT t) ∧
      (∀ s_o O z : ℝ,
        2 * (s_o ^ 2 + O) - (2 * (O + z ^ 2) + 4 * z * (s_o - z)) = 2 * (z - s_o) ^ 2) ∧
      (∀ {m : ℕ} {δ : ℝ}, 0 < δ → ∀ {Δq intA pS vB remB : Fin m → ℝ},
        (∀ k, 0 ≤ Δq k) → (∀ k, intA k ≤ pS k) → (∀ k, (1 + δ) * vB k ≤ pS k) →
        (∀ k, pS k - vB k ≤ remB k) →
        (∑ k : Fin m, Δq k * intA k) ≤ (1 + 1 / δ) * ∑ k : Fin m, Δq k * remB k)) ∧
    -- (2) Unconditional catalytic class collapse `L ⊆ CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`:
    (∀ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InL L →
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCL L) ∧
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCL L ↔
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCUL L) ∧
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCUL L ↔
        PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L) ∧
      (PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCPrL L) ∧
      (PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
        PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => ¬ L x)) ∧
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCPrL L →
        PNP.BKLS16CatalyticNondetAndHierarchyCore.InZPP L)) :=
  ⟨⟨fun {_ _ _ _} hα tr => oa_online_competitive_upper_bound hα tr,
    fun s_o O z => (bcp13_quadratic_sos_witness s_o O z).1,
    fun {_ _} hδ {_ _ _ _ _} h1 h2 h3 h4 => bps10_hdf_speedup_frac_to_int hδ h1 h2 h3 h4⟩,
   PNP.CatalyticNondetLossyAndAmortizedAtlas.catalytic_determinism_lossy_and_collapse_bridge.2.2.1⟩

/-! ## Section 4: Complexity Barriers & Unconditional Peano-Free Master Atlas -/

/-- **Bridge 5: Speed Scaling & Unconditional Complexity Barriers (`Algebrization`, `NaturalProofs`,
`V⁰`/`VTC⁰`/`VNC¹` Witnessing & `GrandBarrierSynthesis`, Peano-Free):**
Connects the unconditional continuous speed-scaling and fairness-trilemma theorems to the
repository's Peano-free complexity-barrier anchors (`three_barriers_p_vs_np_synthesis`,
`razborov_rudich_natural_proofs_barrier`, `v0_vtc0_vnc1_unconditional_witnessing_contrast`,
`unconditional_constructive_separations_choice_free`, and `seven_way_not_inP_satWord_equivalence`).
-/
theorem speed_scaling_and_unconditional_barriers_bridge :
    -- (1) Speed-scaling necessity, blowup & fairness-trilemma separations:
    ((scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched = 2 ∧
        scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched = 4) ∧
      (soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400) = 401 / 40) ∧
      (srptStreamFlow 10 100 = 210 ∧ srptLargeJobSlowdown 10 100 = 11 ∧
        fifoStreamFlow 10 100 = 1110)) ∧
    -- (2) Relativization & Algebrization (`AlgebrizationBarrier`):
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (3) Razborov–Rudich Natural Proofs Barrier (`NaturalProofsBarrier`):
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (4) `V⁰ ⊊ VTC⁰` strict separation & `VTC⁰ ⊆ VNC¹ ⊆ V¹` (`PichVTC0AndVNC1Unprovability`):
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (5) Choice-free constructive separations & 7-way `¬InP satWord` equivalence (`GrandBarrierSynthesis`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨⟨⟨concave_half_bang_bang_and_linear_nonuniqueness.1,
        concave_half_bang_bang_and_linear_nonuniqueness.2.1⟩,
      fixed_speed_blowup_401_over_40.2.2.1,
      ⟨alw10_trilemma_concrete_witness.1, alw10_trilemma_concrete_witness.2.1,
        alw10_trilemma_concrete_witness.2.2.1⟩⟩,
    ⟨h3.1.1, h3.1.2.1⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨hv.1.2.2.2.1, hv.1.2.2.2.2.2⟩,
    ⟨hc.2.1, h7.1⟩⟩

/-- **Unconditional Dynamic Speed Scaling & Energy-Delay Master Atlas (100% Peano-Free):**
Bundles the complete speed-scaling triad (`YDS '95`, `AMS '14`, `BKP '07`, `AF '07`, `BPS '10`,
`BCP '13`, `ALW '10`) with all Peano-free cross-domain bridges (`Murota '98` discrete vs.
continuous Fenchel duality, discrete scheduling `ConfigLP` hardness & `3-SAT`, catalytic amortized
collapse `CL = CUL = CNL = CPrL`, and unconditional complexity barriers). -/
theorem dynamic_speed_scaling_and_energy_delay_unconditional_atlas :
    -- (1) Speed-scaling quantitative hierarchy & strict separations:
    ((75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10) ∧
      (oaCompetitiveRatio 2 = 4 ∧ oaCompetitiveRatio 3 = 27) ∧
      (scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
        scheduleEnergy ydsBenchmarkInst 3 ydsBenchmarkSched = 18 ∧
        scheduleEnergy ydsBenchmarkInst 2 (avrSchedule ydsBenchmarkInst) = 13) ∧
      ((10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400)) ∧
      ((5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100)) ∧
    -- (2) Continuous vs. Murota '98 discrete Fenchel duality contrast:
    ((scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) bangBangFourSched <
        scheduleEnergy convexityNecessityInst ((1 : ℝ) / 2) constSpeedFourSched) ∧
      (∀ p : Fin 1 → ℤ, ∀ a b : ℚ,
        PNP.Murota98DiscreteConvexFenchelCore.FenchelConjLE
          PNP.Murota98DiscreteConvexFenchelCore.halfPos (fun i => (p i : ℚ)) a →
        PNP.Murota98DiscreteConvexFenchelCore.FenchelConjLE
          PNP.Murota98DiscreteConvexFenchelCore.halfNeg (fun i => -(p i : ℚ)) b →
        -a - b ≤ -(1 / 2 : ℚ))) ∧
    -- (3) Discrete scheduling `ConfigLP` hardness & `AKS '17` ratio:
    ((PNP.HypergraphAlternatingTreeSantaClausCore.aks17RatioFn (5 / 8) = 493 / 40 ∧
        (493 : ℚ) / 40 < 13) ∧
      (∀ m, 2 ≤ m →
        PNP.SantaClausConfigLPAndBasicGapCore.BasicLPFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) m ∧
        PNP.SantaClausConfigLPAndBasicGapCore.SCFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) 1 ∧
        ¬ PNP.SantaClausConfigLPAndBasicGapCore.ConfigLPFeasible
          (PNP.SantaClausConfigLPAndBasicGapCore.bs06Instance m) 2)) ∧
    -- (4) Catalytic collapse (`CL = CUL = CNL = CPrL`) & unconditional complexity barriers:
    ((∀ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
        (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCL L ↔
          PNP.KMPS25CollapsingCatalyticClassesTheorem.InCPrL L)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  refine ⟨⟨bkp_beats_oa_at_ten.1,
      ⟨oa_lower_bound_alpha2_38984.2, oa_lower_bound_alpha3_255715.2⟩,
      ⟨yds_benchmark_exact_alpha2_alpha3.1, yds_benchmark_exact_alpha2_alpha3.2.2.1,
        yds_benchmark_exact_alpha2_alpha3.2.2.2.2⟩,
      fixed_speed_blowup_401_over_40.2.2.2,
      alw10_trilemma_concrete_witness.2.2.2.2⟩,
    ⟨continuous_vs_murota_discrete_fenchel_bridge.1.2,
      continuous_vs_murota_discrete_fenchel_bridge.2.2.2.1⟩,
    ⟨speed_scaling_vs_discrete_scheduling_hardness_bridge.2.2.1,
      speed_scaling_vs_discrete_scheduling_hardness_bridge.2.1⟩,
    ⟨fun L =>
        let h := amortized_potential_and_catalytic_collapse_bridge.2 L
        h.2.1.trans (h.2.2.1.trans h.2.2.2.1),
      speed_scaling_and_unconditional_barriers_bridge.2.2.2.2.1,
      speed_scaling_and_unconditional_barriers_bridge.2.2.2.1.2⟩⟩

/-! ## Section 5: Isolated Peano-Conditional Grand Capstone -/

section PeanoCapstone

/-- **Grand Dynamic Speed Scaling, Catalytic & Four-Barrier Capstone (Isolated Peano Hypothesis):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
final capstone uniting the Peano-free `dynamic_speed_scaling_and_energy_delay_unconditional_atlas`
with `PNP.CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping
unrelativized `P vs NP` honestly open. -/
theorem dynamic_speed_scaling_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Full continuous speed-scaling, thermal duality & energy-delay triad:
    ((75000 * bkpCompetitiveRatio 10 < oaCompetitiveRatio 10) ∧
      (scheduleEnergy ydsBenchmarkInst 2 ydsBenchmarkSched = 10 ∧
        scheduleEnergy ydsBenchmarkInst 3 ydsBenchmarkSched = 18) ∧
      ((10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400)) ∧
      ((5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100)) ∧
    -- (2) Catalytic grand atlas (`CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP` + Peano incompleteness):
    ((∀ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCL L ↔
          PNP.KMPS25CollapsingCatalyticClassesTheorem.InCPrL L) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    -- (3) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  have hcat :=
    PNP.CatalyticNondetLossyAndAmortizedAtlas.catalytic_nondet_lossy_and_amortized_grand_atlas
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨bkp_beats_oa_at_ten.1,
      ⟨yds_benchmark_exact_alpha2_alpha3.1, yds_benchmark_exact_alpha2_alpha3.2.2.1⟩,
      fixed_speed_blowup_401_over_40.2.2.2,
      alw10_trilemma_concrete_witness.2.2.2.2⟩,
    ⟨fun L =>
        let h := hcat.1 L
        h.2.1.trans (h.2.2.1.trans h.2.2.2.1),
      hcat.2.2.1.2⟩,
    ⟨hfour.1.1.2.2.2.2.2.2, hfour.1.2⟩⟩

end PeanoCapstone

end PNP.DynamicSpeedScalingAndEnergyDelayAtlas
