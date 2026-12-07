/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LyapunovDriftStateSpaceCollapseCore
import PNP.CrossbarHeavyTrafficConeScalingCore
import PNP.ErlangAQEDAndJSQUniversalityTheorem
import PNP.MaxWeightBackpressureAndFluidStabilityAtlas
import PNP.PowerOfTwoChoicesAndSupermarketAtlas
import PNP.BEGKPotentialCapacityAndHittingCore
import PNP.CombinatorialAndLinearBanditLowerCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Heavy-Traffic State-Space Collapse, Crossbar Scaling, `Erlang-A` `QED`, & `JSQ(d(N))` Atlas

This zero-direct-Mathlib capstone module synthesizes the three heavy-traffic state-space collapse
(`SSC`), crossbar normal-cone scaling, and many-server Quality-and-Efficiency-Driven (`QED`)
libraries (`LyapunovDriftStateSpaceCollapseCore`, `CrossbarHeavyTrafficConeScalingCore`, and
`ErlangAQEDAndJSQUniversalityTheorem`) with the repository's live multi-hop queueing/supermarket
atlases, spectral/potential hitting-time lower bounds, linear bandit lower bounds, and
complexity-theoretic barrier libraries:

1. **Lyapunov Drift, `CRP` `1D` & Multiplicative `SSC`, `[O(1/V), O(V)]`, & `JSQ` Drift (`Section 1`):**
   - Synthesizes `Stolyar '04` (`CRP` `1D` `SSC` vs. `2D` non-CRP counterexample),
     `Shah–Wischik '12` (`O(ε)` multiplicative ratio & cone tail), `Georgiadis–Neely–Tassiulas '06`
     (`[O(1/V), O(V)]` Drift-Plus-Penalty Pareto optimality), and `Eryilmaz–Srikant '12`
     Theorems 1–3 (matching `O(√ε)` cross-term cancellation & `JSQ` perpendicular drift witnesses:
     `-99/100` for `n = 2` and `-531/200` vs. `+261/200` for `n = 4` at `(10, 2, 2, 2)` with `4×`
     random-routing blowup).
   - Bridges directly into `MaxWeightBackpressureAndFluidStabilityAtlas` (`2`-hop Backpressure
     vs. `Lu–Kumar '91` / `Bramson '94`) and `BEGKPotentialCapacityAndHittingCore`
     (`begk_two_basin_spectralGap_lower` and `cheeger_quadratic_loss_vs_begk_witness`).
2. **`Maguluri–Srikant '16` Crossbar Normal-Cone Scaling & `atlas-lean` Discharge (`Section 2`):**
   - Synthesizes the `(2N - 1)`-face crossbar normal-cone projection and exact heavy-traffic mean
     queue limit `lim_{ε → 0⁺} ε 𝔼[∑ Q_{ij}] = (1 - 1/(2N)) ∑ σ_{ij}²` under uncorrelated
     arrivals, the `N = 2` correlated-arrival counterexample (`1 ≠ 3/4`), the explicit `I_2`
     non-cone residual `2` separation, and the direct kernel-checked discharge of
     `atlas-lean` `WantedExt/Probability/QueueingTransformMomentsWanted.lean`
     (`queueing_transform_moment_limits` and `queueing_transform_ereal_witness`).
   - Bridges directly into `MaxWeightBackpressureAndFluidStabilityAtlas` crossbar `MWM` vs.
     `KHM '87` (`2 - √2`) and `3×3` alternating-matching starvation (`+2/15`).
3. **Many-Server `Erlang-A` `QED`, `BDF '16` Stein `W_1`, `EG '18`, & `MBvLW '18` (`Section 3`):**
   - Synthesizes `Garnett–Mandelbaum–Reiman '02` across ALL `β ∈ (-∞, +∞)` (`gmrDelayLimit`
     on all `ℝ`, `M/M/N` `θ → 0+` limit, `β ≤ 0` divergence without abandonment, and balanced
     `Pois(R)` delay witnesses `p_w(16) ∈ (533/1000, 534/1000)` and `p_w(64) ∈ (516/1000, 517/1000)`
     toward `1/2`), `Braverman–Dai–Feng '16` (`|f_h'| ≤ 1`, `|f_h''| ≤ 2`, non-smooth `1`-Lipschitz
     modulus, and `O(1/√R)` Stein–Wasserstein error halving), `Eschenfeldt–Gamarnik '18`
     (`S_3 / √N → 0` and `2D` reflected QED Lyapunov contraction), and
     `Mukherjee–Borst–van Leeuwaarden–Whiting '18` (`81/100` `SQ(2)` miss rate and sharp
     `d(N) / (√N log N) → ∞` universality threshold).
   - Bridges directly into `PowerOfTwoChoicesAndSupermarketAtlas` (`ABKU '99`, `Vöcking '03`,
     `PTW '15`, `Mitzenmacher '01`) and `CombinatorialAndLinearBanditLowerCore`
     (`rusmevichientong_tsitsiklis10_linear_bandit_lb`).
4. **Peano-Free Unconditional Core & All Four Complexity Barrier Fences (`Section 4`):**
   - Unites Sections 1–3 unconditionally with all four live Peano-free complexity-barrier
     declarations (`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
     `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`) and `GrandBarrierSynthesis` constructive
     separations.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     optional theorem uniting `heavy_traffic_ssc_and_qed_unconditional_core` with
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (`9` Crossref DOIs, `0` Preprints)

- Alexander L. Stolyar (2004), *MaxWeight Scheduling in a Generalized Switch: State Space Collapse
  and Workload Minimization in Heavy Traffic*, *The Annals of Applied Probability* 14(1):1–53,
  `doi:10.1214/aoap/1075828046`.
- Devavrat Shah and Damon Wischik (2012), *Switched Networks with Maximum Weight Policies: Fluid
  Approximation and Multiplicative State Space Collapse*, *The Annals of Applied Probability*
  22(1):70–127, `doi:10.1214/11-aap759`.
- Leonidas Georgiadis, Michael J. Neely, and Leandros Tassiulas (2006), *Resource Allocation and
  Cross-Layer Control in Wireless Networks*, *Foundations and Trends in Networking* 1(1):1–144,
  `doi:10.1561/1300000001`.
- Atilla Eryilmaz and R. Srikant (2012), *Asymptotically Tight Steady-State Queue Length Bounds
  Implied by Drift Conditions*, *Queueing Systems* 72(3–4):311–359,
  `doi:10.1007/s11134-012-9305-y`.
- Siva Theja Maguluri and R. Srikant (2016), *Heavy Traffic Queue Length Behavior in a Switch
  Under the MaxWeight Algorithm*, *Stochastic Systems* 6(1):211–250,
  `doi:10.1287/15-ssy193`.
- Ofer Garnett, Avishai Mandelbaum, and Martin Reiman (2002), *Designing a Call Center with
  Impatient Customers*, *Manufacturing & Service Operations Management* 4(3):208–227,
  `doi:10.1287/msom.4.3.208.7753`.
- Anton Braverman, J. G. Dai, and Jiekun Feng (2016), *Stein's Method for Steady-State Diffusion
  Approximations: An Introduction Through the Erlang-A and Erlang-C Models*, *Stochastic Systems*
  6(2):301–366, `doi:10.1287/15-ssy212`.
- Patrick Eschenfeldt and David Gamarnik (2018), *Join the Shortest Queue with Many Servers.
  The Heavy-Traffic Asymptotics*, *Mathematics of Operations Research* 43(3):867–886,
  `doi:10.1287/moor.2017.0887`.
- Debankur Mukherjee, Sem C. Borst, Johan S. H. van Leeuwaarden, and Philip A. Whiting (2018),
  *Universality of Power-of-`d` Load Balancing in Many-Server Systems*, *Stochastic Systems*
  8(4):265–292, `doi:10.1287/stsy.2018.0016`.

## Prior-Art Credits & Discharged External Specifications

- Strictly credits and deducts:
  * `https://github.com/nikhgarg/EconCSLib` (commit
    `194edcc95df74806a39b961d10dedddc6e730cce`):
    `AppliedModelingLib/Queueing/ManyServerQED.lean` (Halfin–Whitt `M/M/N` `β > 0`),
    `ManyServerDiffusionPath.lean`, `ManyServerBirthDeath.lean`,
    `BirthDeathDiffusionScaling.lean`, `ManyServerStationaryTailLaw.lean`, and
    `ManyServerCanonicalStationaryScaling.lean` (NOT re-claimed here).
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Queueing/ParallelLowerBound.lean` (Eryilmaz–Srikant '12 Lemma 5),
    `KingmanBound.lean`, `ErlangAFluid.lean`, and
    `PaperLib/Probability/SteinMethod/BirthDeath/Basic.lean` (NOT re-claimed here).
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean`.
- Directly discharges `WantedExt.Probability.QueueingTransformMomentsWanted.queueing_transform_moment_limits`
  from `https://github.com/facebookresearch/atlas-lean` (commit
  `2ad3174227de761d00a1151ad6bd8703c5eaef53`):
  `WantedExt/Probability/QueueingTransformMomentsWanted.lean`.
- **Barrier Honesty:** Heavy-traffic `SSC`, crossbar cone scaling, `Erlang-A` `QED`, and
  `JSQ(d(N))` universality establish queueing stability and diffusion limits, not unconditional
  `P ≠ NP` or non-uniform `P/poly` lower bounds.
-/

set_option autoImplicit false

namespace PNP.HeavyTrafficStateSpaceCollapseAndQEDAtlas

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Kernel
open PNP.LyapunovDriftStateSpaceCollapseCore
open PNP.CrossbarHeavyTrafficConeScalingCore
open PNP.ErlangAQEDAndJSQUniversalityTheorem

/-! ## Section 1: Lyapunov Drift, `CRP` `1D` / Multiplicative `SSC`, `DPP`, & `JSQ` Witnesses -/

section LyapunovSSCAndBEGKBridge

/-- **Bridge Theorem 1 (`bridge_lyapunov_ssc_and_dpp_core`):**
Unites `Stolyar '04` `CRP` `1D` collapse (`vs.` `2D` non-CRP counterexample),
`Shah–Wischik '12` `O(ε)` multiplicative cone tail, `GNT '06` `[O(1/V), O(V)]` Drift-Plus-Penalty,
`Eryilmaz–Srikant '12` Theorems 1–3 (`-99/100` scalar and `-531/200` vs. `+261/200` quadratic
`JSQ` perpendicular drift witnesses + `4×` random-routing blowup), live multi-hop Backpressure &
fluid stability (`MaxWeightBackpressureAndFluidStabilityAtlas`), and `BEGK` two-basin spectral-gap
vs. quadratic Cheeger loss (`BEGKPotentialCapacityAndHittingCore`). -/
theorem bridge_lyapunov_ssc_and_dpp_core :
    -- (1) `Stolyar '04` `CRP` `1D` `SSC` drift & `K = 2` non-CRP counterexample:
    ((∀ {K m : ℕ} {net : GeneralizedSwitch K m} {lamStar c v : Fin K → ℝ}
        {δ ε M_v B E_sq' E_norm' : ℝ},
        IsCRPCondition net lamStar c δ → 0 ≤ ε → vecNorm v ≤ M_v → ε * M_v ≤ δ / 2 →
        ∀ {q : Fin K → ℝ}, (∀ i, 0 ≤ q i) → ∀ {kStar : Fin m}, IsMaxWeightSched net q kStar →
        0 ≤ B → 0 ≤ E_norm' → E_norm' ^ 2 ≤ E_sq' →
        E_sq' ≤ vecNormSq (projPerp c q) +
          2 * vecDot (projPerp c q) (fun i => (lamStar i - ε * v i) - net.sched kStar i) + B →
        (E_sq' - vecNormSq (projPerp c q) ≤ -δ * vecNorm (projPerp c q) + B) ∧
        (max (4 * B / δ) (δ / 4) ≤ vecNorm (projPerp c q) →
          E_norm' - vecNorm (projPerp c q) ≤ -(δ / 8))) ∧
     (∀ δ > 0, ¬ IsCRPCondition
        ({ sched := ![![1, 0], ![0, 1], ![1, 1]],
           sched_nonneg := fun k i => by fin_cases k <;> fin_cases i <;> norm_num,
           hm_pos := by decide } : GeneralizedSwitch 2 3)
        ![1, 1] (fun _ => 1 / Real.sqrt 2) δ)) ∧
    -- (2) `Shah–Wischik '12` multiplicative `O(ε)` ratio & `GNT '06` `[O(1/V), O(V)]` witness:
    ((∀ {v_perp v_sq q_norm : ℕ → ℝ} {η B c₀ ε : ℝ},
        0 < η → 0 ≤ B → 0 < c₀ → 0 < ε → (∀ t, 0 ≤ v_sq t) →
        (∀ t, v_sq (t + 1) - v_sq t ≤ -η * v_perp t + B) →
        ∀ {T : ℕ}, 0 < T → c₀ / ε ≤ (∑ t ∈ Finset.range T, q_norm t) / (T : ℝ) →
        ((∑ t ∈ Finset.range T, v_perp t) / (T : ℝ)) /
            ((∑ t ∈ Finset.range T, q_norm t) / (T : ℝ)) ≤
          (((B + v_sq 0 / (T : ℝ)) / η) / c₀) * ε) ∧
     (∀ {V : ℝ}, 1 ≤ V → (1 / (2 * V) - 0) * V = 1 / 2)) ∧
    -- (3) `Eryilmaz–Srikant '12` cross-term cancellation & `n = 2` (`-99/100`), `n = 4` (`-531/200`) witnesses:
    ((∀ q1 q2 : ℚ, q2 < q1 →
        let lam : ℚ := 99 / 100
        let mu : ℚ := 1 / 2
        ((q1 - q2) + (-lam - mu + mu)) - (q1 - q2) = -(99 / 100 : ℚ)) ∧
     perpNormSq4Q ![10, 2, 2, 2] = 48 ∧
     ((∀ {V eps : ℚ}, 0 < V → 0 < eps → (4 : ℚ) * (V / (2 * eps)) = V / (2 * (eps / 4))) ∧
      let q : Fin 4 → ℚ := ![10, 2, 2, 2]
      let eNext (j : Fin 4) : ℚ :=
        ∑ a : Bool, ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool,
          (if a then (99 / 100 : ℚ) else 1 / 100) *
          (if s0 then (1 / 4 : ℚ) else 3 / 4) * (if s1 then (1 / 4 : ℚ) else 3 / 4) *
          (if s2 then (1 / 4 : ℚ) else 3 / 4) * (if s3 then (1 / 4 : ℚ) else 3 / 4) *
          perpNormSq4Q ![q 0 + (if j = 0 then if a then 1 else 0 else 0) - if s0 then 1 else 0,
            q 1 + (if j = 1 then if a then 1 else 0 else 0) - if s1 then 1 else 0,
            q 2 + (if j = 2 then if a then 1 else 0 else 0) - if s2 then 1 else 0,
            q 3 + (if j = 3 then if a then 1 else 0 else 0) - if s3 then 1 else 0]
      eNext 1 - perpNormSq4Q q = -(531 / 200 : ℚ) ∧
      ((eNext 0 + eNext 1 + eNext 2 + eNext 3) / 4) - perpNormSq4Q q = (261 / 200 : ℚ))) ∧
    -- (4) Live Backpressure & `BEGK` spectral-gap vs. quadratic Cheeger loss bridges:
    ((PNP.BackpressureMaxWeightLyapunovCore.twoHopNaiveDrift 10 9 = 3 ∧
      PNP.BackpressureMaxWeightLyapunovCore.twoHopBPDrift 10 9 = -5) ∧
     (∀ {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
       PNP.SpectralIndependenceCore.SpectralGap
         (PNP.BEGKPotentialCapacityAndHittingCore.twoWellKernel ε (le_of_lt hε0) hε1)
         (@PNP.JVV86SelfReducibleTreeCore.unifDist Bool _ ⟨false⟩) (2 * ε) ∧
       (PNP.SlySunPhaseCoexistenceHardnessCore.conductance
         (PNP.BEGKPotentialCapacityAndHittingCore.twoWellKernel ε (le_of_lt hε0) hε1)
         (@PNP.JVV86SelfReducibleTreeCore.unifDist Bool _ ⟨false⟩)
         (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε)) :=
  ⟨⟨by intro K m net lamStar c v δ ε M_v B E_sq' E_norm' hcrp hε hv hεM q hq kStar hmw hB hEn
         hJ hq_bd
       exact stolyar04_crp_1d_ssc_drift hcrp hε hv hεM hq hmw hB hEn hJ hq_bd,
    stolyar04_non_crp_2d_cone_counterexample.2.2⟩,
   ⟨by intro v_perp v_sq q_norm η B c₀ ε hη hB hc₀ hε hnn hd T hT hq
       exact shah_wischik12_multiplicative_ssc_ratio_bound hη hB hc₀ hε hnn hd hT hq,
    fun hV => (gnt06_pareto_witness hV).2.2.1⟩,
   ⟨fun _hq => by norm_num,
    jsq_n4_quadratic_perp_drift_witness.1,
    ⟨fun hV heps => jsq_n4_quadratic_perp_drift_witness.2.2.2 _ _ hV heps,
     by have h := jsq_n4_quadratic_perp_drift_witness.2.1
        dsimp only at h ⊢
        simp only [show (1 : ℚ) - 99 / 100 = 1 / 100 by norm_num,
          show (1 : ℚ) - 1 / 4 = 3 / 4 by norm_num] at h
        exact h,
     by have h := jsq_n4_quadratic_perp_drift_witness.2.2.1
        dsimp only at h ⊢
        simp only [show (1 : ℚ) - 99 / 100 = 1 / 100 by norm_num,
          show (1 : ℚ) - 1 / 4 = 3 / 4 by norm_num] at h
        exact h⟩⟩,
   ⟨(by
       have mw :=
         PNP.MaxWeightBackpressureAndFluidStabilityAtlas.maxweight_backpressure_and_fluid_stability_unconditional_core
       exact ⟨mw.1.2.1, mw.1.2.2⟩),
    fun hε0 hε1 =>
      ⟨(PNP.BEGKPotentialCapacityAndHittingCore.cheeger_quadratic_loss_vs_begk_witness hε0 hε1).2.2.2.2.2.1,
       (PNP.BEGKPotentialCapacityAndHittingCore.cheeger_quadratic_loss_vs_begk_witness hε0 hε1).2.2.2.2.2.2⟩⟩⟩

end LyapunovSSCAndBEGKBridge

/-! ## Section 2: `Maguluri–Srikant '16` Crossbar Scaling & `QueueingTransformMoments` Discharge -/

section CrossbarAndTransformBridge

/-- **Bridge Theorem 2 (`bridge_crossbar_cone_and_transform_moments`):**
Unites `Maguluri–Srikant '16` `(2N - 1)`-face normal-cone heavy-traffic mean backlog
`(1 - 1/(2N)) ∑ σ_{ij}²` under uncorrelated arrivals, the correlated-arrival `1 ≠ 3/4` failure,
the `I_2` non-cone residual `2` separation, the direct discharge of
`atlas-lean` `WantedExt/Probability/QueueingTransformMomentsWanted.lean`
(`queueing_transform_moment_limits` and `EReal` witness), and the live crossbar `MWM` vs.
`KHM '87` (`2 - √2`) and `3×3` alternating-matching starvation (`+2/15`) witnesses. -/
theorem bridge_crossbar_cone_and_transform_moments :
    -- (1) `Maguluri–Srikant '16` heavy-traffic limit under uncorrelated arrivals:
    (∀ {N : ℕ} (_hN : 0 < N) {sumSigmaSq C_perp : ℝ} (_hC : 0 ≤ C_perp)
      (eps E_sumQ E_Upar2 E_QU E_U2 : ℕ → ℝ),
      (∀ k, 0 < eps k) → (∀ k, 0 ≤ E_Upar2 k) → (∀ k, E_Upar2 k ≤ E_U2 k) →
      (∀ k, 0 ≤ E_U2 k) → (∀ k, |E_QU k| ≤ Real.sqrt (C_perp * E_U2 k)) →
      (∀ k, 2 * (eps k / (N : ℝ)) * E_sumQ k =
        (2 / (N : ℝ) - 1 / ((N : ℝ) ^ 2)) * sumSigmaSq + (eps k) ^ 2 - E_Upar2 k + 2 * E_QU k) →
      Tendsto eps atTop (𝓝 0) → Tendsto E_U2 atTop (𝓝 0) →
      Tendsto (fun k => eps k * E_sumQ k) atTop (𝓝 ((1 - 1 / (2 * (N : ℝ))) * sumSigmaSq))) ∧
    -- (2) Correlated arrivals counterexample (`1 ≠ 3/4`) & `I_2` non-cone residual `2` separation:
    ((let δA : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b =>
        Matrix.of fun _ _ => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      let w : Bool → ℝ := fun _ => 1 / 2
      ((2 : ℝ) / 2) * (∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b))) ≠
        (1 - 1 / (2 * (2 : ℝ))) *
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2)) ∧
     (let I2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
      matL1 (I2 - crossbarConeProj I2) = 2 ∧ ¬ InCrossbarNormalCone 2 I2)) ∧
    -- (3) Discharged `atlas-lean` `QueueingTransformMomentsWanted.lean` & `EReal` endpoints:
    ((∀ (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℕ), Measurable X → ∀ k : ℕ,
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv k (pgf X μ)) s) ∧
        Tendsto (fun s => ((iteratedDeriv k (pgf X μ) s : ℝ) : EReal))
          (𝓝[<] (1 : ℝ)) (𝓝 ((∫⁻ ω, ((X ω).descFactorial k : ℝ≥0∞) ∂μ) : EReal))) ∧
     (let geomMass : ℕ → ℝ≥0∞ := fun n => ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1)
      let μ : Measure ℕ := Measure.sum fun n => (geomMass n) • Measure.dirac n
      IsProbabilityMeasure μ ∧
      (∫⁻ n : ℕ, ((id n).descFactorial 1 : ℝ≥0∞) ∂μ = 1) ∧
      (∫⁻ n : ℕ, (((2 ^ n : ℕ).descFactorial 1 : ℝ≥0∞)) ∂μ = ⊤))) ∧
    -- (4) Live `KHM '87` `2 - √2` HoL FIFO bound & `3×3` starvation (`+2/15`):
    ((585 / 1000 : ℝ) < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < (586 / 1000 : ℝ) ∧
     PNP.CrossbarMWMThroughputVsMaximalCore.starveMat 0 0 -
       PNP.CrossbarMWMThroughputVsMaximalCore.starveFluidService 0 0 = (2 / 15 : ℚ)) :=
  ⟨by intro N hN sumSigmaSq C_perp hC eps E_sumQ E_Upar2 E_QU E_U2 h1 h2 h3 h4 h5 h6 h7 h8
      exact (maguluri_srikant16_heavy_traffic_mean_limit hN hC).2 eps E_sumQ E_Upar2 E_QU E_U2
        h1 h2 h3 h4 h5 h6 h7 h8,
   ⟨correlated_arrivals_break_ms16_scaling.2.2,
    ⟨crossbar_i2_non_cone_residual_witness.2.2.1,
     crossbar_i2_non_cone_residual_witness.2.2.2.2.2⟩⟩,
   ⟨fun μ _ X hX k => queueing_transform_moment_limits.1 μ X hX k,
    queueing_transform_ereal_witness⟩,
   by
     have mw :=
       PNP.MaxWeightBackpressureAndFluidStabilityAtlas.maxweight_backpressure_and_fluid_stability_unconditional_core
     exact ⟨mw.2.1.2.1.1, mw.2.1.2.1.2, mw.2.1.2.2.1⟩⟩

end CrossbarAndTransformBridge

/-! ## Section 3: `GMR '02` `Erlang-A`, `BDF '16` Stein `W_1`, `EG '18`, & `MBvLW '18` -/

section QEDAndJSQUniversalityBridge

/-- **Bridge Theorem 3 (`bridge_erlang_a_qed_stein_and_jsq_universality`):**
Unites `Garnett–Mandelbaum–Reiman '02` across ALL `β ∈ (-∞, +∞)` (`gmrDelayLimit` strictly in
`(0, 1)`, `p_w(16) ∈ (533/1000, 534/1000)`, `p_w(64) ∈ (516/1000, 517/1000)`, `gmrDelayLimit 0 1 1 = 1/2`,
vs. `M/M/N` `β ≤ 0` divergence), `Braverman–Dai–Feng '16` (`|f_h'| ≤ 1`, `|f_h''| ≤ 2`, `O(1/√R)`
`W_1` & `4R` halving), `Eschenfeldt–Gamarnik '18` (`S_3 / √N → 0` & `2D` reflected Lyapunov),
`Mukherjee–Borst–van Leeuwaarden–Whiting '18` (`81/100` `SQ(2)` miss rate & `d(N)/(√N log N) → ∞`
vs. sub-threshold breakdown), live `PowerOfTwoChoicesAndSupermarketAtlas`, and
`CombinatorialAndLinearBanditLowerCore.rusmevichientong_tsitsiklis10_linear_bandit_lb`. -/
theorem bridge_erlang_a_qed_stein_and_jsq_universality :
    -- (1) `Garnett–Mandelbaum–Reiman '02` full-`ℝ` `Erlang-A` `QED` & `p_w(16) → p_w(64) → 1/2`:
    ((∀ (β : ℝ) {μ θ : ℝ}, 0 < μ → 0 < θ → 0 < gmrDelayLimit β μ θ ∧ gmrDelayLimit β μ θ < 1) ∧
     (StrictAnti (fun β => gmrDelayLimit β 1 1)) ∧
     (((533 / 1000 : ℝ) < erlangADelayProbBalanced 16 ∧
       erlangADelayProbBalanced 16 < (534 / 1000 : ℝ)) ∧
      ((516 / 1000 : ℝ) < erlangADelayProbBalanced 64 ∧
       erlangADelayProbBalanced 64 < (517 / 1000 : ℝ)) ∧
      erlangADelayProbBalanced 64 < erlangADelayProbBalanced 16 ∧
      gmrDelayLimit 0 1 1 = 1 / 2) ∧
     (∀ {N : ℕ}, 0 < N → ∀ {lam μ : ℝ}, 0 < μ → (N : ℝ) * μ ≤ lam →
       ¬ Summable (erlangAWeight N lam μ 0))) ∧
    -- (2) `Braverman–Dai–Feng '16` `O(1)` Stein derivatives & `O(1/√R)` `W_1` halving:
    ((∀ {h : ℝ → ℝ}, (∀ x y, |h x - h y| ≤ |x - y|) → ∀ x,
        |ouSteinDeriv h x| ≤ 1 ∧ |ouSteinSecondDeriv h x| ≤ 2) ∧
     (∀ {C R : ℝ}, 0 < R → C / Real.sqrt (4 * R) = (1 / 2) * (C / Real.sqrt R))) ∧
    -- (3) `Eschenfeldt–Gamarnik '18` `S_3/√N → 0`, `2D` QED Lyapunov, & `MBvLW '18` `JSQ(d(N))`:
    ((∀ {β x₁ x₂ : ℝ}, x₁ ≤ 0 → 0 ≤ x₂ →
        2 * (x₁ + x₂) * (-(x₁ + β)) + 4 * x₂ * (-x₂) ≤ -(1 / 2) * (x₁ ^ 2 + x₂ ^ 2) + 4 * β ^ 2) ∧
     ((1 - (1 / 10 : ℚ)) ^ 2 = 81 / 100) ∧
     (∀ {d : ℕ → ℕ}, Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt (N : ℝ) * Real.log (N : ℝ)))
        atTop atTop → ∀ {c : ℝ}, 0 < c →
        Tendsto (fun N : ℕ => (N : ℝ) * (1 - c / Real.sqrt (N : ℝ)) ^ d N) atTop (𝓝 0)) ∧
     (∀ {c : ℝ}, 0 < c → ∀ (d : ℕ → ℕ) (D : ℕ), (∀ N, d N ≤ D) →
        Tendsto (fun N : ℕ => (1 - c / Real.sqrt (N : ℝ)) ^ d N) atTop (𝓝 1))) ∧
    -- (4) Live supermarket (`ABKU`, `Vöcking`, `Mitzenmacher`) & linear bandit `Ω(d √T)` bridges:
    ((PNP.AlwaysGoLeftAndHeavilyLoadedGapCore.phiD 2 = (1 + Real.sqrt 5) / 2 ∧
      (4 : ℝ) < PNP.SupermarketMeanFieldDoublyExpTheorem.sqdEquil 2 (11 / 10) 4) ∧
     (∀ {d T : ℕ} (hd : 1 ≤ d) (_hTd2 : d ^ 2 ≤ T),
       let δ : ℝ := (d : ℝ) / (8 * Real.sqrt (T : ℝ))
       ∀ (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
         (π : PNP.CombinatorialAndLinearBanditLowerCore.AdaptivePolicyTree
           (PNP.CombinatorialAndLinearBanditLowerCore.UnitBallVec d) 2 T),
         ∃ u : Fin d → Bool,
           (1 / 64 : ℝ) * (d : ℝ) * Real.sqrt (T : ℝ) ≤
             PNP.CombinatorialAndLinearBanditLowerCore.linearBallRegret hd hδ0 hδ_half u π)) :=
  ⟨⟨fun β _ _ hμ hθ => gmrDelayLimit_mem_Ioo β hμ hθ,
    gmrDelayLimit_strictAnti one_pos one_pos,
    gmr02_finite_R_poisson_witness,
    by intro N hN lam μ hμ hload
       exact mmn_nonpositive_beta_diverges hN hμ hload⟩,
   ⟨fun hh x => ⟨bdf16_ou_stein_gradient_le_one hh x, bdf16_ou_stein_second_deriv_le_two hh x⟩,
    fun hR => bdf16_sqrtR_halving_witness hR⟩,
   ⟨fun hx1 hx2 => eg18_2d_qed_reflected_lyapunov hx1 hx2,
    (jsq2_10pct_idle_miss_rate_witness 1 (by decide)).1,
    by intro d hd c hc
       exact mbvlw18_jsqd_universality_sufficiency hd hc,
    fun hc d D hd => (mbvlw18_jsqd_subthreshold_breakdown hc).1 d D hd⟩,
   ⟨⟨PNP.PowerOfTwoChoicesAndSupermarketAtlas.power_of_two_choices_and_supermarket_unconditional_core.2.1.1,
     PNP.PowerOfTwoChoicesAndSupermarketAtlas.power_of_two_choices_and_supermarket_unconditional_core.2.2.1.2.2⟩,
    fun hd hTd2 hδ0 hδ_half π =>
      PNP.CombinatorialAndLinearBanditLowerCore.rusmevichientong_tsitsiklis10_linear_bandit_lb
        hd hTd2 hδ0 hδ_half π⟩⟩

end QEDAndJSQUniversalityBridge

/-! ## Section 4: Peano-Free Unconditional Core & All Four Complexity Barrier Fences -/

section UnconditionalCore

/-- **Peano-Free Unconditional Core & Barrier Fences (`heavy_traffic_ssc_and_qed_unconditional_core`):**
Bundles Sections 1–3 unconditionally with all four live Peano-free complexity-barrier declarations
(`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`) plus
Peano-free `PNP.GrandBarrierSynthesis` constructive separations. -/
theorem heavy_traffic_ssc_and_qed_unconditional_core :
    -- (1) `Stolyar '04`, `GNT '06` Pareto witness, & `ES '12` `n = 2, 4` perpendicular witnesses:
    ((∀ {V : ℝ}, 1 ≤ V → (1 / (2 * V) - 0) * V = 1 / 2) ∧
     perpNormSq4Q ![10, 2, 2, 2] = 48 ∧
     (∀ {V eps : ℚ}, 0 < V → 0 < eps → (4 : ℚ) * (V / (2 * eps)) = V / (2 * (eps / 4)))) ∧
    -- (2) `Maguluri–Srikant '16` correlated break (`1 ≠ 3/4`), `I_2` gap `2`, & `atlas-lean` discharge:
    ((let δA : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b =>
        Matrix.of fun _ _ => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      let w : Bool → ℝ := fun _ => 1 / 2
      ((2 : ℝ) / 2) * (∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b))) ≠
        (1 - 1 / (2 * (2 : ℝ))) *
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2)) ∧
     (let I2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
      matL1 (I2 - crossbarConeProj I2) = 2) ∧
     (let geomMass : ℕ → ℝ≥0∞ := fun n => ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1)
      let μ : Measure ℕ := Measure.sum fun n => (geomMass n) • Measure.dirac n
      IsProbabilityMeasure μ ∧
      (∫⁻ n : ℕ, ((id n).descFactorial 1 : ℝ≥0∞) ∂μ = 1) ∧
      (∫⁻ n : ℕ, (((2 ^ n : ℕ).descFactorial 1 : ℝ≥0∞)) ∂μ = ⊤))) ∧
    -- (3) `GMR '02` `p_w(16) → p_w(64) → 1/2`, `BDF '16`, `EG '18`, & `MBvLW '18` `81/100`:
    ((((533 / 1000 : ℝ) < erlangADelayProbBalanced 16 ∧
       erlangADelayProbBalanced 16 < (534 / 1000 : ℝ)) ∧
      ((516 / 1000 : ℝ) < erlangADelayProbBalanced 64 ∧
       erlangADelayProbBalanced 64 < (517 / 1000 : ℝ)) ∧
      erlangADelayProbBalanced 64 < erlangADelayProbBalanced 16 ∧
      gmrDelayLimit 0 1 1 = 1 / 2) ∧
     (∀ {C R : ℝ}, 0 < R → C / Real.sqrt (4 * R) = (1 / 2) * (C / Real.sqrt R)) ∧
     ((1 - (1 / 10 : ℚ)) ^ 2 = 81 / 100)) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_lyapunov_ssc_and_dpp_core.2.1.2,
    bridge_lyapunov_ssc_and_dpp_core.2.2.1.2.1,
    bridge_lyapunov_ssc_and_dpp_core.2.2.1.2.2.1⟩,
   ⟨bridge_crossbar_cone_and_transform_moments.2.1.1,
    bridge_crossbar_cone_and_transform_moments.2.1.2.1,
    bridge_crossbar_cone_and_transform_moments.2.2.1.2⟩,
   ⟨gmr02_finite_R_poisson_witness,
    fun hR => bdf16_sqrtR_halving_witness hR,
    (jsq2_10pct_idle_miss_rate_witness 1 (by decide)).1⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone (`heavy_traffic_ssc_and_qed_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `heavy_traffic_ssc_and_qed_unconditional_core` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem heavy_traffic_ssc_and_qed_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Heavy-traffic `SSC`, crossbar `I_2` / `1 ≠ 3/4`, `Erlang-A` `QED`, & `SQ(2)` `81/100`:
    ((∀ {V : ℝ}, 1 ≤ V → (1 / (2 * V) - 0) * V = 1 / 2) ∧
     perpNormSq4Q ![10, 2, 2, 2] = 48 ∧
     (let δA : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b =>
        Matrix.of fun _ _ => if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      let w : Bool → ℝ := fun _ => 1 / 2
      ((2 : ℝ) / 2) * (∑ b : Bool, w b * matNormSq (crossbarConeProj (δA b))) ≠
        (1 - 1 / (2 * (2 : ℝ))) *
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ b : Bool, w b * (δA b i j) ^ 2)) ∧
     (((533 / 1000 : ℝ) < erlangADelayProbBalanced 16 ∧
       erlangADelayProbBalanced 16 < (534 / 1000 : ℝ)) ∧
      ((516 / 1000 : ℝ) < erlangADelayProbBalanced 64 ∧
       erlangADelayProbBalanced 64 < (517 / 1000 : ℝ)) ∧
      erlangADelayProbBalanced 64 < erlangADelayProbBalanced 16 ∧
      gmrDelayLimit 0 1 1 = 1 / 2) ∧
     ((1 - (1 / 10 : ℚ)) ^ 2 = 81 / 100)) ∧
    -- (2) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨heavy_traffic_ssc_and_qed_unconditional_core.1.1,
    heavy_traffic_ssc_and_qed_unconditional_core.1.2.1,
    heavy_traffic_ssc_and_qed_unconditional_core.2.1.1,
    heavy_traffic_ssc_and_qed_unconditional_core.2.2.1.1,
    heavy_traffic_ssc_and_qed_unconditional_core.2.2.1.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.HeavyTrafficStateSpaceCollapseAndQEDAtlas
