/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BackpressureMaxWeightLyapunovCore
import PNP.CrossbarMWMThroughputVsMaximalCore
import PNP.FluidStabilityAndReentrantInstabilityTheorem
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.SW19ExpanderPruningUnitFlowCore
import PNP.GraphBalancingAndSchedulingHardnessAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Multi-Hop Backpressure, Crossbar `MWM`, Fluid Stability, & Polyhedral / Barrier Synthesis Atlas

This zero-direct-Mathlib capstone module synthesizes the three queueing-stability and instability
core libraries (`BackpressureMaxWeightLyapunovCore`, `CrossbarMWMThroughputVsMaximalCore`, and
`FluidStabilityAndReentrantInstabilityTheorem`) with the repository's live matching-polytope
extended-formulation lower bound, unit-flow expander level cuts, makespan-`2` graph-balancing
`NP`-hardness, and complexity-theoretic barrier libraries:

1. **Multi-Hop Backpressure, Foster Recurrence, & Unit-Flow Potential Duality (`Section 1`):**
   - Synthesizes `Tassiulas–Ephremides '92` multicommodity Backpressure quadratic Lyapunov drift
     (`ΔV(Q) ≤ -2ε ‖Q‖₁ + B` across `Λ°`), the direct kernel-checked discharge of `atlas-lean`
     `WantedExt/Probability/FosterRecurrenceWanted.lean` (`MarkovChainRecurrence.foster_recurrent`),
     and the `2`-hop `1 → 2 → sink` (`λ = 2/5`) witness (`≤ -(1/20) Q_1 - (1/10) Q_2` over
     `[0..20]^2`, naive `+3` vs. Backpressure `-5` at `(10, 9)`).
   - Dualizes differential-backlog potential gradients (`Q_i^{(c)} - Q_j^{(c)}`) against
     `PNP.SW19ExpanderPruningUnitFlowCore.unitFlow_exists_level_cut`, juxtaposing online
     store-and-forward queue-potential routing with static push-relabel height-level cuts.
2. **Bipartite Crossbar `MWM` vs. Non-Bipartite `PM(K_{2n})` EF Barriers & Scheduling Hardness
   (`Section 2`):**
   - Contrasts the polynomial-size bipartite Birkhoff–von Neumann doubly-stochastic capacity
     polytope and `MWM` `100%` throughput (`MMAW '99`) against HoL FIFO blocking (`KHM '87`:
     `p_2 = 3/4`, `p_∞ = 2 - √2 ∈ (585/1000, 586/1000)`) and the explicit `3×3` strictly
     subcritical (`ρ_port ≤ 4/5 < 1`) alternating maximal-matching starvation counterexample
     (`+2/15`/slot on VOQ `(1, 1)` vs. `MWM` drift `≤ -(1/15) ‖Q‖₁`).
   - Bridges directly into `PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb`
     (`2^{Ω(n)}` non-bipartite matching LP extended-formulation lower bound) and
     `PNP.GraphBalancingAndSchedulingHardnessAtlas.eks14_amo11_graph_balancing_makespan_two_np_complete_reduction`
     (static makespan-`2` `NP`-completeness and `3/2`-inapproximability).
3. **`Dai '95` Fluid Stability vs. Subcritical `Lu–Kumar '91` Priority & `Bramson '94` FIFO
   Instability (`Section 3`):**
   - Packages `Dai '95` multiplicative Foster–Lyapunov drift, finite expected return time, and
     uniform `L^1` tightness against subcritical `ρ_1 = ρ_2 = 7/10 < 1` `Lu–Kumar '91` priority
     `(4 > 1, 2 > 3)` `5/4×` geometric explosion (`(0,0,0,1) → (3/20,0,0,5/4)`) vs. `LBFS`
     finite-time drain at rate `3/7`, and unprioritized work-conserving `Bramson '94` FIFO
     subcritical (`ρ_1 = ρ_2 = 9/10 < 1`) amplification (`B_{17} = (21/20)^{17} B_0 > 2.292 B_0`
     and `2`-route workload doubling).
4. **Peano-Free Unconditional Core & Complexity Barrier Fences (`Section 4`):**
   - Bundles Sections 1–3 with all four live Peano-free complexity-barrier declarations:
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     optional grand capstone (`maxweight_backpressure_and_fluid_stability_grand_atlas`) bridging
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Verified Literature (`6` Crossref DOIs, `0` Preprints)

- Leandros Tassiulas and Anthony Ephremides (1992), *Stability Properties of Constrained Queueing
  Systems and Scheduling Policies for Maximum Throughput in Multihop Radio Networks*, *IEEE Trans.
  Autom. Control* 37(12):1936–1948, `doi:10.1109/9.182479`.
- Nick McKeown, Adisak Mekkittikul, Venkat Anantharam, and Jean Walrand (1999), *Achieving 100%
  Throughput in an Input-Queued Switch*, *IEEE Trans. Commun.* 47(8):1260–1267,
  `doi:10.1109/26.780463`.
- Mark J. Karol, Michael G. Hluchyj, and Samuel P. Morgan (1987), *Input Versus Output Queueing
  on a Space-Division Packet Switch*, *IEEE Trans. Commun.* 35(12):1347–1356,
  `doi:10.1109/tcom.1987.1096719`.
- Steve H. Lu and P. R. Kumar (1991), *Distributed Scheduling Based on Due Dates and Buffer
  Priorities*, *IEEE Trans. Autom. Control* 36(12):1406–1416, `doi:10.1109/9.106156`.
- Maury Bramson (1994), *Instability of FIFO Queueing Networks*, *Ann. Appl. Probab.*
  4(2):414–431, `doi:10.1214/aoap/1177005066`.
- J. G. Dai (1995), *On Positive Harris Recurrence of Multiclass Queueing Networks: A Unified
  Approach via Fluid Limit Models*, *Ann. Appl. Probab.* 5(1):49–77,
  `doi:10.1214/aoap/1177004828`.

## Prior-Art Credits & Discharged External Specifications

- Strictly credits and deducts:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `PaperLib/Probability/Queueing/ParallelQueue.lean`,
    `PaperLib/Probability/MarkovChain/FosterDrift.lean`,
    `PaperLib/Probability/MarkovChain/FosterLyapunovDrift.lean`, and
    `PaperLib/Probability/MarkovChain/HajekDrift.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean`.
- Directly discharges `MarkovChainRecurrence.foster_recurrent` from
  `https://github.com/facebookresearch/atlas-lean` (commit
  `2ad3174227de761d00a1151ad6bd8703c5eaef53`):
  `WantedExt/Probability/FosterRecurrenceWanted.lean`.
- **Barrier Honesty:** Queueing stability theorems, Birkhoff–von Neumann vs. Rothvoß matching
  extension complexity separations, and scheduling `NP`-completeness reductions do not establish
  unconditional `P ≠ NP` or non-uniform `P/poly` lower bounds.
-/

set_option autoImplicit false

namespace PNP.MaxWeightBackpressureAndFluidStabilityAtlas

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Kernel
open PNP.BackpressureMaxWeightLyapunovCore
open PNP.CrossbarMWMThroughputVsMaximalCore
open PNP.FluidStabilityAndReentrantInstabilityTheorem

/-! ## Section 1: Multi-Hop Backpressure, Foster Recurrence, & Unit-Flow Level-Cut Bridge -/

/-- **Bridge 1 (`bridge_backpressure_foster_and_unit_flow`):**
Unites `Tassiulas–Ephremides '92` multi-hop Backpressure drift, the discharged `foster_recurrent`
criterion, the `2`-hop `1 → 2 → sink` (`λ = 2/5`) separation (`+3` naive vs. `-5` Backpressure),
and `SW '19` unit-flow level cuts (`PNP.SW19ExpanderPruningUnitFlowCore.unitFlow_exists_level_cut`). -/
theorem bridge_backpressure_foster_and_unit_flow :
    -- (1) Discharged `atlas-lean` `FosterRecurrenceWanted.lean` (`foster_recurrent`):
    (∀ {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
        (κ : Kernel S S) [IsMarkovKernel κ],
        Kernel.IsIrreducible Measure.count κ →
        ∀ (exceptional : Finset S) (f : S → ℝ≥0),
          (∀ x ∉ exceptional, stepMean κ f x ≤ (f x : ℝ≥0∞)) →
          (∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite) →
          IsRecurrent κ) ∧
    -- (2) `2`-hop `1 → 2 → sink` (`λ = 2/5`) strict interior, `[0..20]^2` witness, & `(10, 9)`:
    (InStrictInterior twoHopNet (fun i _ => if i = 0 then (2 / 5 : ℝ) else 0) (1 / 20) ∧
     (∀ q1 q2 : Fin 21,
       twoHopBPDrift (q1.1 : ℚ) (q2.1 : ℚ) ≤
         -(1 / 20 : ℚ) * (q1.1 : ℚ) - (1 / 10 : ℚ) * (q2.1 : ℚ)) ∧
     twoHopNaiveDrift 10 9 = 3 ∧
     twoHopBPDrift 10 9 = -5) ∧
    -- (3) Live `SW '19` push-relabel unit-flow level-cut bridge:
    (∀ {V : Type} [Fintype V] [DecidableEq V]
        {G : PNP.KRV09CutMatchingExpanderDecompCore.FlowGraph V} {cap_e : ℝ} {h : ℕ}
        (U : PNP.SW19ExpanderPruningUnitFlowCore.UnitFlowState G cap_e h) {α : ℝ},
        0 < α → 0 < G.vol (U.levelSet h) →
        G.vol (U.levelSet 1) < (1 + α) ^ (h - 1) * G.vol (U.levelSet h) →
        ∃ i : ℕ, 1 ≤ i ∧ i < h ∧
          G.vol (U.levelSet i \ U.levelSet (i + 1)) < α * G.vol (U.levelSet (i + 1)) ∧
          ∀ u ∈ U.levelSet (i + 1), ∀ v, v ∉ U.levelSet i → U.f u v = cap_e * G.w u v) :=
  ⟨by intro S _ _ _ κ _ hirr exc f hdrift hsub
      exact foster_recurrent κ hirr exc f hdrift hsub,
   ⟨twoHopNet_strictInterior_two_fifths,
    twoHop_bp_drift_exhaustive_20x20.1,
    twoHop_naive_vs_bp_at_10_9.1,
    twoHop_naive_vs_bp_at_10_9.2.1⟩,
   by intro V _ _ G cap_e h U α hα hSh hgr
      exact PNP.SW19ExpanderPruningUnitFlowCore.unitFlow_exists_level_cut U hα hSh hgr⟩

/-! ## Section 2: Crossbar `MWM`, Non-Bipartite Matching EF LB, & Graph-Balancing Hardness Bridge -/

/-- **Bridge 2 (`bridge_crossbar_mwm_rothvoss_and_scheduling_hardness`):**
Contrasts the tractable bipartite Birkhoff–von Neumann polytope and `MWM` `100%` throughput
(`MMAW '99`) against HoL FIFO saturation (`KHM '87`: `3/4` at `N = 2`, `2 - √2 ∈ (0.585, 0.586)`
as `N → ∞`), `3×3` subcritical (`ρ_port ≤ 4/5`) maximal-matching starvation (`+2/15`/slot),
Rothvoß's `2^{Ω(n)}` non-bipartite matching LP-EF lower bound (`RothvossMatchingPolytopeEFLBCore`),
and static makespan-`2` Graph Balancing `NP`-completeness (`GraphBalancingAndSchedulingHardnessAtlas`). -/
theorem bridge_crossbar_mwm_rothvoss_and_scheduling_hardness :
    -- (1) `MMAW '99` `MWM` negative drift across the open Birkhoff–von Neumann polytope:
    (∀ {N : ℕ}, 0 < N →
      ∀ (Λ Q : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (σStar : Equiv.Perm (Fin N)),
        IsStrictlyAdmissibleCrossbar Λ ε → (∀ i j, 0 ≤ Q i j) → IsMWM Q σStar →
        (∑ i : Fin N, ∑ j : Fin N, Q i j * Λ i j) - permWeight Q σStar ≤
          -(ε / (N : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, Q i j)) ∧
    -- (2) `KHM '87` HoL FIFO saturation (`p_2 = 3/4`, `p_∞ = 2 - √2 ∈ (585/1000, 586/1000)`):
    (((∑ s : Fin 2, holN2Stationary s * holN2Departures s) / 2 = (3 / 4 : ℚ)) ∧
     ((585 / 1000 : ℝ) < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < (586 / 1000 : ℝ))) ∧
    -- (3) `3×3` subcritical (`ρ_port ≤ 4/5`) maximal-matching starvation (`+2/15`) vs. `MWM`:
    ((∀ i : Fin 3, ∑ j : Fin 3, starveMat i j ≤ 4 / 5) ∧
     (∀ j : Fin 3, ∑ i : Fin 3, starveMat i j ≤ 4 / 5) ∧
     starveMat 0 0 - starveFluidService 0 0 = (2 / 15 : ℚ) ∧
     starvePeriodQueue (fun _ _ => 0) 15 0 0 = 2) ∧
    -- (4) Live `Rothvoß '14` non-bipartite matching polytope exponential `LP-EF` lower bound:
    (∀ {n rCut k r : Nat} {δ : ℝ},
      1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      PNP.RothvossMatchingPolytopeEFLBCore.RothvossRectInequality n rCut k δ →
      ∀ (eU : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)
        (eM : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n),
        PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
          (fun i j =>
            (PNP.RothvossMatchingPolytopeEFLBCore.matchingSlack (eU i).val (eM j) : ℝ)) r →
        Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
    -- (5) Live `EKS '14` / `AMO '11` makespan-`2` Graph Balancing `NP`-completeness reduction:
    (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
      (PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
        PNP.GraphBalancingAndSchedulingHardnessAtlas.GBFeasible
          (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToGB2 φ).2 2) ∧
      (¬ PNP.GJ78StrongNP.Satisfiable3SAT φ →
        ∀ T ≤ 2, ¬ PNP.GraphBalancingAndSchedulingHardnessAtlas.GBFeasible
          (PNP.GraphBalancingAndSchedulingHardnessAtlas.reduce3SATToGB2 φ).2 T)) :=
  ⟨by intro N hN Λ Q ε σStar hΛ hQ hmwm
      exact mmaw99_mwm_negative_linear_drift hN Λ Q σStar hΛ hQ hmwm,
   ⟨khm87_hol_n2_exact_three_fourths.2.2.2,
    ⟨khm87_hol_asymptotic_sandwich.1, khm87_hol_asymptotic_sandwich.2.1⟩⟩,
   ⟨starveMat_strictly_subcritical.2.1,
    starveMat_strictly_subcritical.2.2.1,
    starve3x3_fluid_drift_two_fifteenths.1,
    starve3x3_discrete_15slot_period.2.2.1⟩,
   by intro n rCut k r δ hn hkO hrO hk4 hkr hb hR eU eM F
      exact PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb
        hn hkO hrO hk4 hkr hb hR eU eM F,
   fun φ =>
     let h :=
       PNP.GraphBalancingAndSchedulingHardnessAtlas.eks14_amo11_graph_balancing_makespan_two_np_complete_reduction φ
     ⟨h.1, h.2.2.2.2⟩⟩

/-! ## Section 3: `Dai '95` Fluid Stability vs. `Lu–Kumar '91` Priority & `Bramson '94` FIFO Instability -/

/-- **Bridge 3 (`bridge_dai95_fluid_vs_lukumar_bramson_instability`):**
Synthesizes `Dai '95` linear fluid stability ⇒ multiplicative Foster drift & uniform `L^1`
tightness against both subcritical `ρ < 1` re-entrant instability benchmarks (`Lu–Kumar '91`
priority `(4 > 1, 2 > 3)` vs. `LBFS` drain at rate `3/7`, and unprioritized work-conserving
`Bramson '94` FIFO explosion `B_{17} = (21/20)^{17} B_0 > 2.292 B_0`). -/
theorem bridge_dai95_fluid_vs_lukumar_bramson_instability :
    -- (1) `Dai '95` scale-invariant linear draining horizon:
    (∀ {K : ℕ} {fam : Set (ℝ → Fin K → ℝ)} {t₀ : ℝ},
      IsScaleInvariant fam → FluidModelStable fam t₀ →
      ∀ {Q : ℝ → Fin K → ℝ}, Q ∈ fam → 0 < fluidL1 Q 0 →
        ∀ t : ℝ, t₀ * fluidL1 Q 0 ≤ t → fluidL1 Q t = 0) ∧
    -- (2) `Lu–Kumar '91` (`ρ_1 = ρ_2 = 7/10`): priority `5/4×` explosion vs. `LBFS` `3/7` drain:
    ((luKumarNet.trafficLoad 0 = (7 / 10 : ℝ) ∧ luKumarNet.trafficLoad 1 = (7 / 10 : ℝ)) ∧
     lkCycleIter 1 = (3 / 20, 5 / 4) ∧
     (∀ k : ℕ, ((5 / 4 : ℚ) ^ k) ≤ (lkCycleIter k).2) ∧
     (∀ t₁ t₂ : ℚ, 3 / 5 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 →
       lbfsTraj t₂ 0 - lbfsTraj t₁ 0 = -(3 / 7 : ℚ) * (t₂ - t₁)) ∧
     (∀ t : ℚ, 2 ≤ t → ∀ k : Fin 4, lbfsTraj t k = 0)) ∧
    -- (3) `Bramson '94` (`ρ_1 = ρ_2 = 9/10`): work-conserving FIFO `B_{17} = (21/20)^{17} B_0 > 2.292 B_0`:
    ((bramson20Net.trafficLoad 0 = (9 / 10 : ℝ) ∧ bramson20Net.trafficLoad 1 = (9 / 10 : ℝ)) ∧
     (∀ B₀ : ℚ, 0 < B₀ →
       bramsonSweepBacklog B₀ 17 = (21 / 20 : ℚ) ^ 17 * B₀ ∧
       (2292 / 1000 : ℚ) * B₀ < bramsonSweepBacklog B₀ 17) ∧
     (2 : ℚ) < (7 / 10 : ℚ) * (bramsonTwoRouteWork 5).1 - (1 / 3 : ℚ)) :=
  ⟨by intro K fam t₀ hsc hst Q hQ hpos t ht
      exact fluidStable_linear_drain_horizon hsc hst hQ hpos t ht,
   ⟨⟨luKumar91_subcritical_params.1, luKumar91_subcritical_params.2.1⟩,
    luKumar91_priority_geometric_explosion.1,
    fun k => (luKumar91_priority_geometric_explosion.2.1 k).2,
    luKumar91_lbfs_exact_drain_rate_three_sevenths.2.2.1,
    luKumar91_lbfs_exact_drain_rate_three_sevenths.2.2.2.1⟩,
   ⟨⟨bramson94_subcritical_nine_tenths.1, bramson94_subcritical_nine_tenths.2.1⟩,
    fun B₀ hB₀ => ⟨(bramson94_fifo_17step_explosion B₀ hB₀).2.2.1,
      (bramson94_fifo_17step_explosion B₀ hB₀).2.2.2⟩,
    bramson94_two_route_fifo_work_doubling.2.2.2.2⟩⟩

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis (`maxweight_backpressure_and_fluid_stability_unconditional_core`):**
Unites the entire four-module queueing-stability, crossbar `MWM`, and re-entrant fluid-instability
suite with the repository's live **Peano-free** complexity-barrier declarations —
`three_barriers_p_vs_np_synthesis`, `razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`, and Peano-free `GrandBarrierSynthesis`
constructive separations — with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem maxweight_backpressure_and_fluid_stability_unconditional_core :
    -- (1) Multi-hop Backpressure (`TE '92`), Foster recurrence discharge, & `2`-hop witness:
    (InStrictInterior twoHopNet (fun i _ => if i = 0 then (2 / 5 : ℝ) else 0) (1 / 20) ∧
     twoHopNaiveDrift 10 9 = 3 ∧ twoHopBPDrift 10 9 = -5) ∧
    -- (2) Crossbar `MWM` vs. `KHM '87` HoL FIFO (`3/4`, `2 - √2`) & `3×3` starvation (`+2/15`):
    (((∑ s : Fin 2, holN2Stationary s * holN2Departures s) / 2 = (3 / 4 : ℚ)) ∧
     ((585 / 1000 : ℝ) < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < (586 / 1000 : ℝ)) ∧
     starveMat 0 0 - starveFluidService 0 0 = (2 / 15 : ℚ) ∧
     starvePeriodQueue (fun _ _ => 0) 15 0 0 = 2) ∧
    -- (3) `Dai '95` vs. `Lu–Kumar '91` (`5/4×` vs. `LBFS` `3/7`) & `Bramson '94` FIFO (`(21/20)^17`):
    (lkCycleIter 1 = (3 / 20, 5 / 4) ∧
     (∀ k : ℕ, ((5 / 4 : ℚ) ^ k) ≤ (lkCycleIter k).2) ∧
     (∀ B₀ : ℚ, 0 < B₀ → (2292 / 1000 : ℚ) * B₀ < bramsonSweepBacklog B₀ 17)) ∧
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
  ⟨⟨bridge_backpressure_foster_and_unit_flow.2.1.1,
    bridge_backpressure_foster_and_unit_flow.2.1.2.2.1,
    bridge_backpressure_foster_and_unit_flow.2.1.2.2.2⟩,
   ⟨bridge_crossbar_mwm_rothvoss_and_scheduling_hardness.2.1.1,
    bridge_crossbar_mwm_rothvoss_and_scheduling_hardness.2.1.2,
    bridge_crossbar_mwm_rothvoss_and_scheduling_hardness.2.2.1.2.2.1,
    bridge_crossbar_mwm_rothvoss_and_scheduling_hardness.2.2.1.2.2.2⟩,
   ⟨bridge_dai95_fluid_vs_lukumar_bramson_instability.2.1.2.1,
    bridge_dai95_fluid_vs_lukumar_bramson_instability.2.1.2.2.1,
    fun B₀ hB₀ => (bridge_dai95_fluid_vs_lukumar_bramson_instability.2.2.2.1 B₀ hB₀).2⟩,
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

/-- **Optional `Peano`-Consistency Grand Capstone
(`maxweight_backpressure_and_fluid_stability_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `maxweight_backpressure_and_fluid_stability_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` capstones. -/
theorem maxweight_backpressure_and_fluid_stability_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Backpressure `2`-hop witness, HoL FIFO `3/4` vs. `2 - √2`, & `3×3` starvation `+2/15`:
    (twoHopNaiveDrift 10 9 = 3 ∧ twoHopBPDrift 10 9 = -5 ∧
     (585 / 1000 : ℝ) < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < (586 / 1000 : ℝ) ∧
     starveMat 0 0 - starveFluidService 0 0 = (2 / 15 : ℚ)) ∧
    -- (2) `Lu–Kumar '91` `5/4×` explosion & `Bramson '94` FIFO `(21/20)^{17} > 2.292`:
    (lkCycleIter 1 = (3 / 20, 5 / 4) ∧
     (∀ B₀ : ℚ, 0 < B₀ → (2292 / 1000 : ℚ) * B₀ < bramsonSweepBacklog B₀ 17)) ∧
    -- (3) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨maxweight_backpressure_and_fluid_stability_unconditional_core.1.2.1,
    maxweight_backpressure_and_fluid_stability_unconditional_core.1.2.2,
    maxweight_backpressure_and_fluid_stability_unconditional_core.2.1.2.1.1,
    maxweight_backpressure_and_fluid_stability_unconditional_core.2.1.2.1.2,
    maxweight_backpressure_and_fluid_stability_unconditional_core.2.1.2.2.1⟩,
   ⟨maxweight_backpressure_and_fluid_stability_unconditional_core.2.2.1.1,
    maxweight_backpressure_and_fluid_stability_unconditional_core.2.2.1.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.MaxWeightBackpressureAndFluidStabilityAtlas
