/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiprocessorSRPTFlowTimeCore
import PNP.SpeedAugmentationAndNonClairvoyantCore
import PNP.WeightedFlowTimeCompetitiveBarriersCore
import PNP.GraphBalancingAndSchedulingHardnessAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Multiprocessor Flow-Time Phase Transition, Speed Augmentation, & Complexity Barriers Atlas

This zero-direct-Mathlib synthesis atlas unifies the four-module flow-time, resource-augmentation,
weighted-flow, and scheduling-hardness suite into a single four-regime phase transition and connects
it to the repository's live scheduling-hardness and complexity-barrier trunks.

## The Four-Regime Multiprocessor Flow-Time Phase Transition

1. **Regime I — Clairvoyant Unweighted Flow Time & Strong `NP`-Completeness
   (`PNP.MultiprocessorSRPTFlowTimeCore`):**
   - **Single-machine vs. multiprocessor phase transition (`Leonardi–Raz '07`,
     `doi:10.1016/j.jcss.2006.10.018`):** Contrasts single-machine `SRPT` exact optimality
     (`single_machine_srpt_optimal_contrast`) against the `m = 2` `SRPT` break
     (`lr07_m2_srpt_break`: `16 + 3k > 16 + 2k`) and the tight `Θ(log(min(n/m, P)))` cascade
     (`lr07_cascade_exact_checkpoints`: `1.559 → 1.821 → 2.075 → > 7/2`,
     `lr07_cascade_general_lower_bound`, `lr07_srpt_log_min_upper`).
   - **Non-migratory immediate dispatch (`Awerbuch–Azar–Leonardi–Regev '02`,
     `doi:10.1137/s009753970037446x`):** Achieves `O(log(min(n, P)))` total flow time with zero
     job migration (`aalr02_non_migratory_log_min_upper`).
   - **Strong `NP`-completeness discharging two open `atlas-lean` `WantedExt` specifications
     (`Labetoulle–Lawler–Lenstra–Rinnooy Kan '84`, `doi:10.1016/b978-0-12-566780-7.50020-9`):**
     Reduces `3-SAT` via `3-PARTITION` directly to `1 | r_j, pmtn | ∑ w_j C_j`
     (`lllrk84_3sat_to_pwcr_strong_np_complete`, discharging
     `PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean`) and `P | r_j | ∑ (C_j - r_j)`
     (`lllrk84_3sat_to_pptf_strong_np_complete`, discharging
     `ParallelProcessorTotalFlowTimeWanted.lean`), with polynomial-time decidable `NP` verifiers.
2. **Regime II — Non-Clairvoyant Scheduling & Resource-Augmentation Collapse
   (`PNP.SpeedAugmentationAndNonClairvoyantCore`):**
   - **Deterministic non-clairvoyant wall (`Motwani–Phillips–Torng '94`,
     `doi:10.1016/0304-3975(94)90151-1`):** Exact `k = 12` periodic sequential-arrival witness
     (`mpt94_k12_periodic_witness`: `2016 / 366 = 336 / 61 ≈ 5.51×`) and unconditional
     `Ω(n^{1/3})` lower bound against every causal deterministic non-clairvoyant algorithm
     (`mpt94_deterministic_nonclairvoyant_omega_n_cbrt`).
   - **Randomized non-clairvoyant escape (`Becchetti–Leonardi '04`,
     `doi:10.1145/1008731.1008732`):** Geometric-hazard `RMLF` `O(log n)` / `O(log n · log(n/m))`
     upper bounds (`bl04_geometric_hazard_bound`, `bl04_rmlf_log_n_and_multiprocessor_upper`) and
     constructive randomized smash of the `k = 12` deterministic wall
     (`bl04_randomized_breaks_mpt94_wall`: expected flow `366 = OPT_1 < 2016 = SETF_1`).
   - **Speed-augmentation collapse (`Kalyanasundaram–Pruhs '00`, `doi:10.1145/347476.347479`;
     `Phillips–Stein–Torng–Wein '02`, `doi:10.1007/s00453-001-0068-9`):** `(1 + ε)`-speed `SETF`
     is `(1 + 1/ε)`-competitive (`kp00_setf_resource_augmentation`) and collapses the `5.51×`
     `k = 12` witness to `192 / 366 = 32 / 61 ≈ 0.525` at speed `3/2` (`kp00_mpt94_k12_collapse`);
     `(2 - 1/m)`-speed `SRPT` is `1`-competitive against speed-`1` offline `OPT` via `(P₁ ∧ P₂)`
     majorization (`pstw02_srpt_one_competitive`), with tight threshold
     `pstw02_speed_threshold_tight`.
3. **Regime III — Weighted Flow-Time Competitive Barriers & `HDF` Speed Collapse
   (`PNP.WeightedFlowTimeCompetitiveBarriersCore`):**
   - **Fractional `HDF` optimality & dyadic upper bounds (`Chekuri–Khanna–Zhu '01`,
     `doi:10.1145/380752.380778`; `Bansal–Dhamdhere '07`, `doi:10.1145/1290672.1290676`):**
     `hdf_fractional_optimal`, single-class `2`- and `4`-approximations
     (`ckz01_single_weight_class_two_approx`, `ckz01_single_size_class_hwf_four_approx`), and
     `O(log W)` / `O(log P)` weighted flow bounds (`bd07_log_W_weighted_flow_bound`,
     `bd07_log_P_weighted_flow_bound`).
   - **Speed-`1` weighted-flow impossibility (`Bansal–Chan '09`,
     `doi:10.1137/1.9781611973068.134`):** Unconditional deterministic lower bound `> 4/3`
     (`bc09_deterministic_lower_bound_gt_four_thirds`) and Capped Robust Backlog `ω(1)`
     impossibility (`bc09_speed_one_omega_one_impossibility`).
   - **`HDF` speed-`1` `Ω(P)` blowup vs. `(1 + ε)`-speed collapse
     (`Becchetti–Leonardi–Marchetti-Spaccamela–Pruhs '06`, `doi:10.1016/j.jda.2005.12.001`):**
     Exact `(P + 3) / 5` blowup (`blmsp06_hdf1_blowup_general`, yielding `43/5 = 8.60×` at
     `P = 40` in `blmsp06_p40_hdf1_witness`), general `(1 + ε)`-speed `HDF` `(1 + 1/ε)`-competitive
     theorem (`blmsp06_hdf_speed_augmentation`), and exact `3/2`-speed collapse to `2/5 = 0.400`
     (`blmsp06_p40_hdf32_collapse`).
4. **Regime IV — Cross-Trunk Scheduling-Hardness & Complexity-Barrier Synthesis:**
   - Bridges this suite into live `PNP.GraphBalancingAndSchedulingHardnessAtlas`,
     `PNP.AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`),
     `PNP.NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`), and
     `PNP.PichVTC0AndVNC1Unprovability` (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`) without assuming `Peano` consistency.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     optional grand capstone `flowtime_and_augmentation_grand_barrier_peano_capstone` pairing with
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Deductions

- Strictly credits and deducts:
  * `https://github.com/facebookresearch/atlas-lean` (`2ad3174227de761d00a1151ad6bd8703c5eaef53`):
    `CSLibExt/Scheduling/SingleMachine/Preemptive.lean` (`Schrage '68` single-machine `SRPT`
    optimality), while discharging both open `WantedExt` specs
    `WantedExt/Complexity/NPComplete/PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean`
    and `WantedExt/Complexity/NPComplete/ParallelProcessorTotalFlowTimeWanted.lean`;
  * `https://github.com/google-deepmind/formal-papers` (`91adefe6461210c45db016e24d90cbff62062886`):
    `EarliestDeadlineFirst.lean`;
  * `https://github.com/cslib-community/cslib-frontier` (`5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
    `ResourceAugmentation.lean`.
- **Barrier Honesty:** Competitive-ratio separations, speed-augmentation collapses, and strong
  `NP`-completeness reductions do not resolve `P vs NP` or establish unconditional superpolynomial
  circuit or proof-complexity lower bounds.
-/

set_option autoImplicit false

namespace PNP.MultiprocessorFlowTimeAndAugmentationAtlas

open PNP.MultiprocessorSRPTFlowTimeCore
open PNP.SpeedAugmentationAndNonClairvoyantCore
open PNP.WeightedFlowTimeCompetitiveBarriersCore
open PNP.GraphBalancingAndSchedulingHardnessAtlas
open PNP.SantaClausConfigLPAndBasicGapCore
open PNP.GJ78StrongNP

/-! ## Section 1: Peano-Free Four-Regime Flow-Time & Speed-Augmentation Synthesis -/

/-- **Regime I Synthesis (`regime1_clairvoyant_flowtime_and_np_hardness`):**
Packages the clairvoyant unweighted multiprocessor flow-time phase transition (`LR '07`),
non-migratory `O(log(min(n, P)))` dispatch (`AALR '02`), and strong `NP`-completeness discharging
both open `atlas-lean` `WantedExt` specs (`LLLRK '84`). -/
theorem regime1_clairvoyant_flowtime_and_np_hardness :
    (type_of% @single_machine_srpt_optimal_contrast) ∧
    (∀ k : ℕ, IsSRPTSched 2 (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) ∧
      totalFlowTime (lr07BreakJobs k) (lr07BreakSrpt k) (8 + k) = 16 + 3 * k ∧
      totalFlowTime (lr07BreakJobs k) (lr07BreakOpt k) (8 + k) = 16 + 2 * k) ∧
    (type_of% @lr07_cascade_exact_checkpoints) ∧
    (type_of% @lr07_srpt_log_min_upper) ∧
    (type_of% @aalr02_non_migratory_log_min_upper) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ PWCRFeasible (reduce3PartToPWCR (reduce3SATTo3Part φ))) ∧
      (Satisfiable3SAT φ ↔ PPTFFeasible (reduce3PartToPPTF (reduce3SATTo3Part φ)))) :=
  ⟨@single_machine_srpt_optimal_contrast,
   fun k => let h := lr07_m2_srpt_break k; ⟨h.1, h.2.1, h.2.2.2⟩,
   lr07_cascade_exact_checkpoints,
   @lr07_srpt_log_min_upper,
   @aalr02_non_migratory_log_min_upper,
   fun φ => ⟨(lllrk84_3sat_to_pwcr_strong_np_complete φ).2.1,
     (lllrk84_3sat_to_pptf_strong_np_complete φ).2.1⟩⟩

/-- **Regime II Synthesis (`regime2_nonclairvoyant_and_speed_augmentation`):**
Packages the deterministic `Ω(n^{1/3})` non-clairvoyant lower bound (`MPT '94`), the `k = 12`
`5.51×` witness and its `3/2`-speed `SETF` collapse to `32/61 ≈ 0.525` (`KP '00`), `(2 - 1/m)`-speed
`SRPT` `1`-competitiveness (`PSTW '02`), and randomized `RMLF` `O(log n)` / `O(log n · log(n/m))`
escape (`BL '04`). -/
theorem regime2_nonclairvoyant_and_speed_augmentation :
    (type_of% @mpt94_k12_periodic_witness) ∧
    (type_of% @mpt94_deterministic_nonclairvoyant_omega_n_cbrt) ∧
    (type_of% @kp00_setf_resource_augmentation) ∧
    (type_of% @kp00_mpt94_k12_collapse) ∧
    (type_of% @pstw02_srpt_one_competitive) ∧
    (type_of% @pstw02_speed_threshold_tight) ∧
    (type_of% @bl04_rmlf_log_n_and_multiprocessor_upper) ∧
    (type_of% @bl04_randomized_breaks_mpt94_wall) :=
  ⟨mpt94_k12_periodic_witness,
   @mpt94_deterministic_nonclairvoyant_omega_n_cbrt,
   @kp00_setf_resource_augmentation,
   kp00_mpt94_k12_collapse,
   @pstw02_srpt_one_competitive,
   @pstw02_speed_threshold_tight,
   @bl04_rmlf_log_n_and_multiprocessor_upper,
   bl04_randomized_breaks_mpt94_wall⟩

/-- **Regime III Synthesis (`regime3_weighted_flow_barriers_and_hdf_collapse`):**
Packages fractional `HDF` optimality, `CKZ '01` / `BD '07` `O(log W)` and `O(log P)` weighted flow
bounds, `BC '09` deterministic `> 4/3` and `ω(1)` impossibility, and `BLMSP '06` speed-`1` `HDF`
`Ω(P)` blowup (`43/5 = 8.60×` at `P = 40`) contrasted with `(1 + ε)`-speed `HDF` collapse
(`2/5 = 0.400` at speed `3/2`). -/
theorem regime3_weighted_flow_barriers_and_hdf_collapse :
    (type_of% @hdf_fractional_optimal) ∧
    (type_of% @ckz01_single_weight_class_two_approx) ∧
    (type_of% @ckz01_single_size_class_hwf_four_approx) ∧
    (type_of% @bd07_log_W_weighted_flow_bound) ∧
    (type_of% @bd07_log_P_weighted_flow_bound) ∧
    (type_of% @bc09_deterministic_lower_bound_gt_four_thirds) ∧
    (type_of% @bc09_speed_one_omega_one_impossibility) ∧
    (type_of% @blmsp06_hdf1_blowup_general) ∧
    (type_of% @blmsp06_p40_hdf1_witness) ∧
    (type_of% @blmsp06_hdf_speed_augmentation) ∧
    (type_of% @blmsp06_p40_hdf32_collapse) :=
  ⟨@hdf_fractional_optimal,
   @ckz01_single_weight_class_two_approx,
   @ckz01_single_size_class_hwf_four_approx,
   @bd07_log_W_weighted_flow_bound,
   @bd07_log_P_weighted_flow_bound,
   @bc09_deterministic_lower_bound_gt_four_thirds,
   @bc09_speed_one_omega_one_impossibility,
   @blmsp06_hdf1_blowup_general,
   blmsp06_p40_hdf1_witness,
   @blmsp06_hdf_speed_augmentation,
   blmsp06_p40_hdf32_collapse⟩

/-! ## Section 2: Peano-Free Cross-Trunk Scheduling & Complexity-Barrier Bridges -/

/-- **Bridge 1 — Unified Five-Target Scheduling `NP`-Completeness & Approximation Landscape
(`bridge1_scheduling_hardness_and_approximation`):**
Connects the two `LLLRK '84` flow-time `NP`-completeness reductions (`PWCR`, `PPTF`) and the
three-regime flow-time phase transition with `PNP.GraphBalancingAndSchedulingHardnessAtlas`
(`SantaClausWanted`, `UnrelatedMachinesMakespanTwoWanted`, `GraphBalancingMakespanTwoWanted`,
`EKS '14` constructive `7/4` rounding, and Configuration-LP / Star-LP separations). -/
theorem bridge1_scheduling_hardness_and_approximation :
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ PWCRFeasible (reduce3PartToPWCR (reduce3SATTo3Part φ))) ∧
      (Satisfiable3SAT φ ↔ PPTFFeasible (reduce3PartToPPTF (reduce3SATTo3Part φ))) ∧
      (Satisfiable3SAT φ ↔ SCFeasible (reduce3SATToSantaClaus φ)
        (reduce3SATToSantaClausTarget φ)) ∧
      (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
      (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2)) ∧
    (type_of% @santaclaus_configlp_and_scheduling_atlas) ∧
    (type_of% @eks14_amo11_graph_balancing_makespan_two_np_complete_reduction) :=
  ⟨fun φ => ⟨(lllrk84_3sat_to_pwcr_strong_np_complete φ).2.1,
     (lllrk84_3sat_to_pptf_strong_np_complete φ).2.1,
     (bridge2_classical_complexity_barriers.1 φ).1,
     (bridge2_classical_complexity_barriers.1 φ).2.1,
     (bridge2_classical_complexity_barriers.1 φ).2.2⟩,
   santaclaus_configlp_and_scheduling_atlas,
   @eks14_amo11_graph_balancing_makespan_two_np_complete_reduction⟩

/-- **Bridge 2 — Peano-Free Complexity & Proof-Complexity Barriers
(`bridge2_flowtime_complexity_barriers`):**
Fences all competitive-ratio barriers, speed-augmentation collapses, and strong `NP`-completeness
reductions against unconditional `P vs NP` or circuit/proof-complexity lower bounds via live
`PNP.AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`),
`PNP.NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`), and
`PNP.PichVTC0AndVNC1Unprovability` (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem bridge2_flowtime_complexity_barriers :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GraphBalancingAndSchedulingHardnessAtlas.bridge2_classical_complexity_barriers) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GraphBalancingAndSchedulingHardnessAtlas.bridge2_classical_complexity_barriers⟩

/-- **Unified Peano-Free Four-Module Flow-Time & Resource-Augmentation Atlas
(`multiprocessor_flowtime_and_augmentation_atlas`):**
Master unconditional (Peano-free) synthesis combining Regimes I–III with the cross-trunk
scheduling-hardness and complexity-barrier bridges. -/
theorem multiprocessor_flowtime_and_augmentation_atlas :
    (type_of% @regime1_clairvoyant_flowtime_and_np_hardness) ∧
    (type_of% @regime2_nonclairvoyant_and_speed_augmentation) ∧
    (type_of% @regime3_weighted_flow_barriers_and_hdf_collapse) ∧
    (type_of% @bridge1_scheduling_hardness_and_approximation) ∧
    (type_of% @bridge2_flowtime_complexity_barriers) :=
  ⟨regime1_clairvoyant_flowtime_and_np_hardness,
   regime2_nonclairvoyant_and_speed_augmentation,
   regime3_weighted_flow_barriers_and_hdf_collapse,
   bridge1_scheduling_hardness_and_approximation,
   bridge2_flowtime_complexity_barriers⟩

/-! ## Section 3: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`flowtime_and_augmentation_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing `multiprocessor_flowtime_and_augmentation_atlas` with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem flowtime_and_augmentation_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @multiprocessor_flowtime_and_augmentation_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨multiprocessor_flowtime_and_augmentation_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.MultiprocessorFlowTimeAndAugmentationAtlas
