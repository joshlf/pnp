/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MultiTaskCorrelatedAgreementCore
import PNP.MutualInfoAndDMIPeerPredCore
import PNP.ElicitationComplexityHierarchyCore
import PNP.NumeraireRIPrSubProbDualityCore
import PNP.CompositeEProcessDualityTheorem
import PNP.DeterminantIdentitiesProofAtlas
import PNP.PartialMonitoringFourTierMinimaxCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Peer Prediction, Property Elicitation Complexity, `U`-Calibration, & Complexity-Barrier Atlas

This **zero-direct-`Mathlib.*`** synthesis atlas unifies our three core modules
(`PNP.MultiTaskCorrelatedAgreementCore`, `PNP.MutualInfoAndDMIPeerPredCore`, and
`PNP.ElicitationComplexityHierarchyCore`) spanning all nine peer-reviewed sources (`8` DOIs plus
the `COLT '23` PMLR publication) and bridges them directly to live `PNP` information-projection,
e-process channel-contraction, determinant proof-complexity, partial-monitoring minimax, and
complexity-barrier theories:

1. **Pillar 1 — Multi-Task Correlated Agreement & Endogenous-Effort Peer Prediction (`Section 1`):**
   - Synthesizes `Dasgupta–Ghosh '13` (*WWW '13*, `doi:10.1145/2488388.2488417`): exact
     endogenous-effort payment factorization `2 e₁ e₂ Δ (a₁ - a₀)(b₁ - b₀)`, annihilation of
     shirking and constant reporting, strong truthfulness above `2 λ Δ > c`, and negative control
     showing naive same-task agreement collapses to zero-effort shirking.
   - Synthesizes `Shnayder–Agarwal–Frongillo–Parkes '16` (*EC '16*, `doi:10.1145/2940716.2940790`):
     general `|S| ≥ 3` multi-task Correlated Agreement (`T = sign(Δ)`) with informed truthfulness
     over all stochastic strategies, strict `BNE` under diagonally positive `Δ`, the exhaustive
     `3×3` `729`-pair witness (`8 / 15`, equality on `6` coordinated permutations, constant
     strategies `0`), the full-support rank-`2` `det(P) = 0` `3×3` law attaining `1 / 3 > 0`, and
     the `C3-FM1` cross-task-penalty ablation (`1 > 3 / 5`).
   - Strictly excludes `Prelec '04` Bayesian Truth Serum (credited to `atlas-lean`).

2. **Pillar 2 — Prior-Free `f`-MI, `T = 2|S|` Unbiased `DMI`, and Live `RIPr` / `e`-Process /
   Determinant Bridges (`Section 2`):**
   - Synthesizes `Kong–Schoenebeck '19` (*ACM TEAC*, `doi:10.1145/3296670`: general `f`-divergence
     DPI, prior-free dominant truthfulness of `f`-MI, and `3×3` `χ²`-MI witness dropping strictly
     `8 / 25 → 31 / 150`) and `Kong '20/'24` (*SODA '20*, `doi:10.1137/1.9781611975994.147`;
     *J. ACM*, `doi:10.1145/3638239`: arbitrary-`C` `E[det(U_A)] = C! det(P)`, `T = 2|S|`
     unbiased `DMI` `E[det(U_A) det(U_B)] = (C!)² det(P)²`, stochastic matrix determinant
     contraction `|det(K)| ≤ 1` with `= 1 ↔` permutation matrix, strict dominant truthfulness,
     `256`-trajectory witness `1 / 16 = 4 det(P)²`, and single-batch reuse `+1 / 4` uniform-noise
     leak).
   - Bridges directly to live `PNP.NumeraireRIPrSubProbDualityCore` (`strong_minimax_duality_ripr`,
     `ripr_pythagorean_slack`, `strict_subprob_ripr_half_witness`),
     `PNP.CompositeEProcessDualityTheorem` (`subKL_data_processing`,
     `composite_grow_channel_contraction`, `composite_eprocess_duality_master_theorem`), and
     `PNP.DeterminantIdentitiesProofAtlas` (`f2_hard_matrix_identities_consequences`,
     `hrubesTzameret_determinant_identities_grand_atlas`).

3. **Pillar 3 — Elicitation Complexity Hierarchy, `(VaR_α, ES_α)`, `U`-Calibration Discharge, &
   Partial-Monitoring Bridge (`Section 3`):**
   - Synthesizes `Fissler–Ziegel '16` (*Ann. Statist.*, `doi:10.1214/16-aos1439`, strictly scoped
     to `(VaR_α, ES_α)` after deducting `(mean, variance)` in `formal-papers`: Osband refutation
     `6 = 6 ≠ 27 / 4`, exact rational score minimum `-4 / 27` at `(5, 27 / 4)`, and mandatory `N1`
     positivity guard `e > 0` / `ES > 0` with negative-`ES` failure `S_FZ(-2, 1; -2) = -4 < 1 / 2`),
     `Lambert–Pennock–Shoham '08` (*EC '08*, `doi:10.1145/1386790.1386813`: `4`-cell convex
     pinwheel non-power-diagram counterexample at `(5 / 8, 1 / 4)`), `Frongillo–Kash '21`
     (*Biometrika*, `doi:10.1093/biomet/asaa093`: exact `elic(max_i E[X_i]) = d`), and
     `Kleinberg–Paes Leme–Schneider–Teng '23` (*COLT '23*,
     `https://proceedings.mlr.press/v195/kleinberg23a.html`: direct discharge of `atlas-lean`
     `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean`
     `swapRegret_bestResponse_le_two_mul_calibrationError`, `swapRegret = 4 = 2 · calErr`
     tightness, and `u ∈ [0, 1]` necessity).
   - Bridges directly to live `PNP.PartialMonitoringFourTierMinimaxCore`
     (`partial_monitoring_four_tier_summary`, `witness_four_tier_complete_separation`,
     `observability_exploration_rate_minimization`).

4. **Complexity-Barrier Fence (`Section 4`), Unified Peano-Free Atlas (`Section 5`), & Strictly
   Isolated Peano-Conditional Grand Barrier Capstone (`Section 6`):**
   - Fences all statistical, information-theoretic, and mechanism-design separations off from
     unrelativized Boolean complexity separations via `PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier`, and `PNP.PichVTC0AndVNC1Unprovability`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     single final capstone bridging `PNP.GrandBarrierSynthesis`.

## Prior-Art Attribution & Scope Deductions

- Credits and deducts:
  - `https://github.com/facebookresearch/atlas-lean`: `BayesianTruthSerum.lean` (`Prelec '04` BTS,
    strictly excluded), `CorrelatedAgreement.lean` (binary `2×2` correlated agreement, strictly
    extended to endogenous effort and general `|S| ≥ 3`), and `MathlibExt/GameTheory/Regret.lean`
    + `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean` (directly discharged).
  - `https://github.com/google-deepmind/formal-papers`:
    `PaperLib/Statistics/Estimation/Elicitability/Measure.lean` (`(mean, variance)` strictly
    deducted; our `Fissler–Ziegel '16` scope is strictly `(VaR_α, ES_α)`).
  - `https://github.com/cslib-community/cslib-frontier`: orthogonal game-theoretic and
    communication-information infrastructure.
-/

namespace PNP.PeerPredictionElicitationBarrierAtlas

open PNP.MultiTaskCorrelatedAgreementCore
open PNP.MutualInfoAndDMIPeerPredCore
open PNP.ElicitationComplexityHierarchyCore

/-! ## Section 1: Pillar 1 — Multi-Task Correlated Agreement & Endogenous-Effort Peer Prediction -/

/-- **Pillar 1 (`pillar1_multitask_peer_prediction_and_effort`):**
unifies `Dasgupta–Ghosh '13` endogenous-effort strong truthfulness (and naive output-agreement
collapse) with `Shnayder–Agarwal–Frongillo–Parkes '16` general `|S| ≥ 3` multi-task `CA`
informed truthfulness, strict diagonal-positive `BNE`, and all three certified `3×3` witnesses. -/
theorem pillar1_multitask_peer_prediction_and_effort :
    (type_of% @dg13_expected_payment_eq) ∧
    (type_of% @dg13_shirking_zero_payment) ∧
    (type_of% @dg13_endogenous_effort_strong_truthfulness) ∧
    (type_of% @dg13_naive_agreement_collapses_to_shirking) ∧
    (type_of% @caExpectedScore_eq_same_sub_cross) ∧
    (type_of% @caExpectedScore_uninformed_left) ∧
    (type_of% @safp16_informed_truthfulness) ∧
    (type_of% @safp16_strictly_beats_uninformed) ∧
    (type_of% @safp16_strict_bne_diag_positive) ∧
    (type_of% safp16_3x3_truthful_beats_all_729_pairs) ∧
    (type_of% safp16_rank2_det_zero_attains_one_third) ∧
    (type_of% c3_fm1_drop_cross_task_collapse_witness) :=
  ⟨@dg13_expected_payment_eq,
   @dg13_shirking_zero_payment,
   @dg13_endogenous_effort_strong_truthfulness,
   @dg13_naive_agreement_collapses_to_shirking,
   @caExpectedScore_eq_same_sub_cross,
   @caExpectedScore_uninformed_left,
   @safp16_informed_truthfulness,
   @safp16_strictly_beats_uninformed,
   @safp16_strict_bne_diag_positive,
   safp16_3x3_truthful_beats_all_729_pairs,
   safp16_rank2_det_zero_attains_one_third,
   c3_fm1_drop_cross_task_collapse_witness⟩

/-! ## Section 2: Pillar 2 — `f`-MI, `T = 2|S|` `DMI`, and Live `RIPr` / `e`-Process / Determinant Bridges -/

/-- **Pillar 2 (`pillar2_fmi_dmi_and_ripr_det_bridges`):**
unifies `Kong–Schoenebeck '19` prior-free `f`-MI dominant truthfulness and `Kong '20/'24`
`T = 2|S|` unbiased `DMI` with live `PNP` reverse-information-projection (`RIPr`), composite
`e`-process channel contraction (`subKL_data_processing`), and algebraic determinant proof
complexity (`Hrubeš–Tzameret`). -/
theorem pillar2_fmi_dmi_and_ripr_det_bridges :
    (type_of% @fDiv_nonneg) ∧
    (type_of% @fDiv_data_processing) ∧
    (type_of% @ks19_dominant_truthfulness_fMI) ∧
    (type_of% @ks19_unilateral_left_dpi) ∧
    (type_of% ks19_3x3_chi2_mi_witness) ∧
    (type_of% @kong20_expected_batch_det_eq_factorial_mul_det) ∧
    (type_of% @kong20_disjoint_batch_dmi_unbiased) ∧
    (type_of% @abs_det_stochastic_le_one) ∧
    (type_of% @abs_det_stochastic_eq_one_iff_perm) ∧
    (type_of% @kong20_dmi_dominant_truthfulness) ∧
    (type_of% kong20_256_trajectory_dmi_witness) ∧
    (type_of% kong20_single_batch_reuse_uniform_leak) ∧
    (type_of% @PNP.NumeraireRIPrSubProbDualityCore.strong_minimax_duality_ripr) ∧
    (type_of% @PNP.NumeraireRIPrSubProbDualityCore.ripr_pythagorean_slack) ∧
    (type_of% PNP.NumeraireRIPrSubProbDualityCore.strict_subprob_ripr_half_witness) ∧
    (type_of% @PNP.CompositeEProcessDualityTheorem.subKL_data_processing) ∧
    (type_of% @PNP.CompositeEProcessDualityTheorem.composite_grow_channel_contraction) ∧
    (type_of% PNP.CompositeEProcessDualityTheorem.composite_eprocess_duality_master_theorem) ∧
    (type_of% @PNP.DeterminantIdentitiesProofAtlas.f2_hard_matrix_identities_consequences) ∧
    (type_of% PNP.DeterminantIdentitiesProofAtlas.hrubesTzameret_determinant_identities_grand_atlas) :=
  ⟨@fDiv_nonneg,
   @fDiv_data_processing,
   @ks19_dominant_truthfulness_fMI,
   @ks19_unilateral_left_dpi,
   ks19_3x3_chi2_mi_witness,
   @kong20_expected_batch_det_eq_factorial_mul_det,
   @kong20_disjoint_batch_dmi_unbiased,
   @abs_det_stochastic_le_one,
   @abs_det_stochastic_eq_one_iff_perm,
   @kong20_dmi_dominant_truthfulness,
   kong20_256_trajectory_dmi_witness,
   kong20_single_batch_reuse_uniform_leak,
   @PNP.NumeraireRIPrSubProbDualityCore.strong_minimax_duality_ripr,
   @PNP.NumeraireRIPrSubProbDualityCore.ripr_pythagorean_slack,
   PNP.NumeraireRIPrSubProbDualityCore.strict_subprob_ripr_half_witness,
   @PNP.CompositeEProcessDualityTheorem.subKL_data_processing,
   @PNP.CompositeEProcessDualityTheorem.composite_grow_channel_contraction,
   PNP.CompositeEProcessDualityTheorem.composite_eprocess_duality_master_theorem,
   @PNP.DeterminantIdentitiesProofAtlas.f2_hard_matrix_identities_consequences,
   PNP.DeterminantIdentitiesProofAtlas.hrubesTzameret_determinant_identities_grand_atlas⟩

/-! ## Section 3: Pillar 3 — Elicitation Complexity, `U`-Calibration Discharge, & Partial Monitoring -/

/-- **Pillar 3 (`pillar3_elicitation_hierarchy_ucalibration_and_pm_bridge`):**
unifies `Fissler–Ziegel '16` `(VaR_α, ES_α)` + mandatory `N1` positivity guard,
`Lambert–Pennock–Shoham '08` `4`-cell convex pinwheel non-power-diagram counterexample at
`(5 / 8, 1 / 4)`, `Frongillo–Kash '21` `elic(max_i E[X_i]) = d`, and `KPLST '23` direct discharge
of `atlas-lean` `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean` with live
`PNP.PartialMonitoringFourTierMinimaxCore`. -/
theorem pillar3_elicitation_hierarchy_ucalibration_and_pm_bridge :
    (type_of% @osband_convex_level_sets) ∧
    (type_of% @ruObj_minimized_at_VaR) ∧
    (type_of% @expFzScore_sub_truth) ∧
    (type_of% @fisslerZiegel16_joint_strict_consistency) ∧
    (type_of% fisslerZiegel16_osband_es_non_elicitable) ∧
    (type_of% fzScore_n1_positivity_guard_necessary) ∧
    (type_of% @lps08_power_diagram_cells_convex) ∧
    (type_of% pinwheelCell_convex_and_cover) ∧
    (type_of% lps08_pinwheel_not_power_diagram) ∧
    (type_of% @fk21_convex_const_max_in_single_facet) ∧
    (type_of% @fk21_maxMean_elic_le_d) ∧
    (type_of% @fk21_maxMean_ident_complexity_ge_d) ∧
    (type_of% @fk21_maxMean_elic_eq_d) ∧
    (type_of% @swapRegret_bestResponse_le_two_mul_calibrationError) ∧
    (type_of% @uCalibration_swapRegret_le_four_mul_calErr_negOne_one) ∧
    (type_of% kplst23_tightness_swapRegret_eq_four) ∧
    (type_of% kplst23_u_bounds_necessary) ∧
    (type_of% PNP.PartialMonitoringFourTierMinimaxCore.partial_monitoring_four_tier_summary) ∧
    (type_of% PNP.PartialMonitoringFourTierMinimaxCore.witness_four_tier_complete_separation) ∧
    (type_of% @PNP.PartialMonitoringFourTierMinimaxCore.observability_exploration_rate_minimization) :=
  ⟨@osband_convex_level_sets,
   @ruObj_minimized_at_VaR,
   @expFzScore_sub_truth,
   @fisslerZiegel16_joint_strict_consistency,
   fisslerZiegel16_osband_es_non_elicitable,
   fzScore_n1_positivity_guard_necessary,
   @lps08_power_diagram_cells_convex,
   pinwheelCell_convex_and_cover,
   lps08_pinwheel_not_power_diagram,
   @fk21_convex_const_max_in_single_facet,
   @fk21_maxMean_elic_le_d,
   @fk21_maxMean_ident_complexity_ge_d,
   @fk21_maxMean_elic_eq_d,
   @swapRegret_bestResponse_le_two_mul_calibrationError,
   @uCalibration_swapRegret_le_four_mul_calErr_negOne_one,
   kplst23_tightness_swapRegret_eq_four,
   kplst23_u_bounds_necessary,
   PNP.PartialMonitoringFourTierMinimaxCore.partial_monitoring_four_tier_summary,
   PNP.PartialMonitoringFourTierMinimaxCore.witness_four_tier_complete_separation,
   @PNP.PartialMonitoringFourTierMinimaxCore.observability_exploration_rate_minimization⟩

/-! ## Section 4: Complexity-Barrier & Relativization Fences and Certified Witness Bundle -/

/-- **Classical Complexity-Barrier & Relativization Fence (`bridge_complexity_barriers_fence`):**
explicitly fences all information-theoretic peer-prediction, property-elicitation, calibration,
and partial-monitoring separations off from unrelativized Boolean circuit or proof-complexity
separations via `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, and
`PNP.PichVTC0AndVNC1Unprovability`. -/
theorem bridge_complexity_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Complete Constructive Witness Bundle (`witness_peer_elicit_and_calibration_bundle`):**
collects every certified finite rational, algebraic, and combinatorial witness across all three
core modules:
1. `SAFP '16` `3×3` `729`-pair witness (`8 / 15`, `6` permutations, `0` constants), rank-`2`
   `det = 0` `1 / 3 > 0` witness, and `C3-FM1` `1 > 3 / 5` cross-task ablation;
2. `KS '19` `3×3` `χ²`-MI `8 / 25 → 31 / 150` witness;
3. `Kong '20/'24` `256`-trajectory `1 / 16 = 4 det(P)²` witness and `+1 / 4` single-batch reuse
   uniform-noise leak;
4. `Fissler–Ziegel '16` `ES_{1/2}` Osband refutation (`6 = 6 ≠ 27 / 4`), minimum `-4 / 27` at
   `(5, 27 / 4)`, and `N1` negative-`ES` failure `S_FZ(-2, 1; -2) = -4 < 1 / 2`;
5. `LPS '08` `4`-cell convex pinwheel non-power-diagram witness at `(5 / 8, 1 / 4)`; and
6. `KPLST '23` `swapRegret = 4 = 2 · calErr` tightness and `u ∈ [0, 1]` necessity (`8 > 4`). -/
theorem witness_peer_elicit_and_calibration_bundle :
    (type_of% safp16_3x3_truthful_beats_all_729_pairs) ∧
    (type_of% safp16_rank2_det_zero_attains_one_third) ∧
    (type_of% c3_fm1_drop_cross_task_collapse_witness) ∧
    (type_of% ks19_3x3_chi2_mi_witness) ∧
    (type_of% kong20_256_trajectory_dmi_witness) ∧
    (type_of% kong20_single_batch_reuse_uniform_leak) ∧
    (type_of% fisslerZiegel16_osband_es_non_elicitable) ∧
    (type_of% fzScore_n1_positivity_guard_necessary) ∧
    (type_of% lps08_pinwheel_not_power_diagram) ∧
    (type_of% kplst23_tightness_swapRegret_eq_four) ∧
    (type_of% kplst23_u_bounds_necessary) :=
  ⟨safp16_3x3_truthful_beats_all_729_pairs,
   safp16_rank2_det_zero_attains_one_third,
   c3_fm1_drop_cross_task_collapse_witness,
   ks19_3x3_chi2_mi_witness,
   kong20_256_trajectory_dmi_witness,
   kong20_single_batch_reuse_uniform_leak,
   fisslerZiegel16_osband_es_non_elicitable,
   fzScore_n1_positivity_guard_necessary,
   lps08_pinwheel_not_power_diagram,
   kplst23_tightness_swapRegret_eq_four,
   kplst23_u_bounds_necessary⟩

/-! ## Section 5: Unified Peano-Free Peer-Prediction, Elicitation, & Calibration Atlas -/

/-- **Master Peano-Free Synthesis Atlas (`peer_prediction_elicitation_barrier_atlas`):**
packages every Peano-free theorem across all four modules (`MultiTaskCorrelatedAgreementCore`,
`MutualInfoAndDMIPeerPredCore`, `ElicitationComplexityHierarchyCore`, and
`PeerPredictionElicitationBarrierAtlas`) together with all live `PNP` bridges into a single
unconditional Peano-free theorem. -/
theorem peer_prediction_elicitation_barrier_atlas :
    (type_of% pillar1_multitask_peer_prediction_and_effort) ∧
    (type_of% pillar2_fmi_dmi_and_ripr_det_bridges) ∧
    (type_of% pillar3_elicitation_hierarchy_ucalibration_and_pm_bridge) ∧
    (type_of% bridge_complexity_barriers_fence) ∧
    (type_of% witness_peer_elicit_and_calibration_bundle) :=
  ⟨pillar1_multitask_peer_prediction_and_effort,
   pillar2_fmi_dmi_and_ripr_det_bridges,
   pillar3_elicitation_hierarchy_ucalibration_and_pm_bridge,
   bridge_complexity_barriers_fence,
   witness_peer_elicit_and_calibration_bundle⟩

/-! ## Section 6: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`peer_prediction_elicitation_grand_barrier_peano_capstone`):**
the **sole** declaration across all four modules (`MultiTaskCorrelatedAgreementCore`,
`MutualInfoAndDMIPeerPredCore`, `ElicitationComplexityHierarchyCore`, and
`PeerPredictionElicitationBarrierAtlas`) assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
peer-prediction, elicitation, and `U`-calibration atlas
(`peer_prediction_elicitation_barrier_atlas`) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P` versus `NP`
remains completely open and is not claimed. -/
theorem peer_prediction_elicitation_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (type_of% peer_prediction_elicitation_barrier_atlas) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   peer_prediction_elicitation_barrier_atlas⟩

end PNP.PeerPredictionElicitationBarrierAtlas
