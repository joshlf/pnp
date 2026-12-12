/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCMS17LQUPlusAndSubsumptionCore
import PNP.BCMS17QBFResFeasibleInterpolation
import PNP.BCMS17IRMCalcInterpolationAndDuality
import PNP.BCMS17CliqueCoCliqueAndStrategyInterp
import PNP.BCMS17ClockedVerifierCore
import PNP.BCMS17ClockedExtractors
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Feasible Interpolation for QBF Resolution Calculi Atlas (`PNP.BCMS17QBFInterpolationAtlas`)

Zero-Mathlib master synthesis module completing the full formalization of Beyersdorff, Chew,
Mahajan, and Shukla, *"Feasible Interpolation for QBF Resolution Calculi"* (Logical Methods in
Computer Science 13(2:7), 2017, https://doi.org/10.23638/LMCS-13(2:7)2017 ; Proc. 42nd ICALP,
LNCS 9134, 2015, pp. 180–192, https://doi.org/10.1007/978-3-662-47672-7_15 ; arXiv:1611.01328;
ECCC TR15-059):

1. **Concrete Kernel-Checked Witnesses (`bcms17_concrete_witnesses`):**
   - `K_4` exhaustive refutation (`bcms17_k4_edge_polarity_typo_refutation`) of the paper's
     edge-polarity typo (`p_{uv} = 0` for present edges), establishing why positive-edge
     polarity (`p_{uv} = 1`) in `cliqueCoCliquePCNF` is required for monotone interpolation.
   - Kernel-checked `decide` witnesses for Definition 2.1 injective subsumption
     (`bcms17_def2_1_injectivity_witness`), monotonicity of `IR(M)` annotation merging
     (`bcms17_amerge_monotone_witness`), and selector vs. monotone gate budgets
     (`bcms17_selector_vs_monotone_gate_witness`).

2. **Seven-System QBF Resolution Lattice, Feasible Interpolation & Remark 5.1 Duality
   (`bcms17_seven_system_lattice_and_interpolation_atlas`):**
   - Inline soundness of `LQU+-Res` via causal universal countermodel strategy extraction
     (`lquPlus_sound`, `lquPlus_extracts_winning_strategy`), upgrading the QBF resolution
     separation lattice from 6 to 7 systems (`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU+-Res`,
     `∀Exp+Res`, `IR-calc`, `IR(M)-calc`) in `qbf_seven_systems_lattice_atlas`.
   - General (`≤ 3 * π.size`, `InterpCircuit`) and monotone (`≤ 2 * π.size`, `MonotoneCircuit`)
     feasible interpolation for both `F` and selector `F^b` in `LQU+-Res` (Theorems 3.3, 3.5,
     5.2) and `IR(M)-calc` (Theorems 3.4, 3.5, 5.4), propagated across all seven calculi
     (`qbf_seven_systems_feasible_interpolation`), plus both directions of Remark 5.1
     strategy-interpolation duality (`bcms17_remark5_1_strategy_interpolation_duality`).

3. **`CliqueCoClique` Exponential Lower Bounds, Clocked `BinaryMachine` Verifier & `BMPolyTimeFn`
   Circuit Extractors (`bcms17_cliqueCoClique_and_clocked_bm_atlas`):**
   - Instantiation on the live `BCMS16QBFCPMonotoneInterpolation.cliqueCoCliquePCNF` family via
     Razborov–Alon–Boppana (`2 ^ Ω(n ^ {1/8})`, Theorem 4.2) across all seven QBF resolution
     calculi on both `F` and `F^b`, plus exponential separation below `Frege+∀red`
     (`qbf_seven_systems_cliqueCoClique_exp_lb_and_qfrege_sep`).
   - Refutational completeness (`qres_complete`, `lquPlus_complete`), genuine clocked
     `BinaryMachine` proof verifier `lquPlusQBFVerifier : ClockedVerifierFor falsePCNFWord`
     with `lquPlusQBFVerifier_not_polyBounded : ¬ PolyBoundedFor lquPlusQBFVerifier`, and all
     four `Type 0` clocked `BMPolyTimeFn` interpolant extractors via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` matching `extractLQUPlusSpec*` and
     `extractIRMSpec*` bit-for-bit.

4. **Peano-Free Four-Barrier Fence & Isolated Peano-Conditional Grand Capstone:**
   - Unconditional four-barrier fence (`bcms17_four_barriers_peano_free`) and Peano-free master
     atlas (`bcms17_peano_free_master_atlas`), plus the strictly isolated Peano-conditional grand
     capstone (`bcms17_peano_consistent_grand_capstone`).

## References

- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla (2017), *Feasible Interpolation for
  QBF Resolution Calculi*, Logical Methods in Computer Science 13(2:7):1–26,
  https://doi.org/10.23638/LMCS-13(2:7)2017 .
- Olaf Beyersdorff, Leroy Chew, Meena Mahajan, and Anil Shukla (2015), *Feasible Interpolation for
  QBF Resolution Calculi*, Proc. 42nd ICALP, LNCS 9134, pp. 180–192,
  https://doi.org/10.1007/978-3-662-47672-7_15 .
-/

set_option autoImplicit false

namespace PNP.BCMS17QBFInterpolationAtlas

/-- **Concrete Kernel-Checked BCMS17 Witnesses:**
Bundles the exhaustive `K_4` refutation of the edge-polarity typo in `CliqueCoClique`, the
Definition 2.1 injective subsumption counterexample, the monotonicity witness for `IR(M)`
annotation merging, and the selector-vs-monotone gate budget witness. -/
theorem bcms17_concrete_witnesses :
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.bcms17_k4_edge_polarity_typo_refutation) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_def2_1_injectivity_witness) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_amerge_monotone_witness) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_selector_vs_monotone_gate_witness) :=
  ⟨@PNP.BCMS17CliqueCoCliqueAndStrategyInterp.bcms17_k4_edge_polarity_typo_refutation,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_def2_1_injectivity_witness,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_amerge_monotone_witness,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.bcms17_selector_vs_monotone_gate_witness⟩

/-- **Seven-System QBF Resolution Lattice, Feasible Interpolation & Remark 5.1 Duality Atlas:**
Collects inline `LQU+-Res` soundness and strategy extraction, the complete seven-system QBF
resolution `p`-simulation and separation lattice, general and monotone feasible interpolation on
both `F` and `F^b` for `LQU+-Res` (Theorems 3.3, 3.5, 5.2), `IR(M)-calc` (Theorems 3.4, 3.5, 5.4),
and all seven QBF resolution calculi, plus both directions of Remark 5.1 strategy-interpolation
duality. -/
theorem bcms17_seven_system_lattice_and_interpolation_atlas :
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_sound) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_extracts_winning_strategy) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_ldQRes) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_quRes) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_qRes) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.ldQRes_strictly_p_dominated_by_lquPlus) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.quRes_strictly_p_dominated_by_lquPlus) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_not_p_simulated_by_forallExpRes_or_irCalc) ∧
    (type_of% @PNP.BCMS17LQUPlusAndSubsumptionCore.qbf_seven_systems_lattice_atlas) ∧
    (type_of% @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_monotone_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_selector_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_selector_monotone_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_monotone_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_selector_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_selector_monotone_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.qbf_seven_systems_feasible_interpolation) ∧
    (type_of% @PNP.BCMS17IRMCalcInterpolationAndDuality.bcms17_remark5_1_strategy_interpolation_duality) :=
  ⟨@PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_sound,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_extracts_winning_strategy,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_ldQRes,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_quRes,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_p_simulates_qRes,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.ldQRes_strictly_p_dominated_by_lquPlus,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.quRes_strictly_p_dominated_by_lquPlus,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.lquPlus_not_p_simulated_by_forallExpRes_or_irCalc,
   @PNP.BCMS17LQUPlusAndSubsumptionCore.qbf_seven_systems_lattice_atlas,
   @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_feasible_interpolation,
   @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_monotone_feasible_interpolation,
   @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_selector_feasible_interpolation,
   @PNP.BCMS17QBFResFeasibleInterpolation.lquPlus_selector_monotone_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_monotone_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_selector_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.irmCalc_selector_monotone_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.qbf_seven_systems_feasible_interpolation,
   @PNP.BCMS17IRMCalcInterpolationAndDuality.bcms17_remark5_1_strategy_interpolation_duality⟩

/-- **`CliqueCoClique` Exponential Lower Bounds, Clocked `BinaryMachine` Verifier & `BMPolyTimeFn`
Circuit Extractors Atlas:**
Collects the `2 ^ Ω(n ^ {1/8})` `CliqueCoClique` lower bounds across all seven QBF resolution
calculi on `F` and `F^b` plus `Frege+∀red` separation, refutational completeness of `Q-Res` and
`LQU+-Res`, the clocked `BinaryMachine` proof verifier `lquPlusQBFVerifier` with
`¬ PolyBoundedFor lquPlusQBFVerifier`, and all four `Type 0` clocked `BMPolyTimeFn` circuit
extractors with bit-for-bit agreement against `extractLQUPlusSpec*` and `extractIRMSpec*`. -/
theorem bcms17_cliqueCoClique_and_clocked_bm_atlas :
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoCliqueSplitPCNF_toPCNF_eq) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoCliqueSplitPCNF_pPosInA) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoClique_monoInterpolant_exp_lb) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.lquPlus_cliqueCoClique_exp_lb) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.irmCalc_cliqueCoClique_exp_lb) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.selector_cliqueCoClique_exp_lb) ∧
    (type_of% @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.qbf_seven_systems_cliqueCoClique_exp_lb_and_qfrege_sep) ∧
    (type_of% @PNP.BCMS17ClockedVerifierCore.qres_complete) ∧
    (type_of% @PNP.BCMS17ClockedVerifierCore.lquPlus_complete) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_accepts_iff) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_accepts_sound) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_complete_lquPlus) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.encodePCNFW_cliqueCoClique_poly_len) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_cliqueCoClique_bitlen_lb) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_not_polyBounded) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractLQUPlusInterpW_bmPolyTime) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractLQUPlusMonoW_bmPolyTime) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractIRMInterpW_bmPolyTime) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractIRMMonoW_bmPolyTime) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractLQUPlusInterpW_eq) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractLQUPlusMonoW_eq) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractIRMInterpW_eq) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.extractIRMMonoW_eq) ∧
    (type_of% @PNP.BCMS17ClockedExtractors.bcms17_clocked_verifier_and_bm_extractors_synthesis) :=
  ⟨@PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoCliqueSplitPCNF_toPCNF_eq,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoCliqueSplitPCNF_pPosInA,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.cliqueCoClique_monoInterpolant_exp_lb,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.lquPlus_cliqueCoClique_exp_lb,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.irmCalc_cliqueCoClique_exp_lb,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.selector_cliqueCoClique_exp_lb,
   @PNP.BCMS17CliqueCoCliqueAndStrategyInterp.qbf_seven_systems_cliqueCoClique_exp_lb_and_qfrege_sep,
   @PNP.BCMS17ClockedVerifierCore.qres_complete,
   @PNP.BCMS17ClockedVerifierCore.lquPlus_complete,
   @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_accepts_iff,
   @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_accepts_sound,
   @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_complete_lquPlus,
   @PNP.BCMS17ClockedExtractors.encodePCNFW_cliqueCoClique_poly_len,
   @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_cliqueCoClique_bitlen_lb,
   @PNP.BCMS17ClockedExtractors.lquPlusQBFVerifier_not_polyBounded,
   @PNP.BCMS17ClockedExtractors.extractLQUPlusInterpW_bmPolyTime,
   @PNP.BCMS17ClockedExtractors.extractLQUPlusMonoW_bmPolyTime,
   @PNP.BCMS17ClockedExtractors.extractIRMInterpW_bmPolyTime,
   @PNP.BCMS17ClockedExtractors.extractIRMMonoW_bmPolyTime,
   @PNP.BCMS17ClockedExtractors.extractLQUPlusInterpW_eq,
   @PNP.BCMS17ClockedExtractors.extractLQUPlusMonoW_eq,
   @PNP.BCMS17ClockedExtractors.extractIRMInterpW_eq,
   @PNP.BCMS17ClockedExtractors.extractIRMMonoW_eq,
   @PNP.BCMS17ClockedExtractors.bcms17_clocked_verifier_and_bm_extractors_synthesis⟩

/-- **Peano-Free Four-Barrier Fence for QBF Resolution Feasible Interpolation:**
Pairs the relativization/algebrization synthesis, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰` / `VNC¹` bounded-arithmetic unprovability and witnessing contrast, and choice-free
constructive separations with zero Peano consistency assumption. -/
theorem bcms17_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Peano-Free Master Atlas (`bcms17_peano_free_master_atlas`):**
Unites the concrete BCMS17 witnesses, the seven-system QBF resolution lattice and feasible
interpolation / Remark 5.1 duality suite, the `CliqueCoClique` exponential lower bounds and
clocked `BinaryMachine` verifier / `BMPolyTimeFn` circuit extractors, and the Peano-free
four-barrier fence without any Peano consistency assumption. -/
theorem bcms17_peano_free_master_atlas :
    (type_of% @bcms17_concrete_witnesses) ∧
    (type_of% @bcms17_seven_system_lattice_and_interpolation_atlas) ∧
    (type_of% @bcms17_cliqueCoClique_and_clocked_bm_atlas) ∧
    (type_of% @bcms17_four_barriers_peano_free) :=
  ⟨@bcms17_concrete_witnesses,
   @bcms17_seven_system_lattice_and_interpolation_atlas,
   @bcms17_cliqueCoClique_and_clocked_bm_atlas,
   @bcms17_four_barriers_peano_free⟩

/-- **Isolated Peano-Conditional Grand Capstone (`bcms17_peano_consistent_grand_capstone`):**
The sole theorem in the BCMS17 QBF feasible-interpolation suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the full four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem bcms17_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @bcms17_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@bcms17_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BCMS17QBFInterpolationAtlas
