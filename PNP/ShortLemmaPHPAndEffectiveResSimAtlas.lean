/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BussYolcuRegularResEffSimCore
import PNP.RegularResNonClosureAndAutomHardnessTheorem
import PNP.BHJ08SeriesParallelRegWRTIVariableExtCore
import PNP.EffectivePSimulationCore
import PNP.ResolutionAutomatabilityHardness
import PNP.OrderingPrincipleSeparation
import PNP.OntoAndBijectivePHPCore
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Effective Regular Resolution Simulation, `regWRTI ↔ DLL-L-UP`, & `RTLW` `FPHP_n`

This zero-direct-Mathlib synthesis module integrates three foundational proof-complexity modules:

1. `PNP.BussYolcuRegularResEffSimCore` (Buss and Yolcu, *Information Processing Letters* **185**
   (2024), 106489, `doi:10.1016/j.ipl.2024.106489`): `100%` computable (`bussYolcuTranslate_unsat_iff` in
   `[propext, Quot.sound]`)
   level-indexed translation `bussYolcuTranslate Γ h`, equisatisfiability, variable-projection
   reconstruction `bussYolcu_project_to_dagRes`, constructive weakening/tautology elimination
   `elimTautAndWeaken`, and explicit Regular Resolution effective simulation
   `bussYolcu_dagRes_to_regularRes_bounded` (`≤ 6 * h * n * s`) and `bussYolcu_cnf_effPSim`.
2. `PNP.RegularResNonClosureAndAutomHardnessTheorem`: non-closure of Regular Resolution under
   variable substitution via `SearchROBP` sink pruning (`regularRes_not_closed_under_var_subst`,
   `regularRes_nonClosure_under_subst_superpoly`), clocked Cook–Reckhow verifier
   `regularResVerifier`, `CorePolyTimeFn` canonical `CNF` extraction and Buss–Yolcu transformation
   `bussYolcuTransformW`, `EffSimVia regularResVerifier dagResVerifier bussYolcuTransformW`
   (`bussYolcu_effSimVia_regularRes`, `bussYolcu_effSim_regularRes`), and `NP`-hardness of
   automating Regular Resolution (`automating_regularRes_is_np_hard`, Atserias and Müller,
   *J. ACM* **67**(5) (2020), `doi:10.1145/3409472`), bridged to `PNP.EffectivePSimulation`,
   `PNP.OrderingPrincipleSeparation`, and `PNP.ResolutionAutomatabilityHardness`.
3. `PNP.BHJ08SeriesParallelRegWRTIVariableExtCore` (Buss, Hoffmann, and Johannsen, *Logical Methods
   in Computer Science* **4**(4:13) (2008), `doi:10.2168/lmcs-4(4:13)2008`): `100%` computable
   formalization of series-parallel conflict graphs (`spConflict_uip_cut_sound`,
   `spConflict_equiv_treeRes`), `UnitPropTrace`, `regWRTL ↔ DLL-Learn` (`regWRTL_equiv_dllLearn`),
   `regWRTI ↔ DLL-L-UP` (`regWRTI_equiv_dllLUP`), parameter-free variable extension `bhjVEx` with
   `ajpuGtCNF` exponential separation (`bhjVEx_ajpu_regWRTI_separation`) and level-indexed bridge
   `vexLevelCNF_bridge`, and pure-`Nat` `2^{\Omega(n \log n)}` lower bounds on `fphpCNF n` and
   `phpCNF n` for width-`k` Resolution Trees with Lemmas `RTLW(k ≤ n / 2)`
   (`fphpCNF_rtlw_exp_lower_bound`, `rtlw_bounded_width_fphp_superpoly_lb`), bridged to algebraic
   and cutting-planes upper bounds in `PNP.OntoAndBijectivePHPCore`.

Finally, it fences all results against all four classical complexity barriers via
`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`, culminating in a single
strictly isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence:** All proof-complexity separations, effective simulations, and automatability
  hardness reductions operate over concrete finite `CNF` / propositional `Formula` / `BWord`
  proof systems and Cook–Reckhow verifiers. Unrelativized `P` versus `NP`, `NP ⊈ P/poly`, and
  bounded-arithmetic / Peano Arithmetic provability of circuit lower bounds remain completely
  neutral.
- **Primary literature (verified Crossref DOIs):**
  - S. Buss & E. Yolcu, *Regular resolution effectively p-simulates resolution*, *Information
    Processing Letters* **185** (2024), 106489, `doi:10.1016/j.ipl.2024.106489`.
  - A. Atserias & M. Müller, *Automating Resolution is NP-Hard*, *Journal of the ACM* **67**(5)
    (2020), Article 31, `doi:10.1145/3409472`.
  - S. Buss, J. Hoffmann, & J. Johannsen, *Resolution Trees with Lemmas: Resolution Refinements that
    Characterize DLL Algorithms with Clause Learning*, *Logical Methods in Computer Science*
    **4**(4:13) (2008), `doi:10.2168/lmcs-4(4:13)2008`.
- **Additional foundational context:** Regular vs. tree resolution ordering-principle separations
  connect directly to live `PNP.OrderingPrincipleSeparation` (Ben-Sasson–Wigderson / Stålmarck-style
  `GT_n`), while Alekhnovich–Johannsen–Pitassi–Urquhart (`STOC` 2007) ordering formulas `ajpuGtCNF`
  are supplied via live `PNP.RegularVsDAGResolution`.
-/

set_option autoImplicit false

namespace PNP.ShortLemmaPHPAndEffectiveResSimAtlas

open PNP.BussYolcuRegularResEffSimCore
open PNP.RegularResNonClosureAndAutomHardnessTheorem
open PNP.BHJ08SeriesParallelRegWRTIVariableExtCore

/-! ## Section 1: Buss–Yolcu Choice-Free Core & `EffectivePSimulationCore` Bridge -/

/-- **Buss–Yolcu Constructive Effective Simulation Core (`bussYolcu_effective_res_sim_core`):**
packages the `100%` computable effective simulation of `DAGResProof` by `RegularResProof`: variable
encoding injectivity, `≤ F.length + 2 * (h - 1) * n` overhead, equisatisfiability (strictly in
`[propext, Quot.sound]`), variable projection, weakening/tautology elimination, `≤ 6 * h * n * s`
regular simulation, and the `CNFProofSystem` effective simulation theorem. -/
theorem bussYolcu_effective_res_sim_core :
    (type_of% @byVar_inj) ∧
    (type_of% @bussYolcuTranslate_length_le) ∧
    (type_of% @bussYolcuTranslate_eval_iff) ∧
    (type_of% @bussYolcuTranslate_unsat_iff) ∧
    (type_of% @substDAGProof_size) ∧
    (type_of% @substClause_equiv_noTaut_false) ∧
    (type_of% @substCNF_bussYolcuTranslate_subset_or_taut) ∧
    Nonempty (type_of% @bussYolcu_project_to_dagRes) ∧
    (type_of% @bussYolcu_dagRes_to_regularRes_bounded) ∧
    (type_of% @bussYolcu_dagRes_to_regularRes_anyN) ∧
    (type_of% @bussYolcu_general_dagRes_to_regularRes) ∧
    (type_of% @bussYolcu_general_dagRes_to_regularRes_anyN) ∧
    (type_of% @bussYolcu_cnf_effPSim) :=
  ⟨@byVar_inj,
   @bussYolcuTranslate_length_le,
   @bussYolcuTranslate_eval_iff,
   @bussYolcuTranslate_unsat_iff,
   @substDAGProof_size,
   @substClause_equiv_noTaut_false,
   @substCNF_bussYolcuTranslate_subset_or_taut,
   ⟨@bussYolcu_project_to_dagRes⟩,
   @bussYolcu_dagRes_to_regularRes_bounded,
   @bussYolcu_dagRes_to_regularRes_anyN,
   @bussYolcu_general_dagRes_to_regularRes,
   @bussYolcu_general_dagRes_to_regularRes_anyN,
   @bussYolcu_cnf_effPSim⟩

/-- **Buss–Yolcu & `EffectivePSimulationCore` Framework Bridge
(`bussYolcu_effective_psimulation_bridge`):**
connects the concrete `CNF` effective simulation core in `PNP.BussYolcuRegularResEffSimCore` with the
abstract `CookReckhowVerifier` effective simulation hierarchy in `PNP.EffectivePSimulation`:
preorder reflexivity/transitivity, `wrapEffVerifier` upgrade, polynomial-boundedness preservation,
super-polynomial lower-bound transfer, effective vs. standard `(p-)optimal` equivalence, and `coNP`
witnessing (`effOptimal_implies_coNP_Q4`). -/
theorem bussYolcu_effective_psimulation_bridge :
    (type_of% @bussYolcu_effective_res_sim_core) ∧
    (type_of% @PNP.EffectivePSimulation.effPSim0Via_implies_effSim0Via) ∧
    (type_of% @PNP.EffectivePSimulation.effPSimVia_implies_effSimVia) ∧
    (type_of% @PNP.EffectivePSimulation.pSim_implies_effPSim) ∧
    (type_of% @PNP.EffectivePSimulation.optimalSimulates_implies_effSim) ∧
    (type_of% @PNP.EffectivePSimulation.effPSim_refl) ∧
    (type_of% @PNP.EffectivePSimulation.effSim_refl) ∧
    (type_of% @PNP.EffectivePSimulation.effPSim_trans) ∧
    (type_of% @PNP.EffectivePSimulation.effSim_trans) ∧
    (type_of% @PNP.EffectivePSimulation.effPSimVia_implies_wrap_pSimulates) ∧
    (type_of% @PNP.EffectivePSimulation.effSimVia_implies_wrap_optimalSimulates) ∧
    (type_of% @PNP.EffectivePSimulation.effSim_preserves_polyBounded) ∧
    (type_of% @PNP.EffectivePSimulation.effPSim_preserves_polyBounded) ∧
    (type_of% @PNP.EffectivePSimulation.effPSim_transfers_superpoly_lb) ∧
    (type_of% @PNP.EffectivePSimulation.effPOptimal_iff_pOptimal) ∧
    (type_of% @PNP.EffectivePSimulation.effOptimal_iff_optimal) ∧
    (type_of% @PNP.EffectivePSimulation.effOptimal_implies_coNP_Q4) :=
  ⟨bussYolcu_effective_res_sim_core,
   @PNP.EffectivePSimulation.effPSim0Via_implies_effSim0Via,
   @PNP.EffectivePSimulation.effPSimVia_implies_effSimVia,
   @PNP.EffectivePSimulation.pSim_implies_effPSim,
   @PNP.EffectivePSimulation.optimalSimulates_implies_effSim,
   @PNP.EffectivePSimulation.effPSim_refl,
   @PNP.EffectivePSimulation.effSim_refl,
   @PNP.EffectivePSimulation.effPSim_trans,
   @PNP.EffectivePSimulation.effSim_trans,
   @PNP.EffectivePSimulation.effPSimVia_implies_wrap_pSimulates,
   @PNP.EffectivePSimulation.effSimVia_implies_wrap_optimalSimulates,
   @PNP.EffectivePSimulation.effSim_preserves_polyBounded,
   @PNP.EffectivePSimulation.effPSim_preserves_polyBounded,
   @PNP.EffectivePSimulation.effPSim_transfers_superpoly_lb,
   @PNP.EffectivePSimulation.effPOptimal_iff_pOptimal,
   @PNP.EffectivePSimulation.effOptimal_iff_optimal,
   @PNP.EffectivePSimulation.effOptimal_implies_coNP_Q4⟩

/-! ## Section 2: Regular Resolution Non-Closure, `EffSim`, & Automatability `NP`-Hardness -/

/-- **Regular Resolution Non-Closure, Effective Simulation, & Automatability `NP`-Hardness Bridge
(`regularRes_nonClosure_and_automHardness_bridge`):**
unites `PNP.RegularResNonClosureAndAutomHardnessTheorem` (variable-substitution non-closure via
`SearchROBP` pruning, clocked `regularResVerifier`, `dagRes_pSimulates_regularRes`,
`bussYolcuTransformW`, `bussYolcu_effSimVia_regularRes`, `bussYolcu_effSim_regularRes`,
`regularRes_hasPolySizeProj`, `automatable_via_effSim_and_proj_is_np_hard`, and
`automating_regularRes_is_np_hard`) with the live ordering-principle separation in
`PNP.OrderingPrincipleSeparation` and Atserias–Müller / Pudlák / Krajíček–Pudlák automatability
syntheses in `PNP.ResolutionAutomatabilityHardness`. -/
theorem regularRes_nonClosure_and_automHardness_bridge :
    Nonempty (type_of% @pruneSearchROBPToSubset) ∧
    (type_of% @regularRes_not_closed_under_var_subst) ∧
    (type_of% @regularRes_nonClosure_under_subst_superpoly) ∧
    (type_of% @core_checkStepsRegularOnlyW) ∧
    (type_of% @core_checkRawStepsClean2) ∧
    (type_of% @checkRawStepsClean2_sound) ∧
    (type_of% @checkRawStepsClean2_complete) ∧
    (type_of% @core_checkRegularStepsW) ∧
    (type_of% @checkRegularStepsW_sound) ∧
    (type_of% @checkRegularStepsW_complete) ∧
    (type_of% @core_checkRegularProofWord) ∧
    (type_of% @regularResVerifier_accepts_formula_iff) ∧
    (type_of% @regularResVerifier_accepts_cnf_sound) ∧
    (type_of% @regularResVerifier_complete_cnf) ∧
    (type_of% @dagRes_pSimulates_regularRes) ∧
    (type_of% @core_canonExtractCNFW) ∧
    (type_of% @canonExtractCNFW_encode) ∧
    (type_of% @core_bussYolcuTransformW) ∧
    (type_of% @bussYolcuTransformW_encode_cnf) ∧
    (type_of% @bussYolcuTransformW_preserves_coSatWord) ∧
    (type_of% @bussYolcu_effSimVia_regularRes) ∧
    (type_of% @bussYolcu_effSim_regularRes) ∧
    (type_of% @bussYolcu_wrap_optimalSimulates_dagRes) ∧
    (type_of% @bussYolcu_effSim_preserves_polyBounded) ∧
    (type_of% @bussYolcu_effPSim_transfers_superpoly_lb) ∧
    (type_of% @regularRes_hasPolySizeProj) ∧
    (type_of% @amReductionW_poly_upper_bound) ∧
    (type_of% @automatable_via_effSim_and_proj_is_np_hard) ∧
    (type_of% @automating_regularRes_is_np_hard) ∧
    (type_of% @PNP.OrderingPrincipleSeparation.gtCNF_regularRes_poly_refutation) ∧
    (type_of% @PNP.OrderingPrincipleSeparation.gtCNF_treeRes_exp_lower_bound) ∧
    (type_of% @PNP.OrderingPrincipleSeparation.treeRes_strictly_p_dominated_by_regularRes) ∧
    (type_of% @PNP.ResolutionAutomatabilityHardness.automating_resolution_implies_satWordBin_inP) ∧
    (type_of% @PNP.ResolutionAutomatabilityHardness.automating_resolution_is_np_hard) ∧
    (type_of% @PNP.ResolutionAutomatabilityHardness.proof_automatability_barriers_synthesis) :=
  ⟨⟨@pruneSearchROBPToSubset⟩,
   @regularRes_not_closed_under_var_subst,
   @regularRes_nonClosure_under_subst_superpoly,
   @core_checkStepsRegularOnlyW,
   @core_checkRawStepsClean2,
   @checkRawStepsClean2_sound,
   @checkRawStepsClean2_complete,
   @core_checkRegularStepsW,
   @checkRegularStepsW_sound,
   @checkRegularStepsW_complete,
   @core_checkRegularProofWord,
   @regularResVerifier_accepts_formula_iff,
   @regularResVerifier_accepts_cnf_sound,
   @regularResVerifier_complete_cnf,
   @dagRes_pSimulates_regularRes,
   @core_canonExtractCNFW,
   @canonExtractCNFW_encode,
   @core_bussYolcuTransformW,
   @bussYolcuTransformW_encode_cnf,
   @bussYolcuTransformW_preserves_coSatWord,
   @bussYolcu_effSimVia_regularRes,
   @bussYolcu_effSim_regularRes,
   @bussYolcu_wrap_optimalSimulates_dagRes,
   @bussYolcu_effSim_preserves_polyBounded,
   @bussYolcu_effPSim_transfers_superpoly_lb,
   @regularRes_hasPolySizeProj,
   @amReductionW_poly_upper_bound,
   @automatable_via_effSim_and_proj_is_np_hard,
   @automating_regularRes_is_np_hard,
   @PNP.OrderingPrincipleSeparation.gtCNF_regularRes_poly_refutation,
   @PNP.OrderingPrincipleSeparation.gtCNF_treeRes_exp_lower_bound,
   @PNP.OrderingPrincipleSeparation.treeRes_strictly_p_dominated_by_regularRes,
   @PNP.ResolutionAutomatabilityHardness.automating_resolution_implies_satWordBin_inP,
   @PNP.ResolutionAutomatabilityHardness.automating_resolution_is_np_hard,
   @PNP.ResolutionAutomatabilityHardness.proof_automatability_barriers_synthesis⟩

/-! ## Section 3: BHJ '08 Choice-Free Core & `OntoAndBijectivePHPCore` Bridge -/

/-- **BHJ '08 Constructive Core (`bhj08_seriesParallel_regWRTI_and_rtlw_core`):**
packages all four BHJ '08 results (core equivalences in `[propext, Quot.sound]`):
1. Series-parallel `s-t` implication conflict graphs, UIP cuts, `TreeRes` equivalence, and unit
   propagation traces (`spConflict_equiv_treeRes`, `applyUnitPropTrace_sound`);
2. Constructive exact size-preserving equivalences `regWRTL_equiv_dllLearn` (`regWRTL ↔ DLL-Learn`),
   `regWRTI_equiv_dllLUP` (`regWRTI ↔ DLL-L-UP`), and linear embedding `regWRTI_to_regWRTL`;
3. Parameter-free variable extension `bhjVEx` with equisatisfiability, `DAGRes` projection,
   polynomial simulation (`bhjVEx_bounded_dag_to_regWRTI` / `dllLUP` / `regWRTL`), exponential
   separation on `ajpuGtCNF k` (`bhjVEx_ajpu_regWRTI_separation`), and Buss–Yolcu bridge
   `vexLevelCNF_bridge`;
4. Pure-`Nat` `RTLW(k ≤ n / 2)` lower bounds `2^{\Omega(n \log n)}` on `fphpCNF n` and `phpCNF n`
   (`fphpCNF_rtlw_exp_lower_bound`, `phpCNF_rtlw_exp_lower_bound`,
   `rtlw_bounded_width_fphp_superpoly_lb`). -/
theorem bhj08_seriesParallel_regWRTI_and_rtlw_core :
    (type_of% @spConflict_uip_cut_sound) ∧
    (type_of% @spConflict_sound) ∧
    (type_of% @spConflict_equiv_treeRes) ∧
    (type_of% @applyUnitPropTrace_sound) ∧
    (type_of% @regWRTL_sound) ∧
    (type_of% @dllLearn_sound) ∧
    (type_of% @regWRTL_equiv_dllLearn) ∧
    (type_of% @regWRTI_sound) ∧
    (type_of% @regWRTI_to_regWRTL) ∧
    (type_of% @dllLUP_sound) ∧
    (type_of% @regWRTI_equiv_dllLUP) ∧
    (type_of% @vexHeight_pos) ∧
    (type_of% @bhjVEx_length_le) ∧
    (type_of% @bhjVEx_unsat_iff) ∧
    Nonempty (type_of% @bhjVEx_project_to_dagRes) ∧
    (type_of% @bhjVEx_bounded_dag_to_dllLUP) ∧
    (type_of% @bhjVEx_bounded_dag_to_regWRTI) ∧
    (type_of% @bhjVEx_bounded_dag_to_regWRTL) ∧
    (type_of% @ajpuGtCNF_length_ge) ∧
    (type_of% @bhjVEx_ajpu_regWRTI_separation) ∧
    (type_of% @vexLevelCNF_bridge) ∧
    (type_of% @rtlw_sound) ∧
    (type_of% @fphpCNF_rtlw_exp_lower_bound) ∧
    (type_of% @phpCNF_rtlw_exp_lower_bound) ∧
    (type_of% @rtlw_bounded_width_fphp_superpoly_lb) :=
  ⟨@spConflict_uip_cut_sound,
   @spConflict_sound,
   @spConflict_equiv_treeRes,
   @applyUnitPropTrace_sound,
   @regWRTL_sound,
   @dllLearn_sound,
   @regWRTL_equiv_dllLearn,
   @regWRTI_sound,
   @regWRTI_to_regWRTL,
   @dllLUP_sound,
   @regWRTI_equiv_dllLUP,
   @vexHeight_pos,
   @bhjVEx_length_le,
   @bhjVEx_unsat_iff,
   ⟨@bhjVEx_project_to_dagRes⟩,
   @bhjVEx_bounded_dag_to_dllLUP,
   @bhjVEx_bounded_dag_to_regWRTI,
   @bhjVEx_bounded_dag_to_regWRTL,
   @ajpuGtCNF_length_ge,
   @bhjVEx_ajpu_regWRTI_separation,
   @vexLevelCNF_bridge,
   @rtlw_sound,
   @fphpCNF_rtlw_exp_lower_bound,
   @phpCNF_rtlw_exp_lower_bound,
   @rtlw_bounded_width_fphp_superpoly_lb⟩

/-- **BHJ '08 & Bijective/Functional PHP Proof-System Comparison Bridge
(`bhj08_and_bijective_php_comparison_bridge`):**
contrasts the exponential `RTLW(k ≤ n / 2)` lower bound on `fphpCNF n` / `phpCNF n` with the live
short-proof upper bounds in `PNP.OntoAndBijectivePHPCore` (bounded-degree `NS`/`PC` degree & size
collapse, cubic Cutting Planes refutation of `bijectivePHPCNF`, and quartic `LinearIPS` refutation). -/
theorem bhj08_and_bijective_php_comparison_bridge :
    (type_of% @bhj08_seriesParallel_regWRTI_and_rtlw_core) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.fphpCNF_unsat) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.ontoPHPCNF_unsat) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.bijectivePHPCNF_unsat) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.cnfSize_bijectivePHPCNF_le) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.bijectivePHPCNF_width_le) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.graphBijectivePHPCNF_unsat) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.graphBijectivePHPCNF_ns_and_pc_collapse) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.cp_refutes_bijectivePHPCNF_cubic) ∧
    (type_of% @PNP.OntoAndBijectivePHPCore.linearIPS_refutes_bijectivePHPCNF_quartic) :=
  ⟨bhj08_seriesParallel_regWRTI_and_rtlw_core,
   @PNP.OntoAndBijectivePHPCore.fphpCNF_unsat,
   @PNP.OntoAndBijectivePHPCore.ontoPHPCNF_unsat,
   @PNP.OntoAndBijectivePHPCore.bijectivePHPCNF_unsat,
   @PNP.OntoAndBijectivePHPCore.cnfSize_bijectivePHPCNF_le,
   @PNP.OntoAndBijectivePHPCore.bijectivePHPCNF_width_le,
   @PNP.OntoAndBijectivePHPCore.graphBijectivePHPCNF_unsat,
   @PNP.OntoAndBijectivePHPCore.graphBijectivePHPCNF_ns_and_pc_collapse,
   @PNP.OntoAndBijectivePHPCore.cp_refutes_bijectivePHPCNF_cubic,
   @PNP.OntoAndBijectivePHPCore.linearIPS_refutes_bijectivePHPCNF_quartic⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- **Peano-Free Four-Barrier & Uniform-Refuters Fence (`four_barriers_peano_free_bridge`):**
connects the Buss–Yolcu / Atserias–Müller / BHJ '08 synthesis with
`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` and
`uniform_refuters_unconditional_is12_peano_free_atlas` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem four_barriers_peano_free_bridge :
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-- **Unified Peano-Free Master Atlas (`shortLemma_php_and_effective_resSim_peano_free_atlas`):**
combines the Buss–Yolcu effective regular-resolution simulation bridge, Regular Resolution
non-closure and automatability `NP`-hardness bridge, BHJ '08 `regWRTI ↔ DLL-L-UP` and
`RTLW(k ≤ n / 2)` `FPHP_n` lower-bound comparison bridge, and the Peano-free classical complexity
barrier fence. -/
theorem shortLemma_php_and_effective_resSim_peano_free_atlas :
    (type_of% @bussYolcu_effective_psimulation_bridge) ∧
    (type_of% @regularRes_nonClosure_and_automHardness_bridge) ∧
    (type_of% @bhj08_and_bijective_php_comparison_bridge) ∧
    (type_of% @four_barriers_peano_free_bridge) :=
  ⟨bussYolcu_effective_psimulation_bridge,
   regularRes_nonClosure_and_automHardness_bridge,
   bhj08_and_bijective_php_comparison_bridge,
   four_barriers_peano_free_bridge⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`shortLemma_php_and_effective_resSim_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, keeping unrelativized `P`
versus `NP` and bounded-arithmetic / `PA` circuit-lower-bound provability completely neutral. -/
theorem shortLemma_php_and_effective_resSim_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @shortLemma_php_and_effective_resSim_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨shortLemma_php_and_effective_resSim_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ShortLemmaPHPAndEffectiveResSimAtlas
