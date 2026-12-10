/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HR15MediumFanInCore
import PNP.HR15Depth2AndFormulaLBTheorem
import PNP.HR15MediumFanInNOFTheorem
import PNP.HR15CrossModelBridgesTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# HR '15 Medium Fan-In Circuits, Depth-2 Separation, NOF Lower Bounds, & Cross-Model Atlas

Capstone synthesis of Pavel Hrubeš and Anup Rao, *Circuits with Medium Fan-In*, *30th Conference on
Computational Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 381–391
(`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; full ECCC Report TR14-020,
`https://eccc.weizmann.ac.il/report/2014/020/`), with zero Mathlib imports in this atlas module:

1. **Pillar 1 — Medium Fan-In Models, `Proposition 4`, `Proposition 5`, & `B₂` Embedding
   (`PNP.HR15MediumFanInCore`):**
   - Formalizes arbitrary-gate fan-in-`k` circuits (`MedFanInCircuit`, `C_k`, `C^*_k`), layered
     depth-2 circuits (`Depth2MedFanInCircuit`, `C^2_k`), formulas (`MedFanInFormula`, `L_k`), and
     `S`-subfunction counting (`numSubfuncs`).
   - Proves `Proposition 4` (`hr15_prop4_star`, `hr15_prop4_depth2_simulation`:
     `C^2_k(f) ≤ C^*_k(f) · 2^{C^*_k(f)} ≤ C_k(f) · 2^{C_k(f)}`), the constructive pointer-function
     upper bound `Proposition 5` (`hr15_prop5_ptr_circuit_ub`, `hr15_prop5_asymptotic_ub`:
     `C_{(1 - γ) n}(f_{ptr}) ≤ O(γ log n)` with repaired partition count `r = ⌈1 / γ⌉ - 1` and
     `(y, x \ a₀)`/`(y, x \ a₁)` advice routing), and `B2Circuit → MedFanInCircuit` embedding
     (`hr15_b2Circuit_embedding`).
2. **Pillar 2 — Generalized Nechiporuk (`Theorem 3`), Repaired `Claim 3` (`ℓ ≥ 4096`), & Tight
   Exponential Depth-2 Separation (`Theorem 2`) (`PNP.HR15Depth2AndFormulaLBTheorem`):**
   - Proves `Claim 1` (`hr15_claim1_tree_bound`: `|T| ≤ 4 m - 2 < 4 m`,
     `hr15_claim1_formula_subfuncs`: `≤ 2^{(k + 2) m - k} ≤ 2^{4 m k}`) and `Theorem 3`
     (`hr15_theorem3_formula_nechiporuk_lb`: `L_k(ED_n) = Ω(n² / (k log n))`).
   - Proves `Claim 2` (`hr15_claim2_ptr_subfuncs`: exact `2^{2^b}` subfunctions), exact global KL
     lower bound `D(1 - γ / 2 || 1 - γ) > (3 / 20) γ` (`hr15_kl_div_lower_bound`), and finite
     Chernoff–Hoeffding (`hr15_chernoff_hoeffding_tuple`).
   - Falsifies `Claim 3`'s `ℓ > 100` threshold at `ℓ = 128` (`hr15_claim3_falsify_ell_128`), proves
     repaired `Claim 3` at `ℓ ≥ 4096` (`hr15_claim3_repaired_4096`), proves `Theorem 2`
     (`hr15_theorem2_depth2_ptr_lb`: `C^2_{(1 - γ) n}(f_{ptr}) ≥ Ω(n^{γ / 5})`), and establishes
     the tight exponential `C^2` vs `C` separation (`hr15_exponential_depth2_vs_general_separation`).
3. **Pillar 3 — Repaired Two-Phase `Lemma 6`, NOF Simulation, & General `Theorem 1` (`GIP`)
   (`PNP.HR15MediumFanInNOFTheorem`):**
   - Proves the Stirling-free binomial bound (`hr15_lemma6_choose_pow_100_le`), `Lemma 6` Claim
     (`hr15_lemma6_claim_biclique`), repaired two-phase `Lemma 6` (`hr15_lemma6_repaired_two_phase`),
     and exact two-phase threshold calibration (`hr15_lemma6_phase2_threshold_check`: `L = 400_000`
     vs `L = 2_000_000` at constant `1 / 50`, and constant `1 / 60`).
   - Proves `medFanInCircuit_to_nofProtocol` (`cost = C.starSize ≤ C.size`), `decodeGipY_encodeGipY`,
     and `Theorem 1` (`hr15_theorem1_explicit`, `hr15_theorem1_gip_circuit_lb`:
     `C_{(1 - γ) n}(f_{GIP}) ≥ Ω(γ log² n)`) with the `p = 1` dummy-set guard into BNS92.
4. **Pillar 4 — Cross-Model Bridges (`Propositions 7–10`) & Physical `Type 0` Witnesses
   (`PNP.HR15CrossModelBridgesTheorem`):**
   - Proves `Proposition 7` (`hr15_prop7_valiant_b2_depth_bridge`,
     `hr15_prop7_linear_log_depth_corollary`), `Proposition 8` (`hr15_prop8_oblivious_bp_bridge`,
     `hr15_prop8_oblivious_bp_timespace_lb`), `Proposition 9` (`hr15_prop9_depth3_ac0_simulation`),
     `Proposition 10` (`hr15_prop10_f2_variety_extractor_bridge`), and `Type 0` `BinaryMachine`
     witnesses (`hr15_type0_binaryMachine_witnesses`).
5. **Comparative `BNS92`/`CKSV`/`B₂` Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Couples HR '15 with `BNS92GIPLowerBoundAndBranchingTradeoffCore`, `CKSVUnlayeredValiantCutLB`,
     and `NearMaxCircuitAndLinearBounds`, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `hr15_peano_consistent_grand_barrier_capstone`.

## References

- Pavel Hrubeš and Anup Rao (2015), *Circuits with Medium Fan-In*, *CCC 2015*, LIPIcs Vol. 33,
  pp. 381–391 (`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; ECCC Report TR14-020,
  `https://eccc.weizmann.ac.il/report/2014/020/`).
- László Babai, Noam Nisan, and Mario Szegedy (1992), *Multiparty Protocols, Pseudorandom
  Generators for Logspace, and Time-Space Trade-offs*, *J. Comput. Syst. Sci.* 45(2):204–232
  (`https://doi.org/10.1016/0022-0000(92)90047-m`).
- Prashanth Chatterjee, Mrinal Kumar, Adrian She, and Ben Lee Volk (2022), *Quadratic Lower Bounds
  for Algebraic Branching Programs and Formulas*, *Comput. Complex.* 31(2):8
  (`https://doi.org/10.1007/s00037-022-00223-8`; prelim. *CCC 2020*,
  `https://doi.org/10.4230/LIPIcs.CCC.2020.2`).
- Leslie G. Valiant (1977), *Graph-Theoretic Arguments in Low-Level Complexity*, *MFCS 1977*,
  LNCS Vol. 53, pp. 162–176 (`https://doi.org/10.1007/3-540-08353-7_135`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HR15MediumFanInAtlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & `BNS92`/`CKSV`/`B₂` Comparative Bridge -/

/-- **Pillar 1 (`hr15_pillar1_models_prop4_prop5_b2`):**
trivial `n`-gate bounds, `Proposition 4` (`C^2_k ≤ C^*_k · 2^{C^*_k}`), pointer-function encoding
and `Proposition 5` (`C_{(1 - γ) n}(f_{ptr}) ≤ O(γ log n)`), and `B2Circuit` embedding. -/
theorem hr15_pillar1_models_prop4_prop5_b2 :
    (type_of% @PNP.HR15MediumFanInCore.hr15_starSize_le_n) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_depth2_size_le_n) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_prop4_star) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_prop4_depth2_simulation) ∧
    (type_of% @PNP.HR15MediumFanInCore.decodePtrY_encodePtrY) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_prop5_ptr_circuit_ub) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_prop5_asymptotic_ub) ∧
    (type_of% @PNP.HR15MediumFanInCore.hr15_b2Circuit_embedding) :=
  ⟨@PNP.HR15MediumFanInCore.hr15_starSize_le_n,
   @PNP.HR15MediumFanInCore.hr15_depth2_size_le_n,
   @PNP.HR15MediumFanInCore.hr15_prop4_star,
   @PNP.HR15MediumFanInCore.hr15_prop4_depth2_simulation,
   @PNP.HR15MediumFanInCore.decodePtrY_encodePtrY,
   @PNP.HR15MediumFanInCore.hr15_prop5_ptr_circuit_ub,
   @PNP.HR15MediumFanInCore.hr15_prop5_asymptotic_ub,
   @PNP.HR15MediumFanInCore.hr15_b2Circuit_embedding⟩

/-- **Pillar 2 (`hr15_pillar2_formula_depth2_and_separation`):**
`Claim 1` tree & subfunction ceiling, generalized Nechiporuk `Theorem 3`, `Claim 2`, global KL
and Chernoff–Hoeffding bounds, falsification of `Claim 3` at `ℓ = 128`, repaired `Claim 3` at
`ℓ ≥ 4096`, `Theorem 2` (`C^2_{(1 - γ) n}(f_{ptr}) = Ω(n^{γ / 5})`), and the tight exponential
depth-2 vs general medium-fan-in separation. -/
theorem hr15_pillar2_formula_depth2_and_separation :
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim1_tree_bound) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim1_formula_subfuncs) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem3_formula_nechiporuk_lb) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim2_ptr_subfuncs) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_kl_div_lower_bound) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_chernoff_hoeffding_tuple) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_falsify_ell_128) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_repaired_4096) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem2_depth2_ptr_lb) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_exponential_depth2_vs_general_separation) :=
  ⟨@PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim1_tree_bound,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim1_formula_subfuncs,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem3_formula_nechiporuk_lb,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim2_ptr_subfuncs,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_kl_div_lower_bound,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_chernoff_hoeffding_tuple,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_falsify_ell_128,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_repaired_4096,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem2_depth2_ptr_lb,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_exponential_depth2_vs_general_separation⟩

/-- **Pillar 3 (`hr15_pillar3_lemma6_nof_and_theorem1`):**
Stirling-free binomial ceiling, `Lemma 6` Claim, repaired two-phase `Lemma 6` and exact two-phase
threshold calibration (`L = 400_000` vs `2_000_000` at `1 / 50`, and `1 / 60`), `NOFProtocol`
simulation, `gipHardFn` encoding round-trip, and unconditional `Theorem 1`
(`C_{(1 - γ) n}(f_{GIP}) = Ω(γ log² n)`). -/
theorem hr15_pillar3_lemma6_nof_and_theorem1 :
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_choose_pow_100_le) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_claim_biclique.{0, 0}) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_repaired_two_phase.{0, 0}) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_phase2_threshold_check) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.medFanInCircuit_to_nofProtocol) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.decodeGipY_encodeGipY) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_explicit) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb) :=
  ⟨@PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_choose_pow_100_le,
   @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_claim_biclique.{0, 0},
   @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_repaired_two_phase.{0, 0},
   @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_phase2_threshold_check,
   @PNP.HR15MediumFanInNOFTheorem.medFanInCircuit_to_nofProtocol,
   @PNP.HR15MediumFanInNOFTheorem.decodeGipY_encodeGipY,
   @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_explicit,
   @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb⟩

/-- **Pillar 4 (`hr15_pillar4_cross_model_bridges_and_witnesses`):**
Valiant (1977) depth reduction (`Proposition 7`), oblivious BP simulation and `Ω(n log² n)`
time-space trade-off (`Proposition 8`), depth-3 `AC⁰` simulation (`Proposition 9`), `𝔽₂`-variety
extractor lower-bound bridge (`Proposition 10`), and physical clocked `Type 0` `BinaryMachine`
realizations. -/
theorem hr15_pillar4_cross_model_bridges_and_witnesses :
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_linear_log_depth_corollary) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop9_depth3_ac0_simulation) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.localBoolFnDefectPoly_spec) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop10_f2_variety_extractor_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_type0_binaryMachine_witnesses) :=
  ⟨@PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_linear_log_depth_corollary,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop9_depth3_ac0_simulation,
   @PNP.HR15CrossModelBridgesTheorem.localBoolFnDefectPoly_spec,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop10_f2_variety_extractor_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_type0_binaryMachine_witnesses⟩

/-- **Flagship HR '15 Headline Theorem (`hr15_flagship_separations_headline`):**
flat projection uniting `Theorem 1` (`GIP` general bound), `Theorem 2` (`f_{ptr}` depth-2 bound),
`Theorem 3` (`ED_n` formula bound), the tight exponential `C^2` vs `C` separation (`Props 4–5` +
`Thm 2`), both verified errata repairs (`Claim 3` at `ℓ = 128` vs `4096`, `Lemma 6` two-phase
threshold), all four bridges (`Props 7–10`), and `Type 0` `BinaryMachine` witnesses. -/
theorem hr15_flagship_separations_headline :
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem2_depth2_ptr_lb) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem3_formula_nechiporuk_lb) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_exponential_depth2_vs_general_separation) ∧
    (type_of% @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_falsify_ell_128) ∧
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_phase2_threshold_check) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop9_depth3_ac0_simulation) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop10_f2_variety_extractor_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_type0_binaryMachine_witnesses) :=
  ⟨@PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem2_depth2_ptr_lb,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_theorem3_formula_nechiporuk_lb,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_exponential_depth2_vs_general_separation,
   @PNP.HR15Depth2AndFormulaLBTheorem.hr15_claim3_falsify_ell_128,
   @PNP.HR15MediumFanInNOFTheorem.hr15_lemma6_phase2_threshold_check,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop9_depth3_ac0_simulation,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop10_f2_variety_extractor_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_type0_binaryMachine_witnesses⟩

/-- **Comparative `BNS92` / `CKSV` / `B₂` Bridge (`hr15_vs_bns92_cksv_b2_comparative_bridge`):**
pairs HR '15's medium-fan-in lower bounds and bridges directly alongside their upstream anchors in
this repository:
1. `BNS92GIPLowerBoundAndBranchingTradeoffCore` (`gip_nof_cost_lower_bound`,
   `bns_bp_timespace_lower_bound`),
2. `CKSVUnlayeredValiantCutLB` (`exists_light_bit_buckets`, `cksv_unlayered_valiant_cut_abp_lb`),
3. `NearMaxCircuitAndLinearBounds` (`b2_shannon_near_max_slice`,
   `mishra_santhanam_4n_gate_elimination_theorem`, `gate_elimination_potential_barrier`). -/
theorem hr15_vs_bns92_cksv_b2_comparative_bridge :
    (type_of% @PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge) ∧
    (type_of% @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb) ∧
    (type_of% @PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore.gip_nof_cost_lower_bound) ∧
    (type_of% @PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore.bns_bp_timespace_lower_bound) ∧
    (type_of% @PNP.CKSVUnlayeredValiantCutLB.exists_light_bit_buckets) ∧
    (type_of% @PNP.CKSVUnlayeredValiantCutLB.cksv_unlayered_valiant_cut_abp_lb) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.mishra_santhanam_4n_gate_elimination_theorem) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier) :=
  ⟨@PNP.HR15MediumFanInNOFTheorem.hr15_theorem1_gip_circuit_lb,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop7_valiant_b2_depth_bridge,
   @PNP.HR15CrossModelBridgesTheorem.hr15_prop8_oblivious_bp_timespace_lb,
   @PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore.gip_nof_cost_lower_bound,
   @PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore.bns_bp_timespace_lower_bound,
   @PNP.CKSVUnlayeredValiantCutLB.exists_light_bit_buckets,
   @PNP.CKSVUnlayeredValiantCutLB.cksv_unlayered_valiant_cut_abp_lb,
   @PNP.NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice,
   @PNP.NearMaxCircuitAndLinearBounds.mishra_santhanam_4n_gate_elimination_theorem,
   @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`hr15_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem hr15_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **HR '15 Medium Fan-In Circuits & Cross-Model Atlas** package uniting Pillars 1–4,
the flagship headline projection, the `BNS92`/`CKSV`/`B₂` comparative bridge, and the Peano-free
four-barrier fence. -/
structure HR15MediumFanInAtlasPackage : Prop where
  -- Pillar 1: medium fan-in models, `Prop 4`, `Prop 5`, pointer function, and `B₂` embedding.
  pillar1ModelsProp4Prop5B2 : type_of% @hr15_pillar1_models_prop4_prop5_b2
  -- Pillar 2: `Claim 1`, `Thm 3`, `Claim 2`, KL/Chernoff, repaired `Claim 3`, `Thm 2`, separation.
  pillar2FormulaDepth2AndSeparation : type_of% @hr15_pillar2_formula_depth2_and_separation
  -- Pillar 3: repaired two-phase `Lemma 6`, NOF simulation, `gipHardFn`, and `Theorem 1`.
  pillar3Lemma6NOFAndTheorem1 : type_of% @hr15_pillar3_lemma6_nof_and_theorem1
  -- Pillar 4: cross-model bridges (`Propositions 7–10`) and clocked `Type 0` `BinaryMachine`s.
  pillar4CrossModelBridgesAndWitnesses : type_of% @hr15_pillar4_cross_model_bridges_and_witnesses
  -- Flat flagship projection of the main HR '15 theorems across the four core modules.
  headline : type_of% @hr15_flagship_separations_headline
  -- Side-by-side bridge with `BNS92`, `CKSV`, and `NearMaxCircuitAndLinearBounds`.
  bns92CksvB2Bridge : type_of% @hr15_vs_bns92_cksv_b2_comparative_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @hr15_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`hr15_peano_free_master_atlas`):**
constructive witness of `HR15MediumFanInAtlasPackage` over standard Lean foundations with zero
Peano consistency assumptions. -/
theorem hr15_peano_free_master_atlas : HR15MediumFanInAtlasPackage where
  pillar1ModelsProp4Prop5B2 := hr15_pillar1_models_prop4_prop5_b2
  pillar2FormulaDepth2AndSeparation := hr15_pillar2_formula_depth2_and_separation
  pillar3Lemma6NOFAndTheorem1 := hr15_pillar3_lemma6_nof_and_theorem1
  pillar4CrossModelBridgesAndWitnesses := hr15_pillar4_cross_model_bridges_and_witnesses
  headline := hr15_flagship_separations_headline
  bns92CksvB2Bridge := hr15_vs_bns92_cksv_b2_comparative_bridge
  fourBarriersPeanoFree := hr15_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying the tight HR '15 errata and parameter
checkpoints:
1. `Claim 3` `ℓ = 128` (`b = 7`) falsification vs `ℓ = 4096` (`b = 12`) repaired union margin:
   - `10 * (135 * 134 * 133 * 132 * 131 * 130 * 129) < (135 + 56) ^ 7` (`< 1 / 10` at `|y| = 56`),
   - `6 * (135 * 134 * 133 * 132 * 131 * 130 * 129) < (135 + 38) ^ 7` (`< 1 / 6` at `|y| = 38`),
   - `2 * (12 * (12 * 13) + 12 * 11 / 2) < 2 ^ 12 + 12 + 12 * 13` (`3876 < 4264` at `b = 12`);
2. `Lemma 6` Stirling-free binomial arithmetic (`99 * (100 / 99)^{100} < 512`):
   - `20 * 100 ^ 10 ≤ 23 * 99 ^ 10` and `99 * 23 ^ 10 ≤ 512 * 20 ^ 10`,
   - `100 ^ 10 ≤ 2 ^ 70` (`100^{100} ≤ 2^{700} ≤ 2^{900}`);
3. `Lemma 6` two-phase threshold calibration (`γ = 1 / 200`, `γ_in = 1 / 400`, `L / 5` target):
   - `400000 / 5 < 64000 + 19200` (`L = 400_000` at constant `1 / 50` exceeds `80_000`),
   - `53334 + 22400 + 1 ≤ 400000 / 5` (`L = 400_000` at constant `1 / 60` stays `≤ 80_000`),
   - `320001 + 24000 + 1 ≤ 2000000 / 5` (`L = 2_000_000` at constant `1 / 50` stays `≤ 400_000`);
4. `Theorem 3` (`n = 64`) block-parameter checkpoint (`2 ^ 6 = 64`). -/
theorem hr15_numerical_and_threshold_decide_witnesses :
    (10 * (135 * 134 * 133 * 132 * 131 * 130 * 129) < (135 + 56) ^ 7) ∧
    (6 * (135 * 134 * 133 * 132 * 131 * 130 * 129) < (135 + 38) ^ 7) ∧
    (2 * (12 * (12 * 13) + 12 * 11 / 2) < 2 ^ 12 + 12 + 12 * 13) ∧
    (20 * 100 ^ 10 ≤ 23 * 99 ^ 10) ∧
    (99 * 23 ^ 10 ≤ 512 * 20 ^ 10) ∧
    (100 ^ 10 ≤ 2 ^ 70) ∧
    (400000 / 5 < 64000 + 19200) ∧
    (53334 + 22400 + 1 ≤ 400000 / 5) ∧
    (320001 + 24000 + 1 ≤ 2000000 / 5) ∧
    (2 ^ 6 = 64) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`hr15_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the HR '15 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem hr15_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @hr15_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@hr15_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HR15MediumFanInAtlas
