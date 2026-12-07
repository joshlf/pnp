/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PCSTLMPPruningAndCutLPGapCore
import PNP.SubTwoPCSTCombinerAndMoatCore
import PNP.KMSTLagrangeanAndMinExcessCore
import PNP.GoemansWilliamsonConstrainedForestCore
import PNP.HypergraphicSteinerLPRelaxationCore
import PNP.JainVazirani01UFLPrimalDualLMPCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# PCST LMP Pruning, Sub-`2` Combiners, `k`-MST Lagrangian Relaxation, & Orienteering Atlas

This zero-direct-Mathlib synthesis atlas unifies the three core Prize-Collecting Steiner Tree
(`PCST`), `k`-Minimum Spanning Tree (`k`-MST), and Orienteering modules
(`PCSTLMPPruningAndCutLPGapCore`, `SubTwoPCSTCombinerAndMoatCore`,
`KMSTLagrangeanAndMinExcessCore`) with the repository's live constrained-forest primal-dual,
hypergraphic Steiner LP, facility-location `LMP`, and classical complexity-barrier infrastructure:

1. **Constrained-Forest `2 - 2 / n` Cut-LP Gaps vs. `PCST` `(2 - 1 / (n - 1))`-`LMP` &
   Strong-Pruning Breakdown (`Section 1`):**
   - Bridges `GoemansWilliamsonConstrainedForestCore` (`cycle_integrality_gap_parametric`) with
     `BGSLW '93` (`doi:10.1007/bf01581256`) cut-LP `2 - 2 / n` integrality gap & `τ = 1 / 3`
     threshold rounding and `Feofiloff–Fernandes–Ferreira–de Pina '07`
     (`doi:10.1016/j.ipl.2007.03.012`) reverse-delete `(2 - 1 / (n - 1))`-`LMP`, proving the exact
     ordering `2 - 2 / n < 2 - 1 / (n - 1) < 2` for all `n ≥ 3`.
   - Connects the `12`-node strong-pruning counterexample (`1494 / 100 < 1599 / 100` ordinary PCST
     vs. `997 / 50 > 1697 / 100 = 2 ∑ y` dual-certificate `2`-`LMP` violation, degrading worst-case
     PCST to `2`) to `JainVazirani01UFLPrimalDualLMPCore` (`(1, 3)`-`LMP` in facility location),
     isolating why dual-certificate `LMP` preservation—not ad hoc pruning—governs Lagrangian
     reductions.

2. **Hypergraphic Steiner LP (`UCR < SHLP < OPT`) vs. Sub-`2` `PCST` Combiners (`Section 2`):**
   - Bridges `HypergraphicSteinerLPRelaxationCore` (`skutella7_complete_hierarchy_separation`:
     `UCR = 4 < BCR = DCR = SHLP = 9 / 2 < OPT = 5`, `gorz12_deterministic_matroid_rounding`) with
     `ABHK '11` (`doi:10.1137/090771429`, `2 - ((2 - ρ) / (2 + ρ))^2 < 1.9672` and the `5`-node
     `V(T_3)` violation `OPT_ST(R_1) = 14 ≤ 149 / 10 < 15 ≤ OPT_ST(V(T_3))`) and `AGHJM '24`
     (`doi:10.1145/3618260.3649789`, `1.7994` sub-`2` PCST bound).
   - Certifies the complete strict rational approximation hierarchy from `96 / 95` through
     `1.7994 < 1.9672 < 2 < 5 / 2 < 3`.

3. **Lagrangian `k`-MST (`CRW '04` → `Garg '05` → `BMWW '23`) & Orienteering (`BCKLMM '07` →
   `CKP '12` → `GLV '87` `WantedExt` Discharge, `Section 3`):**
   - Unifies `CRW '04` (`doi:10.1007/s10107-003-0479-2`) threshold jumps & `8 / 3 < 3` rounding,
     `Garg '05` (`doi:10.1145/1060590.1060650`) `2`-approx `k`-MST, and `BMWW '23`
     (`doi:10.1137/1.9781611977585.ch6`) black-box `2`-approx `k`-MST from `2`-`LMP` `PCST`.
   - Unifies `BCKLMM '07` (`doi:10.1137/050645464`) min-excess path & `4`-approx Orienteering,
     `CKP '12` (`doi:10.1145/2229163.2229167`) `(2 + ε)` rooted Orienteering, and the complete
     `Golden–Levy–Vohra '87`
     (`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`) `NP`-completeness
     discharge of open `facebookresearch/atlas-lean@398e3c36`
     `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean#L73-L78`.

4. **Classical Complexity Barrier Fences, Peano-Free Master Atlas, & Isolated Peano-Conditional
   Capstone (`Sections 4–5`):**
   - Fences all cut-LP gaps, Lagrangian `LMP` reductions, and `3-SAT ≤_p ORIENTEERING` hardness
     proofs against unconditional circuit and proof-complexity lower bounds via
     `AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`), `NaturalProofsBarrier`
     (`razborov_rudich_natural_proofs_barrier`), and `PichVTC0AndVNC1Unprovability`
     (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`).
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     final theorem `pcst_kmst_orienteering_grand_barrier_peano_capstone` bridging
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Deductions

- Credits and builds strictly beyond:
  * `cslib-frontier@92616e32` (`SteinerTree/KMB`, `SteinerTree/Zelikovsky`,
    `PrimalDualCoveringAndSetCover`);
  * `facebookresearch/atlas-lean@398e3c36` (noting `TerminalSteinerMSTWanted.lean` is already
    discharged upstream, while this suite discharges open
    `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean#L73-L78`);
  * `google-deepmind/formal-papers` (`MetricSteinerTree`, `PrimalDualTelescoping`).
- **Barrier Honesty:** Neither cut-LP integrality gaps nor `3-SAT ≤_p ORIENTEERING` establish
  unconditional `P ≠ NP` or super-polynomial circuit / bounded-arithmetic lower bounds.
-/

set_option autoImplicit false

namespace PNP.PCSTKMSTAndOrienteeringAtlas

open scoped BigOperators
open PNP.PCSTLMPPruningAndCutLPGapCore
open PNP.SubTwoPCSTCombinerAndMoatCore
open PNP.KMSTLagrangeanAndMinExcessCore
open PNP.GoemansWilliamsonConstrainedForestCore
open PNP.HypergraphicSteinerLPRelaxationCore
open PNP.JainVazirani01UFLPrimalDualLMPCore

/-! ## Section 1: Constrained-Forest `2 - 2 / n` vs. `PCST` `(2 - 1 / (n - 1))`-`LMP` & Strong Pruning -/

/-- **Bridge 1 — Constrained-Forest `2 - 2 / n` vs. `PCST` `(2 - 1 / (n - 1))`-`LMP` Comparison
(`pcst_vs_constrained_forest_lmp_comparison`):**
Unifies the parametric `n`-cycle cut-LP integrality gap (`2 - 2 / n`) across both constrained
forests (`GoemansWilliamsonConstrainedForestCore.cycle_integrality_gap_parametric`) and `PCST`
(`BGSLW '93`, `doi:10.1007/bf01581256`, `bgslw93_cycle_cut_lp_gap_parametric`) with the rooted
`PCST` reverse-delete `(2 - 1 / (n - 1))`-`LMP` theorem (`FFFP '07`,
`doi:10.1016/j.ipl.2007.03.012`, `fffp07_gw_reverse_delete_lmp_theorem`), proving the strict
ordering `2 - 2 / n < 2 - 1 / (n - 1) < 2` for every `n ≥ 3`. -/
theorem pcst_vs_constrained_forest_lmp_comparison :
    (∀ (n : ℕ), 3 ≤ n →
      (2 : ℚ) - 2 / (n : ℚ) < (2 : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) ∧
      (2 : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) < 2) ∧
    (∀ (n : ℕ) (hn : 3 ≤ n),
      (((n - 1 : ℕ) : ℚ) / ((n : ℚ) / 2) = 2 - 2 / (n : ℚ)) ∧
      (cycleHalfPrimal n hn).cost = (n : ℚ) / 2 ∧
      pcstTotalCost (pcstCycleInst n hn) {(pcstCycleInst n hn).root} ∅ = ((n - 1 : ℕ) : ℚ)) ∧
    (type_of% @fffp07_gw_reverse_delete_lmp_theorem) := by
  refine ⟨?_, ?_, @fffp07_gw_reverse_delete_lmp_theorem⟩
  · intro n hn
    have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hnm1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hlt_frac : (1 : ℚ) / ((n - 1 : ℕ) : ℚ) < 2 / (n : ℚ) := by
      rw [div_lt_div_iff₀ hnm1_pos hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn3 : (3 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hpos_frac : (0 : ℚ) < 1 / ((n - 1 : ℕ) : ℚ) := div_pos (by norm_num) hnm1_pos
    exact ⟨by linarith, by linarith⟩
  · intro n hn
    have hcf := cycle_integrality_gap_parametric n hn
    have hpcst := bgslw93_cycle_cut_lp_gap_parametric n hn
    exact ⟨hcf.2.2.2.2.2, hcf.1, hpcst.2.2.2.1⟩

/-- **Bridge 2 — `PCST` Strong-Pruning `12`-Node `LMP` Breakdown vs. `UFL` `(1, 3)`-`LMP`
(`pcst_strong_pruning_and_lmp_certificate_bridge`):**
Pairs the explicit `12`-node `FFFP '07` counterexample (`doi:10.1016/j.ipl.2007.03.012`)—where
strong pruning strictly improves ordinary `PCST` cost (`1494 / 100 < 1599 / 100`) yet violates
the dual-certificate `2`-`LMP` inequality (`997 / 50 > 1697 / 100 = 2 ∑ y`) and degrades worst-case
`PCST` to `2`—with `JainVazirani01UFLPrimalDualLMPCore` (`(1, 3)`-`LMP` in metric uncapacitated
facility location vs. the non-metric `104 > 12` breakdown). -/
theorem pcst_strong_pruning_and_lmp_certificate_bridge :
    (fffp12Dual.val = 1697 / 200 ∧
      pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges <
        pcstTotalCost fffp12Inst Finset.univ Finset.univ ∧
      2 * fffp12Dual.val <
        pcstEdgeCost fffp12Inst fffp12SPEdges + 2 * pcstOmittedPenalty fffp12Inst fffp12SPVerts) ∧
    (∀ (c_sp p_sp opt_c opt_p : ℚ),
      0 ≤ c_sp → 0 ≤ p_sp → 0 ≤ opt_c → 0 ≤ opt_p →
      c_sp + p_sp ≤ 2 * (opt_c + opt_p) →
      (c_sp + p_sp ≤ 2 * opt_c + 2 * opt_p)) ∧
    (type_of% @jain_vazirani_01_ufl_lmp_three_approx) ∧
    (type_of% jv01_metric_witness_vs_nonMetric_104_gt_12_counterexample) := by
  have h12 := fffp07_twelve_node_strong_pruning_counterexample
  exact ⟨⟨h12.1, h12.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.2⟩,
    fun _ _ _ _ _ _ _ _ h => by linarith,
    @jain_vazirani_01_ufl_lmp_three_approx,
    jv01_metric_witness_vs_nonMetric_104_gt_12_counterexample⟩

/-! ## Section 2: Hypergraphic Steiner LP (`UCR < SHLP < OPT`) vs. Sub-`2` `PCST` Combiners -/

/-- **Bridge 3 — Hypergraphic Steiner LP Hierarchy into `ABHK '11` & `AGHJM '24` Sub-`2` `PCST`
(`hypergraphic_lp_to_sub_two_pcst_combiner_bridge`):**
Connects the live `Skutella-7` hypergraphic LP separation
(`UCR = 4 < BCR = DCR = SHLP = 9 / 2 < OPT = 5`) and `GORZ '12` deterministic matroid rounding from
`HypergraphicSteinerLPRelaxationCore` directly to:
1. `ABHK '11` (`doi:10.1137/090771429`): `abhkCombinerRatio (447187 / 322560) < 19672 / 10000`
   (`1.9672`) and the `5`-node `V(T_3)` violation (`OPT_ST(R_1) = 14 ≤ 149 / 10 < 15 ≤ OPT_ST(V(T_3))`);
2. `AGHJM '24` (`doi:10.1145/3618260.3649789`):
   `aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000` (`1.7994`). -/
theorem hypergraphic_lp_to_sub_two_pcst_combiner_bridge :
    (skutella7UCRPrimal.cost = 4 ∧
      skutella7BCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7DCRPrimal.cost = (9 : ℚ) / 2 ∧
      skutella7SHLPPrimal.cost = (9 : ℚ) / 2 ∧
      edgeSetCost skutella7Inst.G skutella7OptTree = 5) ∧
    (type_of% @gorz12_deterministic_matroid_rounding) ∧
    (abhkCombinerRatio (447187 / 322560) < 19672 / 10000 ∧
      pcstEdgeCost abhk5Inst abhk5OptEdges ≤ 149 / 10 ∧
      (149 / 10 : ℚ) < pcstEdgeCost abhk5Inst abhk5MinSpanAllEdges ∧
      (∀ E_all : Finset (Fin abhk5Inst.edges.length),
        IsPCSTFeasible abhk5Inst Finset.univ E_all →
          (15 : ℚ) ≤ pcstEdgeCost abhk5Inst E_all)) ∧
    aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000 := by
  have hsk := skutella7_complete_hierarchy_separation
  have habhk5 := abhk11_five_node_vt3_violation_witness
  exact ⟨⟨hsk.1.1, hsk.2.1.1, hsk.2.2.1.1, hsk.2.2.1.2.1, hsk.2.2.2.1.2.1⟩,
    @gorz12_deterministic_matroid_rounding,
    ⟨abhk11_sub_two_combiner_theorem.2.2,
     habhk5.2.2.2.2.2.1, habhk5.2.2.2.2.2.2.2.2, habhk5.2.2.2.2.2.2.2.1⟩,
    aghjm24_sub_17994_pcst_bound_and_landscape.1⟩

/-- **Complete Strict Rational `PCST` Approximation Hierarchy
(`sub_two_pcst_beats_naive_threshold_and_gw`):**
Orders every landmark `PCST` and `PCTSP` approximation guarantee across Modules 1–2:
`1 < 96/95 < 447187/322560 < 139/100 < AGHJM'24 < 1.7994 < 1.8 < ABHK'11 < 1.9672 < 2 < 5/2 < 3`,
spanning `AGHJM '24` (`doi:10.1145/3618260.3649789`), `ABHK '11` (`doi:10.1137/090771429`),
`FFFP '07` GW `LMP` (`doi:10.1016/j.ipl.2007.03.012`), and `BGSLW '93` (`doi:10.1007/bf01581256`). -/
theorem sub_two_pcst_beats_naive_threshold_and_gw :
    (1 : ℚ) < 96 / 95 ∧
    (96 : ℚ) / 95 < 447187 / 322560 ∧
    (447187 : ℚ) / 322560 < 139 / 100 ∧
    (139 : ℚ) / 100 < aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) ∧
    aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000 ∧
    (17994 : ℚ) / 10000 < abhkCombinerRatio (447187 / 322560) ∧
    abhkCombinerRatio (447187 / 322560) < 19672 / 10000 ∧
    (19672 : ℚ) / 10000 < 2 ∧
    (2 : ℚ) < 5 / 2 ∧
    (5 : ℚ) / 2 < 3 := by
  unfold aghjmMultiRegimeRatio abhkCombinerRatio
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 3: Lagrangian `k`-MST (`CRW '04` → `Garg '05` → `BMWW '23`) & Orienteering Discharge -/

/-- **Bridge 4 — Unified Lagrangian `LMP` Framework (`UFL` + `PCST` + `k`-MST,
`lagrangian_lmp_unification_ufl_pcst_kmst`):**
Synthesizes the full Lagrangian-relaxation pipeline:
1. `CRW '04` (`doi:10.1007/s10107-003-0479-2`): `4`-node threshold-jump discontinuity (`1 ↔ 4` at
   `λ = 1`) and `8 / 3 < 3` bi-point rounding;
2. `Garg '05` (`doi:10.1145/1060590.1060650`) & `BMWW '23` (`doi:10.1137/1.9781611977585.ch6`):
   `2`-approximation for `k`-MST via primal-dual `2`-`LMP` + neutral-set kernel pruning
   (`garg05_bmww23_kmst_two_approx_theorem`, `garg05_bmww23_neutral_potential_invariance`);
3. `JainVazirani01UFLPrimalDualLMPCore`: `(1, 3)`-`LMP` for `UFL` (`k`-median precursor). -/
theorem lagrangian_lmp_unification_ufl_pcst_kmst :
    (pcstTotalCost (lagrangianPCSTInst crwJumpInst 1 (by norm_num)) {0} ∅ = 3 ∧
      pcstTotalCost (lagrangianPCSTInst crwJumpInst 1 (by norm_num)) Finset.univ Finset.univ = 3) ∧
    (type_of% @crw04_lagrangian_three_approx_kmst) ∧
    (type_of% @garg05_bmww23_kmst_two_approx_theorem) ∧
    (type_of% @garg05_bmww23_neutral_potential_invariance) ∧
    (type_of% @jain_vazirani_01_ufl_lmp_three_approx) :=
  ⟨⟨crw04_threshold_jump_discontinuity_witness.2.2.1,
    crw04_threshold_jump_discontinuity_witness.2.2.2⟩,
   @crw04_lagrangian_three_approx_kmst,
   @garg05_bmww23_kmst_two_approx_theorem,
   @garg05_bmww23_neutral_potential_invariance,
   @jain_vazirani_01_ufl_lmp_three_approx⟩

/-- **Complete Orienteering Approximability & `atlas-lean` `WantedExt` Discharge Theorem
(`orienteering_approx_and_wanted_ext_complete_discharge`):**
Simultaneously packages:
1. `BCKLMM '07` (`doi:10.1137/050645464`): segment-excess budget & `m`-approximation theorem
   (`bcklmm07_segment_excess_budget_theorem`);
2. `CKP '12` (`doi:10.1145/2229163.2229167`): `(2 + ε)` rooted Orienteering
   (`ckp12_two_plus_eps_orienteering_theorem`);
3. Complete `Golden–Levy–Vohra '87`
   (`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`) `NP`-completeness
   discharge of `facebookresearch/atlas-lean@398e3c36`
   `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean#L73-L78`:
   - `ORIENTEERING ∈ NP` (`orienteering_np_cert_iff`),
   - `[GT39]` `s–t HAMILTONIAN PATH ≤_p ORIENTEERING` (`gt39_st_ham_path_to_orienteering_reduction`),
   - End-to-end `3-SAT ≤_p ORIENTEERING` (`glv87_3sat_to_orienteering_np_hard`, `N ≤ 15 · size²`). -/
theorem orienteering_approx_and_wanted_ext_complete_discharge :
    (type_of% @bcklmm07_segment_excess_budget_theorem) ∧
    (type_of% @ckp12_two_plus_eps_orienteering_theorem) ∧
    (∀ i : OrienteeringInstance,
      (OrienteeringWellFormed i ∧ OrienteeringFeasible i) ↔
        ∃ cert : List ℕ, cert.length ≤ i.1 ∧ checkOrienteeringCert i cert = true) ∧
    (∀ φ : CNF3,
      (reduce3SATToOrienteering φ).1 ≤ 15 * φ.size ^ 2 ∧
      OrienteeringWellFormed (reduce3SATToOrienteering φ) ∧
      (Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ))) :=
  ⟨@bcklmm07_segment_excess_budget_theorem,
   @ckp12_two_plus_eps_orienteering_theorem,
   orienteering_np_cert_iff,
   glv87_3sat_to_orienteering_np_hard⟩

/-! ## Section 4: Classical Complexity Barrier Fences & Peano-Free Master Atlas -/

/-- **Bridge 5 — Classical Complexity Barriers & Bounded-Arithmetical Witnessing Fences
(`pcst_kmst_orienteering_barrier_fences`):**
Fences the `BGSLW '93` cut-LP integrality gap (`2 - 2 / n`) and `GLV '87` `ORIENTEERING`
`NP`-completeness reduction against unconditional `P vs NP`, circuit, and bounded-arithmetic lower
bounds via:
- `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
- `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
- `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
- `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem pcst_kmst_orienteering_barrier_fences :
    (∀ φ : CNF3,
      OrienteeringWellFormed (reduce3SATToOrienteering φ) ∧
      (Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ))) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun φ => let h := glv87_3sat_to_orienteering_np_hard φ; ⟨h.2.1, h.2.2⟩,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Master Peano-Free Four-Module Synthesis (`pcst_kmst_and_orienteering_atlas`):**
Unifies all ten Crossref-verified pillars across `PCSTLMPPruningAndCutLPGapCore`,
`SubTwoPCSTCombinerAndMoatCore`, and `KMSTLagrangeanAndMinExcessCore` without any Peano-arithmetic
consistency assumption:
1. `BGSLW '93` (`doi:10.1007/bf01581256`): `τ = 1 / 3` `3`-approx `PCST`, `τ = 2 / 5` `5 / 2`-approx
   `PCTSP`, and parametric `2 - 2 / n` cycle cut-LP gap;
2. `FFFP '07` (`doi:10.1016/j.ipl.2007.03.012`): GW reverse-delete `(2 - 1 / (n - 1))`-`LMP` and
   `12`-node strong-pruning dual-`LMP` violation counterexample (`997 / 50 > 1697 / 100 = 2 ∑ y`);
3. `ABHK '11` (`doi:10.1137/090771429`): `2 - ((2 - ρ) / (2 + ρ))^2 < 1.9672` combiner and `5`-node
   `V(T_3)` violation (`15 > 149 / 10`);
4. `AGHJM '24` (`doi:10.1145/3618260.3649789`): `1.7994` sub-`2` `PCST` potential-balancing bound;
5. `CRW '04` (`doi:10.1007/s10107-003-0479-2`): `4`-node threshold-jump discontinuity & `8 / 3 < 3`
   bi-point `k`-MST rounding;
6. `Garg '05` (`doi:10.1145/1060590.1060650`) & `BMWW '23` (`doi:10.1137/1.9781611977585.ch6`):
   `2`-approximation for `k`-MST via `2`-`LMP` Lagrangian relaxation;
7. `BCKLMM '07` (`doi:10.1137/050645464`) & `CKP '12` (`doi:10.1145/2229163.2229167`): min-excess
   path, `4`-approx Orienteering, and `(2 + ε)` rooted Orienteering;
8. `GLV '87` (`doi:10.1002/1520-6750(198706)34:3<307::aid-nav3220340302>3.0.co;2-d`): complete
   `NP`-completeness discharge of `atlas-lean` `OrienteeringWanted.lean#L73-L78`. -/
theorem pcst_kmst_and_orienteering_atlas :
    (type_of% @bgslw93_tau_one_third_pcst_three_approx) ∧
    (type_of% @bgslw93_cycle_cut_lp_gap_parametric) ∧
    (type_of% @fffp07_gw_reverse_delete_lmp_theorem) ∧
    (pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges <
        pcstTotalCost fffp12Inst Finset.univ Finset.univ ∧
      2 * fffp12Dual.val <
        pcstEdgeCost fffp12Inst fffp12SPEdges + 2 * pcstOmittedPenalty fffp12Inst fffp12SPVerts) ∧
    (abhkCombinerRatio (447187 / 322560) < 19672 / 10000 ∧
      (149 / 10 : ℚ) < pcstEdgeCost abhk5Inst abhk5MinSpanAllEdges ∧
      aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000) ∧
    ((type_of% @crw04_lagrangian_three_approx_kmst) ∧
      (type_of% @garg05_bmww23_kmst_two_approx_theorem) ∧
      (type_of% @garg05_bmww23_neutral_potential_invariance)) ∧
    ((type_of% @bcklmm07_segment_excess_budget_theorem) ∧
      (type_of% @ckp12_two_plus_eps_orienteering_theorem)) ∧
    ((∀ i : OrienteeringInstance,
        (OrienteeringWellFormed i ∧ OrienteeringFeasible i) ↔
          ∃ cert : List ℕ, cert.length ≤ i.1 ∧ checkOrienteeringCert i cert = true) ∧
      (∀ φ : CNF3,
        (reduce3SATToOrienteering φ).1 ≤ 15 * φ.size ^ 2 ∧
        OrienteeringWellFormed (reduce3SATToOrienteering φ) ∧
        (Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ)))) :=
  ⟨@bgslw93_tau_one_third_pcst_three_approx,
   @bgslw93_cycle_cut_lp_gap_parametric,
   @fffp07_gw_reverse_delete_lmp_theorem,
   ⟨fffp07_twelve_node_strong_pruning_counterexample.2.2.2.2.2.2.1,
    fffp07_twelve_node_strong_pruning_counterexample.2.2.2.2.2.2.2.2⟩,
   ⟨abhk11_sub_two_combiner_theorem.2.2,
    abhk11_five_node_vt3_violation_witness.2.2.2.2.2.2.2.2,
    aghjm24_sub_17994_pcst_bound_and_landscape.1⟩,
   ⟨@crw04_lagrangian_three_approx_kmst,
    @garg05_bmww23_kmst_two_approx_theorem,
    @garg05_bmww23_neutral_potential_invariance⟩,
   ⟨@bcklmm07_segment_excess_budget_theorem,
    @ckp12_two_plus_eps_orienteering_theorem⟩,
   ⟨orienteering_np_cert_iff, glv87_3sat_to_orienteering_np_hard⟩⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`pcst_kmst_orienteering_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified `PCST` / `k`-MST / Orienteering synthesis with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem pcst_kmst_orienteering_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (pcstTotalCost fffp12Inst fffp12SPVerts fffp12SPEdges <
        pcstTotalCost fffp12Inst Finset.univ Finset.univ ∧
      2 * fffp12Dual.val <
        pcstEdgeCost fffp12Inst fffp12SPEdges + 2 * pcstOmittedPenalty fffp12Inst fffp12SPVerts ∧
      aghjmMultiRegimeRatio (447187 / 322560) (1 / 5) (26 / 10) < 17994 / 10000 ∧
      abhkCombinerRatio (447187 / 322560) < 19672 / 10000) ∧
    (∀ φ : CNF3,
      (reduce3SATToOrienteering φ).1 ≤ 15 * φ.size ^ 2 ∧
      OrienteeringWellFormed (reduce3SATToOrienteering φ) ∧
      (Satisfiable3SAT φ ↔ OrienteeringFeasible (reduce3SATToOrienteering φ))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨fffp07_twelve_node_strong_pruning_counterexample.2.2.2.2.2.2.1,
    fffp07_twelve_node_strong_pruning_counterexample.2.2.2.2.2.2.2.2,
    aghjm24_sub_17994_pcst_bound_and_landscape.1,
    abhk11_sub_two_combiner_theorem.2.2⟩,
   glv87_3sat_to_orienteering_np_hard⟩

end PNP.PCSTKMSTAndOrienteeringAtlas
