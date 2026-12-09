/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.KNS16MultilinearDepth3VsROABPTheorem
import PNP.KNS16SkewedPartialDerivIMMCore
import PNP.ROABPAndEvalDimensionCore
import PNP.MSS15InterlacingRamanujanCore
import PNP.MultilinearCircuitVsFormulaAtlas
import PNP.NisanWigdersonDetPermDepth3LB
import PNP.SubsetSumROABPIPSLowerBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Exponential Separation Between ROABPs and Multilinear Depth-3 Circuits

This zero-direct-Mathlib synthesis module integrates the complete Kayal–Nair–Saha (*STACS* '16,
`doi:10.4230/LIPIcs.STACS.2016.46`; *ACM TOCT* '20, `doi:10.1145/3369928`; `ECCC TR15-154`)
exponential mutual incomparability between read-once oblivious algebraic branching programs (ROABPs)
and multilinear depth-3 (`ΣΠΣ`) circuits over arbitrary fields `F`:

1. `PNP.KNS16ExpanderEvalDimROABPCore`:
   - multilinear and set-multilinear `ΣΠΣ` circuits, `t`-set-multilinear superposition, simple
     projections, and `NP`-hardness of `t`-superposition (`kns16_obs1_superposition_iff_kColorable`,
     `kns16_obs1_threeColor_reduces_to_tSuperposition`);
   - evaluation dimension `evalDim` over arbitrary `[Field F]`, subadditivity
     (`kns16_lemma8_evalDim_add`), multilinear independence via Finset Möbius inversion
     (`kns16_lemma11_evalDim_multilinear_indep`), characteristic-free zero-substitution lower bound
     for partially touched linear forms (`evalDim_partially_touched_product_lb`), and ROABP width
     upper bound (`kns16_lemma12_roabp_evalDim_le`, `evalMatrix_rank_le_evalDim`);
   - sharp tightness: every multilinear `ΣΠΣ` circuit of top fan-in at most `2` and at most `2`
     variables per linear form has a width-`6` ROABP (`kns16_obs3_topFanIn2_atMost2Vars_width6_roabp`);
   - Hall matching decomposition of regular bipartite graphs (`bipartite_regular_matching_decomp`).
2. `PNP.KNS16MultilinearDepth3VsROABPTheorem` (Direction 1: `Multilinear ΣΠΣ ⊄ ROABP`, all fields):
   - explicit finite cut witness `kns_g7_cut_lt_one` showing that the `7`-vertex double cover of the
     `3`-regular graph `G_7` has edge expansion `2/3 < 1`;
   - unconditional simple `3`-regular bipartite Ramanujan expander tower with explicit edge
     expansion `h = 1/12` constructed via `PNP.MSS15InterlacingRamanujanCore`
     (`ramanujan3BipartiteGraphTower_exists`);
   - parametric and unconditional exponential ROABP lower bounds for:
     - **Part 1** (`kns16_thm2_part1_unconditional`): top fan-in `3`, `≤ 2` variables per linear
       form, `2`-set-multilinear superposition, wire count `3 + 12 * n`, yet every ROABP in any
       variable order has width `≥ 2 ^ (n / 360)` over every `[Field F]`;
     - **Part 2** (`kns16_thm2_part2_unconditional`): top fan-in `2`, `≤ 3` variables per linear
       form, `3`-set-multilinear superposition, wire count `2 + 10 * n`, yet every ROABP in any
       variable order has width `≥ 2 ^ (n / 740)` over every `[Field F]`;
   - unified sharp `6 → 2^{Ω(n)}` phase-transition theorem (`kns16_direction1_sharp_phase_transition`).
3. `PNP.KNS16SkewedPartialDerivIMMCore` (Direction 2: `ROABP ⊄ Multilinear ΣΠΣ`, all fields):
   - characteristic-free skewed partial derivative `skewedPDeriv` agreeing literally with iterated
     `MvPolynomial.pderiv` followed by `Y := 0` (`skewedPDeriv_eq_iterPDeriv_evalYZero`),
     subadditivity (`kns16_lemma8_skewedPDDim_add`), and the multilinear `ΣΠΣ` upper bound
     `s * (k + 1) * Nat.choose nX k` (`kns16_lemma26_multilinear_sps_skewedPDDim_le`);
   - `IMM_{n, d}` simple projection `immProjPoly` (`kns16_claim24_immProj_simpleProj`), skewed
     partial-derivative lower bound `n ^ (2 * k)` (`kns16_claim25_immProj_skewedPDDim_ge`), exact
     `10 < 4 * Real.exp 1 < 272 / 25` sharpness (`four_mul_exp_one_bounds`), and exponential
     multilinear `ΣΠΣ` lower bounds for `IMM_{n, d}` for all `n ≥ 11` (`kns16_thm4_imm_multilinear_sps_lb`);
   - explicit width-`2 * n` ROABP for `IMM_{n, d}` (`kns16_obs5_imm_roabp_width_2n`);
   - exponential separation of multilinear depth-4 `ΠΣΠ` from multilinear depth-3 `ΣΠΣ`
     (`kns16_thm6_depth4_psp_vs_depth3_sps`);
   - `+1`-sign odd-cycle simple projection from `PNP.MultilinearFormulaAndLogProdCore.detPoly` to
     `immProjPoly F 11 k` yielding a `2^{Ω(D)}` multilinear `ΣΠΣ` lower bound for the `D × D`
     determinant over every field (`kns16_cor27_det_multilinear_sps_two_pow_lb`).

with live `PNP.ROABPAndEvalDimensionCore`, `PNP.MSS15InterlacingRamanujanCore`,
`PNP.MultilinearCircuitVsFormulaAtlas`, `PNP.NisanWigdersonDetPermDepth3LB`,
`PNP.SubsetSumROABPIPSLowerBound`, `PNP.AlgebraicNaturalProofsBarrier`, and all four classical
complexity barriers, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` inside
one final capstone theorem.

## Scope & Primary Literature

- **Scope fence:** All separations are unconditional algebraic lower bounds for explicit polynomial
  families against ROABPs and multilinear depth-3 (`ΣΠΣ`) circuits over arbitrary fields `F`. The
  general `VP` vs. `VNP` and Boolean `P` vs. `NP` questions remain completely open and neutral.
- **Primary literature (verified Crossref DOIs):**
  - N. Kayal, V. Nair, & C. Saha, *Separation between Read-Once Oblivious Algebraic Branching
    Programs (ROABPs) and Multilinear Depth Three Circuits*, *33rd Symposium on Theoretical Aspects
    of Computer Science (STACS 2016)*, LIPIcs **47**, pp. 46:1–46:15 (2016),
    `doi:10.4230/LIPIcs.STACS.2016.46`; journal version *ACM Transactions on Computation Theory*
    **12**(1), Article 2 (2020), `doi:10.1145/3369928`; `ECCC TR15-154` (2015).
  - A. W. Marcus, D. A. Spielman, & N. Srivastava, *Interlacing Families I: Bipartite Ramanujan
    Graphs of All Degrees*, *Annals of Mathematics* **182**(1), pp. 307–325 (2015),
    `doi:10.4007/annals.2015.182.1.7`.
  - N. Nisan & A. Wigderson, *Lower Bounds on Arithmetic Circuits via Partial Derivatives*,
    *Computational Complexity* **6**(3), pp. 217–234 (1997), `doi:10.1007/BF01294256`.
-/

set_option autoImplicit false

namespace PNP.ROABPAndMultilinearDepth3SeparationAtlas

open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KNS16MultilinearDepth3VsROABPTheorem
open PNP.KNS16SkewedPartialDerivIMMCore

/-! ## Section 1: Direction 1 — `Multilinear ΣΠΣ ⊄ ROABP` & Sharp Threshold (Peano-Free) -/

/-- **Direction 1 Atlas (`kns16_direction1_multilinear_depth3_vs_roabp_atlas`):**
packages the KNS '16 evaluation-dimension core, `NP`-hardness of `t`-set-multilinear superposition
for `t ≥ 3`, Hall regular-bipartite matching decomposition, the explicit `G_7` edge-expansion
witness (`2/3 < 1`), the unconditional `3`-regular bipartite Ramanujan expander tower with `h = 1/12`,
both parametric and unconditional `2^{Ω(n)}` ROABP width lower bounds for multilinear `ΣΠΣ` circuits
(Parts 1 and 2 over every `[Field F]`), the sharp width-`6` ROABP upper bound at `(2, 2)`, and the
unified `6 → 2^{Ω(n)}` phase-transition theorem. -/
theorem kns16_direction1_multilinear_depth3_vs_roabp_atlas :
    (type_of% @kns16_obs1_superposition_iff_kColorable) ∧
    (type_of% @kns16_obs1_threeColor_reduces_to_tSuperposition) ∧
    (type_of% @kns16_lemma8_evalDim_add) ∧
    (type_of% @kns16_lemma11_evalDim_multilinear_indep) ∧
    (type_of% @evalDim_partially_touched_product_lb) ∧
    (type_of% @kns16_lemma12_roabp_evalDim_le) ∧
    (type_of% @evalMatrix_rank_le_evalDim) ∧
    (type_of% @kns16_obs3_topFanIn2_atMost2Vars_width6_roabp) ∧
    (type_of% @bipartite_regular_matching_decomp) ∧
    (type_of% @kns_g7_cut_lt_one) ∧
    (type_of% @ramanujan3BipartiteGraphTower_exists) ∧
    (type_of% @kns16_thm2_part1_evalDim_lb) ∧
    (type_of% @kns16_thm2_part1_roabp_lb_parametric) ∧
    (type_of% @kns16_thm2_part1_unconditional) ∧
    (type_of% @kns16_thm2_part2_evalDim_lb) ∧
    (type_of% @kns16_thm2_part2_roabp_lb_parametric) ∧
    (type_of% @kns16_thm2_part2_unconditional) ∧
    (type_of% @kns16_direction1_sharp_phase_transition) :=
  ⟨@kns16_obs1_superposition_iff_kColorable,
   @kns16_obs1_threeColor_reduces_to_tSuperposition,
   @kns16_lemma8_evalDim_add,
   @kns16_lemma11_evalDim_multilinear_indep,
   @evalDim_partially_touched_product_lb,
   @kns16_lemma12_roabp_evalDim_le,
   @evalMatrix_rank_le_evalDim,
   @kns16_obs3_topFanIn2_atMost2Vars_width6_roabp,
   @bipartite_regular_matching_decomp,
   kns_g7_cut_lt_one,
   ramanujan3BipartiteGraphTower_exists,
   @kns16_thm2_part1_evalDim_lb,
   @kns16_thm2_part1_roabp_lb_parametric,
   @kns16_thm2_part1_unconditional,
   @kns16_thm2_part2_evalDim_lb,
   @kns16_thm2_part2_roabp_lb_parametric,
   @kns16_thm2_part2_unconditional,
   @kns16_direction1_sharp_phase_transition⟩

/-! ## Section 2: Direction 2 — `ROABP ⊄ Multilinear ΣΠΣ`, `ΠΣΠ` vs. `ΣΠΣ`, & `Det_D` (Peano-Free) -/

/-- **Direction 2 Atlas (`kns16_direction2_roabp_imm_det_vs_multilinear_depth3_atlas`):**
packages characteristic-free skewed partial derivatives (matching literal iterated `MvPolynomial.pderiv`
plus `Y := 0`), the multilinear `ΣΠΣ` upper bound `s * (k + 1) * Nat.choose nX k`, the `IMM_{n, d}`
simple projection and `n ^ (2 * k)` skewed partial-derivative lower bound, the sharp `10 < 4e < 272/25`
threshold and `n ≥ 11` exponential multilinear `ΣΠΣ` lower bound for `IMM_{n, d}`, the explicit
width-`2 * n` ROABP for `IMM_{n, d}`, the exponential separation of multilinear depth-4 `ΠΣΠ` from
multilinear depth-3 `ΣΠΣ`, and the `+1`-sign odd-cycle determinant projection yielding a `2^{Ω(D)}`
multilinear `ΣΠΣ` lower bound for `detPoly F D` over every `[Field F]`. -/
theorem kns16_direction2_roabp_imm_det_vs_multilinear_depth3_atlas :
    (type_of% @skewedPDeriv_eq_iterPDeriv_evalYZero) ∧
    (type_of% @kns16_lemma8_skewedPDDim_add) ∧
    (type_of% @kns16_lemma26_multilinear_sps_skewedPDDim_le) ∧
    (type_of% @kns16_claim24_immProj_simpleProj) ∧
    (type_of% @kns16_claim25_immProj_skewedPDDim_ge) ∧
    (type_of% @four_mul_exp_one_bounds) ∧
    (type_of% @kns16_thm4_immProj_multilinear_sps_lb) ∧
    (type_of% @kns16_thm4_imm_multilinear_sps_lb) ∧
    (type_of% @kns16_obs5_imm_roabp_width_2n) ∧
    (type_of% @immProjDepth4PSP_spec) ∧
    (type_of% @kns16_thm6_depth4_psp_vs_depth3_sps) ∧
    (type_of% @detPoly_simpleProj_eq_immProjPoly) ∧
    (type_of% @kns16_cor27_det_multilinear_sps_exp_lb) ∧
    (type_of% @kns16_cor27_det_multilinear_sps_two_pow_lb) :=
  ⟨@skewedPDeriv_eq_iterPDeriv_evalYZero,
   @kns16_lemma8_skewedPDDim_add,
   @kns16_lemma26_multilinear_sps_skewedPDDim_le,
   @kns16_claim24_immProj_simpleProj,
   @kns16_claim25_immProj_skewedPDDim_ge,
   four_mul_exp_one_bounds,
   @kns16_thm4_immProj_multilinear_sps_lb,
   @kns16_thm4_imm_multilinear_sps_lb,
   @kns16_obs5_imm_roabp_width_2n,
   @immProjDepth4PSP_spec,
   @kns16_thm6_depth4_psp_vs_depth3_sps,
   @detPoly_simpleProj_eq_immProjPoly,
   @kns16_cor27_det_multilinear_sps_exp_lb,
   @kns16_cor27_det_multilinear_sps_two_pow_lb⟩

/-! ## Section 3: Cross-Paper Algebraic Anchors & Classical Complexity Barriers (Peano-Free) -/

/-- **Live Algebraic Complexity Anchors Bridge (`live_algebraic_complexity_anchors_bridge`):**
connects the KNS '16 mutual separation directly to live `PNP.ROABPAndEvalDimensionCore` (Nisan
rank characterization and fixed-order exponential ROABP lower bound),
`PNP.MSS15InterlacingRamanujanCore` (bipartite Ramanujan two-lifts and Cheeger inequality),
`PNP.MultilinearCircuitVsFormulaAtlas` (Raz multilinear formula lower bounds for `Det`/`Perm` and
multilinear formula vs. circuit / `VP` separations), `PNP.NisanWigdersonDetPermDepth3LB`
(homogeneous depth-3 `Det`/`Perm` lower bounds and plain partial-derivative blindness),
`PNP.SubsetSumROABPIPSLowerBound` (ROABP-IPS and multilinear `ΣΠΣ`-IPS lower bounds), and
`PNP.AlgebraicNaturalProofsBarrier` (algebraic natural proofs barrier and succinct hitting sets). -/
theorem live_algebraic_complexity_anchors_bridge :
    (type_of% @PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank) ∧
    (type_of% @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly_rank_eq) ∧
    (type_of% @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound) ∧
    (type_of% @PNP.MSS15InterlacingRamanujanCore.mss15a_bipartite_ramanujan_twoLift_existence) ∧
    (type_of% @PNP.MSS15InterlacingRamanujanCore.twoLift_charpoly_factorization) ∧
    (type_of% @PNP.MSS15InterlacingRamanujanCore.k_d_d_isBipartiteRamanujan) ∧
    (type_of% @PNP.MSS15InterlacingRamanujanCore.cheeger_edge_expansion_of_spectral_gap) ∧
    (type_of% @PNP.MultilinearCircuitVsFormulaAtlas.detFamily_not_inMultilinearFormulaPoly) ∧
    (type_of% @PNP.MultilinearCircuitVsFormulaAtlas.permanentFamily_not_inMultilinearFormulaPoly) ∧
    (type_of% @PNP.MultilinearCircuitVsFormulaAtlas.multilinear_formula_strictly_below_multilinear_circuit) ∧
    (type_of% @PNP.MultilinearCircuitVsFormulaAtlas.multilinear_formula_strictly_below_vp) ∧
    (type_of% @PNP.MultilinearCircuitVsFormulaAtlas.raz_multilinear_and_algebraic_separations_atlas) ∧
    (type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb) ∧
    (type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb) ∧
    (type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_perm_superpoly_homog_depth3_lb) ∧
    (type_of% @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm) ∧
    (type_of% @PNP.SubsetSumROABPIPSLowerBound.binarySubsetSum_roabp_ips_exp_lb) ∧
    (type_of% @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_roabp_ips_exp_lb) ∧
    (type_of% @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_depth3_ips_exp_lb) ∧
    (type_of% @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_multilinear_sps_ips_exp_lb) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.setMultilinear_no_succinct_hitting_set) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis) :=
  ⟨@PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank,
   @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly_rank_eq,
   @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound,
   @PNP.MSS15InterlacingRamanujanCore.mss15a_bipartite_ramanujan_twoLift_existence,
   @PNP.MSS15InterlacingRamanujanCore.twoLift_charpoly_factorization,
   @PNP.MSS15InterlacingRamanujanCore.k_d_d_isBipartiteRamanujan,
   @PNP.MSS15InterlacingRamanujanCore.cheeger_edge_expansion_of_spectral_gap,
   @PNP.MultilinearCircuitVsFormulaAtlas.detFamily_not_inMultilinearFormulaPoly,
   @PNP.MultilinearCircuitVsFormulaAtlas.permanentFamily_not_inMultilinearFormulaPoly,
   @PNP.MultilinearCircuitVsFormulaAtlas.multilinear_formula_strictly_below_multilinear_circuit,
   @PNP.MultilinearCircuitVsFormulaAtlas.multilinear_formula_strictly_below_vp,
   PNP.MultilinearCircuitVsFormulaAtlas.raz_multilinear_and_algebraic_separations_atlas,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_perm_superpoly_homog_depth3_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm,
   @PNP.SubsetSumROABPIPSLowerBound.binarySubsetSum_roabp_ips_exp_lb,
   @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_roabp_ips_exp_lb,
   @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_depth3_ips_exp_lb,
   @PNP.SubsetSumROABPIPSLowerBound.subsetSumUniv_multilinear_sps_ips_exp_lb,
   @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.setMultilinear_no_succinct_hitting_set,
   PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_barriers_peano_free_fence`):**
fences the ROABP vs. multilinear depth-3 separation atlas against all four live classical
`P` vs. `NP` barriers without assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`;
paired with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free ROABP vs. Multilinear Depth-3 Separation Master Atlas
(`roabp_and_multilinear_depth3_separation_peano_free_atlas`):**
combines Direction 1 (`Multilinear ΣΠΣ ⊄ ROABP`), Direction 2 (`ROABP ⊄ Multilinear ΣΠΣ`,
multilinear `ΠΣΠ` vs. `ΣΠΣ`, and `Det_D` `2^{Ω(D)}`), the live algebraic complexity anchors
bridge, and the Peano-free four-barrier fence. -/
theorem roabp_and_multilinear_depth3_separation_peano_free_atlas :
    (type_of% @kns16_direction1_multilinear_depth3_vs_roabp_atlas) ∧
    (type_of% @kns16_direction2_roabp_imm_det_vs_multilinear_depth3_atlas) ∧
    (type_of% @live_algebraic_complexity_anchors_bridge) ∧
    (type_of% @four_barriers_peano_free_fence) :=
  ⟨kns16_direction1_multilinear_depth3_vs_roabp_atlas,
   kns16_direction2_roabp_imm_det_vs_multilinear_depth3_atlas,
   live_algebraic_complexity_anchors_bridge,
   four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`roabp_and_multilinear_depth3_separation_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`VP` vs. `VNP` and `P` vs. `NP` completely neutral. -/
theorem roabp_and_multilinear_depth3_separation_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @roabp_and_multilinear_depth3_separation_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨roabp_and_multilinear_depth3_separation_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ROABPAndMultilinearDepth3SeparationAtlas
