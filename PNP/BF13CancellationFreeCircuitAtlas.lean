/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF13CancellationFreeXORCore
import PNP.BF13SierpinskiExactLowerBoundTheorem
import PNP.BF13RamseyRankCancellationSepTheorem
import PNP.GKW21LinearCircuitRigidityCore
import PNP.GKPV12XORCircuitAndChernoffCore
import PNP.MorgensternBoundedCoeffLinearLB
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Cancellation-Free & `OR` vs. General `XOR` Circuits (BF13)

This unified zero-Mathlib (`PNP.*` only) atlas packages the complete zero-black-box formalization
of Joan Boyar and Magnus Gausdal Find, *"Cancellation-Free Circuits in Unbounded and Bounded
Depth"*, *Theoretical Computer Science* `572`:1–15 (2015,
`https://doi.org/10.1016/j.tcs.2014.10.014`; *FCT* 2013,
`https://doi.org/10.1007/978-3-642-40164-0_17`; `https://arxiv.org/abs/1305.3041`).

It connects BF13 directly to `GKW21LinearCircuitRigidityCore` (`F2LinearCircuit`,
`F2LinearCircuit.toB2Circuit_spec`, `gkw21_theorem_1_2`), `NearMaxCircuitAndLinearBounds`
(`B2Circuit`), `GKPV12XORCircuitAndChernoffCore` (`XORCircuit` depth/wire composition), and
`MorgensternBoundedCoeffLinearLB` (`LinFormCirc`, `morgenstern_det_asym_bound`, `sylvesterHad`),
provides constructive `Type 0` clocked `BinaryMachine` deciders with kernel-checked `decide`
witnesses (including exact arithmetic refutations of two slips in the source manuscript), preserves
Peano-free barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `BF13` Package & Atlas Capstone (`BF13CancellationFreeCircuitPackage`):**
   - **Module 1 (`BF13CancellationFreeXORCore`):** cancellation-free ↔ ancestor-monotonicity
     (`bf13_isCancellationFree_iff_ancestorMonotone`), Proposition 1 (`bf13_prop1_or_le_cf`,
     `bf13_prop1_depth_or_le_cf`), circuit composition (`compF2Linear_computesMatrix`,
     `BF13ORCircuit.comp_computesBoolMatrix`), exact small separations (`bf13_fig1_or_lb`,
     `bf13_fig1_separation`, `bf13_sepB_separation`), Lemma 1 (`bf13_lem1_nmpw_or_gate_lb`,
     `bf13_lem1_nmpw_depth_wire_lb`), and constructive Lupanov four-Russians circuits
     (`bf13_lupanov_col_cf`, `bf13_lupanov_row_cf`, `bf13_depth1_xor_circuit`,
     `bf13_lupanov_depth2_col`, `bf13_lupanov_depth2_row`).
   - **Module 2 (`BF13SierpinskiExactLowerBoundTheorem`):** Proposition 3 full rank over every
     field (`sierpinskiMat_det_eq_one`, `bf13_prop3_sierpinski_full_rank`), Proposition 4 matching
     upper bound (`bf13_prop4_sierpinski_cf_ub`), exact Theorem 11 & Theorem 10 lower bounds
     (`bf13_thm11_sierpinski_or_lb`, `bf13_thm10_sierpinski_cf_lb`,
     `bf13_sierpinski_exact_complexity`), `§6` `𝔽₂`-rank cross-cut lower bound for general `XOR`
     circuits (`bf13_sierpinski_xor_no_cross_cut_lb`), and Corollary 3 `Θ(log n)` `OR`-circuit
     complementation gap (`bf13_setInter_or_ub`, `bf13_setInter_or_lb`,
     `bf13_cor3_or_complementation_gap`).
   - **Module 3 (`BF13RamseyRankCancellationSepTheorem`):** Theorem 3 Morgenstern cancellation-free
     determinant bound (`bf13_thm3_morgenstern_cf_det_lb`), Proposition 2 Boolean Sylvester–Hadamard
     bounds (`boolSylvesterHad_det_sq`, `bf13_prop2_hadamard_cf_lb`, `bf13_prop2_hadamard_xor_ub`),
     kernel-checked refutations of the BF13 Lemma 2 conditional-bias claim and Theorem 4 `(7/10)²`
     bound (`bf13_lem2_bias_refutation`, `bf13_thm4_l453_refutation`), inline Kővári–Sós–Turán
     (`bf13_thm_kst`), Sylvester rank & low-rank counting (`bf13_sylvester_rank_ineq`,
     `bf13_rank_ge_two_not_mono`, `bf13_rank_le_card_bound`), exact variance and pure-rational
     Chebyshev tail (`bf13_weight_variance_exact`, `bf13_chebyshev_weight_tail`), repaired dense
     `O(log n)`-Ramsey existence (`bf13_ramsey_dense_matrix_exists`), and unbounded/constant-depth
     separations (`bf13_thm4_and_cor2_unbounded_sep`, `bf13_thm9_const_depth_d_ge_4`,
     `bf13_thm9_depth2_sep`).
2. **Section 2 — Literature & Circuit Bridges (`GKW21`/`B2Circuit`, `GKPV12`, `Morgenstern`):**
   - `bf13_gkw21_b2_linear_circuit_bridge` and `bf13_gkpv12_depth_and_morgenstern_bridge`.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`bf13Fig1Row3Word`,
     `bf13Sierpinski4Row2Word`, `bf13SierpinskiComp4Row2Word`) via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` (zero `OracleRAM`), verified via
     kernel-checked `decide`, alongside Peano-free 4-barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bf13_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.BF13CancellationFreeCircuitAtlas

/-! ## Section 1: Unified `BF13` Package & Atlas Capstone -/

/-- Complete formalized package of Boyar–Find (*TCS* `572`:1–15, `2015`,
`https://doi.org/10.1016/j.tcs.2014.10.014`; *FCT* `2013`,
`https://doi.org/10.1007/978-3-642-40164-0_17`; `https://arxiv.org/abs/1305.3041`), uniting all
zero-black-box cancellation-free, `OR`-circuit, Sierpinski exact complexity, Morgenstern
determinant, manuscript-errata refutation, and repaired dense Ramsey separation theorems from
Modules 1–3. -/
structure BF13CancellationFreeCircuitPackage : Prop where
  -- Module 1 (`BF13CancellationFreeXORCore`):
  isCancellationFree_iff_ancestorMonotone :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_isCancellationFree_iff_ancestorMonotone
  prop1_or_le_cf :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_prop1_or_le_cf
  prop1_depth_or_le_cf :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_prop1_depth_or_le_cf
  compF2Linear_computesMatrix :
    type_of% @PNP.BF13CancellationFreeXORCore.compF2Linear_computesMatrix
  or_comp_computesBoolMatrix :
    type_of% @PNP.BF13CancellationFreeXORCore.BF13ORCircuit.comp_computesBoolMatrix
  fig1_or_lb :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_fig1_or_lb
  fig1_separation :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_fig1_separation
  sepB_separation :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_sepB_separation
  lem1_nmpw_or_gate_lb :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lem1_nmpw_or_gate_lb
  lem1_nmpw_depth_wire_lb :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lem1_nmpw_depth_wire_lb
  lupanov_col_cf :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lupanov_col_cf
  lupanov_row_cf :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lupanov_row_cf
  depth1_xor_circuit :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_depth1_xor_circuit
  lupanov_depth2_col :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lupanov_depth2_col
  lupanov_depth2_row :
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_lupanov_depth2_row
  -- Module 2 (`BF13SierpinskiExactLowerBoundTheorem`):
  sierpinskiMat_det_eq_one :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.sierpinskiMat_det_eq_one.{0}
  prop3_sierpinski_full_rank :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_prop3_sierpinski_full_rank.{0}
  prop4_sierpinski_cf_ub :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_prop4_sierpinski_cf_ub
  thm11_sierpinski_or_lb :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_thm11_sierpinski_or_lb
  thm10_sierpinski_cf_lb :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_thm10_sierpinski_cf_lb
  sierpinski_exact_complexity :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_exact_complexity
  sierpinski_xor_no_cross_cut_lb :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_xor_no_cross_cut_lb
  setInter_or_ub :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_setInter_or_ub
  setInter_or_lb :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_setInter_or_lb
  cor3_or_complementation_gap :
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_cor3_or_complementation_gap
  -- Module 3 (`BF13RamseyRankCancellationSepTheorem`):
  thm3_morgenstern_cf_det_lb :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm3_morgenstern_cf_det_lb
  boolSylvesterHad_det_sq :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.boolSylvesterHad_det_sq
  prop2_hadamard_cf_lb :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_cf_lb
  prop2_hadamard_xor_ub :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_xor_ub
  lem2_bias_refutation :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_lem2_bias_refutation
  thm4_l453_refutation :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_l453_refutation
  thm_kst :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm_kst
  sylvester_rank_ineq :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_sylvester_rank_ineq.{0}
  rank_ge_two_not_mono :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_rank_ge_two_not_mono
  rank_le_card_bound :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_rank_le_card_bound
  weight_variance_exact :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_weight_variance_exact
  chebyshev_weight_tail :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_chebyshev_weight_tail
  ramsey_dense_matrix_exists :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_ramsey_dense_matrix_exists
  thm4_and_cor2_unbounded_sep :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_and_cor2_unbounded_sep
  thm9_const_depth_d_ge_4 :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_const_depth_d_ge_4
  thm9_depth2_sep :
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_depth2_sep

/-- Master witness of `BF13CancellationFreeCircuitPackage`: complete zero-placeholder,
zero-black-box formalization of Boyar–Find (2013/2015) using standard Lean axioms only. -/
theorem bf13_cancellation_free_circuit_atlas : BF13CancellationFreeCircuitPackage where
  isCancellationFree_iff_ancestorMonotone :=
    @PNP.BF13CancellationFreeXORCore.bf13_isCancellationFree_iff_ancestorMonotone
  prop1_or_le_cf := @PNP.BF13CancellationFreeXORCore.bf13_prop1_or_le_cf
  prop1_depth_or_le_cf := @PNP.BF13CancellationFreeXORCore.bf13_prop1_depth_or_le_cf
  compF2Linear_computesMatrix := @PNP.BF13CancellationFreeXORCore.compF2Linear_computesMatrix
  or_comp_computesBoolMatrix :=
    @PNP.BF13CancellationFreeXORCore.BF13ORCircuit.comp_computesBoolMatrix
  fig1_or_lb := @PNP.BF13CancellationFreeXORCore.bf13_fig1_or_lb
  fig1_separation := @PNP.BF13CancellationFreeXORCore.bf13_fig1_separation
  sepB_separation := @PNP.BF13CancellationFreeXORCore.bf13_sepB_separation
  lem1_nmpw_or_gate_lb := @PNP.BF13CancellationFreeXORCore.bf13_lem1_nmpw_or_gate_lb
  lem1_nmpw_depth_wire_lb := @PNP.BF13CancellationFreeXORCore.bf13_lem1_nmpw_depth_wire_lb
  lupanov_col_cf := @PNP.BF13CancellationFreeXORCore.bf13_lupanov_col_cf
  lupanov_row_cf := @PNP.BF13CancellationFreeXORCore.bf13_lupanov_row_cf
  depth1_xor_circuit := @PNP.BF13CancellationFreeXORCore.bf13_depth1_xor_circuit
  lupanov_depth2_col := @PNP.BF13CancellationFreeXORCore.bf13_lupanov_depth2_col
  lupanov_depth2_row := @PNP.BF13CancellationFreeXORCore.bf13_lupanov_depth2_row
  sierpinskiMat_det_eq_one :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.sierpinskiMat_det_eq_one.{0}
  prop3_sierpinski_full_rank :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_prop3_sierpinski_full_rank.{0}
  prop4_sierpinski_cf_ub :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_prop4_sierpinski_cf_ub
  thm11_sierpinski_or_lb :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_thm11_sierpinski_or_lb
  thm10_sierpinski_cf_lb :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_thm10_sierpinski_cf_lb
  sierpinski_exact_complexity :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_exact_complexity
  sierpinski_xor_no_cross_cut_lb :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_xor_no_cross_cut_lb
  setInter_or_ub := @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_setInter_or_ub
  setInter_or_lb := @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_setInter_or_lb
  cor3_or_complementation_gap :=
    @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_cor3_or_complementation_gap
  thm3_morgenstern_cf_det_lb :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm3_morgenstern_cf_det_lb
  boolSylvesterHad_det_sq :=
    @PNP.BF13RamseyRankCancellationSepTheorem.boolSylvesterHad_det_sq
  prop2_hadamard_cf_lb :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_cf_lb
  prop2_hadamard_xor_ub :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_xor_ub
  lem2_bias_refutation :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_lem2_bias_refutation
  thm4_l453_refutation :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_l453_refutation
  thm_kst := @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm_kst
  sylvester_rank_ineq := @PNP.BF13RamseyRankCancellationSepTheorem.bf13_sylvester_rank_ineq.{0}
  rank_ge_two_not_mono := @PNP.BF13RamseyRankCancellationSepTheorem.bf13_rank_ge_two_not_mono
  rank_le_card_bound := @PNP.BF13RamseyRankCancellationSepTheorem.bf13_rank_le_card_bound
  weight_variance_exact :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_weight_variance_exact
  chebyshev_weight_tail :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_chebyshev_weight_tail
  ramsey_dense_matrix_exists :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_ramsey_dense_matrix_exists
  thm4_and_cor2_unbounded_sep :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_and_cor2_unbounded_sep
  thm9_const_depth_d_ge_4 :=
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_const_depth_d_ge_4
  thm9_depth2_sep := @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_depth2_sep

/-! ## Section 2: Literature & Circuit Bridges (`GKW21`/`B2Circuit`, `GKPV12`, `Morgenstern`) -/

section LiteratureBridges

/-- **`GKW21` `F2LinearCircuit` & `NearMaxCircuitAndLinearBounds.B2Circuit` Bridge:**
Connects `GKW21LinearCircuitRigidityCore.{F2LinearCircuit.toB2Circuit_spec, gkw21_theorem_1_2}`
(embedding every fan-in-2 `𝔽₂`-linear circuit into `NearMaxCircuitAndLinearBounds.B2Circuit` and
tying linear circuit size to rigidity) directly to `BF13`'s small-matrix separation
(`bf13_fig1_separation`), exact Sierpinski complexity (`bf13_sierpinski_exact_complexity`),
general-`XOR` cross-cut rank bound (`bf13_sierpinski_xor_no_cross_cut_lb`), and unbounded-depth
`Ω(n / log₂² n)` cancellation-free separation (`bf13_thm4_and_cor2_unbounded_sep`). -/
theorem bf13_gkw21_b2_linear_circuit_bridge :
    type_of% @PNP.GKW21LinearCircuitRigidityCore.F2LinearCircuit.toB2Circuit_spec ∧
    type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2 ∧
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_fig1_separation ∧
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_exact_complexity ∧
    type_of% @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_xor_no_cross_cut_lb ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_and_cor2_unbounded_sep :=
  ⟨@PNP.GKW21LinearCircuitRigidityCore.F2LinearCircuit.toB2Circuit_spec,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2,
   @PNP.BF13CancellationFreeXORCore.bf13_fig1_separation,
   @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_exact_complexity,
   @PNP.BF13SierpinskiExactLowerBoundTheorem.bf13_sierpinski_xor_no_cross_cut_lb,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_and_cor2_unbounded_sep⟩

/-- **`GKPV12` Depth-Bounded `XORCircuit` & Morgenstern Determinant Bridge:**
Connects `GKPV12XORCircuitAndChernoffCore.XORCircuit.{comp_hasDepth, comp_wireCount, comp_evalZ2}`
and `MorgensternBoundedCoeffLinearLB.{morgenstern_det_asym_bound, sylvesterHad_det_sq,
morgenstern_sylvester_theta_n_log_n}` directly to `BF13`'s bounded-depth `OR ≤ CF` reduction
(`bf13_prop1_depth_or_le_cf`), depth `d ≥ 4` and depth-`2` separations
(`bf13_thm9_const_depth_d_ge_4`, `bf13_thm9_depth2_sep`), Morgenstern cancellation-free
determinant bound (`bf13_thm3_morgenstern_cf_det_lb`), and Boolean Sylvester–Hadamard bounds
(`bf13_prop2_hadamard_cf_lb`, `bf13_prop2_hadamard_xor_ub`). -/
theorem bf13_gkpv12_depth_and_morgenstern_bridge :
    type_of% @PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_hasDepth ∧
    type_of% @PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_wireCount ∧
    type_of% @PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_evalZ2 ∧
    type_of% @PNP.MorgensternBoundedCoeffLinearLB.morgenstern_det_asym_bound ∧
    type_of% @PNP.MorgensternBoundedCoeffLinearLB.sylvesterHad_det_sq ∧
    type_of% @PNP.MorgensternBoundedCoeffLinearLB.morgenstern_sylvester_theta_n_log_n ∧
    type_of% @PNP.BF13CancellationFreeXORCore.bf13_prop1_depth_or_le_cf ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm3_morgenstern_cf_det_lb ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_cf_lb ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_xor_ub ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_const_depth_d_ge_4 ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_depth2_sep :=
  ⟨@PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_hasDepth,
   @PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_wireCount,
   @PNP.GKPV12XORCircuitAndChernoffCore.XORCircuit.comp_evalZ2,
   @PNP.MorgensternBoundedCoeffLinearLB.morgenstern_det_asym_bound,
   @PNP.MorgensternBoundedCoeffLinearLB.sylvesterHad_det_sq,
   @PNP.MorgensternBoundedCoeffLinearLB.morgenstern_sylvester_theta_n_log_n,
   @PNP.BF13CancellationFreeXORCore.bf13_prop1_depth_or_le_cf,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm3_morgenstern_cf_det_lb,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_cf_lb,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_prop2_hadamard_xor_ub,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_const_depth_d_ge_4,
   @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm9_depth2_sep⟩

end LiteratureBridges

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using core combinators.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

-- Row `3` of `fig1Matrix` is `x_1 ⊕ x_2 ⊕ x_3` (the cancellation-saving output of `fig1XORCircuit`).
private def fig1Row3Leaf (acc : Nat) : Bool :=
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide ((x1 + x2 + x3) % 2 = 1)

-- Row `2` of `sierpinskiBool 2` (`S_4`) has support `{0, 2}`, computing `x_0 ∨ x_2`.
private def sierpinski4Row2Leaf (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 8) % 2 = 1)
  let x2 : Bool := decide ((acc / 2) % 2 = 1)
  x0 || x2

-- Row `2` of `sierpinskiComplementBool 2` (`S̄_4`) has support `{1, 3}`, computing `x_1 ∨ x_3`.
private def sierpinskiComp4Row2Leaf (acc : Nat) : Bool :=
  let x1 : Bool := decide ((acc / 4) % 2 = 1)
  let x3 : Bool := decide (acc % 2 = 1)
  x1 || x3

/-- Constructive `Type 0` Boolean decider on `Word` computing row `3` of BF13 Figure 1's `4 × 4`
matrix (`x_1 ⊕ x_2 ⊕ x_3`, the output computed via cancellation in `fig1XORCircuit`). -/
def bf13Fig1Row3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval fig1Row3Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing row `2` of the `4 × 4` Sierpinski
Boolean matrix `sierpinskiBool 2` (`x_0 ∨ x_2`). -/
def bf13Sierpinski4Row2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval sierpinski4Row2Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing row `2` of the `4 × 4` complemented
Sierpinski matrix `sierpinskiComplementBool 2` (`x_1 ∨ x_3`). -/
def bf13SierpinskiComp4Row2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval sierpinskiComp4Row2Leaf 0 4 0 w

/-- Concrete `4`-bit Boolean assignment embedding `[x₀, x₁, x₂, x₃]` into `Fin 4 → Bool`. -/
def word4BoolAssign (x0 x1 x2 x3 : Bool) : Fin 4 → Bool :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else x3

/-- Concrete `4`-bit `ZMod 2` assignment embedding `[x₀, x₁, x₂, x₃]` into `Fin 4 → ZMod 2`. -/
def word4Z2Assign (x0 x1 x2 x3 : Bool) : Fin 4 → ZMod 2 :=
  fun i => PNP.GKPV12XORCircuitAndChernoffCore.boolToZ2 (word4BoolAssign x0 x1 x2 x3 i)

/-- Kernel-checked `decide` witnesses for Boyar–Find (2013/2015):
1. Exact agreement of `bf13Fig1Row3Word` with both `fig1XORCircuit.eval` and `fig1CFCircuit.eval`
   on row `3` across all `16` `4`-bit inputs;
2. Exact agreement of `bf13Sierpinski4Row2Word` with `boolOrMulVec (sierpinskiBool 2)` on row `2`
   across all `16` `4`-bit inputs;
3. Exact agreement of `bf13SierpinskiComp4Row2Word` with
   `boolOrMulVec (sierpinskiComplementBool 2)` on row `2` across all `16` `4`-bit inputs;
4. Direct bundling of the exact arithmetic refutations `bf13_lem2_bias_refutation`
   (`9/38 ≠ 12/43`) and `bf13_thm4_l453_refutation` (`(7/10)² < 1/2`). -/
theorem bf13_type0_and_decide_witnesses_exact :
    (∀ x0 x1 x2 x3 : Bool,
      bf13Fig1Row3Word [x0, x1, x2, x3] =
        PNP.GKPV12XORCircuitAndChernoffCore.z2ToBool
          (PNP.BF13CancellationFreeXORCore.fig1XORCircuit.eval
            (word4Z2Assign x0 x1 x2 x3) ⟨3, by decide⟩) ∧
      bf13Fig1Row3Word [x0, x1, x2, x3] =
        PNP.GKPV12XORCircuitAndChernoffCore.z2ToBool
          (PNP.BF13CancellationFreeXORCore.fig1CFCircuit.eval
            (word4Z2Assign x0 x1 x2 x3) ⟨3, by decide⟩)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      bf13Sierpinski4Row2Word [x0, x1, x2, x3] =
        PNP.BF13CancellationFreeXORCore.boolOrMulVec
          (PNP.BF13SierpinskiExactLowerBoundTheorem.sierpinskiBool 2)
          (word4BoolAssign x0 x1 x2 x3) 2) ∧
    (∀ x0 x1 x2 x3 : Bool,
      bf13SierpinskiComp4Row2Word [x0, x1, x2, x3] =
        PNP.BF13CancellationFreeXORCore.boolOrMulVec
          (PNP.BF13SierpinskiExactLowerBoundTheorem.sierpinskiComplementBool 2)
          (word4BoolAssign x0 x1 x2 x3) 2) ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_lem2_bias_refutation ∧
    type_of% @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_l453_refutation := by
  refine ⟨fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_,
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_lem2_bias_refutation,
    @PNP.BF13RamseyRankCancellationSepTheorem.bf13_thm4_l453_refutation⟩
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`bf13Fig1Row3Word`, `bf13Sierpinski4Row2Word`, and `bf13SierpinskiComp4Row2Word`
(zero `OracleRAM`). -/
theorem bf13_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13Fig1Row3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bf13Fig1Row3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bf13Fig1Row3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13Sierpinski4Row2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bf13Sierpinski4Row2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bf13Sierpinski4Row2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13SierpinskiComp4Row2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bf13SierpinskiComp4Row2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bf13SierpinskiComp4Row2Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13Fig1Row3Word w]) :=
    core_bitTreeEval fig1Row3Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13Sierpinski4Row2Word w]) :=
    core_bitTreeEval sierpinski4Row2Leaf 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bf13SierpinskiComp4Row2Word w]) :=
    core_bitTreeEval sierpinskiComp4Row2Leaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
    ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

/-- **Unconditional BF13 + Literature/Circuit Bridges + `Type 0` + Peano-Free Barriers:**
Combines `BF13CancellationFreeCircuitPackage`, both literature/circuit bridges, constructive
`Type 0` clocked deciders and `decide` witnesses,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich's
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), `HL25`'s consistency-free barrier
package (`HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers`), and choice-free
constructive separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`)
without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bf13_type0_and_peano_free_barriers_bridge :
    BF13CancellationFreeCircuitPackage ∧
    type_of% @bf13_gkw21_b2_linear_circuit_bridge ∧
    type_of% @bf13_gkpv12_depth_and_morgenstern_bridge ∧
    type_of% @bf13_type0_and_decide_witnesses_exact ∧
    type_of% @bf13_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bf13_cancellation_free_circuit_atlas,
   bf13_gkw21_b2_linear_circuit_bridge,
   bf13_gkpv12_depth_and_morgenstern_bridge,
   bf13_type0_and_decide_witnesses_exact,
   bf13_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bf13_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Boyar–Find (2013/2015) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BF13CancellationFreeCircuitPackage`, literature/circuit bridges, `Type 0` clocked deciders,
`decide` concrete witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bf13_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BF13CancellationFreeCircuitPackage ∧
    type_of% @bf13_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bf13_cancellation_free_circuit_atlas,
   bf13_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BF13CancellationFreeCircuitAtlas
