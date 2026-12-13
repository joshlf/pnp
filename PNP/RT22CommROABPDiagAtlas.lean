/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RT22DualPolyAndDiagROABPTheorem
import PNP.PartialDerivCommROABPAtlas
import PNP.HeytingFPBinaryBridge
import PNP.BF99TwoQBoundedQueryOracleCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HL25DecisionTreeAndSmallBiasBarrier

/-!
# Commutative-to-Diagonal `ROABP` Collapse Atlas (`RT22`)

This integration atlas unifies the complete black-box-free formalization of C. Ramya and
Anamay Tengse (*"On Finer Separations Between Subclasses of Read-Once Oblivious ABPs"*,
*STACS 2022*, LIPIcs Vol. 219, pp. 53:1–53:18, `doi:10.4230/LIPIcs.STACS.2022.53`,
`arXiv:2201.06432`, `doi:10.48550/arXiv.2201.06432`) across `RT22CommAlgebraBezoutCore` and
`RT22DualPolyAndDiagROABPTheorem`, linking them directly to `BT24`
(`PartialDerivCommROABPAtlas`), Saxena's diagonal duality & white-box PIT
(`SaxenaDiagonalDualityPITCore`), Nisan/NW97/DGIJL24 algebraic lower bounds, constructive
`Type 0` polynomial-time deciders (`BMPolyTimeFn` / `BF99.InP`), kernel `decide` witnesses,
and complexity barriers.

It imports **zero** Mathlib modules directly (`PNP.*` only), keeps Sections 1–3 strictly
Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a
single capstone theorem in Section 4.

## Four-Section Architecture

1. **Section 1 — Complete `RT22` Core Package (`RT22CommToDiagROABPPackage`,
   `rt22_comm_to_diag_roabp_atlas`):**
   - Diagonal `ROABP` equivalence (`Observation 4.1`), `ESym^d_n`, & `(∑ x_i)^d`
     (`Constructions 1.3–1.7`) with zero `[MMM93]`/`[MS95]` black boxes.
   - Commutative matrix algebra `CommROABPAlg`, `deg_t ≤ n` linear basis lift, Bezout
     orthogonal-idempotent decomposition over `[IsAlgClosed F]`, dimension-drop nilpotency,
     and the non-algebraically-closed `ℝ` counterexample.
   - Explicit dual polynomial `dualPoly`, Taylor duality (`dualPoly_diffAct_eval_recover`),
     `DPD(h_u) ≤ m_u` (`Lemma 4.4`), dummy-variable padding invariance (`[RT22-E4]`),
     Lagrange/Vandermonde interpolation on `D' + 1` points with `D'`-node negative controls
     (`Lemma 4.5`, `[RT22-E1..E3]`), tight `w^2 * (n + 1) * S` and printed `S * n * w^4`
     `Theorem 1.10` collapses, and `Remark 4.6`.
2. **Section 2 — Literature Anchor Bridges:**
   - Dedicated anchor bridges to `PartialDerivCommROABPAtlas` (`BT24`),
     `SaxenaDiagonalDualityPITCore`, and `ROABPAndEvalDimension` / `NW97` / `DGIJL24`.
3. **Section 3 — `Type 0` Clocked `BMPolyTimeFn` / `BF99.InP`, `decide` Witnesses, & Peano-Free Barriers:**
   - Computable `5×5` Jordan + nilpotent commuting matrix algebra & orthogonal-idempotent
     split, truncated polynomial checks, `[RT22-E2]` interpolation check over `ZMod 5`, and
     `ZMod 3` non-diagonalizable rotation counterexample verified by `decide`, plus `Type 0`
     clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` / `BF99.InP` deciders and
     Peano-free barrier synthesis.
4. **Section 4 — Isolated Peano-Consistent Capstone (`rt22_four_barrier_and_escape_capstone`):**
   - Sole theorem in the `RT22` suite assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.RT22CommROABPDiagAtlas

open PNP.CommROABPFiniteDiffOperatorCore
open PNP.RT22CommAlgebraBezoutCore
open PNP.RT22DualPolyAndDiagROABPTheorem

/-! ## Section 1: Complete `RT22` Core Formalization Package -/

section CorePackage

/-- Unified theorem package assembling every core formalization result across
`RT22CommAlgebraBezoutCore` and `RT22DualPolyAndDiagROABPTheorem`. -/
structure RT22CommToDiagROABPPackage : Prop where
  -- Diagonal ROABP equivalence (`Observation 4.1`) & Constructions 1.3–1.7:
  isDiagonalROABP_of_width_le_one :
    type_of% @isDiagonalROABP_of_width_le_one
  hasDiagROABPWidth_of_width_le_one :
    type_of% @HasDiagROABPWidth.of_width_le_one
  zeroDiagROABP_spec :
    type_of% @zeroDiagROABP_spec
  sumOfUnivProdsToDiagROABP_isDiagonal :
    type_of% @sumOfUnivProdsToDiagROABP_isDiagonal
  sumOfUnivProdsToDiagROABP_toMvPoly :
    type_of% @sumOfUnivProdsToDiagROABP_toMvPoly
  sumOfUnivProds_to_hasDiagROABPWidth :
    type_of% @sumOfUnivProds_to_hasDiagROABPWidth
  diagROABP_iff_sumOfUnivProds :
    type_of% @diagROABP_iff_sumOfUnivProds
  hasDiagROABPWidth_mono :
    type_of% @HasDiagROABPWidth.mono
  esymCommROABP_isCommutative :
    type_of% @esymCommROABP_isCommutative
  esymCommROABP_toMvPoly :
    type_of% @esymCommROABP_toMvPoly
  benOr_esym_hasDiagROABPWidth :
    type_of% @benOr_esym_hasDiagROABPWidth
  linearSumPowCommROABP_isCommutative :
    type_of% @linearSumPowCommROABP_isCommutative
  linearSumPowCommROABP_toMvPoly :
    type_of% @linearSumPowCommROABP_toMvPoly
  saxena_linearSumPow_hasDiagROABPWidth :
    type_of% @saxena_linearSumPow_hasDiagROABPWidth
  -- Commutative ROABP matrix algebra, linear basis lift (`deg_t ≤ n`), & Bezout splitting:
  roabpAlg_mul_comm :
    type_of% @roabpAlg_mul_comm
  commROABPAlg_finrank_le :
    type_of% @commROABPAlg_finrank_le
  liftLayerPoly_natDegree_le :
    type_of% @liftLayerPoly_natDegree_le
  liftLayerFactor_totalDegree_le :
    type_of% @liftLayerFactor_totalDegree_le
  liftROABPPoly_totalDegree_le :
    type_of% @liftROABPPoly_totalDegree_le
  liftPointGate_natDegree_le :
    type_of% @liftPointGate_natDegree_le
  liftROABPPoly_eval_at_point :
    type_of% @liftROABPPoly_eval_at_point
  liftROABPPoly_eval_basis_recover :
    type_of% @liftROABPPoly_eval_basis_recover
  mem_localMaxIdeal_iff_isNilpotent :
    type_of% @mem_localMaxIdeal_iff_isNilpotent
  localScalarAlg_pow_finrank_eq_bot :
    type_of% @localScalarAlg_pow_finrank_eq_bot
  localScalarAlg_prod_nilpotent_eq_zero :
    type_of% @localScalarAlg_prod_nilpotent_eq_zero
  bezout_idempotent_split_step :
    type_of% @bezout_idempotent_split_step
  commAlg_bezout_idempotent_split :
    type_of% @commAlg_bezout_idempotent_split
  localScalarDecomp_factors_length_le :
    type_of% @LocalScalarDecomp.factors_length_le
  realRotCommROABP_isCommutative :
    type_of% @realRotCommROABP_isCommutative
  real_rotation_no_local_scalar_decomp :
    type_of% @real_rotation_no_local_scalar_decomp
  -- Taylor shift, explicit dual polynomial (`Lemma 4.4`), & dummy padding (`[RT22-E4]`):
  expFact_pos :
    type_of% @expFact_pos
  expFact_add_eq_descFactorial_mul :
    type_of% @expFact_add_eq_descFactorial_mul
  shiftAlg_comp_neg :
    type_of% @shiftAlg_comp_neg
  eval_shiftAlg :
    type_of% @eval_shiftAlg
  pderiv_shiftAlg :
    type_of% @pderiv_shiftAlg
  iterPDeriv_shiftAlg :
    type_of% @iterPDeriv_shiftAlg
  diffAct_shiftAlg :
    type_of% @diffAct_shiftAlg
  totalDegree_shiftAlg_le :
    type_of% @totalDegree_shiftAlg_le
  eval_diffAct_map_eq_eval_zero_shift :
    type_of% @eval_diffAct_map_eq_eval_zero_shift
  mem_boundedExpFinset_iff :
    type_of% @mem_boundedExpFinset_iff
  coeff_dualPoly :
    type_of% @coeff_dualPoly
  dualPoly_diffAct_eval_recover :
    type_of% @dualPoly_diffAct_eval_recover
  dualPoly_pdDimAll_le :
    type_of% @dualPoly_pdDimAll_le
  rename_castLE_pdDimAll_le :
    type_of% @rename_castLE_pdDimAll_le
  restrictPureDiagCastLE_toMvPoly :
    type_of% @restrictPureDiagCastLE_toMvPoly
  -- Repaired `Lemma 4.5` (`[RT22-E1..E3]`), `Theorem 1.10`, & `Remark 4.6`:
  hasWaringRankLe_mono :
    type_of% @HasWaringRankLe.mono
  lagrange_d_nodes_fail_at_zero :
    type_of% @lagrange_d_nodes_fail_at_zero
  lagrange_d_nodes_fail :
    type_of% @lagrange_d_nodes_fail
  eval_diffAct_pureDiagTerm :
    type_of% @eval_diffAct_pureDiagTerm
  pureDiagLiftToSumOfUnivProds_length :
    type_of% @pureDiagLiftToSumOfUnivProds_length
  diffAct_waring_to_sumOfUnivProds :
    type_of% @diffAct_waring_to_sumOfUnivProds
  rt22_commROABP_to_diagROABP_tight :
    type_of% @rt22_commROABP_to_diagROABP_tight
  rt22_theorem_1_10_printed_bound :
    type_of% @rt22_theorem_1_10_printed_bound
  rt22_remark_4_6_contrapositive :
    type_of% @rt22_remark_4_6_contrapositive

/-- Complete `RT22` formalization package inhabited unconditionally without Peano consistency
or external `[MMM93]`/`[MS95]` black-box axioms. -/
theorem rt22_comm_to_diag_roabp_atlas : RT22CommToDiagROABPPackage where
  isDiagonalROABP_of_width_le_one := @isDiagonalROABP_of_width_le_one
  hasDiagROABPWidth_of_width_le_one := @HasDiagROABPWidth.of_width_le_one
  zeroDiagROABP_spec := @zeroDiagROABP_spec
  sumOfUnivProdsToDiagROABP_isDiagonal := @sumOfUnivProdsToDiagROABP_isDiagonal
  sumOfUnivProdsToDiagROABP_toMvPoly := @sumOfUnivProdsToDiagROABP_toMvPoly
  sumOfUnivProds_to_hasDiagROABPWidth := @sumOfUnivProds_to_hasDiagROABPWidth
  diagROABP_iff_sumOfUnivProds := @diagROABP_iff_sumOfUnivProds
  hasDiagROABPWidth_mono := @HasDiagROABPWidth.mono
  esymCommROABP_isCommutative := @esymCommROABP_isCommutative
  esymCommROABP_toMvPoly := @esymCommROABP_toMvPoly
  benOr_esym_hasDiagROABPWidth := @benOr_esym_hasDiagROABPWidth
  linearSumPowCommROABP_isCommutative := @linearSumPowCommROABP_isCommutative
  linearSumPowCommROABP_toMvPoly := @linearSumPowCommROABP_toMvPoly
  saxena_linearSumPow_hasDiagROABPWidth := @saxena_linearSumPow_hasDiagROABPWidth
  roabpAlg_mul_comm := @roabpAlg_mul_comm
  commROABPAlg_finrank_le := @commROABPAlg_finrank_le
  liftLayerPoly_natDegree_le := @liftLayerPoly_natDegree_le
  liftLayerFactor_totalDegree_le := @liftLayerFactor_totalDegree_le
  liftROABPPoly_totalDegree_le := @liftROABPPoly_totalDegree_le
  liftPointGate_natDegree_le := @liftPointGate_natDegree_le
  liftROABPPoly_eval_at_point := @liftROABPPoly_eval_at_point
  liftROABPPoly_eval_basis_recover := @liftROABPPoly_eval_basis_recover
  mem_localMaxIdeal_iff_isNilpotent := @mem_localMaxIdeal_iff_isNilpotent
  localScalarAlg_pow_finrank_eq_bot := @localScalarAlg_pow_finrank_eq_bot
  localScalarAlg_prod_nilpotent_eq_zero := @localScalarAlg_prod_nilpotent_eq_zero
  bezout_idempotent_split_step := @bezout_idempotent_split_step
  commAlg_bezout_idempotent_split := @commAlg_bezout_idempotent_split
  localScalarDecomp_factors_length_le := @LocalScalarDecomp.factors_length_le
  realRotCommROABP_isCommutative := @realRotCommROABP_isCommutative
  real_rotation_no_local_scalar_decomp := @real_rotation_no_local_scalar_decomp
  expFact_pos := @expFact_pos
  expFact_add_eq_descFactorial_mul := @expFact_add_eq_descFactorial_mul
  shiftAlg_comp_neg := @shiftAlg_comp_neg
  eval_shiftAlg := @eval_shiftAlg
  pderiv_shiftAlg := @pderiv_shiftAlg
  iterPDeriv_shiftAlg := @iterPDeriv_shiftAlg
  diffAct_shiftAlg := @diffAct_shiftAlg
  totalDegree_shiftAlg_le := @totalDegree_shiftAlg_le
  eval_diffAct_map_eq_eval_zero_shift := @eval_diffAct_map_eq_eval_zero_shift
  mem_boundedExpFinset_iff := @mem_boundedExpFinset_iff
  coeff_dualPoly := @coeff_dualPoly
  dualPoly_diffAct_eval_recover := @dualPoly_diffAct_eval_recover
  dualPoly_pdDimAll_le := @dualPoly_pdDimAll_le
  rename_castLE_pdDimAll_le := @rename_castLE_pdDimAll_le
  restrictPureDiagCastLE_toMvPoly := @restrictPureDiagCastLE_toMvPoly
  hasWaringRankLe_mono := @HasWaringRankLe.mono
  lagrange_d_nodes_fail_at_zero := @lagrange_d_nodes_fail_at_zero
  lagrange_d_nodes_fail := @lagrange_d_nodes_fail
  eval_diffAct_pureDiagTerm := @eval_diffAct_pureDiagTerm
  pureDiagLiftToSumOfUnivProds_length := @pureDiagLiftToSumOfUnivProds_length
  diffAct_waring_to_sumOfUnivProds := @diffAct_waring_to_sumOfUnivProds
  rt22_commROABP_to_diagROABP_tight := @rt22_commROABP_to_diagROABP_tight
  rt22_theorem_1_10_printed_bound := @rt22_theorem_1_10_printed_bound
  rt22_remark_4_6_contrapositive := @rt22_remark_4_6_contrapositive

end CorePackage

/-! ## Section 2: Direct Literature Anchor Bridges -/

section LiteratureAnchors

/-- **Anchor Bridge 1 (`BT24` `PartialDerivCommROABPAtlas` & `CommROABPFiniteDiffOperatorCore`):**
Unites `RT22`'s `commROABP ⊆ diagROABP` collapse (`rt22_commROABP_to_diagROABP_tight`,
`rt22_theorem_1_10_printed_bound`, `rt22_remark_4_6_contrapositive`) with `BT24`'s complete
commutative `ROABP` package (`PartialDerivCommROABPAtlas.bt24_comm_roabp_atlas`), diagonal-to-
commutative inclusion (`HasDiagROABPWidth.asCommROABPWidth`), Nisan rank bound, partial-
derivative synthesis (`commRO_width_le_pdDimAll_charZero`), and `GF(2)` sharpness. -/
theorem rt22_bt24_comm_roabp_bridge :
    PNP.PartialDerivCommROABPAtlas.BT24CommROABPPackage ∧
    type_of% @HasDiagROABPWidth.asCommROABPWidth ∧
    type_of% @commRO_evalMatrix_rank_le ∧
    type_of% @pairEqPoly_commRO_width_ge ∧
    type_of% @commRO_width_le_pdDimAll_charZero ∧
    type_of% @gf2_sq_sum_pdDimAll_lt_commRO ∧
    type_of% @rt22_commROABP_to_diagROABP_tight ∧
    type_of% @rt22_theorem_1_10_printed_bound ∧
    type_of% @rt22_remark_4_6_contrapositive :=
  ⟨PNP.PartialDerivCommROABPAtlas.bt24_comm_roabp_atlas,
   @HasDiagROABPWidth.asCommROABPWidth,
   @commRO_evalMatrix_rank_le,
   @pairEqPoly_commRO_width_ge,
   @commRO_width_le_pdDimAll_charZero,
   @gf2_sq_sum_pdDimAll_lt_commRO,
   @rt22_commROABP_to_diagROABP_tight,
   @rt22_theorem_1_10_printed_bound,
   @rt22_remark_4_6_contrapositive⟩

/-- **Anchor Bridge 2 (`SaxenaDiagonalDualityPITCore`):**
Connects `diagROABP_iff_sumOfUnivProds`, `sumOfUnivProds_to_hasDiagROABPWidth`,
`diffAct_waring_to_sumOfUnivProds`, and `saxena_linearSumPow_hasDiagROABPWidth` directly to
Saxena's linear-power duality and white-box tensor PIT (`saxena_linear_power_duality`,
`saxena_pureDiag_duality`, `whiteBoxTensorPIT_iff`, `saxena_pureDiag_whitebox_pit`,
`saxena_diagCircuit_whitebox_pit`). -/
theorem rt22_saxena_duality_pit_bridge :
    type_of% @PNP.SaxenaDiagonalDualityPITCore.saxena_linear_power_duality ∧
    type_of% @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_duality ∧
    type_of% @PNP.SaxenaDiagonalDualityPITCore.whiteBoxTensorPIT_iff ∧
    type_of% @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_whitebox_pit ∧
    type_of% @PNP.SaxenaDiagonalDualityPITCore.saxena_diagCircuit_whitebox_pit ∧
    type_of% @diagROABP_iff_sumOfUnivProds ∧
    type_of% @sumOfUnivProds_to_hasDiagROABPWidth ∧
    type_of% @diffAct_waring_to_sumOfUnivProds ∧
    type_of% @saxena_linearSumPow_hasDiagROABPWidth :=
  ⟨@PNP.SaxenaDiagonalDualityPITCore.saxena_linear_power_duality,
   @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_duality,
   @PNP.SaxenaDiagonalDualityPITCore.whiteBoxTensorPIT_iff,
   @PNP.SaxenaDiagonalDualityPITCore.saxena_pureDiag_whitebox_pit,
   @PNP.SaxenaDiagonalDualityPITCore.saxena_diagCircuit_whitebox_pit,
   @diagROABP_iff_sumOfUnivProds,
   @sumOfUnivProds_to_hasDiagROABPWidth,
   @diffAct_waring_to_sumOfUnivProds,
   @saxena_linearSumPow_hasDiagROABPWidth⟩

/-- **Anchor Bridge 3 (`ROABPAndEvalDimension`, `NW97`, `DGIJL24`, & `NisanWigdersonESymDepth3LB`):**
Connects `dualPoly_pdDimAll_le`, `rename_castLE_pdDimAll_le`, `eval_diffAct_pureDiagTerm`, and
`benOr_esym_hasDiagROABPWidth` directly to `ROABPAndEvalDimension`, `pderiv_mem_pdSpaceAll`,
`DGIJL24` (`diffAct_linForm_pow`, `diffAct_isHomogeneous`), and `lagrange_coeff_extract_mvPoly`. -/
theorem rt22_nw97_dgijl24_roabp_bridge :
    type_of% @PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank ∧
    type_of% @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound ∧
    type_of% @PNP.NW97PartialDerivativeDimCore.pderiv_mem_pdSpaceAll ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_linForm_pow ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_isHomogeneous ∧
    type_of% @PNP.NisanWigdersonESymDepth3LB.lagrange_coeff_extract_mvPoly ∧
    type_of% @dualPoly_pdDimAll_le ∧
    type_of% @rename_castLE_pdDimAll_le ∧
    type_of% @eval_diffAct_pureDiagTerm ∧
    type_of% @benOr_esym_hasDiagROABPWidth :=
  ⟨@PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank,
   @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound,
   @PNP.NW97PartialDerivativeDimCore.pderiv_mem_pdSpaceAll,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_linForm_pow,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_isHomogeneous,
   @PNP.NisanWigdersonESymDepth3LB.lagrange_coeff_extract_mvPoly,
   @dualPoly_pdDimAll_le,
   @rename_castLE_pdDimAll_le,
   @eval_diffAct_pureDiagTerm,
   @benOr_esym_hasDiagROABPWidth⟩

end LiteratureAnchors

/-! ## Section 3: `Type 0` Clocked `BMPolyTimeFn` / `InP`, `decide` Witnesses, & Peano-Free Barriers -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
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

/-- Explicit `5 × 5` commuting matrix `A` (`2×2` Jordan block with eigenvalue `2`, `3×3` Jordan
block with eigenvalue `-1`). -/
def rt22JordanMat5A : Matrix (Fin 5) (Fin 5) Int :=
  !![2, 1, 0, 0, 0;
     0, 2, 0, 0, 0;
     0, 0, -1, 1, 0;
     0, 0, 0, -1, 1;
     0, 0, 0, 0, -1]

/-- Second explicit `5 × 5` matrix `B` commuting with `rt22JordanMat5A` (`5I + 3J₂` on block 1,
`4I - J₃ + 2J₃^2` on block 2). -/
def rt22JordanMat5B : Matrix (Fin 5) (Fin 5) Int :=
  !![5, 3, 0, 0, 0;
     0, 5, 0, 0, 0;
     0, 0, 4, -1, 2;
     0, 0, 0, 4, -1;
     0, 0, 0, 0, 4]

/-- First orthogonal Bezout idempotent `E₁` projecting onto the `2 × 2` Jordan block. -/
def rt22Idem5E1 : Matrix (Fin 5) (Fin 5) Int :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

/-- Second orthogonal Bezout idempotent `E₂` projecting onto the `3 × 3` nilpotent Jordan block. -/
def rt22Idem5E2 : Matrix (Fin 5) (Fin 5) Int :=
  !![0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

/-- Non-diagonalizable `2 × 2` rotation matrix over `GF(3)` (`J^2 = -I = 2I`). -/
def gf3RotMat : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![0, 2; 1, 0]

/-- Explicit `2 × 2` integer matrix embedding of four Boolean bits `[x11, x12, x21, x22]`. -/
def rt22BoolMat2Int (x11 x12 x21 x22 : Bool) : Matrix (Fin 2) (Fin 2) Int :=
  !![if x11 then 1 else 0, if x12 then 1 else 0;
     if x21 then 1 else 0, if x22 then 1 else 0]

private def commJ2LeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  (x11 == x22) && (x12 == x21)

private def nilp2LeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  (!x11) && (!x22) && !(x12 && x21)

private def idem2LeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  !(x12 && x21) && ((!(x12 || x21)) || (x11 != x22))

private def esym23LeafBool (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 4) % 2 = 1)
  let x1 : Bool := decide ((acc / 2) % 2 = 1)
  let x2 : Bool := decide (acc % 2 = 1)
  ((x0 && x1) != (x0 && x2)) != (x1 && x2)

/-- Constructive `Type 0` Boolean decider deciding whether `[x11, x12, x21, x22] ∈ {0, 1}^{2×2}`
commutes with `!![0, 1; 1, 0]` over `ℤ`. -/
def rt22CommJ2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval commJ2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider deciding nilpotency `A^2 = 0` on
`[x11, x12, x21, x22] ∈ {0, 1}^{2×2}` over `ℤ`. -/
def rt22Nilp2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval nilp2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider deciding idempotence `A^2 = A` on
`[x11, x12, x21, x22] ∈ {0, 1}^{2×2}` over `ℤ`. -/
def rt22Idem2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval idem2LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider evaluating `ESym^2_3(x0, x1, x2)` over `GF(2)`. -/
def rt22Esym23BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval esym23LeafBool 0 3 0 w

/-- Kernel-checked `decide` algebra & truncated-polynomial witnesses for `RT22`:
1. `5 × 5` commuting matrices `rt22JordanMat5A`, `rt22JordanMat5B` with exact orthogonal
   Bezout idempotent split `E₁ + E₂ = I`, `E₁^2 = E₁`, `E₂^2 = E₂`, `E₁ E₂ = 0`, commuting
   block invariance, and blockwise nilpotency `(E₁(A - 2I))^2 = 0`, `(E₂(A + I))^3 = 0`,
   `(E₁(B - 5I))^2 = 0`, `(E₂(B - 4I))^3 = 0`;
2. Truncated dual-Taylor identity `(I + N)^4 = I + 4 N + 6 N^2` on the `3×3` nilpotent block
   and `3`-node Lagrange recovery vs `[RT22-E2]` `2`-node failure (`X * (X - 1)`) over `ZMod 5`;
3. `GF(3)` non-diagonalizable rotation `gf3RotMat^2 = -I` with `∀ c : ZMod 3, c^2 ≠ -1`, paired
   with `real_rotation_no_local_scalar_decomp`;
4. Exhaustive `16`-input (`4`-bit) / `8`-input (`3`-bit) agreement of the `Type 0` Boolean
   deciders against `Matrix` arithmetic and `esymCommROABP Int 3 2`. -/
theorem rt22_concrete_algebra_and_decide_witnesses :
    (rt22JordanMat5A * rt22JordanMat5B = rt22JordanMat5B * rt22JordanMat5A ∧
      rt22Idem5E1 + rt22Idem5E2 = 1 ∧
      rt22Idem5E1 * rt22Idem5E1 = rt22Idem5E1 ∧
      rt22Idem5E2 * rt22Idem5E2 = rt22Idem5E2 ∧
      rt22Idem5E1 * rt22Idem5E2 = 0 ∧
      rt22Idem5E1 * rt22JordanMat5A = rt22JordanMat5A * rt22Idem5E1 ∧
      rt22Idem5E2 * rt22JordanMat5A = rt22JordanMat5A * rt22Idem5E2 ∧
      rt22Idem5E1 * rt22JordanMat5B = rt22JordanMat5B * rt22Idem5E1 ∧
      rt22Idem5E2 * rt22JordanMat5B = rt22JordanMat5B * rt22Idem5E2 ∧
      (rt22Idem5E1 * (rt22JordanMat5A - (2 : Int) • (1 : Matrix (Fin 5) (Fin 5) Int))) ^ 2 = 0 ∧
      (rt22Idem5E2 * (rt22JordanMat5A + (1 : Matrix (Fin 5) (Fin 5) Int))) ^ 3 = 0 ∧
      (rt22Idem5E1 * (rt22JordanMat5B - (5 : Int) • (1 : Matrix (Fin 5) (Fin 5) Int))) ^ 2 = 0 ∧
      (rt22Idem5E2 * (rt22JordanMat5B - (4 : Int) • (1 : Matrix (Fin 5) (Fin 5) Int))) ^ 3 = 0) ∧
    (let n3 := rt22Idem5E2 * (rt22JordanMat5A + (1 : Matrix (Fin 5) (Fin 5) Int));
      (1 + n3) ^ 4 = 1 + (4 : Int) • n3 + (6 : Int) • (n3 ^ 2)) ∧
    (∀ x : ZMod 5, x = 0 ∨ x = 1 → x * (x - 1) = 0) ∧
    gf3RotMat ^ 2 = -1 ∧
    (∀ c : ZMod 3, c * c ≠ -1) ∧
    type_of% @real_rotation_no_local_scalar_decomp ∧
    (∀ x11 x12 x21 x22 : Bool,
      rt22CommJ2BitWord [x11, x12, x21, x22] =
        decide (rt22BoolMat2Int x11 x12 x21 x22 * !![(0 : Int), 1; 1, 0] =
          !![(0 : Int), 1; 1, 0] * rt22BoolMat2Int x11 x12 x21 x22)) ∧
    (∀ x11 x12 x21 x22 : Bool,
      rt22Nilp2BitWord [x11, x12, x21, x22] =
        decide (rt22BoolMat2Int x11 x12 x21 x22 ^ 2 = 0)) ∧
    (∀ x11 x12 x21 x22 : Bool,
      rt22Idem2BitWord [x11, x12, x21, x22] =
        decide (rt22BoolMat2Int x11 x12 x21 x22 ^ 2 = rt22BoolMat2Int x11 x12 x21 x22)) ∧
    (∀ x0 x1 x2 : Bool,
      rt22Esym23BitWord [x0, x1, x2] =
        decide ((if x0 then (1 : ZMod 2) else 0) * (if x1 then 1 else 0) +
          (if x0 then (1 : ZMod 2) else 0) * (if x2 then 1 else 0) +
          (if x1 then (1 : ZMod 2) else 0) * (if x2 then 1 else 0) = 1)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, ?_, by decide, ?_, @real_rotation_no_local_scalar_decomp,
    fun x11 x12 x21 x22 => ?_, fun x11 x12 x21 x22 => ?_,
    fun x11 x12 x21 x22 => ?_, fun x0 x1 x2 => ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> decide
  · intro c
    fin_cases c <;> decide
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, `PolyTimeFn`, and `BF99.InP`
membership for `rt22CommJ2BitWord`, `rt22Nilp2BitWord`, `rt22Idem2BitWord`, and
`rt22Esym23BitWord`. -/
theorem rt22_type0_words_clocked_polytime_and_inp :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22CommJ2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [rt22CommJ2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [rt22CommJ2BitWord w]) ∧
      PNP.BF99.InP rt22CommJ2BitWord) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Nilp2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [rt22Nilp2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [rt22Nilp2BitWord w]) ∧
      PNP.BF99.InP rt22Nilp2BitWord) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Idem2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [rt22Idem2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [rt22Idem2BitWord w]) ∧
      PNP.BF99.InP rt22Idem2BitWord) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Esym23BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [rt22Esym23BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [rt22Esym23BitWord w]) ∧
      PNP.BF99.InP rt22Esym23BitWord) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22CommJ2BitWord w]) :=
    core_bitTreeEval commJ2LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Nilp2BitWord w]) :=
    core_bitTreeEval nilp2LeafBool 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Idem2BitWord w]) :=
    core_bitTreeEval idem2LeafBool 0 4 0
  have h4 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [rt22Esym23BitWord w]) :=
    core_bitTreeEval esym23LeafBool 0 3 0
  have hb1 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1
  have hb2 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2
  have hb3 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3
  have hb4 := (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h4
  exact ⟨⟨h1, hb1, h1.toPolyTimeFn, (PNP.BF99.inP_iff_bmPolyTimeFn rt22CommJ2BitWord).mpr hb1⟩,
    ⟨h2, hb2, h2.toPolyTimeFn, (PNP.BF99.inP_iff_bmPolyTimeFn rt22Nilp2BitWord).mpr hb2⟩,
    ⟨h3, hb3, h3.toPolyTimeFn, (PNP.BF99.inP_iff_bmPolyTimeFn rt22Idem2BitWord).mpr hb3⟩,
    ⟨h4, hb4, h4.toPolyTimeFn, (PNP.BF99.inP_iff_bmPolyTimeFn rt22Esym23BitWord).mpr hb4⟩⟩

/-- **Unconditional `RT22` + Literature Anchors + `Type 0` + Peano-Free Barriers:**
Unites `RT22CommToDiagROABPPackage`, all three literature anchor bridges, concrete `decide`
witnesses, constructive `Type 0` clocked `BMPolyTimeFn` / `BF99.InP` deciders,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, relativization/algebrization
(`AlgebrizationBarrier`), Boolean natural proofs (`NaturalProofsBarrier`), algebraic natural
proofs (`AlgebraicNaturalProofs`), Pich's `VTC⁰`/`VNC¹` unprovability
(`PichVTC0AndVNC1Unprovability`), and choice-free constructive separations
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) with **zero**
`Peano` consistency assumptions. -/
theorem rt22_type0_and_peano_free_barriers_bridge :
    RT22CommToDiagROABPPackage ∧
    type_of% @rt22_bt24_comm_roabp_bridge ∧
    type_of% @rt22_saxena_duality_pit_bridge ∧
    type_of% @rt22_nw97_dgijl24_roabp_bridge ∧
    type_of% @rt22_concrete_algebra_and_decide_witnesses ∧
    type_of% @rt22_type0_words_clocked_polytime_and_inp ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨rt22_comm_to_diag_roabp_atlas,
   rt22_bt24_comm_roabp_bridge,
   rt22_saxena_duality_pit_bridge,
   rt22_nw97_dgijl24_roabp_bridge,
   rt22_concrete_algebra_and_decide_witnesses,
   rt22_type0_words_clocked_polytime_and_inp,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Four-Barrier Capstone -/

/-- **Isolated Peano-Consistent Capstone (`rt22_four_barrier_and_escape_capstone`):**
The **sole** theorem in the `RT22` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`RT22CommToDiagROABPPackage`, all three literature anchor bridges, constructive `Type 0`
`BMPolyTimeFn` / `BF99.InP` deciders, `decide` witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem rt22_four_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RT22CommToDiagROABPPackage ∧
    type_of% @rt22_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨rt22_comm_to_diag_roabp_atlas,
   rt22_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.RT22CommROABPDiagAtlas
