/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.CommSetMultilinABPDerivCore
import PNP.DetMinorCommROABPExplicit
import PNP.ROABPAndEvalDimensionCore
import PNP.Nisan91ExactRankCharCore
import PNP.AlgebraicNaturalProofsCore
import PNP.DGIJL24GADLinearIndepAndSplitCore
import PNP.NisanWigdersonDetPermDepth3LB
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HL25DecisionTreeAndSmallBiasBarrier

/-!
# Commutative ROABPs & Set-Multilinear ABPs from Partial Derivatives Atlas (`BT24`)

This integration atlas unifies the complete formalization of Vishwas Bhargava and Anamay Tengse
(*Explicit Commutative ROABPs from Partial Derivatives*, `arXiv:2407.10143`, *FSTTCS '24*,
LIPIcs Vol. 323, `doi:10.4230/lipics.fsttcs.2024.10`, `doi:10.48550/arXiv.2407.10143`) across
three core modules and anchors every pillar directly into the existing algebraic, non-commutative
`ABP`, Boolean/algebraic natural proofs, bounded arithmetic, and grand-barrier infrastructure of
`PNP`. It imports **zero** Mathlib modules directly (`PNP.*` only), keeps all core, anchor,
constructive `Type 0` polynomial-time, and barrier pillars Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to a single capstone theorem.

## Four-Section Architecture

1. **Section 1 — Complete `BT24` Core Package (`BT24CommROABPPackage`, `bt24_comm_roabp_atlas`):**
   - Commutative/diagonal/any-order `ROABP` hierarchy (`CommROABPFiniteDiffOperatorCore` §1):
     layer shuffling preserving `toMvPoly`, Nisan rank bound `commRO_evalMatrix_rank_le`, and the
     exponential `2^m` lower bound for `pairEqPoly m F` in any variable order.
   - Direct operator synthesis and apolarity (`CommROABPFiniteDiffOperatorCore` §§2–3):
     `pdSpaceAll_eq_span_iterPDeriv`, `diffAct` bridges, `apolarIdeal_eq_idealOfDiffSpace`, and
     the direct finite-difference Taylor-shift construction `commROOperator` proving generalized
     Theorem 1.6 for every polynomial (homogeneous or non-homogeneous) without homogeneity squaring
     when `((f.degreeOf i)! : F) ≠ 0`, plus the `(pdDimAll)^2` fallback in characteristic zero.
   - Characteristic sharpness (`CommROABPFiniteDiffOperatorCore` §4):
     `charSharpnessPoly` and the `GF(2)` witness `X₀^2 + X₁^2` showing
     `pdDimAll = 1 < 2 = rank(evalMatrix) ≤ commRO`.
   - Commutative `SetMultilinABP` (`CommSetMultilinABPDerivCore`, Theorem 1.8):
     over **every** `[Field F]` (including characteristic `2`), `commSMABP_width_le_pdDimAll`,
     arbitrary partition reordering, `SetMultilinABP.toNCABP` Nisan rank bound, and Ryser's
     width-`2^n` diagonal `SetMultilinABP` for the permanent `permRyserDiagSMABP`.
   - Explicit `C(2n, n)` determinant constructions & signed Laplace sign repair
     (`DetMinorCommROABPExplicit`):
     pairwise-commuting `detLaplaceMat` over `[CommRing R]`, `detCommROABP`, `detCommROABPRaw`,
     `detCommRowSMABP`, `detCommColSMABP` all computing `+detPoly R n`, exact equality
     `pdDimAll F (detPoly F n) = C(2n, n)`, plus the `-Det_2` glitch witness from `BT24` §4.2 and
     kernel-decidable `+Det_2`, `+Det_3` evaluation checks.
2. **Section 2 — Literature Anchor Bridges:**
   - Dedicated anchor bridges to `ROABPAndEvalDimensionCore`, `Nisan91ExactRankCharCore`,
     `AlgebraicNaturalProofsCore`, `DGIJL24GADLinearIndepAndSplitCore`, and
     `NisanWigdersonDetPermDepth3LB`.
3. **Section 3 — `Type 0` Clocked `BMPolyTimeFn` Deciders, `decide` Witnesses & Peano-Free Barriers:**
   - Pure `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders for
     `2×2` `Det ≠ 0`, `Det = 1`, `Perm ≠ 0`, and `GF(2)` `X₀^2 + X₁^2`, paired with exhaustive
     kernel `decide` agreement against `detCommROABPRaw`, `permRyserDiagSMABP`, and `ZMod 2`,
     followed by Peano-free relativization, algebrization, Boolean/algebraic natural proofs, and
     Pich's `VTC⁰`/`VNC¹` unprovability barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bt24_grand_barrier_and_escape_capstone`):**
   - Sole theorem in the `BT24` formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.PartialDerivCommROABPAtlas

open PNP.CommROABPFiniteDiffOperatorCore
open PNP.CommSetMultilinABPDerivCore
open PNP.DetMinorCommROABPExplicit

/-! ## Section 1: Complete `BT24` Core Formalization Package -/

section CorePackage

/-- Unified theorem package assembling every core result across
`CommROABPFiniteDiffOperatorCore`, `CommSetMultilinABPDerivCore`, and `DetMinorCommROABPExplicit`. -/
structure BT24CommROABPPackage : Prop where
  -- Commutative ROABP hierarchy & Nisan evaluation-dimension rank bound:
  isDiagonalROABP_isCommutative :
    type_of% @IsDiagonalROABP.isCommutative
  reorderROABP_isCommutative :
    type_of% @reorderROABP_isCommutative
  reorderROABP_isDiagonal :
    type_of% @reorderROABP_isDiagonal
  reorderROABP_toMvPoly_eq :
    type_of% @reorderROABP_toMvPoly_eq
  hasDiagROABPWidth_asCommROABPWidth :
    type_of% @HasDiagROABPWidth.asCommROABPWidth
  hasCommROABPWidth_toAnyOrder :
    type_of% @HasCommROABPWidth.toAnyOrder
  commRO_evalMatrix_rank_le :
    type_of% @commRO_evalMatrix_rank_le
  pairEqPoly_commRO_width_ge :
    type_of% @pairEqPoly_commRO_width_ge
  -- Partial-derivative span, differential action, apolarity & direct Taylor-shift ROABP:
  pdSpaceAll_eq_span_iterPDeriv :
    type_of% @pdSpaceAll_eq_span_iterPDeriv
  monomialDiffAct_expToFinsupp_eq_iterPDeriv :
    type_of% @monomialDiffAct_expToFinsupp_eq_iterPDeriv
  diffAct_eval_zero_symm :
    type_of% @diffAct_eval_zero_symm
  pdSpaceAll_isClosedDiffSpace :
    type_of% @pdSpaceAll_isClosedDiffSpace
  diffAct_mem_of_isClosedDiffSpace :
    type_of% @diffAct_mem_of_isClosedDiffSpace
  apolarIdeal_eq_idealOfDiffSpace :
    type_of% @apolarIdeal_eq_idealOfDiffSpace
  eval_zero_diffAct_taylorTemplate :
    type_of% @eval_zero_diffAct_taylorTemplate
  commROOperator_isCommutative :
    type_of% @commROOperator_isCommutative
  commROOperator_toMvPoly :
    type_of% @commROOperator_toMvPoly
  commRO_width_le_pdDimAll_general :
    type_of% @commRO_width_le_pdDimAll_general
  commRO_width_le_pdDimAll_charZero :
    type_of% @commRO_width_le_pdDimAll_charZero
  commRO_width_le_pdDimAll_of_isHomogeneous :
    type_of% @commRO_width_le_pdDimAll_of_isHomogeneous
  pdDimAll_scaleVarsAlg_le :
    type_of% @pdDimAll_scaleVarsAlg_le
  homogComponent_pdDimAll_le :
    type_of% @homogComponent_pdDimAll_le
  commRO_width_le_sq_pdDimAll_via_homog :
    type_of% @commRO_width_le_sq_pdDimAll_via_homog
  -- Positive-characteristic sharpness (`[BT24-E2]`):
  pderiv_charSharpnessPoly_eq_zero :
    type_of% @pderiv_charSharpnessPoly_eq_zero
  charSharpnessPoly_pdDimAll_eq_one :
    type_of% @charSharpnessPoly_pdDimAll_eq_one
  charSharpnessPoly_evalMatrix_rank_eq_two :
    type_of% @charSharpnessPoly_evalMatrix_rank_eq_two
  charSharpnessPoly_pdDimAll_lt_commRO :
    type_of% @charSharpnessPoly_pdDimAll_lt_commRO
  gf2_sq_sum_pdDimAll_lt_commRO :
    type_of% @gf2_sq_sum_pdDimAll_lt_commRO
  -- Commutative set-multilinear ABPs (`Theorem 1.8`), Nisan-91 bridge & Ryser `Perm`:
  isSetMultilinear_zero :
    type_of% @isSetMultilinear_zero
  isSetMultilinear_add :
    type_of% @isSetMultilinear_add
  isSetMultilinear_smul :
    type_of% @isSetMultilinear_smul
  isSetMultilinear_isHomogeneous :
    type_of% @isSetMultilinear_isHomogeneous
  setMultilinABP_evalHom_toMvPoly :
    type_of% @SetMultilinABP.evalHom_toMvPoly
  setMultilinABP_eval_toMvPoly :
    type_of% @SetMultilinABP.eval_toMvPoly
  setMultilinABP_toMvPoly_isSetMultilinear :
    type_of% @SetMultilinABP.toMvPoly_isSetMultilinear
  isDiagonalSMABP_isCommutative :
    type_of% @IsDiagonalSMABP.isCommutative
  reorderSMABP_evalHom_eq :
    type_of% @reorderSMABP_evalHom_eq
  reorderSMABP_toMvPoly_eq :
    type_of% @reorderSMABP_toMvPoly_eq
  hasDiagSMABPWidth_asCommSMABPWidth :
    type_of% @HasDiagSMABPWidth.asCommSMABPWidth
  hasCommSMABPWidth_toAnyOrder :
    type_of% @HasCommSMABPWidth.toAnyOrder
  commSMABPOperator_isCommutative :
    type_of% @commSMABPOperator_isCommutative
  commSMABPOperator_toMvPoly :
    type_of% @commSMABPOperator_toMvPoly
  commSMABP_width_le_pdDimAll :
    type_of% @commSMABP_width_le_pdDimAll
  commSMABP_width_le_pdDimAll_anyOrder :
    type_of% @commSMABP_width_le_pdDimAll_anyOrder
  setMultilinABP_toNCABP_evalPoly :
    type_of% @SetMultilinABP.toNCABP_evalPoly
  setMultilinABP_nisan_rank_le :
    type_of% @setMultilinABP_nisan_rank_le
  permRyserDiagSMABP_isDiagonal :
    type_of% @permRyserDiagSMABP_isDiagonal
  permRyserDiagSMABP_isCommutative :
    type_of% @permRyserDiagSMABP_isCommutative
  permRyserDiagSMABP_toMvPoly :
    type_of% @permRyserDiagSMABP_toMvPoly
  permPoly_hasDiagSMABPWidth :
    type_of% @permPoly_hasDiagSMABPWidth
  -- Explicit `C(2n, n)` `Det_n` constructions & `[BT24-E3]` signed Laplace repair:
  minorPair_card_eq :
    type_of% @minorPair_card_eq
  allMinorStates_length :
    type_of% @allMinorStates_length
  detLaplaceMat_apply :
    type_of% @detLaplaceMat_apply
  detLaplaceMat_mul_entry :
    type_of% @detLaplaceMat_mul_entry
  detLaplaceMat_comm :
    type_of% @detLaplaceMat_comm
  detLaplaceMat_same_row_mul_zero :
    type_of% @detLaplaceMat_same_row_mul_zero
  detLaplaceMat_same_col_mul_zero :
    type_of% @detLaplaceMat_same_col_mul_zero
  neg_one_pow_invCount_eq_sign :
    type_of% @neg_one_pow_invCount_eq_sign
  detCommRowSMABPOfEquiv_isCommutative :
    type_of% @detCommRowSMABPOfEquiv_isCommutative
  detCommRowSMABP_isCommutative :
    type_of% @detCommRowSMABP_isCommutative
  detCommColSMABP_isCommutative :
    type_of% @detCommColSMABP_isCommutative
  detCommRowSMABPOfEquiv_toMvPoly :
    type_of% @detCommRowSMABPOfEquiv_toMvPoly
  detCommRowSMABP_toMvPoly :
    type_of% @detCommRowSMABP_toMvPoly
  detCommRowSMABPRaw_toMvPoly :
    type_of% @detCommRowSMABPRaw_toMvPoly
  detCommColSMABP_toMvPoly :
    type_of% @detCommColSMABP_toMvPoly
  detCommROABPOfEquiv_isCommutative :
    type_of% @detCommROABPOfEquiv_isCommutative
  detCommROABP_isCommutative :
    type_of% @detCommROABP_isCommutative
  detCommROABPRaw_isCommutative :
    type_of% @detCommROABPRaw_isCommutative
  detCommROABPOfEquiv_toMvPoly :
    type_of% @detCommROABPOfEquiv_toMvPoly
  detCommROABP_toMvPoly :
    type_of% @detCommROABP_toMvPoly
  detCommROABPRaw_toMvPoly :
    type_of% @detCommROABPRaw_toMvPoly
  sum_range_choose_sq :
    type_of% @sum_range_choose_sq
  detPoly_pdDimAll_eq :
    type_of% @detPoly_pdDimAll_eq
  detPoly_hasCommROABPWidth :
    type_of% @detPoly_hasCommROABPWidth
  detPoly_hasAnyOrderROABPWidth :
    type_of% @detPoly_hasAnyOrderROABPWidth
  detPoly_hasCommRowSMABPWidth :
    type_of% @detPoly_hasCommRowSMABPWidth
  detPoly_hasCommColSMABPWidth :
    type_of% @detPoly_hasCommColSMABPWidth
  detPoly_commRO_width_eq_pdDimAll :
    type_of% @detPoly_commRO_width_eq_pdDimAll
  detPoly_birdDetDAG_and_commROABP_bridge :
    type_of% @detPoly_birdDetDAG_and_commROABP_bridge
  bt24A_pairwise_comm :
    type_of% @bt24A_pairwise_comm
  bt24_arxiv_negative_det2_glitch :
    type_of% @bt24_arxiv_negative_det2_glitch
  detCommROABPRaw_eval_flattenMat :
    type_of% @detCommROABPRaw_eval_flattenMat
  detCommROABPRaw_concrete_decide_witnesses :
    type_of% @detCommROABPRaw_concrete_decide_witnesses

/-- Complete `BT24` formalization package inhabited unconditionally without Peano consistency
or black-box axioms. -/
theorem bt24_comm_roabp_atlas : BT24CommROABPPackage where
  isDiagonalROABP_isCommutative := @IsDiagonalROABP.isCommutative
  reorderROABP_isCommutative := @reorderROABP_isCommutative
  reorderROABP_isDiagonal := @reorderROABP_isDiagonal
  reorderROABP_toMvPoly_eq := @reorderROABP_toMvPoly_eq
  hasDiagROABPWidth_asCommROABPWidth := @HasDiagROABPWidth.asCommROABPWidth
  hasCommROABPWidth_toAnyOrder := @HasCommROABPWidth.toAnyOrder
  commRO_evalMatrix_rank_le := @commRO_evalMatrix_rank_le
  pairEqPoly_commRO_width_ge := @pairEqPoly_commRO_width_ge
  pdSpaceAll_eq_span_iterPDeriv := @pdSpaceAll_eq_span_iterPDeriv
  monomialDiffAct_expToFinsupp_eq_iterPDeriv := @monomialDiffAct_expToFinsupp_eq_iterPDeriv
  diffAct_eval_zero_symm := @diffAct_eval_zero_symm
  pdSpaceAll_isClosedDiffSpace := @pdSpaceAll_isClosedDiffSpace
  diffAct_mem_of_isClosedDiffSpace := @diffAct_mem_of_isClosedDiffSpace
  apolarIdeal_eq_idealOfDiffSpace := @apolarIdeal_eq_idealOfDiffSpace
  eval_zero_diffAct_taylorTemplate := @eval_zero_diffAct_taylorTemplate
  commROOperator_isCommutative := @commROOperator_isCommutative
  commROOperator_toMvPoly := @commROOperator_toMvPoly
  commRO_width_le_pdDimAll_general := @commRO_width_le_pdDimAll_general
  commRO_width_le_pdDimAll_charZero := @commRO_width_le_pdDimAll_charZero
  commRO_width_le_pdDimAll_of_isHomogeneous := @commRO_width_le_pdDimAll_of_isHomogeneous
  pdDimAll_scaleVarsAlg_le := @pdDimAll_scaleVarsAlg_le
  homogComponent_pdDimAll_le := @homogComponent_pdDimAll_le
  commRO_width_le_sq_pdDimAll_via_homog := @commRO_width_le_sq_pdDimAll_via_homog
  pderiv_charSharpnessPoly_eq_zero := @pderiv_charSharpnessPoly_eq_zero
  charSharpnessPoly_pdDimAll_eq_one := @charSharpnessPoly_pdDimAll_eq_one
  charSharpnessPoly_evalMatrix_rank_eq_two := @charSharpnessPoly_evalMatrix_rank_eq_two
  charSharpnessPoly_pdDimAll_lt_commRO := @charSharpnessPoly_pdDimAll_lt_commRO
  gf2_sq_sum_pdDimAll_lt_commRO := @gf2_sq_sum_pdDimAll_lt_commRO
  isSetMultilinear_zero := @isSetMultilinear_zero
  isSetMultilinear_add := @isSetMultilinear_add
  isSetMultilinear_smul := @isSetMultilinear_smul
  isSetMultilinear_isHomogeneous := @isSetMultilinear_isHomogeneous
  setMultilinABP_evalHom_toMvPoly := @SetMultilinABP.evalHom_toMvPoly
  setMultilinABP_eval_toMvPoly := @SetMultilinABP.eval_toMvPoly
  setMultilinABP_toMvPoly_isSetMultilinear := @SetMultilinABP.toMvPoly_isSetMultilinear
  isDiagonalSMABP_isCommutative := @IsDiagonalSMABP.isCommutative
  reorderSMABP_evalHom_eq := @reorderSMABP_evalHom_eq
  reorderSMABP_toMvPoly_eq := @reorderSMABP_toMvPoly_eq
  hasDiagSMABPWidth_asCommSMABPWidth := @HasDiagSMABPWidth.asCommSMABPWidth
  hasCommSMABPWidth_toAnyOrder := @HasCommSMABPWidth.toAnyOrder
  commSMABPOperator_isCommutative := @commSMABPOperator_isCommutative
  commSMABPOperator_toMvPoly := @commSMABPOperator_toMvPoly
  commSMABP_width_le_pdDimAll := @commSMABP_width_le_pdDimAll
  commSMABP_width_le_pdDimAll_anyOrder := @commSMABP_width_le_pdDimAll_anyOrder
  setMultilinABP_toNCABP_evalPoly := @SetMultilinABP.toNCABP_evalPoly
  setMultilinABP_nisan_rank_le := @setMultilinABP_nisan_rank_le
  permRyserDiagSMABP_isDiagonal := @permRyserDiagSMABP_isDiagonal
  permRyserDiagSMABP_isCommutative := @permRyserDiagSMABP_isCommutative
  permRyserDiagSMABP_toMvPoly := @permRyserDiagSMABP_toMvPoly
  permPoly_hasDiagSMABPWidth := @permPoly_hasDiagSMABPWidth
  minorPair_card_eq := @minorPair_card_eq
  allMinorStates_length := @allMinorStates_length
  detLaplaceMat_apply := @detLaplaceMat_apply
  detLaplaceMat_mul_entry := @detLaplaceMat_mul_entry
  detLaplaceMat_comm := @detLaplaceMat_comm
  detLaplaceMat_same_row_mul_zero := @detLaplaceMat_same_row_mul_zero
  detLaplaceMat_same_col_mul_zero := @detLaplaceMat_same_col_mul_zero
  neg_one_pow_invCount_eq_sign := @neg_one_pow_invCount_eq_sign
  detCommRowSMABPOfEquiv_isCommutative := @detCommRowSMABPOfEquiv_isCommutative
  detCommRowSMABP_isCommutative := @detCommRowSMABP_isCommutative
  detCommColSMABP_isCommutative := @detCommColSMABP_isCommutative
  detCommRowSMABPOfEquiv_toMvPoly := @detCommRowSMABPOfEquiv_toMvPoly
  detCommRowSMABP_toMvPoly := @detCommRowSMABP_toMvPoly
  detCommRowSMABPRaw_toMvPoly := @detCommRowSMABPRaw_toMvPoly
  detCommColSMABP_toMvPoly := @detCommColSMABP_toMvPoly
  detCommROABPOfEquiv_isCommutative := @detCommROABPOfEquiv_isCommutative
  detCommROABP_isCommutative := @detCommROABP_isCommutative
  detCommROABPRaw_isCommutative := @detCommROABPRaw_isCommutative
  detCommROABPOfEquiv_toMvPoly := @detCommROABPOfEquiv_toMvPoly
  detCommROABP_toMvPoly := @detCommROABP_toMvPoly
  detCommROABPRaw_toMvPoly := @detCommROABPRaw_toMvPoly
  sum_range_choose_sq := @sum_range_choose_sq
  detPoly_pdDimAll_eq := @detPoly_pdDimAll_eq
  detPoly_hasCommROABPWidth := @detPoly_hasCommROABPWidth
  detPoly_hasAnyOrderROABPWidth := @detPoly_hasAnyOrderROABPWidth
  detPoly_hasCommRowSMABPWidth := @detPoly_hasCommRowSMABPWidth
  detPoly_hasCommColSMABPWidth := @detPoly_hasCommColSMABPWidth
  detPoly_commRO_width_eq_pdDimAll := @detPoly_commRO_width_eq_pdDimAll
  detPoly_birdDetDAG_and_commROABP_bridge := @detPoly_birdDetDAG_and_commROABP_bridge
  bt24A_pairwise_comm := @bt24A_pairwise_comm
  bt24_arxiv_negative_det2_glitch := @bt24_arxiv_negative_det2_glitch
  detCommROABPRaw_eval_flattenMat := @detCommROABPRaw_eval_flattenMat
  detCommROABPRaw_concrete_decide_witnesses := @detCommROABPRaw_concrete_decide_witnesses

end CorePackage

/-! ## Section 2: Direct Literature Anchor Bridges -/

section LiteratureAnchors

/-- **Anchor Bridge 1 (`ROABPAndEvalDimensionCore`):**
Connects `BT24`'s commutative/any-order `ROABP` hierarchy (`commRO_evalMatrix_rank_le`,
`pairEqPoly_commRO_width_ge`), explicit determinant `detPoly_hasCommROABPWidth`, and
`detCommROABPRaw_eval_flattenMat` directly to `PNP.ROABPAndEvalDimension` (`ROABP.width_le_size`,
`ROABP.eval_toMvPoly`, `ROABP.evalHom_split`, `nisan_roabp_width_ge_evalMatrix_rank`,
`evalMatrix_pairEqPoly`, `evalMatrix_pairEqPoly_rank_eq`, `roabp_exp_width_lower_bound`). -/
theorem bt24_roabp_eval_dimension_bridge :
    type_of% @PNP.ROABPAndEvalDimension.ROABP.width_le_size ∧
    type_of% @PNP.ROABPAndEvalDimension.ROABP.eval_toMvPoly ∧
    type_of% @PNP.ROABPAndEvalDimension.ROABP.evalHom_split ∧
    type_of% @PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank ∧
    type_of% @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly ∧
    type_of% @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly_rank_eq ∧
    type_of% @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound ∧
    type_of% @commRO_evalMatrix_rank_le ∧
    type_of% @pairEqPoly_commRO_width_ge ∧
    type_of% @detPoly_hasCommROABPWidth ∧
    type_of% @detCommROABPRaw_eval_flattenMat :=
  ⟨@PNP.ROABPAndEvalDimension.ROABP.width_le_size,
   @PNP.ROABPAndEvalDimension.ROABP.eval_toMvPoly,
   @PNP.ROABPAndEvalDimension.ROABP.evalHom_split,
   @PNP.ROABPAndEvalDimension.nisan_roabp_width_ge_evalMatrix_rank,
   @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly,
   @PNP.ROABPAndEvalDimension.evalMatrix_pairEqPoly_rank_eq,
   @PNP.ROABPAndEvalDimension.roabp_exp_width_lower_bound,
   @commRO_evalMatrix_rank_le,
   @pairEqPoly_commRO_width_ge,
   @detPoly_hasCommROABPWidth,
   @detCommROABPRaw_eval_flattenMat⟩

/-- **Anchor Bridge 2 (`Nisan91ExactRankCharCore`):**
Connects `SetMultilinABP.toNCABP_evalPoly`, `setMultilinABP_nisan_rank_le`, and
`commSMABP_width_le_pdDimAll` directly to Nisan's 1991 exact matrix-rank lower bounds in
`PNP.Nisan91ExactRankCharCore` (`nisan91_abp_width_ge_rank`, `nisan91_abp_size_ge_sum_ranks`,
`nisan91_abp_min_width_exists`, `nisan91_abp_min_singleSourceSink_exists`). -/
theorem bt24_nisan91_exact_rank_bridge :
    type_of% @PNP.Nisan91ExactRankCharCore.nisan91_abp_width_ge_rank.{0} ∧
    type_of% @PNP.Nisan91ExactRankCharCore.nisan91_abp_size_ge_sum_ranks.{0} ∧
    type_of% @PNP.Nisan91ExactRankCharCore.nisan91_abp_min_width_exists.{0} ∧
    type_of% @PNP.Nisan91ExactRankCharCore.nisan91_abp_min_singleSourceSink_exists.{0} ∧
    type_of% @SetMultilinABP.toNCABP_evalPoly ∧
    type_of% @setMultilinABP_nisan_rank_le ∧
    type_of% @commSMABP_width_le_pdDimAll :=
  ⟨@PNP.Nisan91ExactRankCharCore.nisan91_abp_width_ge_rank.{0},
   @PNP.Nisan91ExactRankCharCore.nisan91_abp_size_ge_sum_ranks.{0},
   @PNP.Nisan91ExactRankCharCore.nisan91_abp_min_width_exists.{0},
   @PNP.Nisan91ExactRankCharCore.nisan91_abp_min_singleSourceSink_exists.{0},
   @SetMultilinABP.toNCABP_evalPoly,
   @setMultilinABP_nisan_rank_le,
   @commSMABP_width_le_pdDimAll⟩

/-- **Anchor Bridge 3 (`AlgebraicNaturalProofsCore`):**
Connects `BT24`'s division-free determinant and derivative-span constructions directly to
`PNP.AlgebraicNaturalProofsCore.birdDetDAG`, `birdDetDAG_spec`, `birdDetDAG_toMvPoly`,
`iterPDeriv`, and `eval_zero_iterPDeriv`. -/
theorem bt24_algebraic_natural_proofs_bridge :
    Nonempty (type_of% @PNP.AlgebraicNaturalProofsCore.birdDetDAG) ∧
    type_of% @PNP.AlgebraicNaturalProofsCore.birdDetDAG_spec ∧
    type_of% @PNP.AlgebraicNaturalProofsCore.birdDetDAG_toMvPoly ∧
    Nonempty (type_of% @PNP.AlgebraicNaturalProofsCore.iterPDeriv) ∧
    type_of% @PNP.AlgebraicNaturalProofsCore.eval_zero_iterPDeriv ∧
    type_of% @detPoly_birdDetDAG_and_commROABP_bridge ∧
    type_of% @pdSpaceAll_eq_span_iterPDeriv ∧
    type_of% @permPoly_hasDiagSMABPWidth :=
  ⟨⟨@PNP.AlgebraicNaturalProofsCore.birdDetDAG⟩,
   @PNP.AlgebraicNaturalProofsCore.birdDetDAG_spec,
   @PNP.AlgebraicNaturalProofsCore.birdDetDAG_toMvPoly,
   ⟨@PNP.AlgebraicNaturalProofsCore.iterPDeriv⟩,
   @PNP.AlgebraicNaturalProofsCore.eval_zero_iterPDeriv,
   @detPoly_birdDetDAG_and_commROABP_bridge,
   @pdSpaceAll_eq_span_iterPDeriv,
   @permPoly_hasDiagSMABPWidth⟩

/-- **Anchor Bridge 4 (`DGIJL24GADLinearIndepAndSplitCore`):**
Connects `BT24`'s differential-operator symmetry and apolar ideal characterization directly to
`PNP.DGIJL24GADLinearIndepAndSplitCore` (`pderiv1Iter`, `coeff_pderiv1Iter`, `diffAct`,
`coeff_diffAct`, `diffAct_monomial`, `diffAct_linForm_pow`, `apolarIdeal`). -/
theorem bt24_dgijl24_apolarity_diffact_bridge :
    Nonempty (type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.pderiv1Iter) ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.coeff_pderiv1Iter ∧
    Nonempty (type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct) ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.coeff_diffAct ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_monomial ∧
    type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_linForm_pow ∧
    Nonempty (type_of% @PNP.DGIJL24GADLinearIndepAndSplitCore.apolarIdeal) ∧
    type_of% @monomialDiffAct_expToFinsupp_eq_iterPDeriv ∧
    type_of% @diffAct_eval_zero_symm ∧
    type_of% @apolarIdeal_eq_idealOfDiffSpace ∧
    type_of% @eval_zero_diffAct_taylorTemplate :=
  ⟨⟨@PNP.DGIJL24GADLinearIndepAndSplitCore.pderiv1Iter⟩,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.coeff_pderiv1Iter,
   ⟨@PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct⟩,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.coeff_diffAct,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_monomial,
   @PNP.DGIJL24GADLinearIndepAndSplitCore.diffAct_linForm_pow,
   ⟨@PNP.DGIJL24GADLinearIndepAndSplitCore.apolarIdeal⟩,
   @monomialDiffAct_expToFinsupp_eq_iterPDeriv,
   @diffAct_eval_zero_symm,
   @apolarIdeal_eq_idealOfDiffSpace,
   @eval_zero_diffAct_taylorTemplate⟩

/-- **Anchor Bridge 5 (`NisanWigdersonDetPermDepth3LB`):**
Connects `detPoly_pdDimAll_eq`, `detPoly_commRO_width_eq_pdDimAll`, `permPoly_hasDiagSMABPWidth`,
and `gf2_sq_sum_pdDimAll_lt_commRO` directly to `PNP.NisanWigdersonDetPermDepth3LB`
(`detPoly_isHomogeneous`, `detPoly_pdDimEq_eq`, `permPoly_pdDimEq_eq`, `detPoly_pdDim_eq`,
`detPoly_pdDimEq_eq_permPoly`, `nisan_wigderson_det_homog_depth3_exp_lb`,
`nisan_wigderson_perm_homog_depth3_exp_lb`, `plain_pdDim_cannot_separate_det_perm`). -/
theorem bt24_nw_det_perm_depth3_bridge :
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.detPoly_isHomogeneous ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDimEq_eq ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.permPoly_pdDimEq_eq ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDim_eq ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDimEq_eq_permPoly ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm ∧
    type_of% @detPoly_pdDimAll_eq ∧
    type_of% @detPoly_commRO_width_eq_pdDimAll ∧
    type_of% @permPoly_hasDiagSMABPWidth ∧
    type_of% @gf2_sq_sum_pdDimAll_lt_commRO :=
  ⟨@PNP.NisanWigdersonDetPermDepth3LB.detPoly_isHomogeneous,
   @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDimEq_eq,
   @PNP.NisanWigdersonDetPermDepth3LB.permPoly_pdDimEq_eq,
   @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDim_eq,
   @PNP.NisanWigdersonDetPermDepth3LB.detPoly_pdDimEq_eq_permPoly,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm,
   @detPoly_pdDimAll_eq,
   @detPoly_commRO_width_eq_pdDimAll,
   @permPoly_hasDiagSMABPWidth,
   @gf2_sq_sum_pdDimAll_lt_commRO⟩

end LiteratureAnchors

/-! ## Section 3: `Type 0` Clocked `BMPolyTimeFn`, `decide` Witnesses & Peano-Free Barriers -/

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

private def det2NeqZeroLeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  (x11 && x22) != (x12 && x21)

private def det2EqOneLeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  (x11 && x22) && !(x12 && x21)

private def perm2NeqZeroLeafBool (acc : Nat) : Bool :=
  let x11 : Bool := decide ((acc / 8) % 2 = 1)
  let x12 : Bool := decide ((acc / 4) % 2 = 1)
  let x21 : Bool := decide ((acc / 2) % 2 = 1)
  let x22 : Bool := decide (acc % 2 = 1)
  (x11 && x22) || (x12 && x21)

private def gf2SqSumLeafBool (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 2) % 2 = 1)
  let x1 : Bool := decide (acc % 2 = 1)
  x0 != x1

/-- Constructive `Type 0` Boolean decider on `Word` deciding `Det_2(x) ≠ 0` on `4`-bit matrix
inputs `[x11, x12, x21, x22] ∈ {0, 1}^{2×2}` (and exact `Det_2(x) = 1` over `GF(2)`). -/
def det2NeqZeroBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval det2NeqZeroLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding `Det_2(x) = 1` over `ℤ` on `4`-bit
matrix inputs `[x11, x12, x21, x22] ∈ {0, 1}^{2×2}`. -/
def det2EqOneBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval det2EqOneLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding `Perm_2(x) ≠ 0` on `4`-bit matrix
inputs `[x11, x12, x21, x22] ∈ {0, 1}^{2×2}`. -/
def perm2NeqZeroBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval perm2NeqZeroLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating the `[BT24-E2]` characteristic-`2`
sharpness polynomial `X₀^2 + X₁^2` over `GF(2)` on `[x0, x1]`. -/
def gf2SqSumBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval gf2SqSumLeafBool 0 2 0 w

/-- Explicit `2 × 2` integer matrix embedding of four Boolean bits `[x11, x12, x21, x22]`. -/
def boolMat2Int (x11 x12 x21 x22 : Bool) : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (if x11 then 1 else 0) else (if x12 then 1 else 0))
    else (if j = 0 then (if x21 then 1 else 0) else (if x22 then 1 else 0))

/-- Kernel-checked `decide` witnesses for `BT24`:
1. Exhaustive `16`-input agreement of `det2NeqZeroBitWord`, `det2EqOneBitWord`, and
   `perm2NeqZeroBitWord` with the computable `detCommROABPRaw Int 2` (`width = 6`) and
   `permRyserDiagSMABP Int 2` (`width = 4`) constructions;
2. Exhaustive `4`-input agreement of `gf2SqSumBitWord` with `X₀^2 + X₁^2 = 1` over `ZMod 2`;
3. Concrete computable widths `4, 8` of `permRyserDiagSMABP Int {2, 3}` and `6, 20, 70` of
   `detCommROABPRaw Int {2, 3, 4}`, plus `+Det_2 = 7 ≠ 37 = Perm_2` on `!![2, 5; 3, 11]` and
   `+Det_3 = 23` on `!![2, 1, 3; 0, -1, 4; 5, 2, -2]`. -/
theorem bt24_type0_and_decide_witnesses_exact :
    (∀ x11 x12 x21 x22 : Bool,
      det2NeqZeroBitWord [x11, x12, x21, x22] =
        decide ((detCommROABPRaw Int 2).eval (flattenMat (boolMat2Int x11 x12 x21 x22)) ≠ 0)) ∧
    (∀ x11 x12 x21 x22 : Bool,
      det2EqOneBitWord [x11, x12, x21, x22] =
        decide ((detCommROABPRaw Int 2).eval (flattenMat (boolMat2Int x11 x12 x21 x22)) = 1)) ∧
    (∀ x11 x12 x21 x22 : Bool,
      perm2NeqZeroBitWord [x11, x12, x21, x22] =
        decide ((permRyserDiagSMABP Int 2).eval (flattenMat (boolMat2Int x11 x12 x21 x22)) ≠ 0)) ∧
    (∀ x0 x1 : Bool,
      gf2SqSumBitWord [x0, x1] =
        decide ((if x0 then (1 : ZMod 2) else 0) ^ 2 + (if x1 then (1 : ZMod 2) else 0) ^ 2 = 1)) ∧
    ((permRyserDiagSMABP Int 2).width = 4 ∧ (permRyserDiagSMABP Int 3).width = 8) ∧
    (permRyserDiagSMABP Int 2).eval (flattenMat !![(2 : Int), 5; 3, 11]) = 37 ∧
    type_of% @detCommROABPRaw_concrete_decide_witnesses := by
  refine ⟨fun x11 x12 x21 x22 => ?_, fun x11 x12 x21 x22 => ?_,
    fun x11 x12 x21 x22 => ?_, fun x0 x1 => ?_, ⟨by decide, by decide⟩,
    by decide, @detCommROABPRaw_concrete_decide_witnesses⟩
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x11 <;> cases x12 <;> cases x21 <;> cases x22 <;> decide
  · cases x0 <;> cases x1 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`det2NeqZeroBitWord`, `det2EqOneBitWord`, `perm2NeqZeroBitWord`, and `gf2SqSumBitWord`
(via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`). -/
theorem bt24_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [det2NeqZeroBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [det2NeqZeroBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [det2NeqZeroBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [det2EqOneBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [det2EqOneBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [det2EqOneBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [perm2NeqZeroBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [perm2NeqZeroBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [perm2NeqZeroBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gf2SqSumBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gf2SqSumBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gf2SqSumBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [det2NeqZeroBitWord w]) :=
    core_bitTreeEval det2NeqZeroLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [det2EqOneBitWord w]) :=
    core_bitTreeEval det2EqOneLeafBool 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [perm2NeqZeroBitWord w]) :=
    core_bitTreeEval perm2NeqZeroLeafBool 0 4 0
  have h4 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gf2SqSumBitWord w]) :=
    core_bitTreeEval gf2SqSumLeafBool 0 2 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
    ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩,
    ⟨h4, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h4, h4.toPolyTimeFn⟩⟩

/-- **Unconditional `BT24` + Literature Anchors + `Type 0` + Peano-Free Barriers:**
Combines `BT24CommROABPPackage`, all five literature anchor bridges, constructive `Type 0` clocked
deciders and `decide` witnesses, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
relativization/algebrization (`AlgebrizationBarrier`), Boolean natural proofs
(`NaturalProofsBarrier`), algebraic natural proofs (`AlgebraicNaturalProofs`), Pich's `VTC⁰`/`VNC¹`
unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive separations
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bt24_type0_and_peano_free_barriers_bridge :
    BT24CommROABPPackage ∧
    type_of% @bt24_roabp_eval_dimension_bridge ∧
    type_of% @bt24_nisan91_exact_rank_bridge ∧
    type_of% @bt24_algebraic_natural_proofs_bridge ∧
    type_of% @bt24_dgijl24_apolarity_diffact_bridge ∧
    type_of% @bt24_nw_det_perm_depth3_bridge ∧
    type_of% @bt24_type0_and_decide_witnesses_exact ∧
    type_of% @bt24_type0_words_clocked_polytime ∧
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
  ⟨bt24_comm_roabp_atlas,
   bt24_roabp_eval_dimension_bridge,
   bt24_nisan91_exact_rank_bridge,
   bt24_algebraic_natural_proofs_bridge,
   bt24_dgijl24_apolarity_diffact_bridge,
   bt24_nw_det_perm_depth3_bridge,
   bt24_type0_and_decide_witnesses_exact,
   bt24_type0_words_clocked_polytime,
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

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bt24_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the `BT24` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BT24CommROABPPackage`, five literature anchor bridges, `Type 0` clocked `BMPolyTimeFn` deciders,
concrete `decide` witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bt24_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BT24CommROABPPackage ∧
    type_of% @bt24_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bt24_comm_roabp_atlas,
   bt24_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.PartialDerivCommROABPAtlas
