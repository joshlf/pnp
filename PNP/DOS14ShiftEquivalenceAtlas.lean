/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DOS14TaylorShiftKernelCore
import PNP.DOS14ShiftEquivReductionCore
import PNP.DOS14ROABPShiftEquivTheorem
import PNP.IdealProofSystemCore
import PNP.SchwartzZippelAndPITCore
import PNP.ROABPAndEvalDimensionCore
import PNP.AFSSV16InterleavingAndReadKPIT
import PNP.AlgebraicNisanWigdersonHSG
import PNP.HeytingFPBinaryBridge
import PNP.BF99TwoQBoundedQueryOracleCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HL25DecisionTreeAndSmallBiasBarrier

/-!
# Testing Equivalence of Polynomials under Shifts Synthesis Atlas (`DOS14`)

This integration atlas unifies the formalization of Zeev Dvir, Rafael Oliveira, and Amir Shpilka
(*Testing Equivalence of Polynomials under Shifts*, `https://eccc.weizmann.ac.il/report/2014/003/`,
`https://arxiv.org/abs/1401.3714`, *ICALP '14*, `doi:10.1007/978-3-662-43948-7_35`, `§4.2`
non-monotone and `[DOS14-0BB]` excluding `Cor 1.9`) across all three modules (`DOS14TaylorShiftKernelCore`,
`DOS14ShiftEquivReductionCore`, `DOS14ROABPShiftEquivTheorem`), anchors it into `PNP`'s algebraic
`PIT`/`HSG`/`ROABP` infrastructure, and bridges to constructive `Type 0` clocked complexity and
formal complexity barriers. It imports **zero** Mathlib modules directly (`PNP.*` only) and
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
capstone theorem.

## Four-Section Architecture

1. **Section 1 — Complete `DOS14` Core Package (`DOS14ShiftEquivPackage`, `dos14_shift_equiv_atlas`):**
   - Algebraic Taylor expansion, directional derivatives (`dirDeriv`, `dirDerivHomog`), Domino Effect
     (`Observation 3.4`), `Observation 3.2`/`3.6`, shift stabilizer kernel `shiftKernel f`
     (`Observation 4.2`, `Lemma 4.4`, `Lemma 4.5`), and small-characteristic `ZMod 2`/`ZMod 3`
     refutation witnesses (`[DOS14-CHAR]`).
   - Repaired `Algorithm 1` (`[DOS14-E1]`, `[DOS14-E2]`), inline dual-number AD
     (`dirDerivAlgCircuit`), `shiftAlgCircuit`, Strassen homogenization (`Theorem 3.7` /
     `Corollary 3.8`), deterministic white-box PIT reduction (`Theorem 1.5`), explicit-HSG
     black-box reduction (`dos14_explicitHSG_set_iff`), and randomized two-sided error (`Theorem 1.6`,
     `O(d log(d / ε))` repetitions).
   - `ROABP`-internal shift (`roabpShift`, width `w`), dual-number derivative (`roabpDirDeriv`,
     width `2 * w`), state-graded homogeneous extraction (`roabpHomogComp`, width `w * (D + 1)`),
     same-order `ROABP` equivalence testing (`Corollary 1.8`, `[DOS14-SAME-ORDER]`), `pairEqPoly`
     exponential distinct-order separation (`2` vs. `≥ 2 ^ m`), and `2`-pass `AFSSV16` extension.
2. **Section 2 — Literature Anchor Bridges:**
   - Dedicated anchor bridges to `IdealProofSystem`, `SchwartzZippelPIT`, `AlgebraicNisanWigdersonHSG`,
     `ROABPAndEvalDimension`, and `AFSSV16InterleavingAndReadKPIT`.
3. **Section 3 — `Type 0` Clocked Deciders, Kernel `decide` Witnesses, & Peano-Free Barriers:**
   - Constructive `Type 0` clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` witnesses for
     bounded shift-equivalence checking over `ZMod 5` and `pairEqInterleavedROABP`, kernel `decide`
     verification of repaired Algorithm 1 over `ZMod 7`, and Peano-free barrier synthesis
     (`HeytingFPBinaryBridge`, `BF99`, `AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `AlgebraicNaturalProofs`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`).
4. **Section 4 — Isolated Peano-Consistent Four-Barrier Capstone (`dos14_four_barrier_and_escape_capstone`):**
   - Combines `DOS14ShiftEquivPackage`, all anchor bridges, `Type 0` witnesses, and Peano-free barriers
     with `HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under `[Entailment.Consistent Peano]`.
-/

set_option autoImplicit false

namespace PNP.DOS14ShiftEquivalenceAtlas

open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNisanWigdersonHSG
open PNP.ROABPAndEvalDimension
open PNP.AFSSV16ReadKOABPCore
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.DOS14TaylorShiftKernelCore
open PNP.DOS14ShiftEquivReductionCore
open PNP.DOS14ROABPShiftEquivTheorem

/-! ## Section 1: Complete `DOS14` Formalization Package -/

section CorePackage

/-- Bundled constructive formalization package for `DOS14` (`§3`, `§4`, `§4.1`, `§4.2`
non-monotone), covering Taylor shift kernels, repaired `Algorithm 1`, dual-number AD,
deterministic/randomized black-box & white-box PIT reductions, same-order `ROABP` shift
equivalence, `pairEqPoly` separation, and `2`-pass `AFSSV16` distinct-order lift. -/
structure DOS14ShiftEquivPackage : Prop where
  -- Taylor kernel, shift cosets, Domino Effect, & characteristic-guard counterexamples:
  shiftHom_comp_add :
    type_of% @shiftHom_comp_add
  totalDegree_shiftHom_le :
    type_of% @totalDegree_shiftHom_le
  shiftKernel_eq_shiftCoset_self :
    type_of% @shiftKernel_eq_shiftCoset_self
  zero_mem_shiftKernel :
    type_of% @zero_mem_shiftKernel
  mem_shiftCoset_iff_neg :
    type_of% @mem_shiftCoset_iff_neg
  natCast_ne_zero_of_charGuard :
    type_of% @natCast_ne_zero_of_charGuard
  natCast_inj_of_charGuard :
    type_of% @natCast_inj_of_charGuard
  factorial_ne_zero_of_charGuard :
    type_of% @factorial_ne_zero_of_charGuard
  dirDeriv_eq_dirDerivRec :
    type_of% @dirDeriv_eq_dirDerivRec
  dirDeriv_domino :
    type_of% @dirDeriv_domino
  dirDeriv_isHomogeneous :
    type_of% @dirDeriv_isHomogeneous
  dirDeriv_shiftHom :
    type_of% @dirDeriv_shiftHom
  taylorPoly_derivative :
    type_of% @taylorPoly_derivative
  taylorPoly_iterate_derivative :
    type_of% @taylorPoly_iterate_derivative
  shiftHom_eq_sum_dirDeriv :
    type_of% @shiftHom_eq_sum_dirDeriv
  taylor_expansion_homogeneousComponent :
    type_of% @taylor_expansion_homogeneousComponent
  observation_3_2 :
    type_of% @observation_3_2
  observation_3_6 :
    type_of% @observation_3_6
  mem_shiftKernel_iff_dirDeriv1_eq_zero :
    type_of% @mem_shiftKernel_iff_dirDeriv1_eq_zero
  mem_shiftKernel_dirDeriv_eq_zero :
    type_of% @mem_shiftKernel_dirDeriv_eq_zero
  shiftKernel_eq_of_mem_shiftCoset :
    type_of% @shiftKernel_eq_of_mem_shiftCoset
  mem_shiftCoset_iff_dirDeriv1_eq :
    type_of% @mem_shiftCoset_iff_dirDeriv1_eq
  char2_lemma45_counterexample :
    type_of% @char2_lemma45_counterexample
  char3_lemma45_counterexample :
    type_of% @char3_lemma45_counterexample
  -- Linear solver, interpolation, dual-number AD, Strassen homogenization, & Algorithm 1:
  solveLinearSystem_spec :
    type_of% @solveLinearSystem_spec
  bbHomogEval_spec :
    type_of% @bbHomogEval_spec
  bbDirDerivHomogEval_spec :
    type_of% @bbDirDerivHomogEval_spec
  bbHittingSetSolve_spec :
    type_of% @bbHittingSetSolve_spec
  wbFindNonzeroPoint_spec :
    type_of% @wbFindNonzeroPoint_spec
  wbSchurSolve_spec :
    type_of% @wbSchurSolve_spec
  frac_pow_le_half :
    type_of% @frac_pow_le_half
  dirDerivAlgCircuit_spec :
    type_of% @dirDerivAlgCircuit_spec
  shiftAlgCircuit_spec :
    type_of% @shiftAlgCircuit_spec
  strassenHomogCircuit_spec :
    type_of% @strassenHomogCircuit_spec
  higherDirDerivAlgCircuit_spec :
    type_of% @higherDirDerivAlgCircuit_spec
  dirDeriv1HomogAlgCircuit_spec :
    type_of% @dirDeriv1HomogAlgCircuit_spec
  interpHomogCircuit_spec :
    type_of% @interpHomogCircuit_spec
  interpDirDerivHomogCircuit_spec :
    type_of% @interpDirDerivHomogCircuit_spec
  alg1_step_sound :
    type_of% @alg1_step_sound
  alg1_step_complete :
    type_of% @alg1_step_complete
  dos14_blackbox_set_iff :
    type_of% @dos14_blackbox_set_iff
  dos14_explicitHSG_set_iff :
    type_of% @dos14_explicitHSG_set_iff
  dos14_whitebox_set_iff :
    type_of% @dos14_whitebox_set_iff
  dos14_theorem_1_5_bidirectional :
    type_of% @dos14_theorem_1_5_bidirectional
  dos14_randomized_set_goodTape :
    type_of% @dos14_randomized_set_goodTape
  dos14_randomized_set_two_sided_error :
    type_of% @dos14_randomized_set_two_sided_error
  -- ROABP shift/derivative/homogenization operators, Cor 1.8, & distinct-order extension:
  roabp_totalDegree_toMvPoly_le :
    type_of% @roabp_totalDegree_toMvPoly_le
  roabpCastOrder_spec :
    type_of% @roabpCastOrder_spec
  roabpCastWidth_spec :
    type_of% @roabpCastWidth_spec
  roabpPadWidth_spec :
    type_of% @roabpPadWidth_spec
  roabpShift_spec :
    type_of% @roabpShift_spec
  roabpDirDeriv_spec :
    type_of% @roabpDirDeriv_spec
  roabpHomogComp_spec :
    type_of% @roabpHomogComp_spec
  dos14_roabp_same_order_set :
    type_of% @dos14_roabp_same_order_set
  dos14_roabp_same_order_hsg_card_le :
    type_of% @dos14_roabp_same_order_hsg_card_le
  pairEqInterleavedROABP_spec :
    type_of% @pairEqInterleavedROABP_spec
  pairEq_distinct_order_separation :
    type_of% @pairEq_distinct_order_separation
  twoPassLinearROABP_spec :
    type_of% @twoPassLinearROABP_spec
  dos14_roabp_distinct_order_set :
    type_of% @dos14_roabp_distinct_order_set

/-- Complete `DOS14` formalization package inhabited unconditionally without Peano consistency
or external axioms. -/
theorem dos14_shift_equiv_atlas : DOS14ShiftEquivPackage where
  shiftHom_comp_add := @shiftHom_comp_add
  totalDegree_shiftHom_le := @totalDegree_shiftHom_le
  shiftKernel_eq_shiftCoset_self := @shiftKernel_eq_shiftCoset_self
  zero_mem_shiftKernel := @zero_mem_shiftKernel
  mem_shiftCoset_iff_neg := @mem_shiftCoset_iff_neg
  natCast_ne_zero_of_charGuard := @natCast_ne_zero_of_charGuard
  natCast_inj_of_charGuard := @natCast_inj_of_charGuard
  factorial_ne_zero_of_charGuard := @factorial_ne_zero_of_charGuard
  dirDeriv_eq_dirDerivRec := @dirDeriv_eq_dirDerivRec
  dirDeriv_domino := @dirDeriv_domino
  dirDeriv_isHomogeneous := @dirDeriv_isHomogeneous
  dirDeriv_shiftHom := @dirDeriv_shiftHom
  taylorPoly_derivative := @taylorPoly_derivative
  taylorPoly_iterate_derivative := @taylorPoly_iterate_derivative
  shiftHom_eq_sum_dirDeriv := @shiftHom_eq_sum_dirDeriv
  taylor_expansion_homogeneousComponent := @taylor_expansion_homogeneousComponent
  observation_3_2 := @observation_3_2
  observation_3_6 := @observation_3_6
  mem_shiftKernel_iff_dirDeriv1_eq_zero := @mem_shiftKernel_iff_dirDeriv1_eq_zero
  mem_shiftKernel_dirDeriv_eq_zero := @mem_shiftKernel_dirDeriv_eq_zero
  shiftKernel_eq_of_mem_shiftCoset := @shiftKernel_eq_of_mem_shiftCoset
  mem_shiftCoset_iff_dirDeriv1_eq := @mem_shiftCoset_iff_dirDeriv1_eq
  char2_lemma45_counterexample := @char2_lemma45_counterexample
  char3_lemma45_counterexample := @char3_lemma45_counterexample
  solveLinearSystem_spec := @solveLinearSystem_spec
  bbHomogEval_spec := @bbHomogEval_spec
  bbDirDerivHomogEval_spec := @bbDirDerivHomogEval_spec
  bbHittingSetSolve_spec := @bbHittingSetSolve_spec
  wbFindNonzeroPoint_spec := @wbFindNonzeroPoint_spec
  wbSchurSolve_spec := @wbSchurSolve_spec
  frac_pow_le_half := @frac_pow_le_half
  dirDerivAlgCircuit_spec := @dirDerivAlgCircuit_spec
  shiftAlgCircuit_spec := @shiftAlgCircuit_spec
  strassenHomogCircuit_spec := @strassenHomogCircuit_spec
  higherDirDerivAlgCircuit_spec := @higherDirDerivAlgCircuit_spec
  dirDeriv1HomogAlgCircuit_spec := @dirDeriv1HomogAlgCircuit_spec
  interpHomogCircuit_spec := @interpHomogCircuit_spec
  interpDirDerivHomogCircuit_spec := @interpDirDerivHomogCircuit_spec
  alg1_step_sound := @alg1_step_sound
  alg1_step_complete := @alg1_step_complete
  dos14_blackbox_set_iff := @dos14_blackbox_set_iff
  dos14_explicitHSG_set_iff := @dos14_explicitHSG_set_iff
  dos14_whitebox_set_iff := @dos14_whitebox_set_iff
  dos14_theorem_1_5_bidirectional := @dos14_theorem_1_5_bidirectional
  dos14_randomized_set_goodTape := @dos14_randomized_set_goodTape
  dos14_randomized_set_two_sided_error := @dos14_randomized_set_two_sided_error
  roabp_totalDegree_toMvPoly_le := @roabp_totalDegree_toMvPoly_le
  roabpCastOrder_spec := @roabpCastOrder_spec
  roabpCastWidth_spec := @roabpCastWidth_spec
  roabpPadWidth_spec := @roabpPadWidth_spec
  roabpShift_spec := @roabpShift_spec
  roabpDirDeriv_spec := @roabpDirDeriv_spec
  roabpHomogComp_spec := @roabpHomogComp_spec
  dos14_roabp_same_order_set := @dos14_roabp_same_order_set
  dos14_roabp_same_order_hsg_card_le := @dos14_roabp_same_order_hsg_card_le
  pairEqInterleavedROABP_spec := @pairEqInterleavedROABP_spec
  pairEq_distinct_order_separation := @pairEq_distinct_order_separation
  twoPassLinearROABP_spec := @twoPassLinearROABP_spec
  dos14_roabp_distinct_order_set := @dos14_roabp_distinct_order_set

end CorePackage

/-! ## Section 2: Direct Literature Anchor Bridges -/

section LiteratureAnchors

/-- **Anchor Bridge 1 (`IdealProofSystem`, `SchwartzZippelPIT`, & `AlgebraicNisanWigdersonHSG`):**
Unites `DOS14` algebraic-circuit `Theorem 1.5` (`dos14_explicitHSG_set_iff`, `dos14_whitebox_set_iff`,
`dos14_theorem_1_5_bidirectional`) and `Theorem 1.6` (`dos14_randomized_set_two_sided_error`) with
`ExplicitHSG`, `WhiteBoxPIT`, `schwartz_zippel_deg_bound`, and `AlgebraicNisanWigdersonHSG`
hardness-vs.-HSG (`polyNW_hard_poly_implies_explicitHSG`, `algNW_abstract_factoring_hsg`). -/
theorem dos14_pit_hsg_anchor_bridge :
    type_of% @AlgCircuit.size_subst_le ∧
    type_of% @AlgCircuit.eval₂Hom_toMvPoly ∧
    type_of% @schwartz_zippel_deg_bound ∧
    Nonempty (type_of% @polyNW_hard_poly_implies_explicitHSG) ∧
    type_of% @algNW_abstract_factoring_hsg ∧
    type_of% @dos14_explicitHSG_set_iff ∧
    type_of% @dos14_whitebox_set_iff ∧
    type_of% @dos14_theorem_1_5_bidirectional ∧
    type_of% @dos14_randomized_set_two_sided_error :=
  ⟨@AlgCircuit.size_subst_le,
   @AlgCircuit.eval₂Hom_toMvPoly,
   @schwartz_zippel_deg_bound,
   ⟨@polyNW_hard_poly_implies_explicitHSG⟩,
   @algNW_abstract_factoring_hsg,
   @dos14_explicitHSG_set_iff,
   @dos14_whitebox_set_iff,
   @dos14_theorem_1_5_bidirectional,
   @dos14_randomized_set_two_sided_error⟩

/-- **Anchor Bridge 2 (`ROABPAndEvalDimension` & `AFSSV16InterleavingAndReadKPIT`):**
Unites `DOS14` `ROABP` shift equivalence (`dos14_roabp_same_order_set`), the `pairEqPoly`
exponential distinct-order separation (`pairEq_distinct_order_separation`), and the `2`-pass
distinct-order lift (`dos14_roabp_distinct_order_set`) with `gg20_roabp_hitting_set_spec`,
`roabp_exp_width_lower_bound`, `afssv16_corollary_5_14`, and `afssv16_theorem_5_15`. -/
theorem dos14_roabp_afssv16_anchor_bridge :
    type_of% @gg20_roabp_hitting_set_spec ∧
    type_of% @roabp_exp_width_lower_bound ∧
    type_of% @afssv16_corollary_5_14 ∧
    type_of% @afssv16_theorem_5_15 ∧
    type_of% @dos14_roabp_same_order_set ∧
    type_of% @dos14_roabp_same_order_hsg_card_le ∧
    type_of% @pairEq_distinct_order_separation ∧
    type_of% @dos14_roabp_distinct_order_set :=
  ⟨@gg20_roabp_hitting_set_spec,
   @roabp_exp_width_lower_bound,
   @afssv16_corollary_5_14,
   @afssv16_theorem_5_15,
   @dos14_roabp_same_order_set,
   @dos14_roabp_same_order_hsg_card_le,
   @pairEq_distinct_order_separation,
   @dos14_roabp_distinct_order_set⟩

end LiteratureAnchors

/-! ## Section 3: Constructive `Type 0` Clocked Witnesses, `decide` Checks, & Peano-Free Barriers -/

section Type0AndBarriers

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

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

/-- Computable `5`-element field (`Fin 5`) avoiding classical choice in inverse evaluation. -/
def GF5 : Type := Fin 5

private instance : DecidableEq GF5 := inferInstanceAs (DecidableEq (Fin 5))
private instance : Fintype GF5 := inferInstanceAs (Fintype (Fin 5))
private instance : CommRing GF5 := (inferInstance : CommRing (ZMod 5))
private instance : Inv GF5 := ⟨fun a : Fin 5 => ((![0, 1, 3, 2, 4] : Fin 5 → Fin 5) a : GF5)⟩
private instance : Div GF5 := ⟨fun a b => a * b⁻¹⟩
private instance : Nontrivial GF5 := ⟨⟨(0 : GF5), (1 : GF5), by decide⟩⟩

/-- Computable `Field` instance on `GF5` enabling kernel `decide` verification. -/
instance : Field GF5 where
  inv_zero := by decide
  mul_inv_cancel := by intro a ha; fin_cases a <;> first | exact absurd rfl ha | decide
  nnqsmul q a := ((q.num : GF5) * (q.den : GF5)⁻¹) * a
  qsmul q a := ((q.num : GF5) * (q.den : GF5)⁻¹) * a
  nnratCast q := (q.num : GF5) * (q.den : GF5)⁻¹
  ratCast q := (q.num : GF5) * (q.den : GF5)⁻¹
  nnratCast_def _ := rfl
  ratCast_def _ := rfl
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl

/-- Computable `7`-element field (`Fin 7`) avoiding classical choice in inverse evaluation. -/
def GF7 : Type := Fin 7

private instance : DecidableEq GF7 := inferInstanceAs (DecidableEq (Fin 7))
private instance : Fintype GF7 := inferInstanceAs (Fintype (Fin 7))
private instance : CommRing GF7 := (inferInstance : CommRing (ZMod 7))
private instance : Inv GF7 := ⟨fun a : Fin 7 => ((![0, 1, 4, 5, 2, 3, 6] : Fin 7 → Fin 7) a : GF7)⟩
private instance : Div GF7 := ⟨fun a b => a * b⁻¹⟩
private instance : Nontrivial GF7 := ⟨⟨(0 : GF7), (1 : GF7), by decide⟩⟩

/-- Computable `Field` instance on `GF7` enabling kernel `decide` verification. -/
instance : Field GF7 where
  inv_zero := by decide
  mul_inv_cancel := by intro a ha; fin_cases a <;> first | exact absurd rfl ha | decide
  nnqsmul q a := ((q.num : GF7) * (q.den : GF7)⁻¹) * a
  qsmul q a := ((q.num : GF7) * (q.den : GF7)⁻¹) * a
  nnratCast q := (q.num : GF7) * (q.den : GF7)⁻¹
  ratCast q := (q.num : GF7) * (q.den : GF7)⁻¹
  nnratCast_def _ := rfl
  ratCast_def _ := rfl
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl

private def gf7QuadF (x : Fin 2 → GF7) : GF7 :=
  (x 0 + 2) ^ 2 + 3 * x 1

private def gf7QuadG (x : Fin 2 → GF7) : GF7 :=
  (x 0 + 1 + 2) ^ 2 + 3 * (x 1 + 4)

private def gf7QuadNonShiftG (x : Fin 2 → GF7) : GF7 :=
  x 0 ^ 2 + x 1 ^ 2

private def gf7HitList : List (Fin 2 → GF7) :=
  [![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0], ![2, 1]]

private def zmod5ShiftLeafBool (acc : Nat) : Bool :=
  let u0 : GF5 := if decide ((acc / 8) % 2 = 1) then 1 else 0
  let u1 : GF5 := if decide ((acc / 4) % 2 = 1) then 1 else 0
  let v0 : GF5 := if decide ((acc / 2) % 2 = 1) then 1 else 0
  let v1 : GF5 := if decide (acc % 2 = 1) then 1 else 0
  let evalF := fun x : Fin 2 → GF5 => (x 0 + 1) ^ 2 + 2 * x 1 + u0 + 2 * u1
  let evalG := fun x : Fin 2 → GF5 => (x 0 + v0 + 1) ^ 2 + 2 * (x 1 + v1)
  (dos14BlackBoxSET evalF evalG 2 (natCastNodes GF5 2)
    [![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1]]).isSome

private def pairEqROABPLeafBool (acc : Nat) : Bool :=
  let x0 : Int := if decide ((acc / 8) % 2 = 1) then 1 else 0
  let y0 : Int := if decide ((acc / 4) % 2 = 1) then 1 else 0
  let x1 : Int := if decide ((acc / 2) % 2 = 1) then 1 else 0
  let y1 : Int := if decide (acc % 2 = 1) then 1 else 0
  decide ((pairEqInterleavedROABP 2 Int).eval ![x0, x1, y0, y1] ≠ 0)

/-- Constructive `Type 0` Boolean decider on `Word` running repaired black-box `Algorithm 1`
over computable `GF5` on `4`-bit shift-parameter pairs `[u0, u1, v0, v1]`. -/
def dos14ShiftZMod5BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval zmod5ShiftLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `pairEqInterleavedROABP 2 Int`
nonzero-ness on `4`-bit inputs `[x0, y0, x1, y1]`. -/
def dos14PairEqROABPBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval pairEqROABPLeafBool 0 4 0 w

/-- Kernel-checked `decide` witnesses for `DOS14`:
1. `dos14BlackBoxSET` over computable `GF7` recovers the unique shift `![1, 4]` on
   `(x₀ + 2)^2 + 3 x₁`, rejects non-shift-equivalent `x₀^2 + x₁^2`, and `solveLinearSystem`
   handles singular and nonsingular systems over computable `GF5`;
2. `roabpShift` and `pairEqInterleavedROABP 2 Int` evaluate identically to `(1 + x₀ y₀)(1 + x₁ y₁)`
   and its shifted form on concrete integer inputs;
3. Exhaustive `16`-input agreement of `dos14ShiftZMod5BitWord` and `dos14PairEqROABPBitWord`. -/
theorem dos14_concrete_decide_witnesses :
    dos14BlackBoxSET (fun x : Fin 2 → GF7 => (x 0 + 2) ^ 2 + 3 * x 1)
      (fun x : Fin 2 → GF7 => (x 0 + 1 + 2) ^ 2 + 3 * (x 1 + 4))
      2 (natCastNodes GF7 2) [![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0], ![2, 1]] =
      some ![1, 4] ∧
    dos14BlackBoxSET (fun x : Fin 2 → GF7 => (x 0 + 2) ^ 2 + 3 * x 1)
      (fun x : Fin 2 → GF7 => x 0 ^ 2 + x 1 ^ 2)
      2 (natCastNodes GF7 2) [![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 0], ![2, 1]] =
      none ∧
    solveLinearSystem 2 [(![(1 : GF5), 2], 4), (![1, 3], 1)] = some ![0, 2] ∧
    solveLinearSystem 2 [(![(1 : GF5), 1], 1), (![2, 2], 3)] = none ∧
    (roabpShift (pairEqInterleavedROABP 2 Int) ![1, 2, 3, 4]).eval ![5, 6, 7, 8] =
      (1 + 6 * 10) * (1 + 8 * 12) ∧
    (∀ u0 u1 v0 v1 : Bool,
      dos14ShiftZMod5BitWord [u0, u1, v0, v1] =
        (dos14BlackBoxSET
          (fun x : Fin 2 → GF5 =>
            (x 0 + 1) ^ 2 + 2 * x 1 + (if u0 then 1 else 0) + 2 * (if u1 then 1 else 0))
          (fun x : Fin 2 → GF5 =>
            (x 0 + (if v0 then 1 else 0) + 1) ^ 2 + 2 * (x 1 + (if v1 then 1 else 0)))
          2 (natCastNodes GF5 2)
          [![0, 0], ![1, 0], ![0, 1], ![1, 1], ![2, 1]]).isSome) ∧
    (∀ x0 y0 x1 y1 : Bool,
      dos14PairEqROABPBitWord [x0, y0, x1, y1] =
        decide ((1 + (if x0 then (1 : Int) else 0) * (if y0 then 1 else 0)) *
          (1 + (if x1 then (1 : Int) else 0) * (if y1 then 1 else 0)) ≠ 0)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    fun u0 u1 v0 v1 => ?_, fun x0 y0 x1 y1 => ?_⟩
  · cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;> decide
  · cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`dos14ShiftZMod5BitWord` and `dos14PairEqROABPBitWord`. -/
theorem dos14_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dos14ShiftZMod5BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dos14ShiftZMod5BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dos14ShiftZMod5BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dos14PairEqROABPBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dos14PairEqROABPBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dos14PairEqROABPBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dos14ShiftZMod5BitWord w]) :=
    core_bitTreeEval zmod5ShiftLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dos14PairEqROABPBitWord w]) :=
    core_bitTreeEval pairEqROABPLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `DOS14` + Literature Anchors + `Type 0` + Peano-Free Barriers:**
Combines `DOS14ShiftEquivPackage`, both literature anchor bridges, kernel `decide` witnesses,
clocked `BMPolyTimeFn` deciders, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
`BF99.dp_subset_parallel2`, relativization/algebrization (`AlgebrizationBarrier`), Boolean natural
proofs (`NaturalProofsBarrier`), algebraic natural proofs (`AlgebraicNaturalProofs`), Pich's
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem dos14_type0_and_peano_free_barriers_bridge :
    DOS14ShiftEquivPackage ∧
    type_of% @dos14_pit_hsg_anchor_bridge ∧
    type_of% @dos14_roabp_afssv16_anchor_bridge ∧
    type_of% @dos14_concrete_decide_witnesses ∧
    type_of% @dos14_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.BF99.dp_subset_parallel2 ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨dos14_shift_equiv_atlas,
   dos14_pit_hsg_anchor_bridge,
   dos14_roabp_afssv16_anchor_bridge,
   dos14_concrete_decide_witnesses,
   dos14_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.BF99.dp_subset_parallel2,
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

/-- **Isolated Peano-Consistent Capstone (`dos14_four_barrier_and_escape_capstone`):**
The **sole** theorem in the `DOS14` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`DOS14ShiftEquivPackage`, literature anchor bridges, `Type 0` clocked `BMPolyTimeFn` deciders,
kernel `decide` witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem dos14_four_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    DOS14ShiftEquivPackage ∧
    type_of% @dos14_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨dos14_shift_equiv_atlas,
   dos14_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.DOS14ShiftEquivalenceAtlas
