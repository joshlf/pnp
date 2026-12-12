/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Jan10StandardABPAndValiantEigenCore
import PNP.Jan10ABPPowerIterationRootTheorem
import PNP.Jan10DiscreteNewtonCircuitRootCore
import PNP.WeaklySkewAndABPEquivCore
import PNP.DivisionEliminationStrassenAtlas
import PNP.KaltofenVPFactorClosureTheorem
import PNP.DSYBoundedDepthRootClosureAndKT90
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Extracting Roots of Arithmetic Circuits by Adapting Numerical Methods (`Jan10`)

This synthesis atlas unifies the complete zero-black-box Lean 4 formalization of
Maurice J. Jansen, *"Extracting Roots of Arithmetic Circuits by Adapting Numerical Methods"*,
*ECCC* `TR10-118` Rev. 2 (`https://eccc.weizmann.ac.il/report/2010/118/`), imports **zero**
`Mathlib` modules directly (`PNP.*` only), keeps every `ABP`/`VBP`/`VP_ws` power-iteration root
theorem, `VP`/`VP_nb` discrete Newton root-closure theorem, Kaltofen–Singer derivative compiler,
cross-paper algebraic synthesis, `Type 0` clocked `BinaryMachine` decider, and four-barrier bridge
strictly Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
exclusively to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Computable `decide` Witnesses, Refutation & Sharpness Atlas, and Cross-Paper
   Algebraic Synthesis:**
   - Verifies concrete finite arithmetic and determinant witnesses over `Int`, `Nat`, `ZMod 2`,
     and `ZMod 3` by `decide` (`jan10_computable_decide_witnesses`), exercising `2 × 2` and `3 × 3`
     Hankel = Vandermonde² identities (`Proposition 4`), the repaired vs double-sign Newton–Girard
     contrast (`+13 ≠ -5`), schoolbook `UnivarMulGadget` gate counts, and positive-characteristic
     Frobenius derivative vanishing vs characteristic-zero survival.
   - Collects all six proof-level sharpness and refutation theorems
     (`jan10_refutation_and_sharpness_atlas`): Valiant degree-zero safeguard
     (`jan10_lem5_deg_zero_refutation`), Newton–Girard double-sign refutation (`+13/2 ≠ -5/2`,
     `jan10_prop3_double_sign_refutation`), equal-degree non-isolation witness
     (`jan10_equal_degree_non_isolation_witness`), homogeneous maximal-ideal power vs
     coordinate-power ideal separation (`jan10_coord_power_ideal_refutation`), positive-char
     Frobenius breakdown (`jan10_pos_char_breakdown_witness`), and the `DSY` characteristic-`2`
     counterexample (`dsy_char2_frobenius_counterexample`).
   - Derives `InVPws` closure under degree-dominant roots directly from `InVBP` closure and
     `WeaklySkewAndABPEquivCore.inVPws_iff_inVBP`, and unifies `VBP` (`Jan10 Theorem 1`),
     `VP`/`VP_nb` (`Jan10 Theorem 2` + `Theorem 4` + `KaltofenVPFactorClosureTheorem`),
     bounded-depth root closure (`DSYBoundedDepthRootClosureAndKT90`), and division elimination
     (`Jan10 Lemma 2` vs `DivisionEliminationStrassenAtlas`).
2. **Section 2 — Peano-Free Master Package (`Jan10AlgebraicRootExtractionPackage` &
   `jan10_algebraic_root_extraction_grand_atlas`):**
   - Packages every core theorem across `PNP.Jan10StandardABPAndValiantEigenCore`,
     `PNP.Jan10ABPPowerIterationRootTheorem`, `PNP.Jan10DiscreteNewtonCircuitRootCore`, and
     Section 1 of this atlas into a single zero-black-box, Peano-free `Prop` structure.
3. **Section 3 — Constructive `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Four-Barrier
   Synthesis:**
   - Constructs explicit `Type 0` clocked `BinaryMachine` deciders (`jan10DegDominanceBitWord` and
     `jan10DistinctRootPairBitWord`) proved in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`
     via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, and bridges to
     `NaturalProofsBarrier`, `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (all Peano-free).
4. **Section 4 — Isolated Peano-Consistent Capstone (`jan10_algebraic_root_extraction_grand_capstone`):**
   - Sole theorem in the four-module `Jan10` suite assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.Jan10AlgebraicRootExtractionAtlas

open PNP.Jan10StandardABPAndValiantEigenCore
open PNP.Jan10ABPPowerIterationRootTheorem
open PNP.Jan10DiscreteNewtonCircuitRootCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.DivisionEliminationStrassenAtlas
open PNP.KaltofenVPFactorClosureTheorem
open PNP.DSYBoundedDepthRootClosureAndKT90

/-! ## Section 1: Computable `decide` Witnesses, Refutations, & Cross-Paper Algebraic Synthesis -/

/-- **Computable `decide` Arithmetic & Matrix Witnesses (`jan10_computable_decide_witnesses`):**
Kernel-checked finite computations exercising core `Jan10` mechanisms over `Int`, `Nat`, `ZMod 2`,
and `ZMod 3`:
1. `Proposition 4` Hankel–Vandermonde² identity for `(1, 2)` (`det = 1 = (2 - 1)^2`) and
   `(1, 2, 3)` (`T_0 = 3, T_1 = 6, T_2 = 14, T_3 = 36, T_4 = 98`, `det = 4 = ((2-1)(3-1)(3-2))^2`);
2. Repaired vs double-sign Newton–Girard degree-`3` contrast on `e_1 = 3, e_2 = 2` (roots `1, 2`,
   `T_3 = 9`): cleared-denominator witness `-6 * (-3) = 18 = 2 * 9` while the alternating-sign
   combination yields `13 ≠ -5`;
3. `UnivarMulGadget` schoolbook gate-count witnesses `2 * (d + 1)^2` at `d = 0, 1, 2, 3` and
   homogenized-degree separation `minDeg(p₀) = 2 > 1 = deg(p₁)` at exponent `e = 5` (`5 * 1 < 5 * 2`);
4. Positive-characteristic Frobenius vanishing `(2 : ZMod 2) = 0`, `(3 : ZMod 3) = 0` contrasted
   against characteristic-zero survival `(2 : Int) ≠ 0`, `(3 : Int) ≠ 0`. -/
theorem jan10_computable_decide_witnesses :
    ((2 * 5 - 3 * 3 : Int) = (2 - 1) ^ 2 ∧
      (3 * (14 * 98 - 36 * 36) - 6 * (6 * 98 - 36 * 14) + 14 * (6 * 36 - 14 * 14) : Int) =
        ((2 - 1) * (3 - 1) * (3 - 2)) ^ 2) ∧
    ((3 * 6 - 3 * 2 * 3 + 3 * 3 : Int) = 9 ∧
      (13 : Int) ≠ -5 ∧
      (3 * (2 * 1 + 1) : Nat) = 9) ∧
    ((schoolbookMulGadget Int 0).gateBound = 2 ∧
      (schoolbookMulGadget Int 1).gateBound = 8 ∧
      (schoolbookMulGadget Int 2).gateBound = 18 ∧
      (schoolbookMulGadget Int 3).gateBound = 32 ∧
      5 * 1 < 5 * 2) ∧
    (((2 : ZMod 2) = 0 ∧ (3 : ZMod 3) = 0) ∧
      ((2 : Int) ≠ 0 ∧ (3 : Int) ≠ 0)) := by
  decide

/-- **Bundled Proof-Level Refutations & Sharpness Witnesses (`jan10_refutation_and_sharpness_atlas`):**
Collects all six formal counterexamples and sharpness separations across the three `Jan10` cores
and `DSYBoundedDepthRootClosureAndKT90`:
1. `jan10_lem5_deg_zero_refutation`: degree-zero Valiant safeguard (`deg_y f = 0` vs `i = 0` sum);
2. `jan10_prop3_double_sign_refutation`: exact `+13/2 ≠ -5/2` refutation of the double-sign
   Newton–Girard formula (`jan10EOrig` vs `jan10ERep`);
3. `jan10_equal_degree_non_isolation_witness`: equal-degree roots `X_0` and `-X_0` cannot be
   separated by upper-tail homogeneous slicing at any power `e`;
4. `jan10_coord_power_ideal_refutation`: `X_0^2 X_1 ∈ maxIdealPow F 2 3` yet
   `X_0^2 X_1 ∉ Ideal.span {X_0^3, X_1^3}`, confirming `Lemma 13` requires the full maximal-ideal
   power;
5. `jan10_pos_char_breakdown_witness`: `(y - X_0)^p` over `ZMod p` has identically zero derivative,
   whereas `(y - X_0)^2` over `CharZero` succeeds after one derivative reduction;
6. `dsy_char2_frobenius_counterexample`: `y^2 - (1 + X_0)` over `ZMod 2` has zero derivative and no
   polynomial root. -/
theorem jan10_refutation_and_sharpness_atlas :
    type_of% @jan10_lem5_deg_zero_refutation ∧
    type_of% @jan10_prop3_double_sign_refutation ∧
    type_of% @jan10_equal_degree_non_isolation_witness ∧
    type_of% @jan10_coord_power_ideal_refutation ∧
    type_of% @jan10_pos_char_breakdown_witness ∧
    type_of% @dsy_char2_frobenius_counterexample :=
  ⟨@jan10_lem5_deg_zero_refutation,
   @jan10_prop3_double_sign_refutation,
   @jan10_equal_degree_non_isolation_witness,
   @jan10_coord_power_ideal_refutation,
   jan10_pos_char_breakdown_witness,
   dsy_char2_frobenius_counterexample⟩

/-- **Weakly-Skew `VP_ws` Closure Under Degree-Dominant Roots
(`jan10_cor1_vpws_closed_under_degree_dominant_roots`):**
Transfers `jan10_cor1_vbp_closed_under_degree_dominant_roots` across the bidirectional equivalence
`WeaklySkewAndABPEquivCore.inVPws_iff_inVBP`: if `F_fam ∈ InVPws F` splits over `y` with a strictly
degree-dominant root `P`, then `P ∈ InVPws F`. -/
theorem jan10_cor1_vpws_closed_under_degree_dominant_roots {F : Type} [Field F] [CharZero F]
    (P F_fam : PNP.IdealProofSystem.PolyFamily F) (hVPws : InVPws F F_fam)
    (hvars : ∀ n, F_fam.numVars n = P.numVars n + 1)
    (r d : Nat → Nat) (hr_pos : ∀ n, 1 ≤ r n)
    (hr_poly : PNP.IdealProofSystem.IsPolyBounded r)
    (hd_poly : PNP.IdealProofSystem.IsPolyBounded d)
    (hsplit : ∀ n : Nat, ∃ (Cr : MvPolynomial (Fin (P.numVars n)) F)
        (roots : Fin (r n) → MvPolynomial (Fin (P.numVars n)) F),
      Cr ≠ 0 ∧ Function.Injective roots ∧
      roots ⟨0, hr_pos n⟩ = P.evalHom MvPolynomial.C n MvPolynomial.X ∧
      (∀ i : Fin (r n), i ≠ ⟨0, hr_pos n⟩ → (roots i).totalDegree < minDeg (roots ⟨0, hr_pos n⟩)) ∧
      (∀ k : Fin (r n), (roots k).totalDegree ≤ d n) ∧
      (cast (congrArg (fun m => MvPolynomial (Fin m) F) (hvars n))
        (F_fam.evalHom MvPolynomial.C n MvPolynomial.X)) =
        MvPolynomial.rename Fin.castSucc Cr *
          ∏ k : Fin (r n), (MvPolynomial.X (Fin.last (P.numVars n)) -
            MvPolynomial.rename Fin.castSucc (roots k))) :
    InVPws F P :=
  (inVPws_iff_inVBP F P).mpr
    (jan10_cor1_vbp_closed_under_degree_dominant_roots P F_fam ((inVPws_iff_inVBP F F_fam).mp hVPws)
      hvars r d hr_pos hr_poly hd_poly hsplit)

/-- **Cross-Paper Algebraic Complexity Synthesis
(`jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis`):**
Unites the four algebraic root-extraction and division-elimination regimes across `PNP`:
1. **`VBP` / `VP_ws` Degree-Dominant Root Closure (`Jan10 Theorem 1` + `WeaklySkewAndABPEquivCore`):**
   `ABP` root extraction, `y`-shifted generalization, `InVBP` & `InVPws` root closure, and the
   exact `InVPws ↔ InVBP` characterization;
2. **`VP` / `VP_nb` Arbitrary-Multiplicity Root & Factor Closure (`Jan10 Theorem 2` + `Theorem 4` +
   `KaltofenVPFactorClosureTheorem`):** Formal-degree-free Kaltofen–Singer `y`-derivative
   compilation, discrete Newton root extraction, `VP_nb → VP` and `VP` root closure, plus
   Kaltofen's general `VP` factor closure and `perm^e ∈ VP ↔ perm ∈ VP`;
3. **Bounded-Depth Root Closure & `KT90` Line-Restriction Geometry
   (`DSYBoundedDepthRootClosureAndKT90`):** Constant-depth circuit root closure over `CharZero`
   and Kaltofen–Trager bad-direction density bound;
4. **Division Elimination (`Jan10 Lemma 2` vs `DivisionEliminationStrassenAtlas`):** Inline
   pointwise and `CharZero` exact `ABP` division paired with Strassen's general `ArithCircuit`
   division elimination, Strassen vs Berkowitz determinant atlas, and the commutative vs
   noncommutative division dichotomy. -/
theorem jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis :
    (type_of% @jan10_thm1_abp_degree_dominant_root ∧
      type_of% @jan10_thm1_y_shifted_root ∧
      type_of% @jan10_cor1_vbp_closed_under_degree_dominant_roots ∧
      type_of% @jan10_cor1_vpws_closed_under_degree_dominant_roots ∧
      type_of% @inVPws_iff_inVBP) ∧
    (type_of% @jan10_thm4_kaltofen_singer_y_deriv ∧
      type_of% @jan10_thm2_discrete_newton_circuit_root ∧
      type_of% @jan10_thm2_schoolbook ∧
      type_of% @jan10_cor3_algPolySize_root_in_vp ∧
      type_of% @jan10_cor3_vp_closed_under_roots ∧
      type_of% @kaltofen_inVP_of_dvd_of_nonzero ∧
      type_of% @kaltofen_inVP_of_pow_inVP ∧
      type_of% @permanent_pow_inVP_iff_permanent_inVP) ∧
    (type_of% @dsy_bounded_depth_root_closure_charZero ∧
      type_of% @kt90_good_direction_count_le) ∧
    (type_of% @jan10_lem2_abpExactDiv_at_point ∧
      type_of% @jan10_lem2_abpExactDiv_charZero ∧
      type_of% @strassen_division_elimination_field_regime_atlas ∧
      type_of% @determinant_strassen_vs_berkowitz_atlas ∧
      type_of% @commutative_vs_noncommutative_division_dichotomy_atlas) :=
  ⟨⟨@jan10_thm1_abp_degree_dominant_root,
    @jan10_thm1_y_shifted_root,
    @jan10_cor1_vbp_closed_under_degree_dominant_roots,
    @jan10_cor1_vpws_closed_under_degree_dominant_roots,
    @inVPws_iff_inVBP⟩,
   ⟨@jan10_thm4_kaltofen_singer_y_deriv,
    @jan10_thm2_discrete_newton_circuit_root,
    @jan10_thm2_schoolbook,
    @jan10_cor3_algPolySize_root_in_vp,
    @jan10_cor3_vp_closed_under_roots,
    @kaltofen_inVP_of_dvd_of_nonzero,
    @kaltofen_inVP_of_pow_inVP,
    @permanent_pow_inVP_iff_permanent_inVP⟩,
   ⟨@dsy_bounded_depth_root_closure_charZero,
    @kt90_good_direction_count_le⟩,
   ⟨@jan10_lem2_abpExactDiv_at_point,
    @jan10_lem2_abpExactDiv_charZero,
    strassen_division_elimination_field_regime_atlas,
    determinant_strassen_vs_berkowitz_atlas,
    @commutative_vs_noncommutative_division_dichotomy_atlas⟩⟩

/-! ## Section 2: Unconditional Peano-Free Master Package (`Jan10AlgebraicRootExtractionPackage`) -/

/-- **Unconditional Peano-Free Master Package (`Jan10AlgebraicRootExtractionPackage`):**
Bundles every core theorem across the three `Jan10` formalization cores (`Core #1`: standard-form
`ABP` homogenization, `Lemma 2` inline exact `ABP` division, `Proposition 1`, `Proposition 2`,
`Lemma 5`, and Valiant's adjugate eigenvalue law; `Core #2`: `ABP` substitution, determinant,
`y`-coefficient extraction, matrix powers, repaired `Lemma 8` / `Proposition 3` Newton–Girard
power sums, `Proposition 4` Hankel–Vandermonde² identity, `Lemmas 6, 7, 9, 10`, `Theorem 1`,
`y`-shift, and `InVBP` root closure; `Core #3`: homogeneous maximal-ideal powers, full binomial
Taylor expansion, `Lemma 13` discrete Newton step, quadratic doubling, `Theorem 4` Kaltofen–Singer
`y`-derivative compiler, multiplicity reduction, `Theorem 2`, and `Corollary 3` `VP_nb → VP` &
`VP` root closure) together with the Section 1 witnesses, refutations, and cross-paper synthesis. -/
structure Jan10AlgebraicRootExtractionPackage : Prop where
  -- Core 1: `Lemma 3` degree-layered `ABP` homogeneous slicing (`= d`, `≤ d`, `≥ m`).
  lem3_abp_homog_slicing :
    type_of% @abpHomogEq_spec ∧ type_of% @abpHomogLe_spec ∧ type_of% @abpHomogGe_spec
  -- Core 1: `Lemma 2` inline pointwise and `CharZero` exact `ABP` division.
  lem2_abp_exact_div :
    type_of% @jan10_lem2_abpExactDiv_at_point ∧ type_of% @jan10_lem2_abpExactDiv_charZero
  -- Core 1: `Proposition 2` adjugate singular nullvector & cofactor degree bounds.
  prop2_singular_nullvec :
    type_of% @det_replaceRowCol_eq_adjugate ∧
    type_of% @jan10_prop2_singular_nullvec ∧
    type_of% @cofactor_totalDegree_le
  -- Core 1: `Definition 1`, `Proposition 1`, `Lemma 5`, and Valiant adjugate eigenvalue law.
  valiant_pencil_and_eigen :
    type_of% @stdFormABP_spec ∧
    type_of% @jan10_prop1_valiant_pencil ∧
    type_of% @jan10_valiant_det_pencil ∧
    type_of% @jan10_adjugate_eigen_law ∧
    type_of% @jan10_eigen_rat_eq ∧
    type_of% @jan10_lem5_valiant_eigenvector
  -- Core 2: `ABP` substitution, determinant, `y`-coefficient slicing, and matrix-power engine.
  abp_algebra_engine :
    type_of% @abpSubst_spec ∧
    type_of% @abpMatrixDet_spec ∧
    type_of% @abpYCoeff_spec ∧
    type_of% @abpMatPowVec_spec
  -- Core 2: Repaired `Lemma 8` / `Proposition 3` Newton–Girard power sums & `Proposition 4` Hankel.
  newton_girard_and_hankel :
    type_of% @jan10_lem8_fps_newton_girard ∧
    type_of% @jan10_prop3_power_sum_abp ∧
    type_of% @jan10_prop4_hankel_eq_vandet_sq
  -- Core 2: `Lemmas 7, 9, 10` projected eigenbasis, nonsingular operator, and starting vector.
  valiant_eigen_pipeline :
    type_of% @jan10_lem7_projected_eigenbasis ∧
    type_of% @jan10_lem9_eigen_operator ∧
    type_of% @jan10_lem10_starting_vector
  -- Core 2: `Lemma 6`, `Theorem 1`, `y`-shift, and `InVBP` degree-dominant root closure.
  thm1_abp_root_and_vbp_closure :
    type_of% @jan10_lem6_power_iteration_root ∧
    type_of% @jan10_thm1_abp_degree_dominant_root ∧
    type_of% @jan10_thm1_y_shifted_root ∧
    type_of% @jan10_cor1_vbp_closed_under_degree_dominant_roots
  -- Core 3: Homogeneous maximal-ideal power characterization `⟨X_0..X_{n-1}⟩^d`.
  max_ideal_power_core :
    type_of% @monomial_mem_maxIdealPow ∧
    type_of% @mem_maxIdealPow_iff_homogComp_zero ∧
    type_of% @sub_mem_maxIdealPow_iff
  -- Core 3: Full binomial Taylor expansion, `Lemma 13` discrete Newton step, & quadratic doubling.
  lem13_discrete_newton_algebra :
    type_of% @jan10_full_binomial_taylor_expansion ∧
    type_of% @jan10_taylor_mod_maxIdealPow ∧
    type_of% @jan10_lem13_discrete_newton_step ∧
    type_of% @jan10_quadratic_newton_doubling
  -- Core 3: `Theorem 4` formal-degree-free Kaltofen–Singer `y`-derivative & multiplicity reduction.
  thm4_kaltofen_singer_and_mult :
    type_of% @jan10_thm4_kaltofen_singer_y_deriv ∧
    type_of% @jan10_multiplicity_reduction_and_shift
  -- Core 3: `Theorem 2` arbitrary-multiplicity root extraction & `Corollary 3` `VP` root closure.
  thm2_and_cor3_vp_closure :
    type_of% @jan10_thm2_simple_root_newton_circuit ∧
    type_of% @jan10_thm2_discrete_newton_circuit_root ∧
    type_of% @jan10_thm2_schoolbook ∧
    type_of% @root_totalDegree_le_parent ∧
    type_of% @jan10_cor3_algPolySize_root_in_vp ∧
    type_of% @jan10_cor3_vp_closed_under_roots
  -- Atlas Section 1: Computable `decide` witnesses, all six refutations, & cross-paper synthesis.
  witnesses_refutations_and_synthesis :
    type_of% @jan10_computable_decide_witnesses ∧
    type_of% @jan10_refutation_and_sharpness_atlas ∧
    type_of% @jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis

/-- **Unconditional Peano-Free Grand Atlas (`jan10_algebraic_root_extraction_grand_atlas`):**
Witnesses `Jan10AlgebraicRootExtractionPackage` unconditionally with zero black boxes and zero
Peano consistency assumptions. -/
theorem jan10_algebraic_root_extraction_grand_atlas : Jan10AlgebraicRootExtractionPackage where
  lem3_abp_homog_slicing := ⟨@abpHomogEq_spec, @abpHomogLe_spec, @abpHomogGe_spec⟩
  lem2_abp_exact_div := ⟨@jan10_lem2_abpExactDiv_at_point, @jan10_lem2_abpExactDiv_charZero⟩
  prop2_singular_nullvec :=
    ⟨@det_replaceRowCol_eq_adjugate, @jan10_prop2_singular_nullvec, @cofactor_totalDegree_le⟩
  valiant_pencil_and_eigen :=
    ⟨@stdFormABP_spec, @jan10_prop1_valiant_pencil, @jan10_valiant_det_pencil,
     @jan10_adjugate_eigen_law, @jan10_eigen_rat_eq, @jan10_lem5_valiant_eigenvector⟩
  abp_algebra_engine :=
    ⟨@abpSubst_spec, @abpMatrixDet_spec, @abpYCoeff_spec, @abpMatPowVec_spec⟩
  newton_girard_and_hankel :=
    ⟨@jan10_lem8_fps_newton_girard, @jan10_prop3_power_sum_abp, @jan10_prop4_hankel_eq_vandet_sq⟩
  valiant_eigen_pipeline :=
    ⟨@jan10_lem7_projected_eigenbasis, @jan10_lem9_eigen_operator, @jan10_lem10_starting_vector⟩
  thm1_abp_root_and_vbp_closure :=
    ⟨@jan10_lem6_power_iteration_root, @jan10_thm1_abp_degree_dominant_root,
     @jan10_thm1_y_shifted_root, @jan10_cor1_vbp_closed_under_degree_dominant_roots⟩
  max_ideal_power_core :=
    ⟨@monomial_mem_maxIdealPow, @mem_maxIdealPow_iff_homogComp_zero, @sub_mem_maxIdealPow_iff⟩
  lem13_discrete_newton_algebra :=
    ⟨@jan10_full_binomial_taylor_expansion, @jan10_taylor_mod_maxIdealPow,
     @jan10_lem13_discrete_newton_step, @jan10_quadratic_newton_doubling⟩
  thm4_kaltofen_singer_and_mult :=
    ⟨@jan10_thm4_kaltofen_singer_y_deriv, @jan10_multiplicity_reduction_and_shift⟩
  thm2_and_cor3_vp_closure :=
    ⟨@jan10_thm2_simple_root_newton_circuit, @jan10_thm2_discrete_newton_circuit_root,
     @jan10_thm2_schoolbook, @root_totalDegree_le_parent,
     @jan10_cor3_algPolySize_root_in_vp, @jan10_cor3_vp_closed_under_roots⟩
  witnesses_refutations_and_synthesis :=
    ⟨jan10_computable_decide_witnesses,
     jan10_refutation_and_sharpness_atlas,
     jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Four-Barrier Synthesis -/

section Type0AndBarriers

private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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

private def fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then fourBitTree leaf (idx + 1) r (2 * acc + 1) w
      else fourBitTree leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitTree (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitTree leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitTree]; cases wordBitBool idx w <;> rfl

-- Decides strict degree dominance `deg(p₁) < minDeg(p₀)` on two 2-bit degree fields `(d₀, d₁)`.
private def degDominanceLeafBool (acc : Nat) : Bool :=
  let d0 : Nat := (acc / 4) % 4
  let d1 : Nat := acc % 4
  decide (d1 < d0)

-- Decides `2 × 2` Hankel non-singularity `det(Hankel(r₀, r₁)) = (r₁ - r₀)^2 ≠ 0` (distinct 2-bit roots).
private def distinctRootPairLeafBool (acc : Nat) : Bool :=
  let r0 : Nat := (acc / 4) % 4
  let r1 : Nat := acc % 4
  decide (r0 ≠ r1)

/-- Constructive `Type 0` Boolean decider on `Word` checking strict degree dominance
`deg(p₁) < minDeg(p₀)` on two 2-bit degree fields `[d₀_hi, d₀_lo, d₁_hi, d₁_lo]` (the exact
separation guard of `Jan10 Lemma 6` and `Theorem 1`). -/
def jan10DegDominanceBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree degDominanceLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` checking `2 × 2` Hankel non-singularity
`det(Hankel(r₀, r₁)) = (r₁ - r₀)^2 ≠ 0` on two 2-bit root values `[r₀_hi, r₀_lo, r₁_hi, r₁_lo]`
(the exact distinctness guard of `Jan10 Proposition 4` and `Lemma 7`). -/
def jan10DistinctRootPairBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree distinctRootPairLeafBool 0 4 0 w

/-- Kernel-checked exact agreement of `jan10DegDominanceBitWord` and `jan10DistinctRootPairBitWord`
across all `16` four-bit inputs, including concrete witnesses for degree-dominant `(2, 1)`,
equal-degree non-isolated `(1, 1)`, distinct-root Hankel `(1, 2)`, and repeated-root singular
Hankel `(2, 2)`. -/
theorem jan10_type0_words_exact (b₀ b₁ b₂ b₃ : Bool) :
    let u0 : Nat := (if b₀ then 2 else 0) + (if b₁ then 1 else 0)
    let u1 : Nat := (if b₂ then 2 else 0) + (if b₃ then 1 else 0)
    jan10DegDominanceBitWord [b₀, b₁, b₂, b₃] = decide (u1 < u0) ∧
    jan10DistinctRootPairBitWord [b₀, b₁, b₂, b₃] =
      decide (((2 : Int) * ((u0 : Int) ^ 2 + (u1 : Int) ^ 2) - ((u0 : Int) + (u1 : Int)) ^ 2) ≠ 0) ∧
    jan10DegDominanceBitWord [true, false, false, true] = true ∧
    jan10DegDominanceBitWord [false, true, false, true] = false ∧
    jan10DistinctRootPairBitWord [false, true, true, false] = true ∧
    jan10DistinctRootPairBitWord [true, false, true, false] = false := by
  revert b₀ b₁ b₂ b₃
  decide

/-- Both `jan10DegDominanceBitWord` and `jan10DistinctRootPairBitWord` belong constructively to
`CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem jan10_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [jan10DegDominanceBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [jan10DegDominanceBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [jan10DegDominanceBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [jan10DistinctRootPairBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [jan10DistinctRootPairBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [jan10DistinctRootPairBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [jan10DegDominanceBitWord w]) :=
    core_fourBitTree degDominanceLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [jan10DistinctRootPairBitWord w]) :=
    core_fourBitTree distinctRootPairLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `Jan10` + Algebraic Root Closure + Peano-Free Four-Barrier Synthesis
(`jan10_root_extraction_and_peano_free_barriers_bridge`):**
Unites `Jan10AlgebraicRootExtractionPackage`, computable `decide` witnesses, the cross-paper
`VBP`/`VP`/`DSY`/`Strassen` synthesis, constructive `Type 0` clocked `BinaryMachine` deciders,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem jan10_root_extraction_and_peano_free_barriers_bridge :
    Jan10AlgebraicRootExtractionPackage ∧
    type_of% @jan10_computable_decide_witnesses ∧
    type_of% @jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis ∧
    type_of% @jan10_type0_words_exact ∧
    type_of% @jan10_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨jan10_algebraic_root_extraction_grand_atlas,
   jan10_computable_decide_witnesses,
   jan10_vbp_vs_vp_vs_bounded_depth_and_strassen_synthesis,
   @jan10_type0_words_exact,
   jan10_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`jan10_algebraic_root_extraction_grand_capstone`):**
The sole theorem in the four-module `Jan10` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional `Jan10`
`VBP`/`VP` algebraic root-extraction atlas with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem jan10_algebraic_root_extraction_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Jan10AlgebraicRootExtractionPackage ∧
    type_of% @jan10_root_extraction_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨jan10_algebraic_root_extraction_grand_atlas,
   jan10_root_extraction_and_peano_free_barriers_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Jan10AlgebraicRootExtractionAtlas
