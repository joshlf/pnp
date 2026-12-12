/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BL13ModQIdealImmunityCore
import PNP.BL13ExactNegModQImmunityTheorem
import PNP.BL13CarletFengAndAC0ParityLBTheorem
import PNP.Smol93HilbertDimensionCore
import PNP.Smol93ExactModAndMajDegreeCore
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.CH90LucasBinomialAndModPCore
import PNP.PrimeVsCompositeACC0BarrierAtlas
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: One-Sided Modular Polynomial Degree, Immunity, & `AC⁰[p]`/`AC⁰[⊕]` Bounds (Beck–Li 2013)

This unified zero-Mathlib (`PNP.*` only) atlas packages the complete zero-black-box formalization
of Chris Beck and Yuan Li, *"Represent MOD function by low degree polynomial with unbounded
one-sided error"*, `arXiv:1304.0713v1` (`https://doi.org/10.48550/arXiv.1304.0713`), bridges the
formalization directly to `Smol93`, `CH90`, `PrimeVsCompositeACC0BarrierAtlas`, and
`NearMaxCircuitAndLinearBounds` (`B2Circuit`), provides constructive `Type 0` clocked
`BinaryMachine` deciders with kernel-checked `decide` witnesses, preserves Peano-free barriers,
and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `BL13` Theorem Atlas (`BL13OneSidedModDegreePackage`):**
   - **Module 1 (`BL13ModQIdealImmunityCore`, `§§2–4`):**
     `bl13_obs3_2_ideal_iff`, `bl13_lem2_1_composite_mod_reduction`,
     `hasWeakRepModMLe_prime_iff_immunityLe`, `polyLe_eq_span_yMonomial`,
     `yMonomial_linearIndependent`, `bl13_obs3_3_mul_inv_univ`,
     `bl13_thm3_4_modQ_immunity_with_root`, `bl13_thm3_4_modQ_immunity` (`⌈n/2⌉` immunity over
     every field `F` with `(r : F) ≠ 0` for some divisor `r ≥ 2` of `q`),
     `bl13_thm3_4_modQ_immunity_zmod`, `bl13_thm3_4_composite_modm_immunity`,
     `bl13_thm3_4_tight_witness_2q_dvd` (`i = 1..n/2` when `2q ∣ n`),
     `bl13_thm3_4_negModQ_upper_bound`, `bl13_lem4_1_symmetrization`, and
     `bl13_cor4_2_symmetrization_iff`.
   - **Module 2 (`BL13ExactNegModQImmunityTheorem`, `§§5–6`):**
     `elemSymPoly_linearIndependent`, `bl13_binMat_det_mul_fact_rat`, `bl13_lem5_1_det_int`,
     `bl13_lem5_1_det_ring`, `bl13_lem5_1_psiVec_linearIndependent`, `bl13_thm5_4_kron_strong_weak`,
     `bl13_thm5_4_tensor_strong_is_weak`, `pascalMat_strongNondegenerate`,
     `kronPow_pascalMat_eq_choose`, `bl13_lem5_1_via_thm5_4_lucas`,
     `bl13_thm5_2_negModQ_exact_immunity` (`⌊(n + q - 1) / q⌋` exact immunity),
     `bl13_thm5_2_negModQ_exact_immunity_zmod`, `binomial_mobius_inversion`,
     `bl13_prop6_1_mobius_duality`, `bl13_lem6_2_lucas_weight_lb`, `bl13_cor6_4_sym_modQ_lb`,
     repaired `bl13_cor6_4_repaired_sym_ub` (`n - ⌊n / q⌋` equations) with `n = 4, q = 3, p = 2`
     witness (`bl13_cor6_4_n4_q3_p2_witness`), and `bl13_cor6_5_general_n_sym_modQ_lb`.
   - **Module 3 (`BL13CarletFengAndAC0ParityLBTheorem`, `§7`):**
     `bl13_hilbertFn_add_vanish`, `bl13_hilbertFn_eq_binomSum_of_immunity`,
     `altSum_eq_zero_of_polyLe_lt`, repaired `bl13_thm7_3_repaired_strict_01` (`2 h_m(S) ≤ |S|+|E|`)
     with `𝔽_3` `n = 3` counterexample (`bl13_thm7_3_f3_nonzero_as_one_counterexample`),
     `central_binom_sq_three_bound`, `bl13_modQZero_card_approx`, `bl13_modQ_poly_approx_lb`,
     `bl13_modQ_ac0p_correlation_lb`, `bl13_modQ_ac0p_circuit_lb_beats_smol93` (`p^ℓ ≤ 2 q S`
     beating Smolensky's `2^{q-2}` loss), `bl13_n1024_q7_beats_smol93_witness` (`> 13/1000 > 1/128`),
     `polyLe_eq_span_pow_binWeight`, repaired `bl13_thm7_4a_lambdaQ_noncollision`,
     `bl13_thm7_4_decide_collision_witnesses` (`n = 6, 8, 10, 12`), infinite algebraic refutations
     `bl13_thm7_4_infinite_trace_refutation_2k` and `bl13_thm7_4_infinite_q3_refutation_4s`,
     unconditional Carlet–Feng blocks `bl13_cfSet_partition_and_card`,
     `bl13_thm7_4b_carlet_feng_exact_hilbert` (`h_d(Q_r) = min |Q_r| (binomSum n d)`),
     `bl13_thm7_4b_carlet_feng_surj`, `bl13_thm7_5_binary_carlet_feng_ac0parity_exact`,
     `bl13_thm7_5_qary_carlet_feng_ac0parity_exact` (repaired simultaneous agreement set `S'`),
     `exists_gf2n_basis_and_primRoot`, and `bl13_thm7_5_asymptotic_2_pow_rpow_bounds`.
2. **Section 2 — Literature & Circuit Bridges (`Smol93`, `CH90`, `BBR94`/`ACC⁰`, `B2Circuit`):**
   - `bl13_smol93_hilbert_and_ac0p_bridge`, `bl13_ch90_lucas_and_bbr94_acc0_bridge`, and
     `bl13_b2Circuit_mod3_bridge` (explicit `7`-gate `B2Circuit` computing `mod3Eq` on `n = 4` bits
     paired with Schnorr's `2n - 3 = 5` `B_2` gate lower bound `b2_gate_elim_two_n_bound`).
3. **Section 3 — `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`mod3Zero4BitWord`,
     `mod3Nonzero4BitWord`, `pairDiff6WitnessWord`) via `corePolyTimeFn_iff_bmPolyTimeFn` (zero
     `OracleRAM`), verified via kernel-checked `decide`, alongside Peano-free 4-barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bl13_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.BL13OneSidedModDegreeAtlas

/-! ## Section 1: Unified `BL13` Package & Atlas Capstone -/

/-- Complete formalized package of Beck–Li (2013, `arXiv:1304.0713v1`, `§§2–7`), uniting all
zero-black-box immunity, symmetrization, determinant/Lucas, Carlet–Feng Hilbert rank, repaired
correlation, and `AC⁰[p]`/`AC⁰[⊕]` lower-bound theorems from Modules 1–3. -/
structure BL13OneSidedModDegreePackage : Prop where
  -- Module 1 (`BL13ModQIdealImmunityCore`, §§2–4):
  obs3_2_ideal_iff :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_obs3_2_ideal_iff.{0}
  lem2_1_composite_mod_reduction :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_lem2_1_composite_mod_reduction
  hasWeakRepModMLe_prime_iff_immunityLe :
    type_of% @PNP.BL13ModQIdealImmunityCore.hasWeakRepModMLe_prime_iff_immunityLe
  polyLe_eq_span_yMonomial :
    type_of% @PNP.BL13ModQIdealImmunityCore.polyLe_eq_span_yMonomial.{0}
  yMonomial_linearIndependent :
    type_of% @PNP.BL13ModQIdealImmunityCore.yMonomial_linearIndependent.{0}
  obs3_3_mul_inv_univ :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_obs3_3_mul_inv_univ.{0}
  thm3_4_modQ_immunity_with_root :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_with_root.{0}
  thm3_4_modQ_immunity :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity.{0}
  thm3_4_modQ_immunity_zmod :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_zmod
  thm3_4_composite_modm_immunity :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_composite_modm_immunity
  thm3_4_tight_witness_2q_dvd :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_tight_witness_2q_dvd.{0}
  thm3_4_negModQ_upper_bound :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_negModQ_upper_bound.{0}
  lem4_1_symmetrization :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_lem4_1_symmetrization.{0}
  cor4_2_symmetrization_iff :
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_cor4_2_symmetrization_iff.{0}
  -- Module 2 (`BL13ExactNegModQImmunityTheorem`, §§5–6):
  elemSymPoly_linearIndependent :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.elemSymPoly_linearIndependent.{0}
  binMat_det_mul_fact_rat :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_binMat_det_mul_fact_rat
  lem5_1_det_int :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_det_int
  lem5_1_det_ring :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_det_ring.{0}
  lem5_1_psiVec_linearIndependent :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_psiVec_linearIndependent.{0}
  thm5_4_kron_strong_weak :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_4_kron_strong_weak.{0}
  thm5_4_tensor_strong_is_weak :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_4_tensor_strong_is_weak.{0}
  pascalMat_strongNondegenerate :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.pascalMat_strongNondegenerate
  kronPow_pascalMat_eq_choose :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.kronPow_pascalMat_eq_choose
  lem5_1_via_thm5_4_lucas :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_via_thm5_4_lucas
  thm5_2_negModQ_exact_immunity :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity.{0}
  thm5_2_negModQ_exact_immunity_zmod :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity_zmod
  binomial_mobius_inversion :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.binomial_mobius_inversion.{0}
  prop6_1_mobius_duality :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_prop6_1_mobius_duality.{0}
  lem6_2_lucas_weight_lb :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem6_2_lucas_weight_lb
  cor6_4_sym_modQ_lb :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_sym_modQ_lb
  cor6_4_repaired_sym_ub :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_repaired_sym_ub.{0}
  cor6_4_n4_q3_p2_witness :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_n4_q3_p2_witness
  cor6_5_general_n_sym_modQ_lb :
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_5_general_n_sym_modQ_lb
  -- Module 3 (`BL13CarletFengAndAC0ParityLBTheorem`, §7):
  hilbertFn_add_vanish :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_hilbertFn_add_vanish.{0}
  hilbertFn_eq_binomSum_of_immunity :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_hilbertFn_eq_binomSum_of_immunity.{0}
  altSum_eq_zero_of_polyLe_lt :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.altSum_eq_zero_of_polyLe_lt.{0}
  thm7_3_repaired_strict_01 :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_repaired_strict_01.{0}
  thm7_3_f3_nonzero_as_one_counterexample :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_f3_nonzero_as_one_counterexample
  central_binom_sq_three_bound :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.central_binom_sq_three_bound
  modQZero_card_approx :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQZero_card_approx
  modQ_poly_approx_lb :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_poly_approx_lb.{0}
  modQ_ac0p_correlation_lb :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_correlation_lb
  modQ_ac0p_circuit_lb_beats_smol93 :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93
  n1024_q7_beats_smol93_witness :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_n1024_q7_beats_smol93_witness
  polyLe_eq_span_pow_binWeight :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.polyLe_eq_span_pow_binWeight.{0}
  thm7_4a_lambdaQ_noncollision :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4a_lambdaQ_noncollision.{0}
  thm7_4_decide_collision_witnesses :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_decide_collision_witnesses
  thm7_4_infinite_trace_refutation_2k :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_infinite_trace_refutation_2k.{0}
  thm7_4_infinite_q3_refutation_4s :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_infinite_q3_refutation_4s.{0}
  cfSet_partition_and_card :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_cfSet_partition_and_card.{0}
  thm7_4b_carlet_feng_exact_hilbert :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4b_carlet_feng_exact_hilbert.{0}
  thm7_4b_carlet_feng_surj :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4b_carlet_feng_surj.{0}
  thm7_5_binary_carlet_feng_ac0parity_exact :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_binary_carlet_feng_ac0parity_exact.{0}
  thm7_5_qary_carlet_feng_ac0parity_exact :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_qary_carlet_feng_ac0parity_exact.{0}
  exists_gf2n_basis_and_primRoot :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.exists_gf2n_basis_and_primRoot
  thm7_5_asymptotic_2_pow_rpow_bounds :
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_asymptotic_2_pow_rpow_bounds

/-- Master witness of `BL13OneSidedModDegreePackage`: complete zero-placeholder, zero-black-box
formalization of Beck–Li (2013, `arXiv:1304.0713v1`) using standard Lean axioms only. -/
theorem bl13_one_sided_mod_degree_atlas : BL13OneSidedModDegreePackage where
  obs3_2_ideal_iff := @PNP.BL13ModQIdealImmunityCore.bl13_obs3_2_ideal_iff.{0}
  lem2_1_composite_mod_reduction :=
    @PNP.BL13ModQIdealImmunityCore.bl13_lem2_1_composite_mod_reduction
  hasWeakRepModMLe_prime_iff_immunityLe :=
    @PNP.BL13ModQIdealImmunityCore.hasWeakRepModMLe_prime_iff_immunityLe
  polyLe_eq_span_yMonomial := @PNP.BL13ModQIdealImmunityCore.polyLe_eq_span_yMonomial.{0}
  yMonomial_linearIndependent := @PNP.BL13ModQIdealImmunityCore.yMonomial_linearIndependent.{0}
  obs3_3_mul_inv_univ := @PNP.BL13ModQIdealImmunityCore.bl13_obs3_3_mul_inv_univ.{0}
  thm3_4_modQ_immunity_with_root :=
    @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_with_root.{0}
  thm3_4_modQ_immunity := @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity.{0}
  thm3_4_modQ_immunity_zmod := @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_zmod
  thm3_4_composite_modm_immunity :=
    @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_composite_modm_immunity
  thm3_4_tight_witness_2q_dvd :=
    @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_tight_witness_2q_dvd.{0}
  thm3_4_negModQ_upper_bound :=
    @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_negModQ_upper_bound.{0}
  lem4_1_symmetrization := @PNP.BL13ModQIdealImmunityCore.bl13_lem4_1_symmetrization.{0}
  cor4_2_symmetrization_iff := @PNP.BL13ModQIdealImmunityCore.bl13_cor4_2_symmetrization_iff.{0}
  elemSymPoly_linearIndependent :=
    @PNP.BL13ExactNegModQImmunityTheorem.elemSymPoly_linearIndependent.{0}
  binMat_det_mul_fact_rat := @PNP.BL13ExactNegModQImmunityTheorem.bl13_binMat_det_mul_fact_rat
  lem5_1_det_int := @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_det_int
  lem5_1_det_ring := @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_det_ring.{0}
  lem5_1_psiVec_linearIndependent :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_psiVec_linearIndependent.{0}
  thm5_4_kron_strong_weak :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_4_kron_strong_weak.{0}
  thm5_4_tensor_strong_is_weak :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_4_tensor_strong_is_weak.{0}
  pascalMat_strongNondegenerate :=
    @PNP.BL13ExactNegModQImmunityTheorem.pascalMat_strongNondegenerate
  kronPow_pascalMat_eq_choose := @PNP.BL13ExactNegModQImmunityTheorem.kronPow_pascalMat_eq_choose
  lem5_1_via_thm5_4_lucas := @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_via_thm5_4_lucas
  thm5_2_negModQ_exact_immunity :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity.{0}
  thm5_2_negModQ_exact_immunity_zmod :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity_zmod
  binomial_mobius_inversion :=
    @PNP.BL13ExactNegModQImmunityTheorem.binomial_mobius_inversion.{0}
  prop6_1_mobius_duality := @PNP.BL13ExactNegModQImmunityTheorem.bl13_prop6_1_mobius_duality.{0}
  lem6_2_lucas_weight_lb := @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem6_2_lucas_weight_lb
  cor6_4_sym_modQ_lb := @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_sym_modQ_lb
  cor6_4_repaired_sym_ub := @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_repaired_sym_ub.{0}
  cor6_4_n4_q3_p2_witness := @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_n4_q3_p2_witness
  cor6_5_general_n_sym_modQ_lb :=
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_5_general_n_sym_modQ_lb
  hilbertFn_add_vanish := @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_hilbertFn_add_vanish.{0}
  hilbertFn_eq_binomSum_of_immunity :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_hilbertFn_eq_binomSum_of_immunity.{0}
  altSum_eq_zero_of_polyLe_lt :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.altSum_eq_zero_of_polyLe_lt.{0}
  thm7_3_repaired_strict_01 :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_repaired_strict_01.{0}
  thm7_3_f3_nonzero_as_one_counterexample :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_f3_nonzero_as_one_counterexample
  central_binom_sq_three_bound :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.central_binom_sq_three_bound
  modQZero_card_approx := @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQZero_card_approx
  modQ_poly_approx_lb := @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_poly_approx_lb.{0}
  modQ_ac0p_correlation_lb :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_correlation_lb
  modQ_ac0p_circuit_lb_beats_smol93 :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93
  n1024_q7_beats_smol93_witness :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_n1024_q7_beats_smol93_witness
  polyLe_eq_span_pow_binWeight :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.polyLe_eq_span_pow_binWeight.{0}
  thm7_4a_lambdaQ_noncollision :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4a_lambdaQ_noncollision.{0}
  thm7_4_decide_collision_witnesses :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_decide_collision_witnesses
  thm7_4_infinite_trace_refutation_2k :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_infinite_trace_refutation_2k.{0}
  thm7_4_infinite_q3_refutation_4s :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_infinite_q3_refutation_4s.{0}
  cfSet_partition_and_card :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_cfSet_partition_and_card.{0}
  thm7_4b_carlet_feng_exact_hilbert :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4b_carlet_feng_exact_hilbert.{0}
  thm7_4b_carlet_feng_surj :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4b_carlet_feng_surj.{0}
  thm7_5_binary_carlet_feng_ac0parity_exact :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_binary_carlet_feng_ac0parity_exact.{0}
  thm7_5_qary_carlet_feng_ac0parity_exact :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_qary_carlet_feng_ac0parity_exact.{0}
  exists_gf2n_basis_and_primRoot :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.exists_gf2n_basis_and_primRoot
  thm7_5_asymptotic_2_pow_rpow_bounds :=
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_asymptotic_2_pow_rpow_bounds

/-! ## Section 2: Literature & Circuit Bridges (`Smol93`, `CH90`, `BBR94`/`ACC⁰`, `B2Circuit`) -/

section LiteratureBridges

/-- **Smolensky (`1993`) Hilbert-Dimension & `AC⁰[p]` Contrast Bridge:**
Connects `Smol93HilbertDimensionCore.smol93_hilbert_error_lemma`,
`smol93_polyLe_surjective_res_bound`, `Smol93ExactModAndMajDegreeCore.exists_nontrivial_root_of_unity_ext`,
and `Smol93AC0pLinearAlgebraLBTheorem.{ac0pDag_razborov_smolensky_approx, smol93_prob_poly_to_ac0p_modq_circuit_lb}`
directly to Beck–Li's sharper `MOD_q` immunity bound `bl13_thm3_4_modQ_immunity`, the improved
`AC⁰[p]` circuit lower bound `bl13_modQ_ac0p_circuit_lb_beats_smol93` (linear `2q` vs Smolensky's
`4 * 2^{q-2}`), the concrete `n = 1024, q = 7` witness (`> 13/1000 > 1/128`), and the asymptotic
`2^{n^{1/((2+ε)h)}}` `AC⁰[p]`/`AC⁰[⊕]` correlation bounds. -/
theorem bl13_smol93_hilbert_and_ac0p_bridge :
    type_of% @PNP.Smol93HilbertDimensionCore.smol93_hilbert_error_lemma.{0} ∧
    type_of% @PNP.Smol93HilbertDimensionCore.smol93_polyLe_surjective_res_bound.{0} ∧
    type_of% @PNP.Smol93ExactModAndMajDegreeCore.exists_nontrivial_root_of_unity_ext.{0} ∧
    type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.ac0pDag_razborov_smolensky_approx ∧
    type_of% @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_prob_poly_to_ac0p_modq_circuit_lb ∧
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity.{0} ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93 ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_n1024_q7_beats_smol93_witness ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_asymptotic_2_pow_rpow_bounds :=
  ⟨@PNP.Smol93HilbertDimensionCore.smol93_hilbert_error_lemma.{0},
   @PNP.Smol93HilbertDimensionCore.smol93_polyLe_surjective_res_bound.{0},
   @PNP.Smol93ExactModAndMajDegreeCore.exists_nontrivial_root_of_unity_ext.{0},
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.ac0pDag_razborov_smolensky_approx,
   @PNP.Smol93AC0pLinearAlgebraLBTheorem.smol93_prob_poly_to_ac0p_modq_circuit_lb,
   @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity.{0},
   @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93,
   @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_n1024_q7_beats_smol93_witness,
   @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_5_asymptotic_2_pow_rpow_bounds⟩

/-- **Lucas Binomial (`CH90`) & Composite-Modulus `BBR94`/`ACC⁰` Dichotomy Bridge:**
Connects `CH90LucasBinomialAndModPCore.{lucas_step_nat, lucas_choose_prime_pow}` and
`PrimeVsCompositeACC0BarrierAtlas.{or_degree_dichotomy_atlas, prime_vs_composite_acc0_barrier_atlas}`
directly to Beck–Li's composite-modulus reduction (`bl13_lem2_1_composite_mod_reduction`,
`bl13_thm3_4_composite_modm_immunity`), Kronecker-Lucas Lemma 5.1 proof
(`bl13_lem5_1_via_thm5_4_lucas`), and Section 6 symmetric `MOD_q` Lucas-weight lower bounds
(`bl13_lem6_2_lucas_weight_lb`, `bl13_cor6_5_general_n_sym_modQ_lb`). -/
theorem bl13_ch90_lucas_and_bbr94_acc0_bridge :
    type_of% @PNP.CH90LucasBinomialAndModPCore.lucas_step_nat ∧
    type_of% @PNP.CH90LucasBinomialAndModPCore.lucas_choose_prime_pow ∧
    type_of% @PNP.PrimeVsCompositeACC0BarrierAtlas.or_degree_dichotomy_atlas ∧
    type_of% @PNP.PrimeVsCompositeACC0BarrierAtlas.prime_vs_composite_acc0_barrier_atlas ∧
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_lem2_1_composite_mod_reduction ∧
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_composite_modm_immunity ∧
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_via_thm5_4_lucas ∧
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem6_2_lucas_weight_lb ∧
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_5_general_n_sym_modQ_lb :=
  ⟨@PNP.CH90LucasBinomialAndModPCore.lucas_step_nat,
   @PNP.CH90LucasBinomialAndModPCore.lucas_choose_prime_pow,
   @PNP.PrimeVsCompositeACC0BarrierAtlas.or_degree_dichotomy_atlas,
   @PNP.PrimeVsCompositeACC0BarrierAtlas.prime_vs_composite_acc0_barrier_atlas,
   @PNP.BL13ModQIdealImmunityCore.bl13_lem2_1_composite_mod_reduction,
   @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_composite_modm_immunity,
   @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem5_1_via_thm5_4_lucas,
   @PNP.BL13ExactNegModQImmunityTheorem.bl13_lem6_2_lucas_weight_lb,
   @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_5_general_n_sym_modQ_lb⟩

/-- Concrete `7`-gate well-formed full-basis `B_2` circuit computing `mod3Eq` (`|x| % 3 = 0`) on
`n = 4` input bits: encodes `(x₀ + x₁) mod 3` as `(x₀ ∨ x₁, x₀ ∧ x₁)` and `-(x₂ + x₃) mod 3` as
`(x₂ ∨ x₃, x₂ ⊕ x₃)`, then tests bit-pair equality via `XNOR` + `AND`. -/
def mod3Eq4B2Circuit : PNP.NearMaxCircuitAndLinearBounds.B2Circuit where
  varCount := 4
  gates :=
    [ { op := ⟨false, true, true, true⟩, lhs := 0, rhs := 1 },   -- wire 4: x₀ ∨ x₁
      { op := ⟨false, false, false, true⟩, lhs := 0, rhs := 1 }, -- wire 5: x₀ ∧ x₁
      { op := ⟨false, true, true, true⟩, lhs := 2, rhs := 3 },   -- wire 6: x₂ ∨ x₃
      { op := ⟨false, true, true, false⟩, lhs := 2, rhs := 3 },  -- wire 7: x₂ ⊕ x₃
      { op := ⟨true, false, false, true⟩, lhs := 4, rhs := 6 },  -- wire 8: w₄ ↔ w₆
      { op := ⟨true, false, false, true⟩, lhs := 5, rhs := 7 },  -- wire 9: w₅ ↔ w₇
      { op := ⟨false, false, false, true⟩, lhs := 8, rhs := 9 } ] -- wire 10: w₈ ∧ w₉
  out := .wire 10 false

/-- `mod3Eq4B2Circuit` is topologically well-formed, computes `mod3Eq` on all `16` `4`-bit words,
has exact gate count `7`, and satisfies Schnorr's `2n - 3 = 5` `B_2` lower bound. -/
theorem mod3Eq4B2Circuit_computes :
    PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice
      mod3Eq4B2Circuit PNP.NearMaxCircuitAndLinearBounds.mod3Eq 4 ∧
    PNP.NearMaxCircuitAndLinearBounds.HasB2Size
      PNP.NearMaxCircuitAndLinearBounds.mod3Eq 4 7 ∧
    mod3Eq4B2Circuit.size = 7 := by
  have hwf : mod3Eq4B2Circuit.WellFormed := by
    apply PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall (by decide)
    intro i hi
    match i, hi with
    | 0, _ => simp [mod3Eq4B2Circuit]
    | 1, _ => simp [mod3Eq4B2Circuit]
    | 2, _ => simp [mod3Eq4B2Circuit]
    | 3, _ => simp [mod3Eq4B2Circuit]
    | 4, _ => simp [mod3Eq4B2Circuit]
    | 5, _ => simp [mod3Eq4B2Circuit]
    | 6, _ => simp [mod3Eq4B2Circuit]
    | n + 7, h => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 7 n) h
  have hcomp : PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice
      mod3Eq4B2Circuit PNP.NearMaxCircuitAndLinearBounds.mod3Eq 4 := by
    refine ⟨hwf, rfl, fun z hz => ?_⟩
    rcases z with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
    · simp at hz
    · simp at hz
    · simp at hz
    · simp at hz
    · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
    · simp at hz
  exact ⟨hcomp, ⟨mod3Eq4B2Circuit, Nat.le_refl 7, hcomp⟩, rfl⟩

/-- **`B2Circuit` `MOD_3` Gate-Elimination & Constant-Depth `AC⁰[p]` Contrast Bridge:**
Unites `NearMaxCircuitAndLinearBounds.{mod3Eq_inP, b2_gate_elim_two_n_bound}` (`≥ 2n - 3` `B_2`
gates; `5 ≤ mod3Eq4B2Circuit.size = 7` on `n = 4`) with `BL13`'s exponential `AC⁰[p]` lower bound
and exact one-sided modular immunity for `MOD_3`. -/
theorem bl13_b2Circuit_mod3_bridge :
    type_of% @PNP.NearMaxCircuitAndLinearBounds.mod3Eq_inP ∧
    type_of% @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound ∧
    PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice
      mod3Eq4B2Circuit PNP.NearMaxCircuitAndLinearBounds.mod3Eq 4 ∧
    (5 ≤ mod3Eq4B2Circuit.size ∧ mod3Eq4B2Circuit.size = 7) ∧
    type_of% @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_zmod ∧
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity_zmod ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93 := by
  have h4 := mod3Eq4B2Circuit_computes
  have hlb : mod3Eq4B2Circuit.size ≥ 2 * 4 - 3 :=
    PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound 4 mod3Eq4B2Circuit h4.1.1 h4.1
  exact ⟨@PNP.NearMaxCircuitAndLinearBounds.mod3Eq_inP,
   @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound,
   h4.1,
   ⟨hlb, h4.2.2⟩,
   @PNP.BL13ModQIdealImmunityCore.bl13_thm3_4_modQ_immunity_zmod,
   @PNP.BL13ExactNegModQImmunityTheorem.bl13_thm5_2_negModQ_exact_immunity_zmod,
   @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_modQ_ac0p_circuit_lb_beats_smol93⟩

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

private def mod3Zero4Leaf (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide ((x0 + x1 + x2 + x3) % 3 = 0)

private def mod3Nonzero4Leaf (acc : Nat) : Bool :=
  !(mod3Zero4Leaf acc)

private def pairDiff6Leaf (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 32) % 2 = 1)
  let x1 : Bool := decide ((acc / 16) % 2 = 1)
  let x2 : Bool := decide ((acc / 8) % 2 = 1)
  let x3 : Bool := decide ((acc / 4) % 2 = 1)
  let x4 : Bool := decide ((acc / 2) % 2 = 1)
  let x5 : Bool := decide (acc % 2 = 1)
  (x0 != x1) && (x2 != x3) && (x4 != x5)

/-- Constructive `Type 0` Boolean decider on `Word` computing `modQZeroBool 3 4` (`|x| % 3 = 0`). -/
def mod3Zero4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mod3Zero4Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing `modQBool 3 4` (`|x| % 3 ≠ 0`). -/
def mod3Nonzero4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mod3Nonzero4Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing the Theorem 3.4 tight `n = 6, q = 3`
pair-difference witness `(x₀ ≠ x₁) ∧ (x₂ ≠ x₃) ∧ (x₄ ≠ x₅)` (degree `3 = ⌈6/2⌉`, nonzero on
weight-`3` alternating inputs, vanishing whenever `3 ∤ |x|`). -/
def pairDiff6WitnessWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval pairDiff6Leaf 0 6 0 w

/-- Concrete 4-bit assignment embedding `[x₀, x₁, x₂, x₃]` into `Fin 4 → Bool`. -/
def word4Assign (x0 x1 x2 x3 : Bool) : Fin 4 → Bool :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else x3

/-- Concrete 6-bit assignment embedding `[x₀, ..., x₅]` into `Fin 6 → Bool`. -/
def word6Assign (x0 x1 x2 x3 x4 x5 : Bool) : Fin 6 → Bool :=
  fun i =>
    if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2
    else if i.1 = 3 then x3 else if i.1 = 4 then x4 else x5

/-- Kernel-checked `decide` witnesses for Beck–Li (2013):
1. Exact agreement of `mod3Zero4BitWord`, `mod3Eq4B2Circuit.eval`, `mod3Eq`, and `modQZeroBool 3 4`
   on all `16` `4`-bit inputs;
2. Exact agreement of `mod3Nonzero4BitWord` with `modQBool 3 4` on all `16` `4`-bit inputs;
3. Exact Theorem 3.4 tight `n = 6, q = 3` (`2q ∣ n`) witness verification on all `64` `6`-bit
   inputs: `pairDiff6WitnessWord` vanishes on every input with `|x| % 3 ≠ 0` and evaluates to
   `true` on `[true, false, true, false, true, false]`;
4. Direct bundling of the kernel-checked `decide` refutations for Corollary 6.4 (`n = 4, q = 3`),
   Theorem 7.3 (`𝔽_3, n = 3`), and Theorem 7.4 (`n = 6, 8, 10, 12`). -/
theorem bl13_type0_and_decide_witnesses_exact :
    (∀ x0 x1 x2 x3 : Bool,
      mod3Zero4BitWord [x0, x1, x2, x3] =
        PNP.Smol93ExactModAndMajDegreeCore.modQZeroBool 3 4 (word4Assign x0 x1 x2 x3) ∧
      mod3Zero4BitWord [x0, x1, x2, x3] =
        PNP.NearMaxCircuitAndLinearBounds.mod3Eq [x0, x1, x2, x3] ∧
      mod3Eq4B2Circuit.eval [x0, x1, x2, x3] =
        PNP.Smol93ExactModAndMajDegreeCore.modQZeroBool 3 4 (word4Assign x0 x1 x2 x3)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      mod3Nonzero4BitWord [x0, x1, x2, x3] =
        PNP.Smol93ExactModAndMajDegreeCore.modQBool 3 4 (word4Assign x0 x1 x2 x3)) ∧
    (pairDiff6WitnessWord [true, false, true, false, true, false] = true ∧
      ∀ x0 x1 x2 x3 x4 x5 : Bool,
        PNP.Smol93ExactModAndMajDegreeCore.modQZeroBool 3 6
          (word6Assign x0 x1 x2 x3 x4 x5) = false →
        pairDiff6WitnessWord [x0, x1, x2, x3, x4, x5] = false) ∧
    type_of% @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_n4_q3_p2_witness ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_f3_nonzero_as_one_counterexample ∧
    type_of% @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_decide_collision_witnesses := by
  refine ⟨fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_, ⟨by decide, fun x0 x1 x2 x3 x4 x5 => ?_⟩,
    @PNP.BL13ExactNegModQImmunityTheorem.bl13_cor6_4_n4_q3_p2_witness,
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_3_f3_nonzero_as_one_counterexample,
    @PNP.BL13CarletFengAndAC0ParityLBTheorem.bl13_thm7_4_decide_collision_witnesses⟩
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`mod3Zero4BitWord`, `mod3Nonzero4BitWord`, and `pairDiff6WitnessWord` (zero `OracleRAM`). -/
theorem bl13_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Zero4BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mod3Zero4BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [mod3Zero4BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Nonzero4BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mod3Nonzero4BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [mod3Nonzero4BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pairDiff6WitnessWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [pairDiff6WitnessWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [pairDiff6WitnessWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Zero4BitWord w]) :=
    core_bitTreeEval mod3Zero4Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Nonzero4BitWord w]) :=
    core_bitTreeEval mod3Nonzero4Leaf 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pairDiff6WitnessWord w]) :=
    core_bitTreeEval pairDiff6Leaf 0 6 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
    ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

/-- **Unconditional Beck–Li (`2013`) + Literature/Circuit Bridges + `Type 0` + Peano-Free Barriers:**
Combines `BL13OneSidedModDegreePackage`, all three literature/circuit bridges, constructive
`Type 0` clocked deciders and `decide` witnesses, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
Pich's `VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bl13_type0_and_peano_free_barriers_bridge :
    BL13OneSidedModDegreePackage ∧
    type_of% @bl13_smol93_hilbert_and_ac0p_bridge ∧
    type_of% @bl13_ch90_lucas_and_bbr94_acc0_bridge ∧
    type_of% @bl13_b2Circuit_mod3_bridge ∧
    type_of% @bl13_type0_and_decide_witnesses_exact ∧
    type_of% @bl13_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bl13_one_sided_mod_degree_atlas,
   bl13_smol93_hilbert_and_ac0p_bridge,
   bl13_ch90_lucas_and_bbr94_acc0_bridge,
   bl13_b2Circuit_mod3_bridge,
   bl13_type0_and_decide_witnesses_exact,
   bl13_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bl13_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Beck–Li (2013) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BL13OneSidedModDegreePackage`, literature and `B2Circuit` bridges, `Type 0` clocked deciders,
`decide` concrete witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bl13_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BL13OneSidedModDegreePackage ∧
    type_of% @bl13_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bl13_one_sided_mod_degree_atlas,
   bl13_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BL13OneSidedModDegreeAtlas
