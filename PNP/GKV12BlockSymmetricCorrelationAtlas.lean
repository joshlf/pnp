/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKV12SpectralCorrelationCore
import PNP.GKV12BlockVsSymmetricTheorem
import PNP.GKV12SwitchSymmetricAndSearch
import PNP.AH94UniformCircuitAndPolyCore
import PNP.ACCSymPlusBeigelTarui94Atlas
import PNP.AC0ParityLowerBound
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Block-Symmetric, Symmetric, & Switch-Symmetric Correlation Bounds (GKV12)

This unified zero-Mathlib (`PNP.*` only) atlas packages the complete zero-black-box formalization
of Frederic Green, Daniel Kreymer, and Emanuele Viola, *"Block-Symmetric Polynomials Correlate with
Parity Better Than Symmetric"*, *ECCC TR12-160* (2012) and *Computational Complexity* 26 (2017)
(`doi:10.1007/s00037-017-0153-3`), bridges it directly to `AH94` (`lucas_choose_prime_pow`),
`ACCSymPlusBeigelTarui94Atlas` (`btPoly_k2_toda_cubic`, `mod6_acc0_in_symPlus`), and
`AC0ParityLowerBound` (`parityWord`, `AC0Circuit`, `parity_not_in_AC0`), provides constructive
`Type 0` clocked `BinaryMachine` deciders with kernel-checked `decide` witnesses, preserves
Peano-free barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `GKV12` Theorem Atlas (`GKV12BlockSymmetricCorrelationPackage`):**
   - **Module 1 (`GKV12SpectralCorrelationCore`, `§§2–3`, `§7`, App. A):**
     `corrComplex_sym`, `corrComplex_sum_blocks`, `indicator_mod_ne_zero`, repaired Appendix A
     `appA_parity_condCorr_eq_sum` and `appA_p3_q2_condCorr`, inlined Green (1999) Lemma 2.6
     `gkv12_lem2_2_green99`, `sigmaCoeff_eq_zero_of_not_dvd`, Lemma 2.1
     `gkv12_lem2_1_spectral_parity`, `gkv12_eq9_sym_corr_le`, elementary Lemma 3.4
     `gkv12_lem3_4_sym_interpolation`, `choose_prime_pow_periodic_via_ah94`,
     `symPoly_prime_pow_periodic`, composite-modulus period refutations
     `composite_mod_period_refutation` and `p9_d8_period_counterexample`, Theorem 3.1
     `gkv12_thm3_1_betaStar`, `§7` shift-sign guard `gkv12_sec7_shift_sign_guard`, repaired
     Lemma 3.3 `gkv12_lem3_3_p3_D3_repaired`, `gkv12_lem3_3_D_ge_5`, and `gkv12_lem3_3_limit`.
   - **Module 2 (`GKV12BlockVsSymmetricTheorem`, `§§3–4`):**
     `norm_zetaPow_sub_le`, Lemma 3.5 `gkv12_lem3_5_perturbation`, `alpha3_div_alpha1_eq`,
     erratum refutation `gkv12_erratum_E1_refutation` and repaired ratio `gkv12_erratum_E1_repaired`,
     `corrComplex_blockSymPoly`, `gkv12_single_block_boost_D_ge_5`, repaired
     `gkv12_single_block_boost_p3_d2`, **Theorem 1.2** (`gkv12_thm1_2_block_beats_sym`,
     `gkv12_thm1_2_ratio`), Lemma 4.1 `gkv12_lem4_1_deg_p_pow` (anchored on `AH94`),
     **Theorem 1.3** `gkv12_thm1_3_sym_beats_block_prime_pow`, Theorem 4.2
     `gkv12_thm4_2_mod2_vs_mod3`, and **Theorem 1.4** `gkv12_thm1_4_sym_mod2_beats_block_mod3`.
   - **Module 3 (`GKV12SwitchSymmetricAndSearch`, `§§5–7`):**
     `pmCorr_eq_corrComplex`, Lemma 5.3 `gkv12_lem5_3_even_wlog`, Lemma 5.4
     `gkv12_lem5_4_step_equality`, **Theorem 5.2** `gkv12_thm5_2_step_invariance`,
     `symToPM_spec`, `switchSymFromSym_spec`, repaired `p = 3` `ω² A_2` decomposition
     `gkv12_p3_omega_decomp`, elementary Taylor certificates `cos_taylor6_bounds`,
     `sin_taylor7_bounds`, `cosTab18_sound`, `cosIv36_sound`, pure kernel `decide` Table 1 `(4, 3)`
     certificate `gkv12_table1_4_3_cert`, **Theorem 1.5** (`gkv12_thm1_5_general_from_beta_gap`,
     `gkv12_thm1_5_switch_beats_sym_4_3`), **Theorem 7.1** `gkv12_thm7_1_p3_beta_optimal`, and
     exact Table 1 `(2, 3)` optimality `gkv12_table1_2_3_exact`.
2. **Section 2 — Literature & Circuit Bridges (`AH94`, `ACC⁰`/`SYM⁺`, `AC⁰` Parity):**
   - `gkv12_ah94_lucas_and_acc0_symPlus_bridge` and `gkv12_ac0_parity_bridge`.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`parity4BitWord`,
     `gkv12BlockSym4Mod3Word`, `mod3Zero4BitWord`) via `corePolyTimeFn_iff_bmPolyTimeFn` (zero
     `OracleRAM`), verified via kernel-checked `decide`, alongside Peano-free 4-barriers.
4. **Section 4 — Isolated Peano-Consistent Capstone (`gkv12_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.GKV12BlockSymmetricCorrelationAtlas

/-! ## Section 1: Unified `GKV12` Package & Atlas Capstone -/

/-- Complete formalized package of Green–Kreymer–Viola (2012/2017, *ECCC TR12-160*,
`doi:10.1007/s00037-017-0153-3`), uniting all zero-black-box spectral, block-symmetric vs.
symmetric, switch-symmetric, Table 1 certified search, and `p = 3` optimality theorems from
Modules 1–3. -/
structure GKV12BlockSymmetricCorrelationPackage : Prop where
  -- Module 1 (`GKV12SpectralCorrelationCore`):
  corrComplex_sym :
    type_of% @PNP.GKV12SpectralCorrelationCore.corrComplex_sym
  corrComplex_sum_blocks :
    type_of% @PNP.GKV12SpectralCorrelationCore.corrComplex_sum_blocks
  indicator_mod_ne_zero :
    type_of% @PNP.GKV12SpectralCorrelationCore.indicator_mod_ne_zero
  appA_parity_condCorr_eq_sum :
    type_of% @PNP.GKV12SpectralCorrelationCore.appA_parity_condCorr_eq_sum
  appA_p3_q2_condCorr :
    type_of% @PNP.GKV12SpectralCorrelationCore.appA_p3_q2_condCorr
  lem2_2_green99 :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem2_2_green99
  sigmaCoeff_eq_zero_of_not_dvd :
    type_of% @PNP.GKV12SpectralCorrelationCore.sigmaCoeff_eq_zero_of_not_dvd
  lem2_1_spectral_parity :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem2_1_spectral_parity
  eq9_sym_corr_le :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_eq9_sym_corr_le
  lem3_4_sym_interpolation :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_4_sym_interpolation
  choose_prime_pow_periodic_via_ah94 :
    type_of% @PNP.GKV12SpectralCorrelationCore.choose_prime_pow_periodic_via_ah94
  symPoly_prime_pow_periodic :
    type_of% @PNP.GKV12SpectralCorrelationCore.symPoly_prime_pow_periodic
  composite_mod_period_refutation :
    type_of% @PNP.GKV12SpectralCorrelationCore.composite_mod_period_refutation
  p9_d8_period_counterexample :
    type_of% @PNP.GKV12SpectralCorrelationCore.p9_d8_period_counterexample
  thm3_1_betaStar :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_thm3_1_betaStar
  sec7_shift_sign_guard :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_sec7_shift_sign_guard
  lem3_3_p3_D3_repaired :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_p3_D3_repaired
  lem3_3_D_ge_5 :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_D_ge_5
  lem3_3_limit :
    type_of% @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_limit
  -- Module 2 (`GKV12BlockVsSymmetricTheorem`):
  norm_zetaPow_sub_le :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.norm_zetaPow_sub_le
  lem3_5_perturbation :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem3_5_perturbation
  alpha3_div_alpha1_eq :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.alpha3_div_alpha1_eq
  erratum_E1_refutation :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_erratum_E1_refutation
  erratum_E1_repaired :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_erratum_E1_repaired
  corrComplex_blockSymPoly :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.corrComplex_blockSymPoly
  single_block_boost_D_ge_5 :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_single_block_boost_D_ge_5
  single_block_boost_p3_d2 :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_single_block_boost_p3_d2
  thm1_2_block_beats_sym :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_block_beats_sym
  thm1_2_ratio :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_ratio
  lem4_1_deg_p_pow :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem4_1_deg_p_pow
  thm1_3_sym_beats_block_prime_pow :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_3_sym_beats_block_prime_pow
  thm4_2_mod2_vs_mod3 :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm4_2_mod2_vs_mod3
  thm1_4_sym_mod2_beats_block_mod3 :
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_4_sym_mod2_beats_block_mod3
  -- Module 3 (`GKV12SwitchSymmetricAndSearch`):
  pmCorr_eq_corrComplex :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.pmCorr_eq_corrComplex
  lem5_3_even_wlog :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_lem5_3_even_wlog
  lem5_4_step_equality :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_lem5_4_step_equality
  thm5_2_step_invariance :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm5_2_step_invariance
  symToPM_spec :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.symToPM_spec
  switchSymFromSym_spec :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.switchSymFromSym_spec
  p3_omega_decomp :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_p3_omega_decomp
  cos_taylor6_bounds :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.cos_taylor6_bounds
  sin_taylor7_bounds :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.sin_taylor7_bounds
  cosTab18_sound :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.cosTab18_sound
  cosIv36_sound :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.cosIv36_sound
  table1_4_3_cert :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_4_3_cert
  thm1_5_general_from_beta_gap :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_general_from_beta_gap
  thm1_5_switch_beats_sym_4_3 :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_switch_beats_sym_4_3
  thm7_1_p3_beta_optimal :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm7_1_p3_beta_optimal
  table1_2_3_exact :
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_2_3_exact

/-- Master witness of `GKV12BlockSymmetricCorrelationPackage`: complete zero-placeholder,
zero-black-box formalization of Green–Kreymer–Viola (2012/2017) using standard Lean axioms only. -/
theorem gkv12_block_symmetric_correlation_atlas : GKV12BlockSymmetricCorrelationPackage where
  corrComplex_sym := @PNP.GKV12SpectralCorrelationCore.corrComplex_sym
  corrComplex_sum_blocks := @PNP.GKV12SpectralCorrelationCore.corrComplex_sum_blocks
  indicator_mod_ne_zero := @PNP.GKV12SpectralCorrelationCore.indicator_mod_ne_zero
  appA_parity_condCorr_eq_sum := @PNP.GKV12SpectralCorrelationCore.appA_parity_condCorr_eq_sum
  appA_p3_q2_condCorr := @PNP.GKV12SpectralCorrelationCore.appA_p3_q2_condCorr
  lem2_2_green99 := @PNP.GKV12SpectralCorrelationCore.gkv12_lem2_2_green99
  sigmaCoeff_eq_zero_of_not_dvd := @PNP.GKV12SpectralCorrelationCore.sigmaCoeff_eq_zero_of_not_dvd
  lem2_1_spectral_parity := @PNP.GKV12SpectralCorrelationCore.gkv12_lem2_1_spectral_parity
  eq9_sym_corr_le := @PNP.GKV12SpectralCorrelationCore.gkv12_eq9_sym_corr_le
  lem3_4_sym_interpolation := @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_4_sym_interpolation
  choose_prime_pow_periodic_via_ah94 :=
    @PNP.GKV12SpectralCorrelationCore.choose_prime_pow_periodic_via_ah94
  symPoly_prime_pow_periodic := @PNP.GKV12SpectralCorrelationCore.symPoly_prime_pow_periodic
  composite_mod_period_refutation :=
    @PNP.GKV12SpectralCorrelationCore.composite_mod_period_refutation
  p9_d8_period_counterexample := @PNP.GKV12SpectralCorrelationCore.p9_d8_period_counterexample
  thm3_1_betaStar := @PNP.GKV12SpectralCorrelationCore.gkv12_thm3_1_betaStar
  sec7_shift_sign_guard := @PNP.GKV12SpectralCorrelationCore.gkv12_sec7_shift_sign_guard
  lem3_3_p3_D3_repaired := @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_p3_D3_repaired
  lem3_3_D_ge_5 := @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_D_ge_5
  lem3_3_limit := @PNP.GKV12SpectralCorrelationCore.gkv12_lem3_3_limit
  norm_zetaPow_sub_le := @PNP.GKV12BlockVsSymmetricTheorem.norm_zetaPow_sub_le
  lem3_5_perturbation := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem3_5_perturbation
  alpha3_div_alpha1_eq := @PNP.GKV12BlockVsSymmetricTheorem.alpha3_div_alpha1_eq
  erratum_E1_refutation := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_erratum_E1_refutation
  erratum_E1_repaired := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_erratum_E1_repaired
  corrComplex_blockSymPoly := @PNP.GKV12BlockVsSymmetricTheorem.corrComplex_blockSymPoly
  single_block_boost_D_ge_5 := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_single_block_boost_D_ge_5
  single_block_boost_p3_d2 := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_single_block_boost_p3_d2
  thm1_2_block_beats_sym := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_block_beats_sym
  thm1_2_ratio := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_ratio
  lem4_1_deg_p_pow := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem4_1_deg_p_pow
  thm1_3_sym_beats_block_prime_pow :=
    @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_3_sym_beats_block_prime_pow
  thm4_2_mod2_vs_mod3 := @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm4_2_mod2_vs_mod3
  thm1_4_sym_mod2_beats_block_mod3 :=
    @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_4_sym_mod2_beats_block_mod3
  pmCorr_eq_corrComplex := @PNP.GKV12SwitchSymmetricAndSearch.pmCorr_eq_corrComplex
  lem5_3_even_wlog := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_lem5_3_even_wlog
  lem5_4_step_equality := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_lem5_4_step_equality
  thm5_2_step_invariance := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm5_2_step_invariance
  symToPM_spec := @PNP.GKV12SwitchSymmetricAndSearch.symToPM_spec
  switchSymFromSym_spec := @PNP.GKV12SwitchSymmetricAndSearch.switchSymFromSym_spec
  p3_omega_decomp := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_p3_omega_decomp
  cos_taylor6_bounds := @PNP.GKV12SwitchSymmetricAndSearch.cos_taylor6_bounds
  sin_taylor7_bounds := @PNP.GKV12SwitchSymmetricAndSearch.sin_taylor7_bounds
  cosTab18_sound := @PNP.GKV12SwitchSymmetricAndSearch.cosTab18_sound
  cosIv36_sound := @PNP.GKV12SwitchSymmetricAndSearch.cosIv36_sound
  table1_4_3_cert := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_4_3_cert
  thm1_5_general_from_beta_gap :=
    @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_general_from_beta_gap
  thm1_5_switch_beats_sym_4_3 :=
    @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_switch_beats_sym_4_3
  thm7_1_p3_beta_optimal := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm7_1_p3_beta_optimal
  table1_2_3_exact := @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_2_3_exact

/-! ## Section 2: Literature & Circuit Bridges (`AH94`, `ACC⁰`/`SYM⁺`, `AC⁰` Parity) -/

section LiteratureBridges

/-- **Allender–Hertrampf (`1994`) Lucas Binomial & Beigel–Tarui (`1994`) `ACC⁰ ⊆ SYM⁺` Bridge:**
Connects `AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow` and
`ACCSymPlusBeigelTarui94Atlas.{btPoly_k2_toda_cubic, mod6_acc0_in_symPlus}` directly to `GKV12`'s
prime-power binomial periodicity (`choose_prime_pow_periodic_via_ah94`), the Lucas-sharp `d = p^t`
collapse (`gkv12_lem4_1_deg_p_pow`), exponential block-symmetric vs. symmetric separation
(`gkv12_thm1_2_block_beats_sym`), and complementary large-block symmetric optimality
(`gkv12_thm1_3_sym_beats_block_prime_pow`, `gkv12_thm1_4_sym_mod2_beats_block_mod3`). -/
theorem gkv12_ah94_lucas_and_acc0_symPlus_bridge :
    type_of% @PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow ∧
    type_of% @PNP.ACCSymPlusBeigelTarui94Atlas.btPoly_k2_toda_cubic ∧
    type_of% @PNP.ACCSymPlusBeigelTarui94Atlas.mod6_acc0_in_symPlus ∧
    type_of% @PNP.GKV12SpectralCorrelationCore.choose_prime_pow_periodic_via_ah94 ∧
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem4_1_deg_p_pow ∧
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_block_beats_sym ∧
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_3_sym_beats_block_prime_pow ∧
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_4_sym_mod2_beats_block_mod3 :=
  ⟨@PNP.AH94UniformCircuitAndPolyCore.lucas_choose_prime_pow,
   @PNP.ACCSymPlusBeigelTarui94Atlas.btPoly_k2_toda_cubic,
   @PNP.ACCSymPlusBeigelTarui94Atlas.mod6_acc0_in_symPlus,
   @PNP.GKV12SpectralCorrelationCore.choose_prime_pow_periodic_via_ah94,
   @PNP.GKV12BlockVsSymmetricTheorem.gkv12_lem4_1_deg_p_pow,
   @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_block_beats_sym,
   @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_3_sym_beats_block_prime_pow,
   @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_4_sym_mod2_beats_block_mod3⟩

/-- **`AC⁰` Parity Lower Bound & Modular Polynomial Correlation Bridge:**
Unites `AC0ParityLowerBound.parity_not_in_AC0` (showing `PARITY` escapes polynomial-size
constant-depth `AC⁰` circuits) with `GKV12`'s exact Appendix A conditional-correlation reduction
(`appA_parity_condCorr_eq_sum`, `appA_p3_q2_condCorr`), exponential block-symmetric vs. symmetric
separation (`gkv12_thm1_2_ratio`), and degree-`4` mod `3` switch-symmetric separation
(`gkv12_thm1_5_switch_beats_sym_4_3`). -/
theorem gkv12_ac0_parity_bridge :
    type_of% @PNP.AC0ParityLowerBound.parity_not_in_AC0 ∧
    type_of% @PNP.GKV12SpectralCorrelationCore.appA_parity_condCorr_eq_sum ∧
    type_of% @PNP.GKV12SpectralCorrelationCore.appA_p3_q2_condCorr ∧
    type_of% @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_ratio ∧
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_switch_beats_sym_4_3 :=
  ⟨@PNP.AC0ParityLowerBound.parity_not_in_AC0,
   @PNP.GKV12SpectralCorrelationCore.appA_parity_condCorr_eq_sum,
   @PNP.GKV12SpectralCorrelationCore.appA_p3_q2_condCorr,
   @PNP.GKV12BlockVsSymmetricTheorem.gkv12_thm1_2_ratio,
   @PNP.GKV12SwitchSymmetricAndSearch.gkv12_thm1_5_switch_beats_sym_4_3⟩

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

private def parity4Leaf (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide ((x0 + x1 + x2 + x3) % 2 = 1)

private def gkv12BlockSym4Leaf (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  let b1 : Nat := (1 + 2 * (x0 + x1) + 2 * (x0 * x1)) % 3
  let b2 : Nat := (1 + 2 * (x2 + x3) + 2 * (x2 * x3)) % 3
  decide ((b1 + b2) % 3 ≠ 0)

private def mod3Zero4Leaf (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide ((x0 + x1 + x2 + x3) % 3 = 0)

/-- Constructive `Type 0` Boolean decider on `Word` computing `4`-bit parity (`|x| % 2 = 1`). -/
def parity4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval parity4Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing the `n = 4, d = 2, p = 3`
`2`-block-symmetric witness `(1 + 2 e_1 + 2 e_2)(x_0, x_1) + (1 + 2 e_1 + 2 e_2)(x_2, x_3) ≢ 0 (mod 3)`. -/
def gkv12BlockSym4Mod3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval gkv12BlockSym4Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing `4`-bit `Mod_3` (`|x| % 3 = 0`). -/
def mod3Zero4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval mod3Zero4Leaf 0 4 0 w

/-- Concrete `4`-bit assignment embedding `[x₀, x₁, x₂, x₃]` into `Fin 4 → Bool`. -/
def word4Assign (x0 x1 x2 x3 : Bool) : Fin 4 → Bool :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else x3

/-- Concrete `n = 4, d = 2` `2`-block-symmetric polynomial `B` (`blocks = [(2, (1, 2, 2)), (2, (1, 2, 2))]`),
instantiating the optimal repaired even-block `p = D = 3` construction on `4` variables. -/
def gkv12BlockSym4Witness : PNP.GKV12BlockVsSymmetricTheorem.BlockSymPoly 4 2 where
  blocks :=
    let c2 : Fin 3 → Int := fun j => if j.1 = 0 then 1 else 2
    [(2, c2), (2, c2)]
  sum_sizes := rfl

/-- Kernel-checked `decide` witnesses for Green–Kreymer–Viola (2012/2017):
1. Exact agreement of `parity4BitWord`, `AC0ParityLowerBound.parityWord`, and
   `decide (hammingWeight ... % 2 = 1)` across all `16` `4`-bit inputs;
2. Exact agreement of `gkv12BlockSym4Mod3Word` with
   `decide (gkv12BlockSym4Witness.eval ... % 3 ≠ 0)` across all `16` `4`-bit inputs;
3. Exact agreement of `mod3Zero4BitWord` with `decide (hammingWeight ... % 3 = 0)` on all `16`
   `4`-bit inputs;
4. Direct bundling of the composite-modulus period counterexample `p9_d8_period_counterexample`
   and the exhaustive `81 × 18` Table 1 `(4, 3)` kernel certificate `gkv12_table1_4_3_cert`. -/
theorem gkv12_type0_and_decide_witnesses_exact :
    (∀ x0 x1 x2 x3 : Bool,
      parity4BitWord [x0, x1, x2, x3] = PNP.AC0ParityLowerBound.parityWord [x0, x1, x2, x3] ∧
      parity4BitWord [x0, x1, x2, x3] =
        decide (PNP.GKV12SpectralCorrelationCore.hammingWeight (word4Assign x0 x1 x2 x3) % 2 = 1)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      gkv12BlockSym4Mod3Word [x0, x1, x2, x3] =
        decide (gkv12BlockSym4Witness.eval (word4Assign x0 x1 x2 x3) % 3 ≠ 0)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      mod3Zero4BitWord [x0, x1, x2, x3] =
        decide (PNP.GKV12SpectralCorrelationCore.hammingWeight (word4Assign x0 x1 x2 x3) % 3 = 0)) ∧
    type_of% @PNP.GKV12SpectralCorrelationCore.p9_d8_period_counterexample ∧
    type_of% @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_4_3_cert := by
  refine ⟨fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_,
    @PNP.GKV12SpectralCorrelationCore.p9_d8_period_counterexample,
    @PNP.GKV12SwitchSymmetricAndSearch.gkv12_table1_4_3_cert⟩
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`parity4BitWord`, `gkv12BlockSym4Mod3Word`, and `mod3Zero4BitWord` (zero `OracleRAM`). -/
theorem gkv12_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [parity4BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [parity4BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gkv12BlockSym4Mod3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gkv12BlockSym4Mod3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gkv12BlockSym4Mod3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Zero4BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mod3Zero4BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [mod3Zero4BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4BitWord w]) :=
    core_bitTreeEval parity4Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gkv12BlockSym4Mod3Word w]) :=
    core_bitTreeEval gkv12BlockSym4Leaf 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mod3Zero4BitWord w]) :=
    core_bitTreeEval mod3Zero4Leaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
    ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

/-- **Unconditional GKV12 + Literature/Circuit Bridges + `Type 0` + Peano-Free Barriers:**
Combines `GKV12BlockSymmetricCorrelationPackage`, both literature/circuit bridges, constructive
`Type 0` clocked deciders and `decide` witnesses, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
Pich's `VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem gkv12_type0_and_peano_free_barriers_bridge :
    GKV12BlockSymmetricCorrelationPackage ∧
    type_of% @gkv12_ah94_lucas_and_acc0_symPlus_bridge ∧
    type_of% @gkv12_ac0_parity_bridge ∧
    type_of% @gkv12_type0_and_decide_witnesses_exact ∧
    type_of% @gkv12_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨gkv12_block_symmetric_correlation_atlas,
   gkv12_ah94_lucas_and_acc0_symPlus_bridge,
   gkv12_ac0_parity_bridge,
   gkv12_type0_and_decide_witnesses_exact,
   gkv12_type0_words_clocked_polytime,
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

/-- **Isolated Peano-Consistent Capstone (`gkv12_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Green–Kreymer–Viola (2012/2017) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`GKV12BlockSymmetricCorrelationPackage`, literature/circuit bridges, `Type 0` clocked deciders,
`decide` concrete witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem gkv12_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GKV12BlockSymmetricCorrelationPackage ∧
    type_of% @gkv12_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨gkv12_block_symmetric_correlation_atlas,
   gkv12_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GKV12BlockSymmetricCorrelationAtlas
