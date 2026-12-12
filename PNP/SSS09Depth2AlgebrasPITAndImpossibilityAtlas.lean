/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SSS09UpperTriangDepth2PITCore
import PNP.SSS09CommAlgebraLocalDecompPITCore
import PNP.SSS09Depth2MatrixImpossibilityTheorem
import PNP.Depth3IdentityTestingKS07Atlas
import PNP.ConstantRegisterAlgebraicBC92Atlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: The Power of Depth 2 Circuits over Algebras (`SSS '09`)

This synthesis atlas unifies the complete zero-black-box Lean 4 formalization of
Chandan Saha, Ramprasad Saptharishi, and Nitin Saxena,
*"The Power of Depth 2 Circuits over Algebras"*,
*FSTTCS 2009* (`doi:10.4230/LIPIcs.FSTTCS.2009.2333`) /
`arXiv:0904.2058v1` (`doi:10.48550/arXiv.0904.2058`) / *ECCC* `TR09-036`,
imports **zero** `Mathlib` modules directly (`PNP.*` only), keeps every depth-2 algebra `PIT`,
local commutative decomposition, `U_2(F)` and degree-restricted `M_2(F)` impossibility theorem,
`KS07` / `BC92` cross-paper synthesis, `Type 0` clocked `BinaryMachine` decider, and four-barrier
bridge strictly Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
exclusively to the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Computable `decide` Witnesses (`ZMod 2` / `ZMod 3`), `[SSS09-E1..E6]` Repairs,
   & `U_2(F)` vs `KS07` / `M_2(F)` vs `M_3(F)` (`BC92`) Structural Synthesis:**
   - Verifies concrete finite arithmetic and matrix witnesses over `ZMod 2`, `ZMod 3`, and `Nat` by
     `decide` (`sss09_zmod2_zmod3_computable_decide_witnesses`), covering noncommutativity of
     `U_2(𝔽₂)` / `U_2(𝔽₃)`, `[SSS09-E1b]` ceiling-bound sharpness `4^{⌈log₂ s⌉} < 4 s²`,
     non-ACF `𝔽₂` / `𝔽₃` quadratic irreducibility (`[SSS09-E2a]`), idempotent vs nilpotent traps
     (`[SSS09-E2b, E2c]`), `R_{s,d}` dimensions (`[SSS09-E3]`), `d_k = 0` top-right survival
     (`[SSS09-E4]`), and `c₁ = 0` column-swap normal form over `𝔽₃` (`[SSS09-E5a]`).
   - Bundles all proof-level `[SSS09-E1..E6]` counterexamples, repairs, and multi-field
     (`ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 5`) witnesses (`sss09_all_errata_and_multifield_witnesses`).
   - Proves the cross-paper structural contrast (`sss09_width2_vs_width3_and_ks07_contrast`),
     connecting `U_2(F)` / planar width-2 ABP `PIT` to `Depth3IdentityTestingKS07Atlas` and
     contrasting `U_2(F)` & degree-restricted `M_2(F)` impossibility against Ben-Or–Cleve
     `M_3(F)` / `SL_3(𝔽₂)` universality (`ConstantRegisterAlgebraicBC92Atlas`).
2. **Section 2 — Peano-Free Master Package (`SSS09Depth2AlgebrasPackage` &
   `sss09_depth2_algebras_grand_atlas`):**
   - Packages every core theorem across `PNP.SSS09UpperTriangDepth2PITCore`,
     `PNP.SSS09CommAlgebraLocalDecompPITCore`, `PNP.SSS09Depth2MatrixImpossibilityTheorem`, and
     Section 1 of this atlas into a single zero-black-box, Peano-free `Prop` record.
3. **Section 3 — Constructive `Type 0` Clocked `BinaryMachine` Deciders & Peano-Free Four-Barrier
   Synthesis:**
   - Constructs explicit `Type 0` clocked `BinaryMachine` deciders (`u2ActiveGateFilterBitWord` and
     `f2Idempotent2x2BitWord`) proved in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
     `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, and bridges to `KS07`, `BC92`,
     `NaturalProofsBarrier`, `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis` (all Peano-free).
4. **Section 4 — Isolated Peano-Consistent Capstone (`sss09_depth2_algebras_grand_capstone`):**
   - Sole theorem in the four-module `SSS09` suite assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.SSS09Depth2AlgebrasPITAndImpossibilityAtlas

open scoped BigOperators
open Matrix
open PNP.KS07Depth3
open PNP.MultilinearFormulaAndLogProdCore
open PNP.ConstantRegisterAlgebraicBC92Atlas
open PNP.SSS09UpperTriangDepth2PITCore
open PNP.SSS09CommAlgebraLocalDecompPITCore
open PNP.SSS09Depth2MatrixImpossibilityTheorem

/-! ## Section 1: Computable `ZMod 2`/`ZMod 3` Witnesses, `[SSS09-E1..E6]`, & `KS07`/`BC92` Contrasts -/

/-- **Computable `decide` Arithmetic & Matrix Witnesses over `ZMod 2`, `ZMod 3`, & `Nat`
(`sss09_zmod2_zmod3_computable_decide_witnesses`):**
Kernel-checked finite computations exercising every `[SSS09-E1..E6]` mechanism:
1. `U_2(𝔽₂)` and `U_2(𝔽₃)` noncommutativity (`A * B ≠ B * A`);
2. `[SSS09-E1b]` ceiling sharpness `4^{⌈log₂ 3⌉} = 16 > 3²`, `4^{⌈log₂ 5⌉} = 64 < 4 · 5²`, and
   symmetric-diagonal linear-size advantage `symDiagGateLen true 3 4 = 10`, `3 * 10 < 16 * 10`;
3. `[SSS09-E2a, E2b]` non-ACF irreducibility of `x² + x + 1` over `ZMod 2` and `x² + 1` over
   `ZMod 3`, alongside `𝔽₂ × 𝔽₂` nontrivial idempotent splitting and `2 × 2` nilpotent matrix square;
4. `[SSS09-E3]` `R_{s,d}` dimension formula `s(d - 1) + 2` at `(3, 2)` (`5`) and `(2, 4)` (`8`),
   plus `sss09CommAlgPITOps` quantitative witnesses;
5. `[SSS09-E4, E5a]` concrete `ZMod 2` `d_k = 0` upper-triangular product and `ZMod 3` `c₁ = 0`
   column-swap normal form `[[0, 2], [1, 2]] * [[0, 1], [2, 0]] = [[1, 0], [1, 1]]`. -/
theorem sss09_zmod2_zmod3_computable_decide_witnesses :
    (((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 1] ≠
        !![0, 1; 0, 1] * !![1, 0; 0, 0]) ∧
      ((!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![2, 1; 0, 1] ≠
        !![2, 1; 0, 1] * !![1, 1; 0, 2])) ∧
    (4 ^ Nat.clog 2 3 = 16 ∧ 3 ^ 2 < 4 ^ Nat.clog 2 3 ∧
      4 ^ Nat.clog 2 5 = 64 ∧ 64 < 4 * 5 ^ 2 ∧
      symDiagGateLen false 3 4 = 7 ∧ symDiagGateLen true 3 4 = 10 ∧
      3 * symDiagGateLen true 3 4 < 4 ^ Nat.clog 2 3 * 10) ∧
    ((∀ a : ZMod 2, a * a + a + 1 ≠ 0) ∧ (∀ a : ZMod 3, a * a + 1 ≠ 0) ∧
      ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![1, 0; 0, 0] = !![1, 0; 0, 0]) ∧
      ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 0, 0] = 0)) ∧
    (3 * (2 - 1) + 2 = 5 ∧ 2 * (4 - 1) + 2 = 8 ∧
      0 < sss09CommAlgPITOps 2 3 2 ∧ 0 < sss09CommAlgPITOps 3 4 3) ∧
    (((!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![1, 1; 0, 1] = !![0, 1; 0, 1]) ∧
      ((!![0, 2; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 3)) * !![0, 1; 2, 0] = !![1, 0; 1, 1]) ∧
      3 - 1 = 2 ∧ 6 - 1 = 5) := by
  decide

/-- **Bundled Proof-Level `[SSS09-E1..E6]` Errata Repairs & Multi-Field Witnesses
(`sss09_all_errata_and_multifield_witnesses`):**
Collects every concrete counterexample, sharpness proof, and multi-field (`ℚ`, `ZMod 2`, `ZMod 3`,
`ZMod 5`) instantiation across all three core modules:
- `[SSS09-E1a, E1b, E6]`: raw zero-factor collapse witnesses, `4^{⌈log₂ s⌉}` ceiling sharpness,
  `< 4 s²` bound, and multi-field `U_2(F)` witnesses (`ℚ`, `ZMod 2`, `ZMod 3`, `ZMod 5`);
- `[SSS09-E2a, E2b, E2c]`: `F2Field4 × F2Trunc3` non-ACF Fitting split, nilpotent/unit traps, and
  char-free `t^{m - 1} ≠ 0` nilpotency sharpness over `ℚ`, `ZMod 2`, `ZMod 3`;
- `[SSS09-E3a, E3b]`: `s = 1` unguarded ideal degeneracy (`rawIdealRsd F 1 d = ⊥`) and decoupled
  `s ≠ d` witnesses (`LocalRsdSucc F 3 1`, `LocalRsdSucc F 2 3`);
- `[SSS09-E4, E5a, E5b]`: `d_k = 0` vanishing-diagonal `U_2` witness, `c₁ = 0` column-swap matrix
  identity, and `[f]_d` robustness-drop witness. -/
theorem sss09_all_errata_and_multifield_witnesses :
    type_of% @sss09_e1a_depth1_zero_factor_collapse ∧
    type_of% @sss09_e1a_depth2_three_gate_collapse ∧
    type_of% @sss09_e1b_clog_four_pow_sharpness ∧
    type_of% @four_pow_clog_lt_four_sq ∧
    type_of% @sss09_core1_multi_field_witnesses ∧
    type_of% @sss09_e2a_f2_non_acf_fitting_witness ∧
    type_of% @sss09_e2b_nilpotent_and_unit_traps ∧
    type_of% @sss09_e2c_nilpotency_sharp.{0} ∧
    type_of% @sss09_e3a_s1_rawIdeal_eq_bot ∧
    type_of% @sss09_e3b_decoupled_s_ne_d_witness ∧
    type_of% @sss09_e4_dk_zero_witness ∧
    type_of% @sss09_e5_colswap_and_robdrop_witnesses :=
  ⟨@sss09_e1a_depth1_zero_factor_collapse,
   @sss09_e1a_depth2_three_gate_collapse,
   sss09_e1b_clog_four_pow_sharpness,
   @four_pow_clog_lt_four_sq,
   @sss09_core1_multi_field_witnesses,
   sss09_e2a_f2_non_acf_fitting_witness,
   sss09_e2b_nilpotent_and_unit_traps,
   @sss09_e2c_nilpotency_sharp.{0},
   @sss09_e3a_s1_rawIdeal_eq_bot,
   @sss09_e3b_decoupled_s_ne_d_witness,
   @sss09_e4_dk_zero_witness,
   sss09_e5_colswap_and_robdrop_witnesses⟩

/-- **Cross-Paper Structural Synthesis (`sss09_width2_vs_width3_and_ks07_contrast`):**
Unites the two fundamental structural connections of Saha–Saptharishi–Saxena (2009):
1. **`U_2(F)` & Planar Width-2 ABP `PIT` ↔ `KS07` Depth-3 `PIT`:** Pairs the bidirectional
   `ΣΠΣ ↔ U_2(F)` reductions (`theorem1_4_depth3_to_u2_pit`, `theorem1_4_u2_to_depth3_pit`),
   planar width-2 ABP equivalence (`corollary1_5_depth3_to_planar_width2_abp_pit`), and `KS07`
   `U_2(F)` identity tester (`u2_pit_via_ks07`) with `KS07Depth3.ks07_four_pillar_atlas`,
   `KS07Depth3.ks07_small_fanin_atlas`, and `Depth3Circuit.ks07_depth4_transfer`;
2. **Sharp Width-2 (`U_2(F)` / Degree-Restricted `M_2(F)`) Impossibility vs Width-3 (`M_3(F)` /
   `SL_3(𝔽₂)`) Ben-Or–Cleve Universality:** Pairs char-free `U_2(F)` impossibility for `Q_6`,
   `det_3`, `perm_3` (`corollary4_1_q2m_u2_impossibility`, `corollary4_1_det_perm_u2_impossibility`)
   and degree-restricted `M_2(F)` impossibility for `Q_{12}`, `det_6`, `perm_6`
   (`theorem4_3_q12_det_perm_m2_impossibility`) — including concrete instantiations over `ZMod 2`
   and `ℚ` — with Ben-Or–Cleve's `M_3(F)` / `SL_3(𝔽₂)` universality and `2`-register impossibility
   (`ConstantRegisterAlgebraicBC92Atlas.ben_or_cleve_atlas`, `ncFormula_to_threeRegSLP`,
   `threeRegSLP_to_ncFormula`, `boolean_formula_to_poly_sl3_f2_program`). -/
theorem sss09_width2_vs_width3_and_ks07_contrast :
    type_of% @theorem1_4_depth3_to_u2_pit ∧
    type_of% @theorem1_4_u2_to_depth3_pit ∧
    type_of% @corollary1_5_depth3_to_planar_width2_abp_pit ∧
    type_of% @u2_pit_via_ks07 ∧
    type_of% @PNP.KS07Depth3.ks07_four_pillar_atlas ∧
    type_of% @PNP.KS07Depth3.ks07_small_fanin_atlas ∧
    type_of% @PNP.KS07Depth3.Depth3Circuit.ks07_depth4_transfer ∧
    (∀ (D : Depth2U2Circuit (ZMod 2) 6) (i j : Fin 2), evalU2 D i j ≠ q2mPoly (ZMod 2) 3) ∧
    (∀ (D : Depth2U2Circuit (ZMod 2) 9) (i j : Fin 2), evalU2 D i j ≠ detPoly (ZMod 2) 3) ∧
    (∀ (D : Depth2Mat2Circuit (ZMod 2) 12), HasSuffixDegLE 2 D →
      ∀ i j : Fin 2, evalM2 D i j ≠ q2mPoly (ZMod 2) 6) ∧
    (∀ (D : Depth2Mat2Circuit ℚ 36), HasSuffixDegLE 6 D →
      ∀ i j : Fin 2, evalM2 D i j ≠ detPoly ℚ 6) ∧
    type_of% @PNP.ConstantRegisterAlgebraicBC92Atlas.ben_or_cleve_atlas.{0, 0} ∧
    type_of% @PNP.ConstantRegisterAlgebraicBC92Atlas.ncFormula_to_threeRegSLP.{0} ∧
    type_of% @PNP.ConstantRegisterAlgebraicBC92Atlas.threeRegSLP_to_ncFormula.{0} ∧
    type_of% @PNP.ConstantRegisterAlgebraicBC92Atlas.boolean_formula_to_poly_sl3_f2_program :=
  ⟨@theorem1_4_depth3_to_u2_pit,
   @theorem1_4_u2_to_depth3_pit,
   @corollary1_5_depth3_to_planar_width2_abp_pit,
   @u2_pit_via_ks07,
   @PNP.KS07Depth3.ks07_four_pillar_atlas,
   @PNP.KS07Depth3.ks07_small_fanin_atlas,
   @PNP.KS07Depth3.Depth3Circuit.ks07_depth4_transfer,
   (corollary4_1_q2m_u2_impossibility (ZMod 2) (m := 3) (by omega)).2,
   (corollary4_1_det_perm_u2_impossibility (ZMod 2) (n := 3) (by omega)).2.2.1,
   (theorem4_3_q12_det_perm_m2_impossibility (ZMod 2) (n := 6) (by omega)).1,
   (theorem4_3_q12_det_perm_m2_impossibility ℚ (n := 6) (by omega)).2.1,
   @PNP.ConstantRegisterAlgebraicBC92Atlas.ben_or_cleve_atlas.{0, 0},
   @PNP.ConstantRegisterAlgebraicBC92Atlas.ncFormula_to_threeRegSLP.{0},
   @PNP.ConstantRegisterAlgebraicBC92Atlas.threeRegSLP_to_ncFormula.{0},
   @PNP.ConstantRegisterAlgebraicBC92Atlas.boolean_formula_to_poly_sl3_f2_program⟩

/-! ## Section 2: Peano-Free Master Theorem Package (`SSS09Depth2AlgebrasPackage`) -/

/-- **Master Zero-Black-Box Theorem Package for Saha–Saptharishi–Saxena (2009)
(`SSS09Depth2AlgebrasPackage`):**
Bundles every core theorem across all three core modules (`SSS09UpperTriangDepth2PITCore`,
`SSS09CommAlgebraLocalDecompPITCore`, `SSS09Depth2MatrixImpossibilityTheorem`) together with the
computable `ZMod 2`/`ZMod 3` witnesses, `[SSS09-E1..E6]` repairs, and `KS07`/`BC92` contrasts into
a single Peano-free `Prop` structure. -/
structure SSS09Depth2AlgebrasPackage : Prop where
  -- Core 1: Exact `finrank F (upperTriangSubmodule F) = 3` and noncommutativity of `U_2(F)`.
  u2_dim3_noncomm :
    type_of% @finrank_upperTriangSubmodule ∧ type_of% @upperTriang_noncomm
  -- Core 1: Explicit entry formula for `evalU2 D` (`u2_evalU2_entries`).
  u2_entries_formula : type_of% @u2_evalU2_entries
  -- Core 1: `Lemma 2.1` doubling compiler specification (`lemma2_1_doubling_compiler_spec`).
  lem2_1_doubling : type_of% @lemma2_1_doubling_compiler_spec
  -- Core 1: Linear-size symmetric-diagonal `U_2(F)` compiler (`compileDepth3SymDiag_spec`).
  symdiag_linear_compiler : type_of% @compileDepth3SymDiag_spec
  -- Core 1: `Theorem 1.4` forward reduction: `ΣΠΣ` `PIT` reduces to `U_2(F)` `PIT`.
  thm1_4_depth3_to_u2 : type_of% @theorem1_4_depth3_to_u2_pit
  -- Core 1: `Theorem 1.4` reverse reduction: `U_2(F)` `PIT` reduces to `ΣΠΣ` `PIT`.
  thm1_4_u2_to_depth3 : type_of% @theorem1_4_u2_to_depth3_pit
  -- Core 1: General `M_2(F)` to homogeneous width-2 ABP reduction (`mat2_to_width2_abp_pit`).
  mat2_to_width2_abp : type_of% @mat2_to_width2_abp_pit
  -- Core 1: `Corollary 1.5`: `ΣΠΣ` `PIT` reduces to planar homogeneous width-2 ABP `PIT`.
  cor1_5_planar_width2_abp : type_of% @corollary1_5_depth3_to_planar_width2_abp_pit
  -- Core 1: `U_2(F)` deterministic `PIT` via `KS07` (`u2_pit_via_ks07`).
  u2_pit_ks07 : type_of% @u2_pit_via_ks07
  -- Core 2: Characteristic-free Fitting's Lemma (`fitting_lemma_char_free`).
  fitting_char_free : type_of% @fitting_lemma_char_free.{0, 0}
  -- Core 2: Guarded nontrivial idempotent split (`theorem3_2_guarded_idempotent_split`, `[SSS09-E2]`).
  thm3_2_guarded_split : type_of% @theorem3_2_guarded_idempotent_split.{0, 0}
  -- Core 2: `Theorem 3.2` full local product decomposition over any `[Field F]`.
  thm3_2_local_decomp : type_of% @theorem3_2_local_product_decomposition
  -- Core 2: Nakayama nilpotency `𝔪^k = ⊥` (`maxIdealLocal_pow_finrank_eq_bot`).
  local_nilpotency : type_of% @maxIdealLocal_pow_finrank_eq_bot.{0, 0}
  -- Core 2: `Theorem 1.6` local `≤ k^3`-variable compression `PIT`.
  thm1_6_local_compression : type_of% @theorem1_6_local_comm_alg_compression_pit.{0}
  -- Core 2: `Theorem 1.6` full finite-dimensional commutative-algebra deterministic `PIT`.
  thm1_6_comm_alg_pit : type_of% @theorem1_6_comm_alg_pit
  -- Core 2: `R_{s,d}` quotient algebra equivalence (`rawIdealRsd_quotient_algEquiv`).
  rsd_quotient_equiv :
    ∀ (F : Type) [Field F] {s : Nat}, 2 ≤ s → ∀ m : Nat,
      Nonempty ((MvPolynomial (Fin s) F ⧸ rawIdealRsd F s (m + 1)) ≃ₐ[F] LocalRsdSucc F s m)
  -- Core 2: `Theorem 1.7` homogeneous `ΣΠΣ` to local commutative algebra `R_{s,d}` reduction.
  thm1_7_homog_depth3_rsd : type_of% @theorem1_7_homogeneous_depth3_to_local_rsd
  -- Core 3: Exact common-zero criterion and proportional-ideal reduction (`[SSS09-E4]`).
  e4_ideal_criteria :
    type_of% @not_one_mem_span_pair_iff_exists_common_zero ∧
    type_of% @linForm_const_mod_of_one_mem_span
  -- Core 3: `Theorem 1.8` (`FSTTCS Theorem 7`): every `U_2(F)` entry is linear mod two linear forms.
  thm1_8_u2_mod_two : type_of% @theorem1_8_u2_entries_linear_mod_two
  -- Core 3: Unified `2`-robustness obstruction to `ModTwoLinearIsLinear`.
  robust2_obstruction : type_of% @not_modTwoLinearIsLinear_of_isRobust2
  -- Core 3: Characteristic-free polarization bilinear restriction rank inequality.
  bilin_restrict_rank : type_of% @bilinear_restrict_finrank_ge.{0, 0}
  -- Core 3: `(m - 1)`-robustness of `Q_{2m}` over every `[Field F]`.
  q2m_robust : type_of% @q2mPoly_isRobust
  -- Core 3: `Lemma 4.4` char-free companion-matrix `(n - 1)`-robustness of `weightedPermPoly`/`det`/`perm`.
  lem4_4_companion_robust :
    type_of% @lemma4_4_weightedPermPoly_isRobust ∧ type_of% @lemma4_4_det_perm_isRobust
  -- Core 3: `Corollary 4.1`: unconditional `U_2(F)` impossibility for `Q_{2m}`, `det_n`, `perm_n`.
  cor4_1_u2_impossibility :
    type_of% @corollary4_1_q2m_u2_impossibility ∧
    type_of% @corollary4_1_weightedPermPoly_not_modTwoLinearIsLinear ∧
    type_of% @corollary4_1_det_perm_u2_impossibility
  -- Core 3: `FSTTCS Lemma 17` normal form (`[SSS09-E5a]`) & robustness drop (`[SSS09-E5b]`).
  lem17_normal_form_and_drop :
    type_of% @fsttcs_lemma17_normal_form ∧ type_of% @IsRobust.of_sub_lin_mul
  -- Core 3: `Theorem 4.3` (`FSTTCS Theorem 16`): degree-restricted `M_2(F)` impossibility.
  thm4_3_m2_impossibility :
    type_of% @theorem4_3_robust5_impossibility ∧ type_of% @theorem4_3_q12_det_perm_m2_impossibility
  -- Atlas Sec 1: Computable `ZMod 2`/`ZMod 3` witnesses, `[SSS09-E1..E6]` proofs, & `KS07`/`BC92` contrasts.
  witnesses_and_contrasts :
    type_of% @sss09_zmod2_zmod3_computable_decide_witnesses ∧
    type_of% @sss09_all_errata_and_multifield_witnesses ∧
    type_of% @sss09_width2_vs_width3_and_ks07_contrast

/-- **Unconditional Peano-Free Grand Atlas (`sss09_depth2_algebras_grand_atlas`):**
Witnesses `SSS09Depth2AlgebrasPackage` unconditionally with zero black boxes and zero Peano
consistency assumptions. -/
theorem sss09_depth2_algebras_grand_atlas : SSS09Depth2AlgebrasPackage where
  u2_dim3_noncomm := ⟨@finrank_upperTriangSubmodule, @upperTriang_noncomm⟩
  u2_entries_formula := @u2_evalU2_entries
  lem2_1_doubling := @lemma2_1_doubling_compiler_spec
  symdiag_linear_compiler := @compileDepth3SymDiag_spec
  thm1_4_depth3_to_u2 := @theorem1_4_depth3_to_u2_pit
  thm1_4_u2_to_depth3 := @theorem1_4_u2_to_depth3_pit
  mat2_to_width2_abp := @mat2_to_width2_abp_pit
  cor1_5_planar_width2_abp := @corollary1_5_depth3_to_planar_width2_abp_pit
  u2_pit_ks07 := @u2_pit_via_ks07
  fitting_char_free := @fitting_lemma_char_free.{0, 0}
  thm3_2_guarded_split := @theorem3_2_guarded_idempotent_split.{0, 0}
  thm3_2_local_decomp := @theorem3_2_local_product_decomposition
  local_nilpotency := @maxIdealLocal_pow_finrank_eq_bot.{0, 0}
  thm1_6_local_compression := @theorem1_6_local_comm_alg_compression_pit.{0}
  thm1_6_comm_alg_pit := @theorem1_6_comm_alg_pit
  rsd_quotient_equiv := fun F _ _ hs m => ⟨rawIdealRsd_quotient_algEquiv F hs m⟩
  thm1_7_homog_depth3_rsd := @theorem1_7_homogeneous_depth3_to_local_rsd
  e4_ideal_criteria :=
    ⟨@not_one_mem_span_pair_iff_exists_common_zero, @linForm_const_mod_of_one_mem_span⟩
  thm1_8_u2_mod_two := @theorem1_8_u2_entries_linear_mod_two
  robust2_obstruction := @not_modTwoLinearIsLinear_of_isRobust2
  bilin_restrict_rank := @bilinear_restrict_finrank_ge.{0, 0}
  q2m_robust := @q2mPoly_isRobust
  lem4_4_companion_robust :=
    ⟨@lemma4_4_weightedPermPoly_isRobust, @lemma4_4_det_perm_isRobust⟩
  cor4_1_u2_impossibility :=
    ⟨@corollary4_1_q2m_u2_impossibility,
     @corollary4_1_weightedPermPoly_not_modTwoLinearIsLinear,
     @corollary4_1_det_perm_u2_impossibility⟩
  lem17_normal_form_and_drop := ⟨@fsttcs_lemma17_normal_form, @IsRobust.of_sub_lin_mul⟩
  thm4_3_m2_impossibility :=
    ⟨@theorem4_3_robust5_impossibility, @theorem4_3_q12_det_perm_m2_impossibility⟩
  witnesses_and_contrasts :=
    ⟨sss09_zmod2_zmod3_computable_decide_witnesses,
     sss09_all_errata_and_multifield_witnesses,
     sss09_width2_vs_width3_and_ks07_contrast⟩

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

-- Decides whether a 2-factor `ΣΠΣ` product gate encoded by 4 bits `[a₀, a₁, b₀, b₁]` is active
-- (neither linear factor identically zero, `[SSS09-E1a, E6]`).
private def u2ActiveGateLeafBool (acc : Nat) : Bool :=
  let a0 : Nat := (acc / 8) % 2
  let a1 : Nat := (acc / 4) % 2
  let b0 : Nat := (acc / 2) % 2
  let b1 : Nat := acc % 2
  decide (a0 + a1 > 0 ∧ b0 + b1 > 0)

-- Decides whether a `2 × 2` matrix `[a₀₀, a₀₁, a₁₀, a₁₁]` over `𝔽₂` is a nontrivial idempotent
-- (`M² = M`, `M ≠ 0`, `M ≠ I`), matching the `Theorem 3.2` algebra-splitting predicate `[SSS09-E2]`.
private def f2Idempotent2x2LeafBool (acc : Nat) : Bool :=
  let a00 : Nat := (acc / 8) % 2
  let a01 : Nat := (acc / 4) % 2
  let a10 : Nat := (acc / 2) % 2
  let a11 : Nat := acc % 2
  decide (a00 + a01 + a10 + a11 > 0 ∧
    ¬(a00 = 1 ∧ a01 = 0 ∧ a10 = 0 ∧ a11 = 1) ∧
    (a00 * a00 + a01 * a10) % 2 = a00 ∧
    (a00 * a01 + a01 * a11) % 2 = a01 ∧
    (a10 * a00 + a11 * a10) % 2 = a10 ∧
    (a10 * a01 + a11 * a11) % 2 = a11)

/-- Constructive `Type 0` Boolean decider on `Word` deciding whether a 2-factor `ΣΠΣ` product gate
with 2-bit linear-form coefficient vectors `[a₀, a₁, b₀, b₁]` is active (`[SSS09-E1a, E6]`). -/
def u2ActiveGateFilterBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree u2ActiveGateLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding whether a 4-bit `2 × 2` matrix
`[a₀₀, a₀₁, a₁₀, a₁₁]` over `𝔽₂` is a nontrivial idempotent splitter (`M² = M`, `M ≠ 0`, `M ≠ I`,
`[SSS09-E2]`). -/
def f2Idempotent2x2BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitTree f2Idempotent2x2LeafBool 0 4 0 w

/-- Exact kernel-checked agreement of `u2ActiveGateFilterBitWord` and `f2Idempotent2x2BitWord` across
all `16` four-bit inputs, including concrete witnesses for active vs zero-collapsed gates
(`[SSS09-E1a]`) and split idempotent `[[1, 0], [0, 0]]`, nilpotent `[[0, 1], [0, 0]]`, identity
`[[1, 0], [0, 1]]`, and `𝔽₄` companion `[[0, 1], [1, 1]]` (`[SSS09-E2a, E2b]`). -/
theorem sss09_type0_words_exact (b₀ b₁ b₂ b₃ : Bool) :
    u2ActiveGateFilterBitWord [b₀, b₁, b₂, b₃] = ((b₀ || b₁) && (b₂ || b₃)) ∧
    f2Idempotent2x2BitWord [b₀, b₁, b₂, b₃] =
      decide (
        let M : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
          !![if b₀ then 1 else 0, if b₁ then 1 else 0;
             if b₂ then 1 else 0, if b₃ then 1 else 0]
        M ≠ 0 ∧ M ≠ 1 ∧ M * M = M) ∧
    u2ActiveGateFilterBitWord [true, false, false, true] = true ∧
    u2ActiveGateFilterBitWord [false, false, true, true] = false ∧
    f2Idempotent2x2BitWord [true, false, false, false] = true ∧
    f2Idempotent2x2BitWord [false, true, false, false] = false ∧
    f2Idempotent2x2BitWord [true, false, false, true] = false ∧
    f2Idempotent2x2BitWord [false, true, true, true] = false := by
  revert b₀ b₁ b₂ b₃
  decide

/-- Both `u2ActiveGateFilterBitWord` and `f2Idempotent2x2BitWord` belong constructively to
`CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`. -/
theorem sss09_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [u2ActiveGateFilterBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [u2ActiveGateFilterBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [u2ActiveGateFilterBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [f2Idempotent2x2BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [f2Idempotent2x2BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [f2Idempotent2x2BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [u2ActiveGateFilterBitWord w]) :=
    core_fourBitTree u2ActiveGateLeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [f2Idempotent2x2BitWord w]) :=
    core_fourBitTree f2Idempotent2x2LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `SSS09` + `KS07` + `BC92` + Peano-Free Four-Barrier Synthesis
(`sss09_depth2_algebras_and_peano_free_barriers_bridge`):**
Unites `SSS09Depth2AlgebrasPackage`, computable `ZMod 2`/`ZMod 3` witnesses, the `KS07`/`BC92`
structural contrast, constructive `Type 0` clocked `BinaryMachine` deciders,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, `NaturalProofsBarrier`,
`AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem sss09_depth2_algebras_and_peano_free_barriers_bridge :
    SSS09Depth2AlgebrasPackage ∧
    type_of% @sss09_zmod2_zmod3_computable_decide_witnesses ∧
    type_of% @sss09_width2_vs_width3_and_ks07_contrast ∧
    type_of% @sss09_type0_words_exact ∧
    type_of% @sss09_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨sss09_depth2_algebras_grand_atlas,
   sss09_zmod2_zmod3_computable_decide_witnesses,
   sss09_width2_vs_width3_and_ks07_contrast,
   @sss09_type0_words_exact,
   sss09_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`sss09_depth2_algebras_grand_capstone`):**
The sole theorem in the four-module `SSS09` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional `SSS09`
depth-2 algebras `PIT`, local commutative decomposition, and `U_2(F)` / degree-restricted `M_2(F)`
impossibility atlas with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem sss09_depth2_algebras_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SSS09Depth2AlgebrasPackage ∧
    type_of% @sss09_depth2_algebras_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨sss09_depth2_algebras_grand_atlas,
   sss09_depth2_algebras_and_peano_free_barriers_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SSS09Depth2AlgebrasPITAndImpossibilityAtlas
