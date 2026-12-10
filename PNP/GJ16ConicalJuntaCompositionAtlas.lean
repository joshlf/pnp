/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ16ConicalJuntaCompositionCore
import PNP.GJ16NandAndMaj3CertsCore
import PNP.GJ16IPBPackingLiftingCore
import PNP.GJ16NandMaj3CommLBsCore
import PNP.NonnegativeJuntasGLMWZAtlas
import PNP.SW86GameTreeLowerBoundTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GJ '16 Module 5: Conical Junta Composition, `IP_b` Lifting, & Game-Tree Synthesis Atlas

This zero-Mathlib synthesis atlas completes our five-module formalization of Mika Göös and
T. S. Jayram, *"A Composition Theorem for Conical Juntas"*, *31st Conference on Computational
Complexity (CCC 2016)*, LIPIcs Vol. 50, Art. 5, pp. 5:1–5:16,
`https://doi.org/10.4230/LIPIcs.CCC.2016.5`, together with the self-contained Section 2 `IP_b`
Junta Theorem of Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman,
*"Rectangles Are Nonnegative Juntas"*, *ECCC TR14-147* (2014),
`https://eccc.weizmann.ac.il/report/2014/147/` (conference/journal counterpart
`https://doi.org/10.1137/15m103145x`), uniting Modules 1–4 with the live GLMWZ nonnegative-juntas
atlas (`NonnegativeJuntasGLMWZAtlas`), the Saks–Wigderson randomized game-tree lower bound
(`SW86GameTreeLowerBoundTheorem`, `https://doi.org/10.1109/SFCS.1986.44`), kernel-checked `decide`
witnesses, and the four complexity-theoretic barrier modules:

1. **Dual-Certificate Composition, `Ind_m` vs `IP_b` Lifting, & Saks–Wigderson Bridges (`Section 1`):**
   - Packages the unnormed and normed LP-dual composition theorems (`gj16_thm4_2_composition`,
     `gj16_thm6_2_normed_composition`) and explicit rational dual certificates for `Maj_3^{∘1, 2, 3}`,
     `NAND^{∘k}`, and `Maj_3^{∘k}` (`gj16_dual_cert_composition_and_instances`).
   - Contrasts deterministic/nonnegative-rank `Ind_m^N` lifting (`nonnegative_juntas_glmwz16_grand_atlas`)
     with two-party inner-product `IP_b^n` rectangle-to-conical-junta packing (`tr14_thm1_ip_junta_theorem`)
     and direct sum-over-leaves `BPP^{cc}` lifting (`gj16_thm7_1_ip_comm_lifting`) in
     `gj16_vs_glmwz_ind_and_ip_lifting_bridge`.
   - Unites Saks–Wigderson's exact zero-error and `(1 / 3)`-error `NAND` query lower bounds
     (`sw86_exact_zero_error_optimality`, `sw86_one_third_error_nand_lb`) with exact rational/real
     `(nandAlpha k, nandBeta k) = (swCost0 k, swCost1 k)` recurrence agreement, Göös–Jayram
     Theorem 2.1 (`deg_{1/2^k}(NAND^{∘k}) = Ω(swAlpha^k)`), `R^{dt}` amplification, and Theorem 2.3
     (`BPP^{cc}_{1/3}(NAND^{∘k}) = Ω̃(N^{0.753...})`) in `gj16_vs_sw86_nand_hierarchy_bridge`.
2. **Kernel `decide` Checkpoints & Complete Six-Point Structural Audit (`Section 2`):**
   - Kernel-checked `decide` checkpoints (`gj16_decide_and_compression_witnesses`) verifying
     `47 < 4 * 12` (`OR ∘ Maj_3^2` balance witness), the `18`-point Pareto / `1,140`-triple
     `5.6`-billion-fold compression of `3 ^ 27 = 7,625,597,484,987` conjunctions for `Maj_3^{∘3}`,
     `2 * 2596 ^ 3 < 35 * 1000 ^ 3`, the sharp `k = 1, 2, 3` vs `k = 4` `NAND` threshold numerators,
     `45956 ^ 2 < 33 * 8000 ^ 2` (`swAlpha > 13489 / 8000`), and canonical `ipBlockLen` evaluations.
   - Unified structural audit (`gj16_all_six_structural_pillars_audit`) bundling all six verified
     analytical pillars across Modules 1–4.
3. **Peano-Free Master Package & Four-Barrier Fence (`Section 3`):**
   - `GJ16ConicalJuntaCompositionPackage`, `gj16_four_barriers_peano_free`, and
     `gj16_peano_free_master_atlas` over standard Lean foundations with zero Peano hypotheses.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `gj16_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all five
     GJ '16 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.GJ16ConicalJuntaCompositionAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.FiniteSearch (Assignment)
open PNP.SW86GameTreeDecisionCore (nandEval)
open PNP.SW86GameTreeLowerBoundTheorem
  (sw86_exact_zero_error_optimality sw86_one_third_error_nand_lb)
open PNP.NonnegativeJuntasGLMWZAtlas
  (nonnegative_juntas_glmwz16_grand_atlas glmwz_nonneg_juntas_headline)
open PNP.GJ16ConicalJuntaCompositionCore
open PNP.GJ16NandAndMaj3CertsCore
open PNP.GJ16IPBPackingLiftingCore
open PNP.GJ16NandMaj3CommLBsCore

/-! ## Section 1: Dual-Certificate Composition, `Ind_m` vs `IP_b` Lifting, & `SW86` Bridges -/

section ComparativeBridges

/-- Propositional existence packaging of Göös–Jayram's unnormed and normed LP-dual composition
constructors (`gj16_thm4_2_composition`, `gj16_thm6_2_normed_composition`), the Table 1 rational
certificates for `Maj_3^{∘1, 2, 3}` (`5 / 2`, `20 / 3`, `35 / 2`), and the all-depth recursive
certificates for `NAND^{∘k}` (`gj16_nandEval_cert`) and `Maj_3^{∘k}` (`gj16_maj3Eval_cert`). -/
theorem gj16_dual_cert_composition_and_instances :
    (∀ {n m : Nat} {f : Assignment n → Bool} {g : Assignment m → Bool}
      {a₀ a₁ b₀ b₁ : ℝ},
      ConicalDualCert f a₀ a₁ b₀ b₁ → ConicalDualCert g b₀ b₁ 1 1 →
      Nonempty (ConicalDualCert (composeFn f g) a₀ a₁ 1 1)) ∧
    (∀ {n m : Nat} {f : Assignment n → Bool} {g : Assignment m → Bool}
      {a₀ a₁ b₀ b₁ c d : ℝ},
      NormedConicalDualCert f a₀ a₁ b₀ b₁ c → NormedConicalDualCert g b₀ b₁ 1 1 d →
      Nonempty (NormedConicalDualCert (composeFn f g) a₀ a₁ 1 1 (c + (n : ℝ) * d))) ∧
    Nonempty (NormedConicalDualCert (maj3Eval 1) (5 / 2 : ℚ) (5 / 2) 1 1 1) ∧
    Nonempty (NormedConicalDualCert (maj3Eval 2) (20 / 3 : ℚ) (20 / 3) 1 1 (14 / 3)) ∧
    Nonempty (NormedConicalDualCert (maj3Eval 3) (35 / 2 : ℚ) (35 / 2) 1 1 19) ∧
    (∀ k : Nat,
      Nonempty (NormedConicalDualCert (nandEval k)
        (nandAlpha k) (nandBeta k) 1 1 (nandGamma k))) ∧
    (∀ k : Nat,
      Nonempty (NormedConicalDualCert (maj3Eval k)
        (maj3Alpha k) (maj3Alpha k) 1 1 (maj3Gamma k))) :=
  ⟨fun cF cG => ⟨gj16_thm4_2_composition cF cG⟩,
   fun cF cG => ⟨gj16_thm6_2_normed_composition cF cG⟩,
   ⟨gj16_table1_maj3_1_cert⟩,
   ⟨gj16_table1_maj3_2_cert⟩,
   ⟨gj16_table1_maj3_3_cert⟩,
   fun k => ⟨gj16_nandEval_cert k⟩,
   fun k => ⟨gj16_maj3Eval_cert k⟩⟩

/-- **GLMWZ `Ind_m^N` Nonnegative-Rank Lifting vs `TR14-147` / GJ '16 `IP_b^n` `BPP^{cc}` Bridge:**
couples the live GLMWZ `Ind_m^N` nonnegative-juntas grand atlas and headline separations
(`nonnegative_juntas_glmwz16_grand_atlas`, `glmwz_nonneg_juntas_headline`) with the self-contained
`TR14-147` Section 2 `IP_b` Junta Theorem (`tr14_thm1_ip_junta_theorem`), randomized protocol
leaf-sum conical-junta sandwich (`randComm_ip_junta_sandwich`), and Göös–Jayram Theorem 7.1
(`gj16_thm7_1_ip_comm_lifting`). -/
theorem gj16_vs_glmwz_ind_and_ip_lifting_bridge :
    (type_of% @nonnegative_juntas_glmwz16_grand_atlas) ∧
    (type_of% @glmwz_nonneg_juntas_headline) ∧
    (type_of% @tr14_thm1_ip_junta_theorem) ∧
    (type_of% @randComm_ip_junta_sandwich) ∧
    (type_of% @gj16_thm7_1_ip_comm_lifting) :=
  ⟨nonnegative_juntas_glmwz16_grand_atlas,
   glmwz_nonneg_juntas_headline,
   @tr14_thm1_ip_junta_theorem,
   @randComm_ip_junta_sandwich,
   @gj16_thm7_1_ip_comm_lifting⟩

/-- **Saks–Wigderson (1986) Query Hierarchy vs Göös–Jayram Conical Junta & `BPP^{cc}` `NAND` Bridge:**
unites exact zero-error alpha–beta optimality (`sw86_exact_zero_error_optimality`), Santha's
`(1 / 3)`-error randomized query lower bound (`sw86_one_third_error_nand_lb`), exact agreement
between `(nandAlpha k, nandBeta k)` and `(swCost0 k, swCost1 k)` (`nandAlpha_nandBeta_eq_swCost`),
Göös–Jayram Theorem 2.1 (`gj16_thm2_1_nand_inv2k`), the `R^{dt}` amplification corollary
(`gj16_cor_nand_randDT_lb`), the rational exponent bound `753 / 1000 < log₂ swAlpha`
(`swAlpha_exponent_gt_753`), and Theorem 2.3 (`gj16_thm2_3_nand_bpp_cc_lb`). -/
theorem gj16_vs_sw86_nand_hierarchy_bridge :
    (type_of% @sw86_exact_zero_error_optimality) ∧
    (type_of% @sw86_one_third_error_nand_lb) ∧
    (type_of% @nandAlpha_nandBeta_eq_swCost) ∧
    (type_of% @gj16_thm2_1_nand_inv2k) ∧
    (type_of% @gj16_cor_nand_randDT_lb) ∧
    (type_of% @swAlpha_exponent_gt_753) ∧
    (type_of% @gj16_thm2_3_nand_bpp_cc_lb) :=
  ⟨@sw86_exact_zero_error_optimality,
   @sw86_one_third_error_nand_lb,
   @nandAlpha_nandBeta_eq_swCost,
   @gj16_thm2_1_nand_inv2k,
   @gj16_cor_nand_randDT_lb,
   swAlpha_exponent_gt_753,
   @gj16_thm2_3_nand_bpp_cc_lb⟩

end ComparativeBridges

/-! ## Section 2: Kernel `decide` Checkpoints & Complete Six-Pillar Audit -/

section DecideAndStructuralAudit

/-- Kernel-checked `decide` checkpoints verifying all finite combinatorial and integer arithmetic
thresholds across Modules 1–4:
1. Section 3.2 `OR ∘ Maj_3^2` balance witness arithmetic: `47 < 4 * 12` (`47 / 12 < 4`);
2. Table 1 `Maj_3^{∘3}` Pareto frontier compression: `pareto18.length = 18`,
   `18 * 19 * 20 / 6 = 1140` unordered Pareto triples, `3 ^ 27 = 7625597484987`, and
   `(1140 + 220) * 5600000000 < 3 ^ 27` (`> 5.6 × 10^9`-fold reduction);
3. `Maj_3^{∘k}` growth rate and norm identity constants: `2 * 2596 ^ 3 < 35 * 1000 ^ 3`
   (`2.596^3 < 35 / 2`) and `2 * 27 - 35 = 19` (`c_1 = 2(3^3 - 35/2) = 19`);
4. `NAND^{∘k}` `ε = 1 / 2^k` threshold numerators (`k = 1, 2, 3` fail: `3 < 4`, `11 < 14`,
   `35 < 39`; `k = 4` succeeds: `191 < 246`) and `45956 ^ 2 < 33 * 8000 ^ 2`
   (`13489 / 8000 < (1 + √33) / 4`);
5. Canonical `TR14-147` block length evaluations `ipBlockLen 0 = 1000` and `ipBlockLen 14 = 1600`;
6. Exhaustive `Maj_3` self-duality on `Assignment 3`. -/
theorem gj16_decide_and_compression_witnesses :
    (47 < 4 * 12 ∧ 47 * 162 = 7614 ∧ 1944 * 4 = 7776 ∧ 7614 < 7776) ∧
    (pareto18.length = 18 ∧ 18 * 19 * 20 / 6 = 1140 ∧ 3 ^ 27 = 7625597484987 ∧
      (1140 + 220) * 5600000000 < 3 ^ 27) ∧
    (2 * 2596 ^ 3 < 35 * 1000 ^ 3 ∧ 2 * 27 - 35 = 19) ∧
    (3 < 4 ∧ 11 < 14 ∧ 35 < 39 ∧ 191 < 246 ∧ 45956 ^ 2 < 33 * 8000 ^ 2) ∧
    (ipBlockLen 0 = 1000 ∧ ipBlockLen 14 = 1600) ∧
    (∀ z : Assignment 3, maj3Fn (negAssign z) = !(maj3Fn z)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Unified audit theorem bundling all six structural pillars across Modules 1–4:
1. `NAND^{∘k}` `γ_k < 4 · 2^k` growth bound, `k = 1, 2, 3` counterexamples, `3^k` failure through
   `k = 12`, and sharp `k ≥ 4` Lemma 6.1 threshold;
2. `Maj_3^{∘k}` exact closed-form `maj3Gamma k = 2 * (3^k - maj3Alpha k)` and all-`k` (`3 ∣ k` and
   `3 ∤ k`) Theorem 2.2 lower bound;
3. `Maj_3^{∘3}` `18`-point Pareto + `v_1 = 0` symbolic dominance over all `3^{27}` conjunctions;
4. Section 3.2 `OR ∘ Maj_3^2` explicit `9`-orbit rational conical junta (`adeg = 47 / 12 < 4`);
5. Self-contained `TR14-147` Section 2 `IP_b` Junta Theorem and sum-over-leaves Theorem 7.1;
6. Fixed-bipartition `IP_b` submatrix embeddings into `NAND^{∘(k₁ + 2t + 2)}` and
   `Maj_3^{∘(k₁ + 2t + 1)}` and Theorems 2.3–2.4. -/
theorem gj16_all_six_structural_pillars_audit :
    (type_of% @nandGamma_lt_four_mul_two_pow) ∧
    (type_of% @nand_inv2k_fails_k1_k2_k3) ∧
    (type_of% @gj16_three_pow_fails_le_12) ∧
    (type_of% @nandGamma_div_two_pow_le_quarter_beta) ∧
    (type_of% @maj3Gamma_eq_exact) ∧
    (type_of% @gj16_thm2_2_maj3_inv3k) ∧
    (type_of% @maj3_3_gateIneq_all) ∧
    (type_of% @gj16_orMaj3Sq_adeg_eq_47_div_12) ∧
    (type_of% @tr14_thm1_ip_junta_theorem) ∧
    (type_of% @gj16_thm7_1_ip_comm_lifting) ∧
    (type_of% @nandEmbedIP_eval) ∧
    (type_of% @maj3EmbedIP_eval) :=
  ⟨@nandGamma_lt_four_mul_two_pow,
   nand_inv2k_fails_k1_k2_k3,
   @gj16_three_pow_fails_le_12,
   @nandGamma_div_two_pow_le_quarter_beta,
   @maj3Gamma_eq_exact,
   @gj16_thm2_2_maj3_inv3k,
   @maj3_3_gateIneq_all,
   gj16_orMaj3Sq_adeg_eq_47_div_12,
   @tr14_thm1_ip_junta_theorem,
   @gj16_thm7_1_ip_comm_lifting,
   @nandEmbedIP_eval,
   @maj3EmbedIP_eval⟩

end DecideAndStructuralAudit

/-! ## Section 3: Peano-Free Four-Barrier Fence & Master GJ '16 Package -/

section PeanoFreeAtlas

/-- **Peano-Free Four-Barrier Fence (`gj16_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem gj16_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **GJ '16 Composition Theorem for Conical Juntas & `IP_b` Lifting** package uniting all
core theorems across Modules 1–5, comparative GLMWZ and Saks–Wigderson bridges, all six verified
structural pillars and `decide` witnesses, and the Peano-free four-barrier fence. -/
structure GJ16ConicalJuntaCompositionPackage : Prop where
  -- Module 1: LP weak duality, `OR ∘ Maj_3^2` `47/12 < 4` witness, Lemmas 5.1–5.2, Lemma 6.1.
  lpWeakDualityAdeg : type_of% @lp_weak_duality_adeg
  orMaj3SqBalanceWitness : type_of% @gj16_orMaj3Sq_adeg_eq_47_div_12
  lemma51ProjAdeg : type_of% @gj16_lemma5_1_proj_adeg
  lemma52LiftDot : type_of% @gj16_lemma5_2_lift_dot
  lemma61ApproxDegLb : type_of% @gj16_lemma6_1_approx_deg_lb
  dualCertCompositionAndInstances : type_of% @gj16_dual_cert_composition_and_instances
  -- Module 2: `NAND^{∘k}` & `Maj_3^{∘k}` certificates, Pareto compression, Theorems 2.1–2.2, `R^{dt}`.
  randDtToApproxConicalDeg : type_of% @randDT_to_approxConicalDeg
  nandGammaFourTwoPow : type_of% @nandGamma_lt_four_mul_two_pow
  theorem21NandApproxDeg : type_of% @gj16_thm2_1_nand_approx_deg
  theorem21NandInv2k : type_of% @gj16_thm2_1_nand_inv2k
  maj33ParetoGateIneq : type_of% @maj3_3_gateIneq_all
  maj3GammaExact : type_of% @maj3Gamma_eq_exact
  theorem22Maj3ApproxDeg : type_of% @gj16_thm2_2_maj3_approx_deg
  theorem22Maj3Inv3k : type_of% @gj16_thm2_2_maj3_inv3k
  corNandRandDtLb : type_of% @gj16_cor_nand_randDT_lb
  corMaj3RandDtLb : type_of% @gj16_cor_maj3_randDT_lb
  -- Module 3: Self-contained `TR14-147` §2 `IP_b` Junta Theorem (`Lem 13`, `Cor 14`, `Lems 18–19`, `Thm 1`).
  tr14Lemma13Extractor : type_of% @tr14_lemma13_ip_extractor
  tr14Cor14ConjRect : type_of% @tr14_cor14_prop17_conj_rect
  tr14Lemma18CorePacking : type_of% @tr14_lemma18_core_packing
  tr14Lemma19Pruning : type_of% @tr14_lemma19_pruning
  tr14Thm16Packing : type_of% @tr14_thm16_packing_with_conjunctions
  tr14Thm1IpJunta : type_of% @tr14_thm1_ip_junta_theorem
  -- Module 4: Majority amplification, Theorem 7.1 `IP_b` lifting, fixed-bipartition embeddings, Thms 2.3–2.4.
  randCcMajorityAmplify : type_of% @randCC_majority_amplify
  theorem71IpCommLifting : type_of% @gj16_thm7_1_ip_comm_lifting
  nandEmbedIpEval : type_of% @nandEmbedIP_eval
  theorem23NandBppCcLb : type_of% @gj16_thm2_3_nand_bpp_cc_lb
  maj3EmbedIpEval : type_of% @maj3EmbedIP_eval
  theorem24Maj3BppCcLb : type_of% @gj16_thm2_4_maj3_bpp_cc_lb
  -- Module 5: Comparative GLMWZ & `SW86` bridges, `decide` witnesses, 6-pillar audit, Peano-free fence.
  glmwzIndVsIpBridge : type_of% @gj16_vs_glmwz_ind_and_ip_lifting_bridge
  sw86NandHierarchyBridge : type_of% @gj16_vs_sw86_nand_hierarchy_bridge
  decideAndCompressionWitnesses : type_of% @gj16_decide_and_compression_witnesses
  allSixStructuralPillarsAudit : type_of% @gj16_all_six_structural_pillars_audit
  fourBarriersPeanoFree : type_of% @gj16_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`gj16_peano_free_master_atlas`):**
verified inhabitant of `GJ16ConicalJuntaCompositionPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem gj16_peano_free_master_atlas : GJ16ConicalJuntaCompositionPackage where
  lpWeakDualityAdeg := @lp_weak_duality_adeg
  orMaj3SqBalanceWitness := gj16_orMaj3Sq_adeg_eq_47_div_12
  lemma51ProjAdeg := @gj16_lemma5_1_proj_adeg
  lemma52LiftDot := @gj16_lemma5_2_lift_dot
  lemma61ApproxDegLb := @gj16_lemma6_1_approx_deg_lb
  dualCertCompositionAndInstances := gj16_dual_cert_composition_and_instances
  randDtToApproxConicalDeg := @randDT_to_approxConicalDeg
  nandGammaFourTwoPow := @nandGamma_lt_four_mul_two_pow
  theorem21NandApproxDeg := @gj16_thm2_1_nand_approx_deg
  theorem21NandInv2k := @gj16_thm2_1_nand_inv2k
  maj33ParetoGateIneq := @maj3_3_gateIneq_all
  maj3GammaExact := @maj3Gamma_eq_exact
  theorem22Maj3ApproxDeg := @gj16_thm2_2_maj3_approx_deg
  theorem22Maj3Inv3k := @gj16_thm2_2_maj3_inv3k
  corNandRandDtLb := @gj16_cor_nand_randDT_lb
  corMaj3RandDtLb := @gj16_cor_maj3_randDT_lb
  tr14Lemma13Extractor := @tr14_lemma13_ip_extractor
  tr14Cor14ConjRect := @tr14_cor14_prop17_conj_rect
  tr14Lemma18CorePacking := @tr14_lemma18_core_packing
  tr14Lemma19Pruning := @tr14_lemma19_pruning
  tr14Thm16Packing := @tr14_thm16_packing_with_conjunctions
  tr14Thm1IpJunta := @tr14_thm1_ip_junta_theorem
  randCcMajorityAmplify := @randCC_majority_amplify
  theorem71IpCommLifting := @gj16_thm7_1_ip_comm_lifting
  nandEmbedIpEval := @nandEmbedIP_eval
  theorem23NandBppCcLb := @gj16_thm2_3_nand_bpp_cc_lb
  maj3EmbedIpEval := @maj3EmbedIP_eval
  theorem24Maj3BppCcLb := @gj16_thm2_4_maj3_bpp_cc_lb
  glmwzIndVsIpBridge := gj16_vs_glmwz_ind_and_ip_lifting_bridge
  sw86NandHierarchyBridge := gj16_vs_sw86_nand_hierarchy_bridge
  decideAndCompressionWitnesses := gj16_decide_and_compression_witnesses
  allSixStructuralPillarsAudit := gj16_all_six_structural_pillars_audit
  fourBarriersPeanoFree := gj16_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`gj16_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all five GJ '16 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem gj16_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GJ16ConicalJuntaCompositionPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨gj16_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GJ16ConicalJuntaCompositionAtlas
