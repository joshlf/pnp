/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CLLM12MarkovReversibilizationCore
import PNP.CLLM12SpectralChernoffCore
import PNP.CLLM12MixingTimeChernoffTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: CLLM '12 Markov-Chain Mixing-Time and Spectral Chernoff–Hoeffding Bounds

This module is the **zero-Mathlib (`0` `import Mathlib.*`) `Type 0` grand atlas** unifying the
four-module formalization of Kai-Min Chung, Henry Lam, Zhenming Liu, and Michael Mitzenmacher,
*"Chernoff-Hoeffding Bounds for Markov Chains: Generalized and Simplified"*, **STACS 2012**
(LIPIcs Vol. 14, pp. 124–135, `https://doi.org/10.4230/LIPIcs.STACS.2012.124`, and full proof
version `arXiv:1201.0559v2`, `https://doi.org/10.48550/arXiv.1201.0559`), verified against only
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture Across the Four Modules

1. `PNP.CLLM12MarkovReversibilizationCore`: Finite Markov chains `MarkovChain n` with strictly
   positive stationary distributions (`∀ x, 0 < π x`), `π`-kernel inner product `⟨u, v⟩_π` and norm
   `‖u‖_π`, orthogonal decomposition `x = x^∥ + x^⊥`, spectral expansion `λ(M)`, multiplicative
   time-reversibilization `M̃` and `M M̃`, inline 3-line Fill bound `λ(M)^2 ≤ λ(M M̃)` and exact
   equality `λ(M)^2 = λ(M M̃)`, `Claim 3.3` total-variation split contraction, spectral mixing
   bound `Lemma 3.2` (`λ(M^{T(ε)}) ≤ √(2ε)` for reversible chains with strict `π_j > 0` and
   signed `|λ_i|` guards), and non-circular `Claim 3.1`.
2. `PNP.CLLM12SpectralChernoffCore`: Elementary `L₂(π)` step-operator norm bounds `Lemma 3.4` and
   `Lemma B.1`, repaired upper-tail `Claim 3.2` (`r := min(δ, 1) (1 - λ) / 18`, zero `Real.log`,
   covering both `λ = 0` and `δ > 1`), repaired step-dependent lower-tail `Claim B.1` via
   normalized potential `ρ = λ / (1 - r)` and tightened Lyapunov potential recovering the exact
   `1/36` exponent with `2 ‖φ‖_π` prefactor, plus explicit falsifications of the published
   `r ≤ 1/2` / `log(1/0)` slip (`published_claim32_r_exceeds_half`) and `∏ A_i` factoring flaw
   (`published_claimB1_factoring_false`, `11/32 < 1/2`).
3. `PNP.CLLM12MixingTimeChernoffTheorem`: Repaired mixing-time multiplicative Chernoff–Hoeffding
   bounds `Theorem 3.1` across arbitrary `t ≥ 1, T ≥ 1, δ ≥ 0` via weighted residue-class Jensen
   (`1/72` when `T ∣ t`, `1/144` for all `t ≥ 1`), additive Hoeffding specialization, two-state
   asymptotic tightness, repaired `Appendix A` explicit aperiodic irreversible gadget chain
   `splitThreeChain C` (`λ(M') = 1` via universal orthogonal witness `e_{(v,mid)} - π'`, exact
   renewal/Binomial mixing bound `T_{M'}(1/4) ≤ 8 T(1/8) + 12`, and explicit `n = 1` counterexample
   refuting published `8 T`), plus live bridges to `PNP.BCP83MarkovLogSpaceCore`,
   `PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem`, and `PNP.AKS87ExpanderChernoffCore`.
4. `PNP.CLLM12MarkovChernoffAtlas` (this module): `Type 0` master package uniting Pillars 1–4 with
   the Peano-free complexity-barrier exports (`PNP.AlgebrizationBarrier`,
   `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, `PNP.GrandBarrierSynthesis`),
   and isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly on the
   final capstone theorem `cllm12_peano_consistent_grand_barrier_capstone`.

## Scope Boundary and Caveats

- Continuous-time Section 3.3 / Appendix C (which invokes Lezaud's discretization theorem) is
  intentionally excluded so the entire discrete-time development has **zero external black-boxes**.
- Every discrete-time Markov-chain concentration, mixing-time, expander, Dobrushin, and log-space
  theorem in `CLLM12MarkovChernoffMasterAtlas` is unconditional and Peano-free.
-/

set_option autoImplicit false

namespace PNP.CLLM12MarkovChernoffAtlas

open PNP.CLLM12MarkovReversibilizationCore
open PNP.CLLM12SpectralChernoffCore
open PNP.CLLM12MixingTimeChernoffTheorem

/-! ## Section 1: Monomorphic `Type 0` Grand Atlas Record -/

/-- Monomorphic `Type 0` master atlas bundling all four discrete-time pillars of CLLM '12
(reversibilization and spectral mixing contraction, unified step-dependent spectral
Chernoff–Hoeffding bounds and published-proof refutations, mixing-time Chernoff–Hoeffding
and `Appendix A` spectral degeneracy separation, and `BCP83` / `Dobrushin` / `AKS87`
expander bridges) together with the Peano-free four-barrier exports. -/
structure CLLM12MarkovChernoffMasterAtlas : Type where
  -- Pillar I: `CLLM12MarkovReversibilizationCore` (`Lemma 3.4(M)`, Fill bound, `Claim 3.3`,
  -- `Lemma 3.2`, and non-circular `Claim 3.1`).
  lemma34_M_operator : type_of% @lemma_3_4_M_operator
  fill_spectral_sq_le : type_of% @fill_spectralExp_sq_le
  fill_spectral_sq_eq : type_of% @fill_spectralExp_sq_eq
  claim33_tv_split : type_of% @claim_3_3_tv_split_contraction
  lemma32_rev_one_step : type_of% @lemma_3_2_reversible_one_step
  spectralExp_rev_pow : type_of% @spectralExp_reversible_pow
  lemma32_reversible : type_of% @lemma_3_2_reversible
  claim31_mixing_to_spectral : type_of% @claim_3_1_mixing_to_spectral
  spectralExp_timeRev : type_of% @spectralExp_timeRev_eq
  spectralExp_pow : type_of% @spectralExp_pow_le
  -- Pillar II: `CLLM12SpectralChernoffCore` (repaired `Claim 3.2` and step-dependent `Claim B.1`
  -- via tightened Lyapunov potential, plus constructive published-proof refutations).
  lemma34_P_operator : type_of% @lemma_3_4_P_operator
  lemmaB1_ndop : type_of% @lemma_B_1_ndop
  claim32_mgf_step_dep : type_of% @claim_3_2_mgf_step_dep
  claim32_chernoff_step_dep : type_of% @claim_3_2_chernoff_step_dep
  claim32_chernoff_small : type_of% @claim_3_2_chernoff_small
  claim32_chernoff_large : type_of% @claim_3_2_chernoff_large
  claim32_chernoff : type_of% @claim_3_2_chernoff
  claimB1_mgf_step_dep : type_of% @claim_B_1_mgf_step_dep
  claimB1_chernoff_step_dep : type_of% @claim_B_1_chernoff_step_dep
  claimB1_chernoff : type_of% @claim_B_1_chernoff
  refute_published_claim32_r : type_of% @published_claim32_r_exceeds_half
  refute_published_claimB1_factoring : type_of% @published_claimB1_factoring_false
  -- Pillar III: `CLLM12MixingTimeChernoffTheorem` (`Theorem 3.1` across all `t ≥ 1, T ≥ 1`,
  -- additive Hoeffding, two-state tightness, and repaired `Appendix A` gadget chain `M'`).
  weighted_arith_jensen : type_of% @walkExpect_exp_arith_jensen
  thm31_upper_div : type_of% @theorem_3_1_upper_div
  thm31_upper : type_of% @theorem_3_1_upper
  thm31_lower_div : type_of% @theorem_3_1_lower_div
  thm31_lower : type_of% @theorem_3_1_lower
  thm31_two_sided : type_of% @theorem_3_1_two_sided
  mixing_additive_hoeffding : type_of% @mixingTime_additive_hoeffding
  twoState_spectralExp : type_of% @twoStateChain_spectralExp
  twoState_tightness : type_of% @twoStateChain_tightness
  threeState_mixing_12 : type_of% @threeStateChain_isMixingTime_12
  appendixA_spectral_one : type_of% @appendixA_spectralExp_eq_one
  appendixA_mixing : type_of% @appendixA_mixing_time
  refute_published_appendixA_8T : type_of% @published_appendixA_8T_false
  -- Pillar IV: Live bridges to `BCP83` probabilistic log-space, `MRT19` Dobrushin contraction,
  -- and `AKS87` regular expander walks (universe-pinned at `Type 0`).
  bcp83_acceptProb_matPow : type_of% @bcp83_acceptProb_eq_realMatPow
  bcp83_acceptProb_sub_stat : type_of% @bcp83_acceptProb_sub_stat_le
  bcp83_logspace_hierarchy : type_of% @bcp83_logspace_hierarchy_realMat
  dobrushin_tv_bound : type_of% @tvDist_vecMul_le_dobrushinCoeff
  dobrushin_mixing_spectral : type_of% @dobrushin_implies_mixing_and_spectral
  dobrushin_vs_appendixA : type_of% @dobrushin_vs_cllm12_appendixA_separation
  expander_timeRev_walk : type_of% @expanderChain_timeRev_vecMul_eq_walk.{0}
  expander_spectralExp : type_of% @expanderChain_spectralExp_le.{0}
  expander_walkExpect_avg : type_of% @expanderChain_walkExpect_eq_avg.{0}
  expander_two_sided_offset_free : type_of% @cllm12_expander_two_sided_offset_free.{0}
  -- Peano-free four-barrier exports (`Algebrization`, `NaturalProofs`, `VTC⁰/VNC¹`, `Grand`).
  algebrization_two_way_barrier :
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  three_barriers_p_vs_np :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  natural_proofs_barrier :
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier
  firstHardTable_anti_large :
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large
  compileTableau_non_extensional :
    type_of% @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  vtc0_unprovability :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
  vnc1_unprovability :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
  bounded_arith_witnessing_contrast :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  unconditional_choice_free_seps :
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  seven_way_not_inP_sat :
    type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence

/-- Canonical Peano-free `Type 0` master witness instantiating `CLLM12MarkovChernoffMasterAtlas`. -/
def cllm12_markov_chernoff_master_atlas : CLLM12MarkovChernoffMasterAtlas where
  lemma34_M_operator := @lemma_3_4_M_operator
  fill_spectral_sq_le := @fill_spectralExp_sq_le
  fill_spectral_sq_eq := @fill_spectralExp_sq_eq
  claim33_tv_split := @claim_3_3_tv_split_contraction
  lemma32_rev_one_step := @lemma_3_2_reversible_one_step
  spectralExp_rev_pow := @spectralExp_reversible_pow
  lemma32_reversible := @lemma_3_2_reversible
  claim31_mixing_to_spectral := @claim_3_1_mixing_to_spectral
  spectralExp_timeRev := @spectralExp_timeRev_eq
  spectralExp_pow := @spectralExp_pow_le
  lemma34_P_operator := @lemma_3_4_P_operator
  lemmaB1_ndop := @lemma_B_1_ndop
  claim32_mgf_step_dep := @claim_3_2_mgf_step_dep
  claim32_chernoff_step_dep := @claim_3_2_chernoff_step_dep
  claim32_chernoff_small := @claim_3_2_chernoff_small
  claim32_chernoff_large := @claim_3_2_chernoff_large
  claim32_chernoff := @claim_3_2_chernoff
  claimB1_mgf_step_dep := @claim_B_1_mgf_step_dep
  claimB1_chernoff_step_dep := @claim_B_1_chernoff_step_dep
  claimB1_chernoff := @claim_B_1_chernoff
  refute_published_claim32_r := @published_claim32_r_exceeds_half
  refute_published_claimB1_factoring := @published_claimB1_factoring_false
  weighted_arith_jensen := @walkExpect_exp_arith_jensen
  thm31_upper_div := @theorem_3_1_upper_div
  thm31_upper := @theorem_3_1_upper
  thm31_lower_div := @theorem_3_1_lower_div
  thm31_lower := @theorem_3_1_lower
  thm31_two_sided := @theorem_3_1_two_sided
  mixing_additive_hoeffding := @mixingTime_additive_hoeffding
  twoState_spectralExp := @twoStateChain_spectralExp
  twoState_tightness := @twoStateChain_tightness
  threeState_mixing_12 := @threeStateChain_isMixingTime_12
  appendixA_spectral_one := @appendixA_spectralExp_eq_one
  appendixA_mixing := @appendixA_mixing_time
  refute_published_appendixA_8T := @published_appendixA_8T_false
  bcp83_acceptProb_matPow := @bcp83_acceptProb_eq_realMatPow
  bcp83_acceptProb_sub_stat := @bcp83_acceptProb_sub_stat_le
  bcp83_logspace_hierarchy := @bcp83_logspace_hierarchy_realMat
  dobrushin_tv_bound := @tvDist_vecMul_le_dobrushinCoeff
  dobrushin_mixing_spectral := @dobrushin_implies_mixing_and_spectral
  dobrushin_vs_appendixA := @dobrushin_vs_cllm12_appendixA_separation
  expander_timeRev_walk := @expanderChain_timeRev_vecMul_eq_walk.{0}
  expander_spectralExp := @expanderChain_spectralExp_le.{0}
  expander_walkExpect_avg := @expanderChain_walkExpect_eq_avg.{0}
  expander_two_sided_offset_free := @cllm12_expander_two_sided_offset_free.{0}
  algebrization_two_way_barrier :=
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  three_barriers_p_vs_np :=
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  natural_proofs_barrier :=
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier
  firstHardTable_anti_large :=
    @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large
  compileTableau_non_extensional :=
    @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  vtc0_unprovability :=
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
  vnc1_unprovability :=
    @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
  bounded_arith_witnessing_contrast :=
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  unconditional_choice_free_seps :=
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  seven_way_not_inP_sat :=
    @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence

/-! ## Section 2: Isolated Peano-Consistent Four-Barrier Capstone -/

/-- **Standalone Peano-Consistent Grand Barrier Capstone:**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly outside
`CLLM12MarkovChernoffMasterAtlas`, pairing the unconditional `Type 0` CLLM '12 Markov
Chernoff–Hoeffding master package with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
and `AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem cllm12_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty CLLM12MarkovChernoffMasterAtlas ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨⟨cllm12_markov_chernoff_master_atlas⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.CLLM12MarkovChernoffAtlas
