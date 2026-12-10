/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KS15MultiKicHardPolyCore
import PNP.KS15GreedyColoringAndChernoffCore
import PNP.KS15MultiKicDepth3LowerBound
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.ROABPAndMultilinearDepth3SeparationAtlas
import PNP.KSTMultiRicDepth4IMMLowerBound
import PNP.AlgebraicNaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Multi-`k`-ic Depth-Three Circuit Lower Bounds & Complexity Barriers (`KS '15`)

This zero-direct-Mathlib synthesis module integrates the complete Kayal–Saha
(*Multi-k-ic Depth Three Circuit Lower Bound*, *32nd International Symposium on Theoretical
Aspects of Computer Science (STACS 2015)*, LIPIcs **30**, pp. 527–539,
`https://doi.org/10.4230/LIPIcs.STACS.2015.527`) exponential lower bound for multi-`k`-ic
depth-three arithmetic circuits (`ΣΠΣ`) over arbitrary fields `F`, together with all formal
completeness and soundness repairs (`[KS15-E1]`–`[KS15-E4]` and `[P2-KS15-CATCH-1]`) and
cross-paper bridges across the repository:

1. `PNP.KS15MultiKicHardPolyCore` (`§1`–`§4`, `Definition 1`, `Eq. (1)`, `Lemma 4`, `Lemma 5`):
   - Syntactic multi-`k`-ic depth-three circuits `MultiKicDepth3Circuit`, exact equivalence with
     `KNS16ExpanderEvalDimROABPCore.IsMultilinearSPS` at `k = 1`, simple-projection closure,
     submultiplicativity and individual-degree bounds for `evalDim`, explicit `4 * n`-variable
     hard family `ks15HardPoly F k n` with complete `uSelector` indicator (and counterexample
     `stacs15_bare_uA_selector_fails` showing why bare `u_A` fails), characteristic-free `InVNP`
     membership (`ks15PolyFamily_inVNP`), and Vandermonde Kronecker rank (`(k + 1) ^ min |A| |Aᶜ|`)
     with `[KS15-E1]` finite-field guard `k + 1 ≤ |F|` and explicit `ZMod 2` counterexamples.
2. `PNP.KS15GreedyColoringAndChernoffCore` (`§5.1`–`§5.2`):
   - Three-way gate partition `(P^{(1)}, P^{(2)}, P^{(3)})` with `r_2 + r_3 ≤ 2 k n`, constructive
     greedy conflict-graph coloring (`q ≤ c k^2`), `[KS15-E2]` guarded threshold splitting
     `tauThreshold` (`τ_j = 0` when empty), finite-hypercube disjoint-block Bernoulli pushforward,
     two-sided Chernoff tails (`[KS15-E4]`), and the `Eq. (9)` double-sum expectation bound.
3. `PNP.KS15MultiKicDepth3LowerBound` (`§5`–`§6`, `Claim 7`, `Lemmas 8–12`, `Theorem 2`):
   - `Claim 7` (`[KS15-E3]`) and `Lemma 8`, AM-GM and monotonicity of `(1 + C / m)^m` yielding
     `Lemma 9` (requiring only `|A| ≤ (1 + δ) n`) and `Corollary 10`, repaired `Lemma 11` for
     **all `k ≥ 2`** (`[KS15-E3]` + `[P2-KS15-CATCH-1]`, with explicit `k = 1` and STACS p. 537
     literal-typo counterexamples), two-sided union bound `Lemma 12` (`c = 3`, `Δ = 2^{6k}`), and
     `ks15_thm2_multiKic_depth3_exp_lb` (`2^{n / 2^{25k}}` and `2^{n / (128 · 2^{25k})}`).
4. **Live Cross-Paper Bridges & Classical Barriers (Peano-Free + Isolated Capstone):**
   - Bridges directly to `KNS16ExpanderEvalDimROABPCore` (`ROABP` rank & evaluation dimension),
     `ROABPAndMultilinearDepth3SeparationAtlas`, `KSTMultiRicDepth4IMMLowerBound` (multi-`r`-ic
     depth-4 `IMM` lower bound), `AlgebraicNaturalProofsBarrier`, and all four classical barriers
     (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis`), isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     inside the single final capstone `ks15_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.KS15MultiKicDepth3Atlas

open PNP.KS15MultiKicHardPolyCore
open PNP.KS15GreedyColoringAndChernoffCore
open PNP.KS15MultiKicDepth3LowerBound

/-! ## Section 1: KS '15 Hard Polynomial, `VNP` Membership, & Lower-Bound Synthesis -/

section KS15CoreSynthesis

/-- **Hard Polynomial & `Lemma 5` Core Synthesis (`ks15_hard_poly_and_evalDim_core`):**
packages multi-`k`-ic circuit definitions, `k = 1` multilinear equivalence, simple-projection
closure, `evalDim` subadditivity and submultiplicativity, `uSelector` projection identity (and
`stacs15_bare_uA_selector_fails`), characteristic-free `InVNP` membership (`ks15PolyFamily_inVNP`),
Vandermonde Kronecker `Lemma 5` over infinite and finite fields `k + 1 ≤ |F|`, and the `[KS15-E1]`
`ZMod 2` counterexample. -/
theorem ks15_hard_poly_and_evalDim_core :
    (type_of% @isMultiKicSPS_one_iff_isMultilinearSPS) ∧
    (type_of% @MultiKicDepth3Circuit.toMvPoly_applySimpleProj) ∧
    (type_of% @ks15_lemma4_evalDim_add) ∧
    (type_of% @ks15_lemma4_evalDim_mul) ∧
    (type_of% @evalDim_list_sum_le) ∧
    (type_of% @evalDim_list_prod_le) ∧
    (type_of% @evalDim_affLinearForm_le_one_of_card_le_one) ∧
    (type_of% @evalDim_prodGatePoly_le_one_of_card_le_one) ∧
    (type_of% @evalDim_le_prod_degreeOf_add_one) ∧
    (type_of% @evalUAlgHom_ks15HardPoly) ∧
    (type_of% @stacs15_bare_uA_selector_fails) ∧
    (type_of% @ks15PolyFamily_toMvPoly_eq) ∧
    (type_of% @ks15PolyFamily_inVNP) ∧
    (type_of% @ks15_lemma5_evalDim_hardPoly_of_embedding) ∧
    (type_of% @ks15_lemma5_evalDim_hardPoly_infinite) ∧
    (type_of% @ks15_lemma5_evalDim_hardPoly_fintype) ∧
    (type_of% @ks15_e1_zmod2_counterexample) :=
  ⟨@isMultiKicSPS_one_iff_isMultilinearSPS,
   @MultiKicDepth3Circuit.toMvPoly_applySimpleProj,
   @ks15_lemma4_evalDim_add,
   @ks15_lemma4_evalDim_mul,
   @evalDim_list_sum_le,
   @evalDim_list_prod_le,
   @evalDim_affLinearForm_le_one_of_card_le_one,
   @evalDim_prodGatePoly_le_one_of_card_le_one,
   @evalDim_le_prod_degreeOf_add_one,
   @evalUAlgHom_ks15HardPoly,
   @stacs15_bare_uA_selector_fails,
   @ks15PolyFamily_toMvPoly_eq,
   @ks15PolyFamily_inVNP,
   @ks15_lemma5_evalDim_hardPoly_of_embedding,
   @ks15_lemma5_evalDim_hardPoly_infinite,
   @ks15_lemma5_evalDim_hardPoly_fintype,
   ks15_e1_zmod2_counterexample⟩

/-- **Coloring, Threshold Splitting, & Finite-Hypercube Chernoff Core
(`ks15_coloring_threshold_and_chernoff_core`):**
packages the three-way gate partition, `r_2 + r_3 ≤ 2 k n`, constructive greedy conflict-graph
coloring, `[KS15-E2]` guarded `tauThreshold`, `primeGate` length bound, `tildeGate` double-sum
identity, disjoint-block hypercube pushforward, two-sided Bernoulli and Hamming Chernoff tails
(`[KS15-E4]`), color-class expectation and Chernoff bounds, and `Eq. (9)`. -/
theorem ks15_coloring_threshold_and_chernoff_core :
    (type_of% @perm_gatePartition) ∧
    (type_of% @occCount_gate_partition) ∧
    (type_of% @rVarCount_p2_add_p3_le) ∧
    (type_of% @gateP3_length_mul_le_r3) ∧
    (type_of% @evalDim_evalU_gate_le_prod) ∧
    (type_of% @greedy_coloring_exists) ∧
    (type_of% @numColors_le_c_mul_k_sq) ∧
    (type_of% @exists_ks15_conflict_coloring) ∧
    (type_of% @perm_flatMap_colorClass) ∧
    (type_of% @colorClass_occCount_le_one) ∧
    (type_of% @tauThreshold_lt) ∧
    (type_of% @tauThreshold_lower) ∧
    (type_of% @tauThreshold_upper) ∧
    (type_of% @perm_split_by_tau) ∧
    (type_of% @evalDim_untouchedForms_le_one) ∧
    (type_of% @evalDim_colorSplit_le) ∧
    (type_of% @primeGate_length_lt) ∧
    (type_of% @sum_occCount_tildeGate_eq) ∧
    (type_of% @uniformCubeDist_eq_bernoulli) ∧
    (type_of% @bernoulli_chernoff_upper_exp) ∧
    (type_of% @bernoulli_chernoff_two_sided) ∧
    (type_of% @uniformCube_hamming_two_sided_chernoff) ∧
    (type_of% @uniformCube_prob_disjoint_block_eq) ∧
    (type_of% @rCount_colorClass_expect) ∧
    (type_of% @rCount_colorClass_expect_ge_of_tau) ∧
    (type_of% @rCount_colorClass_two_sided_chernoff) ∧
    (type_of% @ks15_eq9_sum_i_mul_expect_le) :=
  ⟨@perm_gatePartition,
   @occCount_gate_partition,
   @rVarCount_p2_add_p3_le,
   @gateP3_length_mul_le_r3,
   @evalDim_evalU_gate_le_prod,
   @greedy_coloring_exists,
   @numColors_le_c_mul_k_sq,
   @exists_ks15_conflict_coloring,
   @perm_flatMap_colorClass,
   @colorClass_occCount_le_one,
   @tauThreshold_lt,
   @tauThreshold_lower,
   @tauThreshold_upper,
   @perm_split_by_tau,
   @evalDim_untouchedForms_le_one,
   @evalDim_colorSplit_le,
   @primeGate_length_lt,
   @sum_occCount_tildeGate_eq,
   @uniformCubeDist_eq_bernoulli,
   @bernoulli_chernoff_upper_exp,
   @bernoulli_chernoff_two_sided,
   @uniformCube_hamming_two_sided_chernoff,
   @uniformCube_prob_disjoint_block_eq,
   @rCount_colorClass_expect,
   @rCount_colorClass_expect_ge_of_tau,
   @rCount_colorClass_two_sided_chernoff,
   @ks15_eq9_sum_i_mul_expect_le⟩

/-- **`VNP` Hard Family + Exponential Multi-`k`-ic Depth-3 Lower-Bound Synthesis
(`ks15_vnp_lower_bound_synthesis`):**
unifies `Claim 7` (`[KS15-E3]`), `Lemma 8`, AM-GM and `(1 + C / m)^m` monotonicity, `Lemma 9`,
`Corollary 10`, repaired `Lemma 11` for all `k ≥ 2` and `k ≥ 4`, the explicit `k = 1` and STACS
p. 537 line 1147 counterexamples (`[P2-KS15-CATCH-1]`, `[KS15-E3]`), and all variants of `KS '15`
`Theorem 2` (`2^{n / 2^{25 k}}` and `2^{n / (128 · 2^{25 k})}`) alongside `ks15PolyFamily_inVNP`. -/
theorem ks15_vnp_lower_bound_synthesis :
    (type_of% @ks15PolyFamily_inVNP) ∧
    (type_of% @ks15_claim7_gateP1_evalDim_le_one) ∧
    (type_of% @ks15_lemma8_gateP3_evalDim_le_two_pow) ∧
    (type_of% @ks15_lemma8_gateP3_evalDim_le_rpow) ∧
    (type_of% @ks15_gate_evalDim_split_upper) ∧
    (type_of% @one_add_div_rpow_monotoneOn) ∧
    (type_of% @am_gm_finset_prod_le) ∧
    (type_of% @ks15_lemma9_tildeGate_evalDim_bound) ∧
    (type_of% @ks15_cor10_gate_evalDim_bound) ∧
    (type_of% @two_rpow_le_one_add) ∧
    (type_of% @ks15_e3_catch1_universal_quad_le) ∧
    (type_of% @ks15_e3_catch1_base_factor_le) ∧
    (type_of% @ks15_e3_k_ge4_base_factor_le) ∧
    (type_of% @ks15_catch1_k1_counterexample) ∧
    (type_of% @ks15_e3_l1147_typo_counterexample) ∧
    (type_of% @ks15_lemma11_term_evalDim_bound) ∧
    (type_of% @ks15_thm2_multiKic_depth3_exp_lb_of_embedding) ∧
    (type_of% @ks15_thm2_multiKic_depth3_nat_lb_of_embedding) ∧
    (type_of% @ks15_thm2_multiKic_depth3_exp_lb_infinite) ∧
    (type_of% @ks15_thm2_multiKic_depth3_exp_lb_fintype) ∧
    (type_of% @ks15_thm2_multiKic_depth3_exp_lb) :=
  ⟨@ks15PolyFamily_inVNP,
   @ks15_claim7_gateP1_evalDim_le_one,
   @ks15_lemma8_gateP3_evalDim_le_two_pow,
   @ks15_lemma8_gateP3_evalDim_le_rpow,
   @ks15_gate_evalDim_split_upper,
   @one_add_div_rpow_monotoneOn,
   @am_gm_finset_prod_le,
   @ks15_lemma9_tildeGate_evalDim_bound,
   @ks15_cor10_gate_evalDim_bound,
   @two_rpow_le_one_add,
   @ks15_e3_catch1_universal_quad_le,
   @ks15_e3_catch1_base_factor_le,
   @ks15_e3_k_ge4_base_factor_le,
   ks15_catch1_k1_counterexample,
   @ks15_e3_l1147_typo_counterexample,
   @ks15_lemma11_term_evalDim_bound,
   @ks15_thm2_multiKic_depth3_exp_lb_of_embedding,
   @ks15_thm2_multiKic_depth3_nat_lb_of_embedding,
   @ks15_thm2_multiKic_depth3_exp_lb_infinite,
   @ks15_thm2_multiKic_depth3_exp_lb_fintype,
   @ks15_thm2_multiKic_depth3_exp_lb⟩

end KS15CoreSynthesis

/-! ## Section 2: Algebraic Complexity Bridges & Classical Barriers (Peano-Free) -/

section CrossPaperBridges

/-- **Algebraic Complexity Anchors Bridge (`ks15_algebraic_complexity_bridges`):**
connects the KS '15 multi-`k`-ic depth-three lower bound directly to:
1. `PNP.KNS16ExpanderEvalDimROABPCore` (`evalDim` subadditivity, multilinear independence, ROABP
   width `evalDim` bound, and Nisan evaluation-matrix rank) and
   `PNP.ROABPAndMultilinearDepth3SeparationAtlas.roabp_and_multilinear_depth3_separation_peano_free_atlas`
   (`Multilinear ΣΠΣ ⊄ ROABP` and `ROABP ⊄ Multilinear ΣΠΣ`);
2. `PNP.KSTMultiRicDepth4IMMLowerBound` (non-homogeneous multi-`r`-ic depth-4 `ΣΠΣΠ` lower bound
   `n^{Ω(√(d/r))}` for `IMM_{n, d}`);
3. `PNP.AlgebraicNaturalProofs` (`algebraic_natural_proofs_barrier`,
   `vp_algebraic_natural_proofs_barrier`, and `five_barriers_p_vs_np_and_vp_synthesis`). -/
theorem ks15_algebraic_complexity_bridges :
    (type_of% @PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma8_evalDim_add) ∧
    (type_of% @PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma11_evalDim_multilinear_indep) ∧
    (type_of% @PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma12_roabp_evalDim_le) ∧
    (type_of% @PNP.KNS16ExpanderEvalDimROABPCore.evalMatrix_rank_le_evalDim) ∧
    (type_of% @PNP.ROABPAndMultilinearDepth3SeparationAtlas.roabp_and_multilinear_depth3_separation_peano_free_atlas) ∧
    (type_of% @PNP.KSTMultiRicDepth4IMMLowerBound.kst_imm_multiric_b_pow_lb) ∧
    (type_of% @PNP.KSTMultiRicDepth4IMMLowerBound.kst_imm_multiric_depth4_lb) ∧
    (type_of% @PNP.KSTMultiRicDepth4IMMLowerBound.kst_multiric_depth4_closed_form_lb) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier) ∧
    (type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis) :=
  ⟨@PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma8_evalDim_add,
   @PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma11_evalDim_multilinear_indep,
   @PNP.KNS16ExpanderEvalDimROABPCore.kns16_lemma12_roabp_evalDim_le,
   @PNP.KNS16ExpanderEvalDimROABPCore.evalMatrix_rank_le_evalDim,
   PNP.ROABPAndMultilinearDepth3SeparationAtlas.roabp_and_multilinear_depth3_separation_peano_free_atlas,
   @PNP.KSTMultiRicDepth4IMMLowerBound.kst_imm_multiric_b_pow_lb,
   @PNP.KSTMultiRicDepth4IMMLowerBound.kst_imm_multiric_depth4_lb,
   @PNP.KSTMultiRicDepth4IMMLowerBound.kst_multiric_depth4_closed_form_lb,
   @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier,
   PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`ks15_peano_free_four_barriers_fence`):**
fences the KS '15 multi-`k`-ic depth-three atlas against all four classical `P` vs. `NP`
barriers without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
relativization and algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`),
Razborov–Rudich natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`), and
bounded-arithmetic `VTC^0` / `VNC^1` unprovability (`PichVTC0AndVNC1Unprovability`), paired with
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem ks15_peano_free_four_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end CrossPaperBridges

/-! ## Section 3: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

section MasterAtlasAndCapstone

/-- **Master Peano-Free KS '15 Multi-`k`-ic Depth-Three Atlas (`ks15_peano_free_atlas`):**
combines the hard-polynomial / Vandermonde Kronecker core (`ks15_hard_poly_and_evalDim_core`),
the greedy-coloring / `τ_j`-threshold / hypercube Chernoff core
(`ks15_coloring_threshold_and_chernoff_core`), the complete `VNP` exponential lower bound with all
`[KS15-E1]`–`[KS15-E4]` and `[P2-KS15-CATCH-1]` repairs (`ks15_vnp_lower_bound_synthesis`), live
algebraic complexity bridges (`ks15_algebraic_complexity_bridges`), and the Peano-free
four-barrier fence (`ks15_peano_free_four_barriers_fence`). -/
theorem ks15_peano_free_atlas :
    (type_of% @ks15_hard_poly_and_evalDim_core) ∧
    (type_of% @ks15_coloring_threshold_and_chernoff_core) ∧
    (type_of% @ks15_vnp_lower_bound_synthesis) ∧
    (type_of% @ks15_algebraic_complexity_bridges) ∧
    (type_of% @ks15_peano_free_four_barriers_fence) :=
  ⟨ks15_hard_poly_and_evalDim_core,
   ks15_coloring_threshold_and_chernoff_core,
   ks15_vnp_lower_bound_synthesis,
   ks15_algebraic_complexity_bridges,
   ks15_peano_free_four_barriers_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`ks15_grand_capstone`):**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `ks15_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`VP` vs. `VNP` and `P` vs. `NP` neutral. -/
theorem ks15_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @ks15_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨ks15_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end MasterAtlasAndCapstone

end PNP.KS15MultiKicDepth3Atlas
