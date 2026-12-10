/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KOS19EdgeFrontierBase
import PNP.KOS19EdgeFrontierQuotientCore
import PNP.KOS19RightHeavyMultiKicBalanceCore
import PNP.KOS19DepthDeltaReductionCore
import PNP.VSBRMainTheorem
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.ConstDepthMultilinearAtlas
import PNP.MultilinearDepthHierarchyAtlas
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.BDS22GoldenRatioLSTAndBarrierAtlas
import PNP.GrandBarrierSynthesis

/-!
# Multilinear & Multi-`k`-ic Depth-Reduction Atlas (`KOS '19`)

This integration atlas unifies the complete formalization of **Kumar–Oliveira–Saptharishi (2019)**
multilinear and multi-`k`-ic algebraic depth reduction (*ICALP 2019*,
`10.4230/LIPIcs.ICALP.2019.78`, `arXiv:1902.07063`) across all four repaired core modules
(`KOS19EdgeFrontierBase`, `KOS19EdgeFrontierQuotientCore`, `KOS19RightHeavyMultiKicBalanceCore`,
and `KOS19DepthDeltaReductionCore`) together with the live VSBR, Raz–Yehudayoff, CELS–CLS,
depth-4 chasm, BDS '22 golden-ratio/LST, and four-barrier atlases in `PNP`. It imports zero
Mathlib modules directly (`PNP.*` only), keeps all mathematical and barrier synthesis pillars
100% Peano-free, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to the final capstone theorem inside `section PeanoCapstone`.

## Four-Pillar & Capstone Architecture

1. **Pillar 1 — Edge-Frontier Quotients & Right-Heavy Multi-`k`-ic Balancing
   (`kos19_edge_frontier_and_balance_pillar`):**
   - Binarization (`≤ 2 * wireSize`), right-heavy orientation (`|Var(w_L)| ≤ |Var(w_R)|`),
     rightmost-path proof trees and `v`-snipped proof trees (`[AJMV98]` Lemma 2.5,
     Observation 2.7), port-indexed frontiers `F_m^× ∪ F_m^+` (`[KOS19-E6]`), repaired
     Lemma 4.1 (`[KOS19-E5, E6]`), Theorem 5.1 (`[KOS19-E1, E2, E5, E6]`), and kernel-checked
     errata witnesses (`[KOS19-E1, E5, E6]`).
2. **Pillar 2 — Tight Depth-`2Δ` Multi-`k`-ic Reduction & Conditional Lower Bounds
   (`kos19_depth_delta_reduction_pillar`):**
   - Tight `≤ 2^t` monomial box expansion (`[KOS19-E3]`), Lemma 6.1 potential-drop tree
     unrolling for all `1 ≤ t` via the repaired `4 * S + t < 4 * |Var(g)|` vs
     `4 * |Var(g)| ≤ 4 * S + t` split (`[KOS19-E7]`), global variable-degree `|Var(C)| ≤ V`
     induction for `Theorem 1.8` (`[KOS19-E4]`), `Theorem 1.7` (`Δ = 2`), `Corollary 1.9`
     (`d = ω(n / log n)` bridge), and kernel-checked witnesses (`[KOS19-E3, E7]`).
3. **Pillar 3 — Live Algebraic Depth-Reduction, Chasm, & Multilinear Hierarchy Bridges
   (`kos19_algebraic_depth_and_chasm_bridges_pillar`):**
   - Positions `KOS '19` beside `VSBRMainTheorem`, `ConstDepthMultilinearAtlas`,
     `MultilinearDepthHierarchyAtlas` (`CELS '18` & `CLS '19`),
     `AlgebraicChasmAndVPBarrierAtlas`, and `AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp`.
4. **Pillar 4 — Peano-Free Four-Barrier Synthesis
   (`kos19_peano_free_four_barriers_synthesis`):**
   - Connects the multilinear/multi-`k`-ic depth-reduction framework to all four complexity-theoretic
     barriers (relativization/algebrization, Razborov–Rudich natural proofs, `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`
     and bounded-arithmetic unprovability, indirect diagonalization, and Williams `CAPP`) without any
     arithmetic consistency assumption.
5. **Isolated Peano Capstone (`kos19_multilinear_depth_reduction_peano_grand_capstone`):**
   - Sole theorem in the file requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
     uniting Pillars 1–4 with `BDS22GoldenRatioLSTAndBarrierAtlas`,
     `MultilinearDepthHierarchyAtlas`, and `GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.KOS19MultilinearDepthReductionAtlas

open PNP.KOS19EdgeFrontierBase
open PNP.KOS19EdgeFrontierQuotientCore
open PNP.KOS19RightHeavyMultiKicBalanceCore
open PNP.KOS19DepthDeltaReductionCore

/-! ## Section 1: Pillar 1 — Edge-Frontier Quotients & Right-Heavy Balancing (`[KOS19-E1, E2, E5, E6]`) -/

section FrontierAndBalancePillar

/-- **Pillar 1 (`kos19_edge_frontier_and_balance_pillar`):**
Unites the binarization, right-heavy orientation, proof-tree/snipped-tree decomposition, repaired
port-indexed edge-frontier `Lemma 4.1`, `Theorem 5.1` balanced `5`-way compilation, and
kernel-checked `[KOS19-E1, E5, E6]` errata witnesses across `KOS19EdgeFrontierBase`,
`KOS19EdgeFrontierQuotientCore`, and `KOS19RightHeavyMultiKicBalanceCore`. -/
theorem kos19_edge_frontier_and_balance_pillar :
    type_of% @binarizeUnboundedDAG_spec ∧
    type_of% @orientRightHeavy_spec ∧
    type_of% @kos19_lemma25_ptree_sum ∧
    type_of% @kos19_lemma25_snipped_sum ∧
    type_of% @kos19_obs27_ptree ∧
    type_of% @kos19_obs27_snipped ∧
    type_of% @kos19_lemma41_val_decomp ∧
    type_of% @kos19_lemma41_quot_decomp ∧
    type_of% @expandLe2_spec ∧
    type_of% @BalancedSumProdDAG.balancedSumProdToArithDAG_spec ∧
    type_of% @kos19BalanceRightHeavy_spec ∧
    type_of% @kos19_theorem51_balance ∧
    type_of% @kos19_erratum_e5_t2_m1_counterexample ∧
    type_of% @kos19_erratum_e6_right_edge_and_port_witness ∧
    type_of% @kos19_erratum_e1_left_child_witness :=
  ⟨@binarizeUnboundedDAG_spec,
   @orientRightHeavy_spec,
   @kos19_lemma25_ptree_sum,
   @kos19_lemma25_snipped_sum,
   @kos19_obs27_ptree,
   @kos19_obs27_snipped,
   @kos19_lemma41_val_decomp,
   @kos19_lemma41_quot_decomp,
   @expandLe2_spec,
   @BalancedSumProdDAG.balancedSumProdToArithDAG_spec,
   @kos19BalanceRightHeavy_spec,
   @kos19_theorem51_balance,
   kos19_erratum_e5_t2_m1_counterexample,
   kos19_erratum_e6_right_edge_and_port_witness,
   kos19_erratum_e1_left_child_witness⟩

end FrontierAndBalancePillar

/-! ## Section 2: Pillar 2 — Depth-`2Δ` Reduction, `Theorem 1.7–1.8`, & `Corollary 1.9` (`[KOS19-E3, E4, E7]`) -/

section DepthDeltaPillar

/-- **Pillar 2 (`kos19_depth_delta_reduction_pillar`):**
Unites the tight `≤ 2^t` monomial box enumeration (`[KOS19-E3]`), `Lemma 6.1` potential-drop
unrolling (`[KOS19-E7]`) for both `Depth4SPSP` and `MultiKicAC0Circuit`, `Theorem 1.8` under
global variable-degree `|Var(C)| ≤ V` induction (`[KOS19-E4]`), `Theorem 1.7` (`Δ = 2`),
`Corollary 1.9` (`d = ω(n / log n)` bridge to multilinear `UnboundedDAG` lower bounds), and
kernel-checked `[KOS19-E3, E7]` witnesses. -/
theorem kos19_depth_delta_reduction_pillar :
    type_of% @boxExps_length_le_two_pow ∧
    type_of% @expandBoxTerms_spec ∧
    type_of% @kos19_e7_phi_drop ∧
    type_of% @unrollGateToThreshold_spec ∧
    type_of% @kos19Lemma61Depth4SPSP_spec ∧
    type_of% @kos19Lemma61AC0_spec ∧
    type_of% @kos19_theorem18_depth_delta_reduction ∧
    type_of% @kos19_theorem18_multikic ∧
    type_of% @kos19_theorem17_depth4_reduction ∧
    type_of% @kos19_corollary19_multilin_lb ∧
    type_of% @kos19_erratum_e7_case2_witness ∧
    type_of% @kos19_erratum_e3_tight_box_witness :=
  ⟨@boxExps_length_le_two_pow,
   @expandBoxTerms_spec,
   @kos19_e7_phi_drop,
   @unrollGateToThreshold_spec,
   @kos19Lemma61Depth4SPSP_spec,
   @kos19Lemma61AC0_spec,
   @kos19_theorem18_depth_delta_reduction,
   @kos19_theorem18_multikic,
   @kos19_theorem17_depth4_reduction,
   @kos19_corollary19_multilin_lb,
   kos19_erratum_e7_case2_witness,
   kos19_erratum_e3_tight_box_witness⟩

end DepthDeltaPillar

/-! ## Section 3: Pillar 3 — Live Algebraic Depth-Reduction & Multilinear Hierarchy Bridges -/

section AlgebraicBridgesPillar

/-- **Pillar 3 (`kos19_algebraic_depth_and_chasm_bridges_pillar`):**
Synthesizes `KOS '19` depth reduction beside the live algebraic-circuit depth reduction and
multilinear hierarchy atlases in `PNP` (all Peano-free):
1. VSBR logarithmic depth reduction (`vsbr_log_depth_reduction`,
   `vsbr_general_circuit_log_depth_reduction`, `vsbr_alg_circuit_log_depth_reduction`);
2. Raz–Yehudayoff (2009) constant-depth multilinear hierarchy
   (`PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas`);
3. `CELS '18` superconstant-depth multilinear hierarchy and `CLS '19` `IMM_{2,d}` lower bounds
   (`PNP.MultilinearDepthHierarchyAtlas.cels18_superconstant_depth_hierarchy_pillar`,
   `PNP.MultilinearDepthHierarchyAtlas.cls19_imm2_lower_bounds_and_separation_pillar`);
4. Agrawal–Vinay / Koiran / Tavenas depth-4 chasm, GKKS depth-3 chasm, and conditional `VP ≠ VNP`
   triggers (`PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`,
   `PNP.AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp`). -/
theorem kos19_algebraic_depth_and_chasm_bridges_pillar :
    type_of% @PNP.VSBRMainTheorem.vsbr_log_depth_reduction ∧
    type_of% @PNP.VSBRMainTheorem.vsbr_general_circuit_log_depth_reduction ∧
    type_of% @PNP.VSBRMainTheorem.vsbr_alg_circuit_log_depth_reduction ∧
    type_of% @PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas ∧
    type_of% @PNP.MultilinearDepthHierarchyAtlas.cels18_superconstant_depth_hierarchy_pillar ∧
    type_of% @PNP.MultilinearDepthHierarchyAtlas.cls19_imm2_lower_bounds_and_separation_pillar ∧
    type_of% @PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas ∧
    type_of% @PNP.AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp :=
  ⟨@PNP.VSBRMainTheorem.vsbr_log_depth_reduction,
   @PNP.VSBRMainTheorem.vsbr_general_circuit_log_depth_reduction,
   @PNP.VSBRMainTheorem.vsbr_alg_circuit_log_depth_reduction,
   PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas,
   PNP.MultilinearDepthHierarchyAtlas.cels18_superconstant_depth_hierarchy_pillar,
   PNP.MultilinearDepthHierarchyAtlas.cls19_imm2_lower_bounds_and_separation_pillar,
   PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas,
   @PNP.AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp⟩

end AlgebraicBridgesPillar

/-! ## Section 4: Pillar 4 — Peano-Free Four-Barrier Synthesis -/

section PeanoFreeBarriersPillar

/-- **Pillar 4 (`kos19_peano_free_four_barriers_synthesis`):**
Connects `KOS '19` to all four formal complexity-theoretic barriers without any Peano consistency
hypothesis, uniting `MultilinearDepthHierarchyAtlas.multilinear_hierarchy_peano_free_barriers_synthesis`
(relativization & algebrization, Razborov–Rudich natural proofs, indirect diagonalization, and
Williams `CAPP`) with `BDS22GoldenRatioLSTAndBarrierAtlas.bds22_classical_and_bounded_arithmetic_barrier_anchors`
(including `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast). -/
theorem kos19_peano_free_four_barriers_synthesis :
    type_of% @PNP.MultilinearDepthHierarchyAtlas.multilinear_hierarchy_peano_free_barriers_synthesis ∧
    type_of% @PNP.BDS22GoldenRatioLSTAndBarrierAtlas.bds22_classical_and_bounded_arithmetic_barrier_anchors :=
  ⟨PNP.MultilinearDepthHierarchyAtlas.multilinear_hierarchy_peano_free_barriers_synthesis,
   PNP.BDS22GoldenRatioLSTAndBarrierAtlas.bds22_classical_and_bounded_arithmetic_barrier_anchors⟩

end PeanoFreeBarriersPillar

/-! ## Section 5: Isolated Peano-Consistent Grand Capstone -/

section PeanoCapstone

/-- **Grand Unified `KOS '19` Multilinear Depth-Reduction & Barrier Capstone
(`kos19_multilinear_depth_reduction_peano_grand_capstone`):**
The **sole** theorem in this atlas requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
unites Pillars 1–4 (`kos19_edge_frontier_and_balance_pillar`, `kos19_depth_delta_reduction_pillar`,
`kos19_algebraic_depth_and_chasm_bridges_pillar`, `kos19_peano_free_four_barriers_synthesis`) with
`BDS22GoldenRatioLSTAndBarrierAtlas.bds22_grand_barrier_and_golden_ratio_capstone`,
`MultilinearDepthHierarchyAtlas.multilinear_depth_hierarchy_peano_grand_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem kos19_multilinear_depth_reduction_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @kos19_edge_frontier_and_balance_pillar ∧
    type_of% @kos19_depth_delta_reduction_pillar ∧
    type_of% @kos19_algebraic_depth_and_chasm_bridges_pillar ∧
    type_of% @kos19_peano_free_four_barriers_synthesis ∧
    type_of% @PNP.BDS22GoldenRatioLSTAndBarrierAtlas.bds22_grand_barrier_and_golden_ratio_capstone ∧
    type_of% @PNP.MultilinearDepthHierarchyAtlas.multilinear_depth_hierarchy_peano_grand_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨kos19_edge_frontier_and_balance_pillar,
   kos19_depth_delta_reduction_pillar,
   kos19_algebraic_depth_and_chasm_bridges_pillar,
   kos19_peano_free_four_barriers_synthesis,
   PNP.BDS22GoldenRatioLSTAndBarrierAtlas.bds22_grand_barrier_and_golden_ratio_capstone,
   PNP.MultilinearDepthHierarchyAtlas.multilinear_depth_hierarchy_peano_grand_capstone,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoCapstone

end PNP.KOS19MultilinearDepthReductionAtlas
