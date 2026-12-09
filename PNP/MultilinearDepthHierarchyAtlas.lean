/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CELS18SeriesParallelMultilinearCore
import PNP.CELS18BaseCase
import PNP.CELS18Case1Downward
import PNP.CELS18SuperconstantDepthHierarchy
import PNP.CLSIMM2MultilinearFormulaLB
import PNP.CLSIMM2LowerBoundsAndSeparation
import PNP.ConstDepthMultilinearAtlas
import PNP.Depth4IMMLowerBoundAtlas
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.GrandBarrierSynthesis

/-!
# Multilinear Algebraic Circuit Depth Hierarchy & `IMM_{2,d}` Lower Bounds Atlas (`CELS '18` / `CLS '19`)

This integration atlas unifies the formalization of superconstant-depth syntactic multilinear
algebraic circuit depth hierarchies and tight `2 × 2` Iterated Matrix Multiplication (`IMM_{2,d}`)
multilinear formula and circuit lower bounds with the surrounding algebraic-complexity and
complexity-theoretic barrier atlases in `PNP`. It imports zero Mathlib modules directly (`PNP.*`
only), keeps all algebraic and barrier pillars Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to a single capstone theorem.

## Primary Peer-Reviewed Sources

- Suryajith Chillara, Christian Engels, Nutan Limaye, and Srikanth Srinivasan, *A Near-Optimal
  Depth-Hierarchy Theorem for Small-Depth Multilinear Circuits*, *FOCS '18*, pp. 934–945,
  `doi:10.1109/focs.2018.00092` (`arXiv:1804.02520`).
- Suryajith Chillara, Nutan Limaye, and Srikanth Srinivasan, *Small-Depth Multilinear Formula Lower
  Bounds for Iterated Matrix Multiplication with Applications*, *SIAM J. Comput.* **48**(4):
  1284–1302, 2019, `doi:10.1137/18m1191567` (preliminary version *STACS '18*, `arXiv:1710.05481`).
- Ankit Gupta, Pritish Kamath, Neeraj Kayal, and Ramprasad Saptharishi, *Arithmetic Circuits:
  A Chasm at Depth Three*, *FOCS '13*, pp. 578–587, `doi:10.1109/focs.2013.68`; journal version
  *SIAM J. Comput.* **45**(3):1064–1079, 2016, `doi:10.1137/140957123`.

## Five-Section Architecture

1. **Section 1 — Unified `CELS '18` Superconstant-Depth Multilinear Hierarchy Pillar
   (`cels18_superconstant_depth_hierarchy_pillar`):**
   - Relative-rank calculus (`relrk_le_one`, `relrk_add_le`, `relrk_mul_eq`, `relrk_linear_le`),
     series-parallel polynomials `celsPoly` (`P^{(Δ)}`), linear-size depth-`(2Δ+1)` upper bounds
     (`celsPoly_linear_size_circuit`), and deterministic full-rank witnesses
     (`celsPoly_restr_full_rank`).
   - Self-contained Turán greedy independent-set read-16 conflict bound (`read16_conflict_indep_set`)
     and base-case `Δ = 1` product-gate rank collapse (`cels_thm16_base`).
   - Downward induction for Case 0 & Case 1 (`cels_case1_downward_ind`, `cels_thm16_case0`,
     `cels_thm16_case1`), Case 2, Case 3 with exact `256 · k^5` divisor (`cels_case3b_M_prime_ge`,
     `cels_thm16_case2`, `cels_thm16_case3`), main rank-collapse induction (`cels_thm16`),
     superconstant-depth circuit lower bound (`cels_thm13`), `Δ = o(log N / log log N)` hierarchy
     (`cels_cor14`), and consecutive alternating-depth separation for both parities (`cels_cor15`).
2. **Section 2 — Unified `CLS '19` Tight `IMM_{2,d}` Lower Bounds & Characteristic-Zero Separation
   (`cls19_imm2_lower_bounds_and_separation_pillar`):**
   - Divide-and-conquer multilinear `(ΣΠ)^Δ` upper bound (`cls_lemma7_formula_ub`), structural
     decomposition (`cls_lemma6_extract_list`, `cls_lemma16_amgm`, `cls_lemma15_decomp`), and
     Algorithm 1 deterministic high-rank witness (`cls_lemma18_part1`) + exponential rank-collapse
     tails (`cls_claim19`, `cls_lemma18_part2`, `cls_claim21`, `cls_lemma18_part3`).
   - Tight `2^{Ω(Δ · d^{1/Δ})}` multilinear formula lower bound (`cls_thm10_parametric`,
     `cls_cor12_formula_lb`), `2^{Ω(d^{1/Δ})}` multilinear circuit lower bound
     (`cls_cor11_circuit_lb`), and tightness of Brent's `O(log s)` depth reduction
     (`cls_cor13_brent_tightness`).
   - Characteristic-zero general-vs-multilinear depth-`Δ` formula separation via live
     `gkks_depth4_to_depth3_collapse` (`cls_claim9_gkks`, `cls_lemma8_gen_formula_ub`,
     `cls_cor14_gen_vs_multilin_sep`) paired with the explicit characteristic-`2` polarization
     counterexample in `ZMod 2` (`cls_char2_polarization_counterexample`).
3. **Section 3 — Algebraic Complexity & Depth-Hierarchy Bridges
   (`multilinear_hierarchy_algebraic_bridges_pillar`):**
   - Connects Sections 1–2 directly to the Raz–Yehudayoff constant-depth multilinear atlas
     (`PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas`), the FLMS
     depth-4 `IMM_{n,d}` lower-bound atlas (`PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas`),
     and the VSBR / AVT / GKKS algebraic chasm & `VP ≠ VNP` atlas
     (`PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`).
4. **Section 4 — Peano-Free Four-Barrier Synthesis
   (`multilinear_hierarchy_peano_free_barriers_synthesis`):**
   - Unites all four formal complexity barriers (relativization & algebrization, Razborov–Rudich
     natural proofs vs. non-extensionality, indirect diagonalization, and Williams `CAPP`/`n + G`
     frontier) without any Peano consistency assumption.
5. **Section 5 — Single Peano-Consistent Grand Capstone
   (`multilinear_depth_hierarchy_peano_grand_capstone`):**
   - The sole theorem in this atlas assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
     combining Sections 1–4 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.MultilinearDepthHierarchyAtlas

open PNP.CELS18SeriesParallelMultilinearCore
open PNP.CELS18BaseCase
open PNP.CELS18Case1Downward
open PNP.CELS18SuperconstantDepthHierarchy
open PNP.CLSIMM2MultilinearFormulaLB
open PNP.CLSIMM2LowerBoundsAndSeparation

/-! ## Section 1: Unified `CELS '18` Superconstant-Depth Multilinear Hierarchy Pillar -/

section CELS18Pillar

/-- **Pillar 1 (`cels18_superconstant_depth_hierarchy_pillar`):**
Unites the complete `CELS '18` superconstant-depth syntactic multilinear hierarchy across all four
core modules (`CELS18SeriesParallelMultilinearCore`, `CELS18BaseCase`, `CELS18Case1Downward`,
`CELS18SuperconstantDepthHierarchy`):
1. Relative-rank calculus (`relrk_le_one`, `relrk_add_le`, `relrk_mul_eq`, `relrk_linear_le`);
2. Series-parallel polynomials `celsPoly`, linear-size depth-`(2Δ+1)` upper bounds, and
   deterministic full-rank witnesses (`celsPoly_linear_size_circuit`, `celsPoly_restr_full_rank`);
3. Self-contained Turán greedy independent-set read-16 conflict bound (`read16_conflict_indep_set`)
   and base-case `Δ = 1` product-gate rank collapse (`cels_thm16_base`);
4. Downward induction and Case 0–3 rank collapse with exact `256 · k^5` Case `(3b)` divisor
   (`cels_case1_downward_ind`, `cels_thm16_case0`, `cels_thm16_case1`, `cels_thm16_case2`,
   `cels_case3b_M_prime_ge`, `cels_thm16_case3`, `cels_thm16`);
5. Superconstant-depth circuit lower bound (`cels_thm13`), `Δ = o(log N / log log N)` depth
   hierarchy (`cels_cor14`), and consecutive alternating-depth separation for both parities
   (`cels_cor15`). -/
theorem cels18_superconstant_depth_hierarchy_pillar :
    type_of% @relrk_le_one ∧
    type_of% @relrk_add_le ∧
    type_of% @relrk_mul_eq ∧
    type_of% @relrk_linear_le ∧
    type_of% @celsPoly_linear_size_circuit ∧
    type_of% @celsPoly_restr_full_rank ∧
    type_of% @read16_conflict_indep_set ∧
    type_of% @cels_thm16_base ∧
    type_of% @cels_case1_downward_ind ∧
    type_of% @cels_thm16_case0 ∧
    type_of% @cels_thm16_case1 ∧
    type_of% @cels_thm16_case2 ∧
    type_of% @cels_case3b_M_prime_ge ∧
    type_of% @cels_thm16_case3 ∧
    type_of% @cels_thm16 ∧
    type_of% @cels_thm13 ∧
    type_of% @cels_cor14 ∧
    type_of% @cels_cor15 :=
  ⟨@relrk_le_one,
   @relrk_add_le,
   @relrk_mul_eq,
   @relrk_linear_le,
   @celsPoly_linear_size_circuit,
   @celsPoly_restr_full_rank,
   @read16_conflict_indep_set,
   @cels_thm16_base,
   @cels_case1_downward_ind,
   @cels_thm16_case0,
   @cels_thm16_case1,
   @cels_thm16_case2,
   @cels_case3b_M_prime_ge,
   @cels_thm16_case3,
   @cels_thm16,
   @cels_thm13,
   @cels_cor14,
   @cels_cor15⟩

end CELS18Pillar

/-! ## Section 2: Unified `CLS '19` Tight `IMM_{2,d}` Lower Bounds & Separation Pillar -/

section CLS19Pillar

/-- **Pillar 2 (`cls19_imm2_lower_bounds_and_separation_pillar`):**
Unites the complete `CLS '19` formalization across `CLSIMM2MultilinearFormulaLB` and
`CLSIMM2LowerBoundsAndSeparation`:
1. Formula-size vs. product-gate count (`treeProdCount_le_treeFormSize`,
   `MultilinAC0Circuit.exists_sumMLTree_prodCount`) and divide-and-conquer `(ΣΠ)^Δ` upper bound
   (`cls_lemma7_formula_ub`);
2. Structural decomposition (`cls_lemma6_extract_list`, `cls_lemma16_amgm`, `cls_lemma15_decomp`);
3. Algorithm 1 random restriction: deterministic high-rank witness for `IMM_{2,d}` over every field
   (`cls_imm_restr_eval`, `cls_lemma18_part1`) and exponential rank-collapse tails for `t`-product
   and `r`-simple polynomials (`cls_claim19`, `cls_lemma18_part2`, `cls_claim21`,
   `cls_lemma18_part3`);
4. Tight `2^{Ω(Δ · d^{1/Δ})}` multilinear formula lower bound (`cls_thm10_parametric`,
   `cls_cor12_formula_lb`), `2^{Ω(d^{1/Δ})}` multilinear circuit lower bound
   (`cls_cor11_circuit_lb`), and tightness of Brent's `O(log s)` depth reduction
   (`cls_cor13_brent_tightness`);
5. Characteristic-zero general-vs-multilinear depth-`Δ` formula separation via live
   `gkks_depth4_to_depth3_collapse` (`cls_claim9_gkks`, `cls_lemma8_gen_formula_ub`,
   `cls_cor14_gen_vs_multilin_sep`) and the explicit `ZMod 2` polarization counterexample
   (`cls_char2_polarization_counterexample`). -/
theorem cls19_imm2_lower_bounds_and_separation_pillar :
    type_of% @treeProdCount_le_treeFormSize ∧
    type_of% @MultilinAC0Circuit.exists_sumMLTree_prodCount ∧
    type_of% @cls_lemma7_formula_ub ∧
    type_of% @cls_lemma6_extract_list ∧
    type_of% @cls_lemma16_amgm ∧
    type_of% @cls_lemma15_decomp ∧
    type_of% @cls_imm_restr_eval ∧
    type_of% @cls_lemma18_part1 ∧
    type_of% @cls_claim19 ∧
    type_of% @cls_lemma18_part2 ∧
    type_of% @cls_claim21 ∧
    type_of% @cls_lemma18_part3 ∧
    type_of% @cls_thm10_parametric ∧
    type_of% @cls_cor12_formula_lb ∧
    type_of% @cls_cor11_circuit_lb ∧
    type_of% @cls_cor13_brent_tightness ∧
    type_of% @cls_claim9_gkks ∧
    type_of% @cls_lemma8_gen_formula_ub ∧
    type_of% @cls_cor14_gen_vs_multilin_sep ∧
    type_of% @cls_char2_polarization_counterexample :=
  ⟨@treeProdCount_le_treeFormSize,
   @MultilinAC0Circuit.exists_sumMLTree_prodCount,
   @cls_lemma7_formula_ub,
   @cls_lemma6_extract_list,
   @cls_lemma16_amgm,
   @cls_lemma15_decomp,
   @cls_imm_restr_eval,
   @cls_lemma18_part1,
   @cls_claim19,
   @cls_lemma18_part2,
   @cls_claim21,
   @cls_lemma18_part3,
   @cls_thm10_parametric,
   @cls_cor12_formula_lb,
   @cls_cor11_circuit_lb,
   @cls_cor13_brent_tightness,
   @cls_claim9_gkks,
   @cls_lemma8_gen_formula_ub,
   @cls_cor14_gen_vs_multilin_sep,
   @cls_char2_polarization_counterexample⟩

end CLS19Pillar

/-! ## Section 3: Algebraic Complexity & Depth-Hierarchy Bridges (Peano-Free) -/

section AlgebraicBridges

/-- **Pillar 3 (`multilinear_hierarchy_algebraic_bridges_pillar`):**
Positions the `CELS '18` superconstant-depth multilinear hierarchy and `CLS '19` `IMM_{2,d}` lower
bounds directly beside the three live algebraic-complexity atlases in `PNP` (all Peano-free):
1. Raz–Yehudayoff (2009) constant-depth multilinear lower bounds & strict hierarchy
   (`PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas`);
2. Fournier–Limaye–Malod–Srinivasan (2015) homogeneous depth-4 `IMM_{n,d}` lower bounds and Tavenas
   optimality (`PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas`);
3. VSBR (1983), Agrawal–Vinay / Koiran / Tavenas depth-4 chasm, and GKKS (2013/2016)
   characteristic-zero depth-3 chasm & conditional `VP ≠ VNP` triggers
   (`PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`). -/
theorem multilinear_hierarchy_algebraic_bridges_pillar :
    type_of% @PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas ∧
    type_of% @PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas ∧
    type_of% @PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas :=
  ⟨PNP.ConstDepthMultilinearAtlas.const_depth_multilinear_ry09_grand_atlas,
   PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas,
   PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas⟩

end AlgebraicBridges

/-! ## Section 4: Peano-Free Four-Barrier Synthesis -/

section PeanoFreeFourBarriers

/-- **Pillar 4 (`multilinear_hierarchy_peano_free_barriers_synthesis`):**
Unites all four formal complexity-theoretic barriers without any Peano consistency hypothesis:
1. Relativization & algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
   `MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis`);
2. Razborov–Rudich natural proofs vs. `firstHardTable` non-extensionality (`NaturalProofsBarrier`);
3. Indirect diagonalization quartic ceiling & `barrierModel` (`SATTimeSpaceTradeoff`);
4. Williams `CAPP` / `n + G` frontier (`EasyWitnessWilliamsBridge`). -/
theorem multilinear_hierarchy_peano_free_barriers_synthesis :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.OracleCircuit.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   fun p x m T => (PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun {_ _ _ _} => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩

end PeanoFreeFourBarriers

/-! ## Section 5: Single Peano-Consistent Grand Capstone -/

section PeanoGrandCapstone

/-- **Grand Synthesis Capstone (`multilinear_depth_hierarchy_peano_grand_capstone`):**
The **sole** theorem in this atlas requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
unites all four Peano-free pillars (`cels18_superconstant_depth_hierarchy_pillar`,
`cls19_imm2_lower_bounds_and_separation_pillar`, `multilinear_hierarchy_algebraic_bridges_pillar`,
`multilinear_hierarchy_peano_free_barriers_synthesis`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem multilinear_depth_hierarchy_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @cels18_superconstant_depth_hierarchy_pillar ∧
    type_of% @cls19_imm2_lower_bounds_and_separation_pillar ∧
    type_of% @multilinear_hierarchy_algebraic_bridges_pillar ∧
    type_of% @multilinear_hierarchy_peano_free_barriers_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cels18_superconstant_depth_hierarchy_pillar,
   cls19_imm2_lower_bounds_and_separation_pillar,
   multilinear_hierarchy_algebraic_bridges_pillar,
   multilinear_hierarchy_peano_free_barriers_synthesis,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.MultilinearDepthHierarchyAtlas
