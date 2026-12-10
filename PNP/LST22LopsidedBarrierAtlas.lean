/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LST22TreebiasDirichletCore
import PNP.LST22UPTAndIMMLopsidedCore
import PNP.LST22DyadicTightnessAndIMMLem7Core
import PNP.LST22LopsidedOptimalBarrierTheorem
import PNP.LST22HigherDepthBarrierCore
import PNP.BDS22RelativeRankBarrierCore
import PNP.LSTConstantDepthConversionCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# LST '22 Lopsided Set-Multilinear `Treebias` & Higher-Depth Barrier Atlas

Capstone synthesis of Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas, *On the Partial
Derivative Method Applied to Lopsided Set-Multilinear Polynomials* (*CCC* 2022, LIPIcs Vol. 234,
Art. 32, `https://doi.org/10.4230/LIPIcs.CCC.2022.32`; ECCC Report TR22-090,
`https://eccc.weizmann.ac.il/report/2022/090/`), establishing both the sharp `Θ(d^{1/4})` depth-3
`Treebias` characterization (yielding an `N^{Ω(d^{1/4})}` constant-depth `IMM` lower bound) and
the higher-depth barrier `Treebias_Δ(W) ≤ O_Δ(d^{1 / Γ(Δ)})` with a repaired leading constant:

1. **Pillar 1 — `Treebias`, Generalized Dirichlet, `UPT` Decomposition, Dyadic Tightness, &
   Greedy-Permuted `IMM` (`PNP.LST22TreebiasDirichletCore`, `PNP.LST22UPTAndIMMLopsidedCore`,
   `PNP.LST22DyadicTightnessAndIMMLem7Core`):**
   - Formalizes `WTree`, `Pathbias`, `Treebias`, `Nodebias`, `Proposition 8`
     (`lst22_prop8_pathBias_eq`), `Proposition 17` (`lst22_prop17_nodeBias_treeBias_equiv`), and
     the Generalized Dirichlet Principle `Lemma 9` (`lst22_lemma9_generalized_dirichlet`).
   - Proves the `d^{3d}` canonical `UPT` decomposition `Lemma 12` (`lst22_lemma12_upt_decomp`),
     `UPT` relative-rank upper bound `Lemma 13` (`lst22_lemma13_upt_relRank_ub`), and `Theorem 3`
     Part 1 for both set-multilinear and unrestricted constant-depth circuits
     (`lst22_theorem3_part1_circuit`, `lst22_theorem3_part1_constDepth`).
   - Proves `Lemma 14` (`lst22_lemma14_wordVar_full_rank`) and pure-rational dyadic `Theorem 3`
     Part 2 (`lst22_theorem3_part2_wordSig`), together with greedy sign-alternating permuted
     `IMM` projections (`Lemma 7`: `lst22_lemma7_imm_setMultilin_lb`,
     `lst22_lemma7_imm_constDepth_lb`).
2. **Pillar 2 — Structural `Treebias` Operations & Depth-3 Upper Bound `O(d^{1/4})`
   (`PNP.LST22LopsidedOptimalBarrierTheorem`):**
   - Proves `Lemma 18` grouping/pasting (`lst22_lemma18_grouping_paste`), `Lemma 19`
     preprocessing (`lst22_lemma19_preprocessing`), `Lemma 20` balanced-tree bias
     (`lst22_lemma20_balanced_tree`), `Lemma 21` pasting (`lst22_lemma21_pasting`), and
     `Lemma 22` balancing (`lst22_lemma22_balancing`).
   - Discharges `Lemma 24` depth-3 halving (`lst22_lemma24_depth3_halving`) and proves
     `Theorem 23` (`lst22_theorem23_depth3_nodebias_ub`: `Nodebias_3(W) ≤ 65536 · d^{1/4}`).
3. **Pillar 3 — Optimal Depth-3 `Θ(d^{1/4})`, Repaired Higher-Depth Barrier `Theorem 27`, &
   Physical `Type 0` Witnesses (`PNP.LST22HigherDepthBarrierCore`):**
   - Proves the matching depth-3 lower bound `Proposition 25` (`lst22_prop25_depth3_nodebias_lb`,
     `lst22_prop25_intWord_spec`) and `Theorem 4` (`lst22_theorem4_optimal_depth3`:
     `max_W Treebias_3(W) = Θ(d^{1/4})` and `N^{Ω(d^{1/4})}` `IMM` lower bound).
   - Falsifies the paper's original constant `2 · 2^{Δ · Γ(Δ)}` at `Δ = 1025` for inequalities
     `(13)` and `(14)` (`lst22_orig_C_delta_fails_13_14`), proves that the repaired constant
     `lst22RepairedC Δ = 2 · 2^{Δ · ⌈log₂ Δ⌉ · Γ(Δ)}` passes `(12)–(14)` for all `Δ ≥ 1025`
     (`lst22_repaired_C_delta_passes_12_13_14`), and establishes `Lemma 28`
     (`lst22_lemma28_higher_depth_halving`) and `Theorem 27` / `Theorem 5`
     (`lst22_theorem27_higher_depth_barrier`:
     `Nodebias_Δ(W) ≤ lst22RepairedC Δ · d^{1 / Γ(Δ)}`).
   - Provides constructive clocked `Type 0` `BinaryMachine` witnesses
     (`lst22_type0_binaryMachine_witnesses`).
4. **Comparative `BDS22`/`LST21` Bridge, Peano-Free Four-Barrier Fence, & Peano Capstone
   (`Sections 1–3`):**
   - Pairs LST '22 (`Theorem 4` and `Theorem 27`) side-by-side with `BDS22RelativeRankBarrierCore`
     (*MFCS* 2022, `https://doi.org/10.4230/LIPIcs.MFCS.2022.18`) and
     `LSTConstantDepthConversionCore` (*J. ACM* 2025 / *FOCS* 2021,
     `https://doi.org/10.1145/3734215`).
   - Packages the Peano-free four-barrier fence (relativization, algebrization, natural proofs,
     Pich `VTC⁰`/`VNC¹` unprovability) and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `lst22_peano_consistent_grand_barrier_capstone`.

## References

- Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas (2022), *On the Partial Derivative
  Method Applied to Lopsided Set-Multilinear Polynomials*, *CCC 2022*, LIPIcs Vol. 234, Art. 32
  (`https://doi.org/10.4230/LIPIcs.CCC.2022.32`; ECCC Report TR22-090,
  `https://eccc.weizmann.ac.il/report/2022/090/`).
- C. S. Bhargav, Sagnik Dutta, and Nitin Saxena (2022), *Improved Lower Bound, and Proof Barrier,
  for Constant Depth Algebraic Circuits*, *MFCS 2022*, LIPIcs Vol. 241, Art. 18
  (`https://doi.org/10.4230/LIPIcs.MFCS.2022.18`).
- Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas (2025), *Superpolynomial Lower Bounds
  Against Low-Depth Algebraic Circuits*, *J. ACM* 72(4) (`https://doi.org/10.1145/3734215`;
  *FOCS* 2021, ECCC Report TR21-081 `https://eccc.weizmann.ac.il/report/2021/081/`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LST22LopsidedBarrierAtlas

/-! ## Section 1: Pillars 1–3, Headline Separations, & `BDS22`/`LST21` Bridge -/

/-- **Pillar 1 (`lst22_pillar1_treebias_upt_imm`):**
combinatorial `Treebias`/`Nodebias` equivalence (`Propositions 8 & 17`), Generalized Dirichlet
Principle (`Lemma 9`), `d^{3d}` `UPT` decomposition and relative-rank ceiling (`Lemmas 12–13`,
`Theorem 3` Part 1), full-rank dyadic tightness (`Lemma 14`, `Theorem 3` Part 2), and
greedy-permuted `IMM` lower bounds (`Lemma 7`) across set-multilinear and constant-depth circuits. -/
theorem lst22_pillar1_treebias_upt_imm :
    (type_of% @PNP.LST22TreebiasDirichletCore.lst22_prop8_pathBias_eq) ∧
    (type_of% @PNP.LST22TreebiasDirichletCore.lst22_prop17_nodeBias_treeBias_equiv) ∧
    (type_of% @PNP.LST22TreebiasDirichletCore.lst22_lemma9_generalized_dirichlet) ∧
    (type_of% @PNP.LST22UPTAndIMMLopsidedCore.lst22_lemma12_upt_decomp) ∧
    (type_of% @PNP.LST22UPTAndIMMLopsidedCore.lst22_lemma13_upt_relRank_ub) ∧
    (type_of% @PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_constDepth) ∧
    (type_of% @PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_circuit) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma14_wordVar_full_rank) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_theorem3_part2_wordSig) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_setMultilin_lb) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb) :=
  ⟨@PNP.LST22TreebiasDirichletCore.lst22_prop8_pathBias_eq,
   @PNP.LST22TreebiasDirichletCore.lst22_prop17_nodeBias_treeBias_equiv,
   @PNP.LST22TreebiasDirichletCore.lst22_lemma9_generalized_dirichlet,
   @PNP.LST22UPTAndIMMLopsidedCore.lst22_lemma12_upt_decomp,
   @PNP.LST22UPTAndIMMLopsidedCore.lst22_lemma13_upt_relRank_ub,
   @PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_constDepth,
   @PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_circuit,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma14_wordVar_full_rank,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_theorem3_part2_wordSig,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_setMultilin_lb,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb⟩

/-- **Pillar 2 (`lst22_pillar2_depth3_structural_ub`):**
structural `Treebias` surgery (`Lemmas 18–22`: grouping, preprocessing, balanced-tree bound,
pasting, and balancing), depth-3 halving (`Lemma 24`), and the optimal depth-3 `Nodebias` ceiling
`Nodebias_3(W) ≤ 65536 · d^{1/4}` (`Theorem 23`). -/
theorem lst22_pillar2_depth3_structural_ub :
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma18_grouping_paste) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma19_preprocessing) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma20_balanced_tree) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma21_pasting) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma22_balancing) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma24_depth3_halving) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_theorem23_depth3_nodebias_ub) :=
  ⟨@PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma18_grouping_paste,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma19_preprocessing,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma20_balanced_tree,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma21_pasting,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma22_balancing,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_lemma24_depth3_halving,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_theorem23_depth3_nodebias_ub⟩

/-- **Pillar 3 (`lst22_pillar3_higher_depth_and_witnesses`):**
matching depth-3 lower bound (`Proposition 25`) and `Theorem 4`, falsification of the paper's
original `C_Δ = 2 · 2^{Δ · Γ(Δ)}` at `Δ = 1025`, verification of the repaired constant
`lst22RepairedC Δ`, higher-depth halving (`Lemma 28`), `Theorem 27` / `Theorem 5`, and
constructive clocked `Type 0` `BinaryMachine` witnesses. -/
theorem lst22_pillar3_higher_depth_and_witnesses :
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_prop25_depth3_nodebias_lb) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_prop25_intWord_spec) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_orig_C_delta_fails_13_14) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_repaired_C_delta_passes_12_13_14) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_lemma28_higher_depth_halving) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_type0_binaryMachine_witnesses) :=
  ⟨@PNP.LST22HigherDepthBarrierCore.lst22_prop25_depth3_nodebias_lb,
   @PNP.LST22HigherDepthBarrierCore.lst22_prop25_intWord_spec,
   @PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3,
   @PNP.LST22HigherDepthBarrierCore.lst22_orig_C_delta_fails_13_14,
   @PNP.LST22HigherDepthBarrierCore.lst22_repaired_C_delta_passes_12_13_14,
   @PNP.LST22HigherDepthBarrierCore.lst22_lemma28_higher_depth_halving,
   @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier,
   @PNP.LST22HigherDepthBarrierCore.lst22_type0_binaryMachine_witnesses⟩

/-- **Flagship LST '22 Headline Theorem (`lst22_flagship_separations_headline`):**
flat projection combining `Theorem 3` (both circuit upper bound and dyadic word tightness),
`Lemma 7` (`IMM` lower bound), `Theorem 23` (`Nodebias_3 ≤ 65536 · d^{1/4}`), `Theorem 4`
(`Θ(d^{1/4})` optimality and `N^{Ω(d^{1/4})}` separation), the `Δ = 1025` constant falsification,
repaired `Theorem 27` / `Theorem 5` higher-depth barrier, and `Type 0` `BinaryMachine` witnesses. -/
theorem lst22_flagship_separations_headline :
    (type_of% @PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_circuit) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_theorem3_part2_wordSig) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb) ∧
    (type_of% @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_theorem23_depth3_nodebias_ub) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_orig_C_delta_fails_13_14) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_type0_binaryMachine_witnesses) :=
  ⟨@PNP.LST22UPTAndIMMLopsidedCore.lst22_theorem3_part1_circuit,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_theorem3_part2_wordSig,
   @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb,
   @PNP.LST22LopsidedOptimalBarrierTheorem.lst22_theorem23_depth3_nodebias_ub,
   @PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3,
   @PNP.LST22HigherDepthBarrierCore.lst22_orig_C_delta_fails_13_14,
   @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier,
   @PNP.LST22HigherDepthBarrierCore.lst22_type0_binaryMachine_witnesses⟩

/-- **LST '22 vs. `BDS22` & `LST21` Comparative Algebraic-Barrier Bridge
(`lst22_vs_bds22_lst21_comparative_bridge`):**
simultaneously exhibits:
1. LST '22 sharp depth-3 `max Treebias_3 = Θ(d^{1/4})` (`Theorem 4`) and repaired higher-depth
   `Treebias_Δ ≤ O_Δ(d^{1 / Γ(Δ)})` barrier (`Theorem 27`),
2. `BDS22RelativeRankBarrierCore` Fibonacci-exponent set-multilinear/general lower bounds
   (`Theorems 1–2`) and relative-rank multi-size barrier (`Theorem 3`, `Corollary 4`), and
3. `LSTConstantDepthConversionCore` unrestricted-to-set-multilinear escalation and baseline
   super-polynomial `IMM` separation (`d^{1 / (2 ^ Δ - 1)}`, beating `d^{1/7}` at depth 3). -/
theorem lst22_vs_bds22_lst21_comparative_bridge :
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3) ∧
    (type_of% @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier) ∧
    (type_of% @PNP.BDS22RelativeRankBarrierCore.bds22_theorem1_general_circuit_lb) ∧
    (type_of% @PNP.BDS22RelativeRankBarrierCore.bds22_theorem2_setMultilin_lb) ∧
    (type_of% @PNP.BDS22RelativeRankBarrierCore.bds22_theorem3_multiSize_barrier) ∧
    (type_of% @PNP.BDS22RelativeRankBarrierCore.bds22_corollary4_relative_rank_barrier) ∧
    (type_of% @PNP.LSTConstantDepthConversionCore.lst_depthDelta_to_setMultilinear) ∧
    (type_of% @PNP.LSTConstantDepthConversionCore.lst_constant_depth_imm_superpoly_lb) ∧
    (type_of% @PNP.LSTConstantDepthConversionCore.lst_constant_depth_imm_beats_any_poly) :=
  ⟨@PNP.LST22HigherDepthBarrierCore.lst22_theorem4_optimal_depth3,
   @PNP.LST22HigherDepthBarrierCore.lst22_theorem27_higher_depth_barrier,
   @PNP.BDS22RelativeRankBarrierCore.bds22_theorem1_general_circuit_lb,
   @PNP.BDS22RelativeRankBarrierCore.bds22_theorem2_setMultilin_lb,
   @PNP.BDS22RelativeRankBarrierCore.bds22_theorem3_multiSize_barrier,
   @PNP.BDS22RelativeRankBarrierCore.bds22_corollary4_relative_rank_barrier,
   @PNP.LSTConstantDepthConversionCore.lst_depthDelta_to_setMultilinear,
   @PNP.LSTConstantDepthConversionCore.lst_constant_depth_imm_superpoly_lb,
   @PNP.LSTConstantDepthConversionCore.lst_constant_depth_imm_beats_any_poly⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`lst22_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem lst22_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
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

/-- Master **LST '22 Lopsided Set-Multilinear `Treebias` & Higher-Depth Barrier Atlas** package
uniting Pillars 1–3, the flat headline projection, the `BDS22`/`LST21` comparative algebraic-barrier
bridge, and the Peano-free four-barrier fence. -/
structure LST22LopsidedBarrierAtlasPackage : Prop where
  -- Pillar 1: `Treebias`/`Nodebias`, Generalized Dirichlet, `UPT` (`Thm 3` Pt 1), dyadic tightness, `IMM`.
  pillar1TreebiasUptImm : type_of% @lst22_pillar1_treebias_upt_imm
  -- Pillar 2: structural `Lemmas 18–22`, depth-3 halving (`Lemma 24`), and `Theorem 23` (`O(d^{1/4})`).
  pillar2Depth3StructuralUB : type_of% @lst22_pillar2_depth3_structural_ub
  -- Pillar 3: `Prop 25`, `Thm 4`, `Δ = 1025` falsification, repaired `Thm 27`, and `Type 0` witnesses.
  pillar3HigherDepthAndWitnesses : type_of% @lst22_pillar3_higher_depth_and_witnesses
  -- Flat flagship projection of the main theorems across the five core modules.
  headline : type_of% @lst22_flagship_separations_headline
  -- Side-by-side bridge with `BDS22` relative-rank barriers and `LST21` constant-depth conversion.
  bds22Lst21Bridge : type_of% @lst22_vs_bds22_lst21_comparative_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @lst22_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`lst22_peano_free_master_atlas`):**
constructive witness of `LST22LopsidedBarrierAtlasPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem lst22_peano_free_master_atlas : LST22LopsidedBarrierAtlasPackage where
  pillar1TreebiasUptImm := lst22_pillar1_treebias_upt_imm
  pillar2Depth3StructuralUB := lst22_pillar2_depth3_structural_ub
  pillar3HigherDepthAndWitnesses := lst22_pillar3_higher_depth_and_witnesses
  headline := lst22_flagship_separations_headline
  bds22Lst21Bridge := lst22_vs_bds22_lst21_comparative_bridge
  fourBarriersPeanoFree := lst22_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying the tight LST '22 numerical thresholds:
1. Depth-3 halving & contraction (`Lemma 24` / `Theorem 23`):
   - `16 ^ 4 = 65536` (`Theorem 23` base-case threshold),
   - `128 < 144` (`4 / (t - 1) < 12 / √d` whenever `d < 8 · (t - 1)^2`),
   - `11 ^ 4 < 2 * 10 ^ 4` (`(1 / 2)^{1/4} < 10 / 11` recursive halving contraction);
2. Original `C_Δ = 2 · 2^{Δ · Γ(Δ)}` falsification at `Δ = 1025`, `m = 512`:
   - `1025 ^ 10 < 2 ^ 101` (`log₂ 1025 < 101 / 10`, hence `ε(1025) < 101 / 10250`),
   - `274 ^ 10 < 2 ^ 81` (`Γ(512) = 2^{81 / 10} > 274`),
   - `2 * 100 ^ 4 < 119 ^ 4` (`2^{1/4} < 119 / 100`, hence `Γ(1025) < 1024 · 119 / 100 < 1219`),
   - `101 * (2 + 1025 * 1219) < 2 * 10250 * 1024 * 12` (falsifying `(13)` at `Δ = 1025`),
   - `101 * (2 + 1025 * 1219) < 4 * 10250 * 274 * 12` (falsifying `(14)` at `Δ = 1025`);
3. Repaired `lst22RepairedC Δ` & rational `ln 2` / `exp 1` checkpoints:
   - `2 ^ 10 < 1025 ∧ 1025 ≤ 2 ^ 11` (`⌈log₂ 1025⌉ = 11`),
   - `24 * 26880 < 35 * 18523` (`24 / 35 < ∑_{k=1}^7 1 / (k · 2^k) < ln 2`, so `(8 / 35) / ln 2 < 1 / 3`),
   - `13701 * 100 < 272 * 5040` (`∑_{k=0}^6 1 / k! + 1 / 2520 = 13701 / 5040 < 272 / 100`, so `exp 1 < 272 / 100`). -/
theorem lst22_numerical_and_threshold_decide_witnesses :
    (16 ^ 4 = 65536) ∧
    (128 < 144) ∧
    (11 ^ 4 < 2 * 10 ^ 4) ∧
    (1025 ^ 10 < 2 ^ 101) ∧
    (274 ^ 10 < 2 ^ 81) ∧
    (2 * 100 ^ 4 < 119 ^ 4) ∧
    (101 * (2 + 1025 * 1219) < 2 * 10250 * 1024 * 12) ∧
    (101 * (2 + 1025 * 1219) < 4 * 10250 * 274 * 12) ∧
    (2 ^ 10 < 1025) ∧
    (1025 ≤ 2 ^ 11) ∧
    (24 * 26880 < 35 * 18523) ∧
    (13701 * 100 < 272 * 5040) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`lst22_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the LST '22 six-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem lst22_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @lst22_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@lst22_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LST22LopsidedBarrierAtlas
