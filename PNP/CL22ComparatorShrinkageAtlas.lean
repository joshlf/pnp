/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CL22NechiporukAvgCaseCore
import PNP.CL22AvgCaseCorollariesCore
import PNP.CL22ComparatorSharpSATCore
import PNP.CL22PseudorandomWireShrinkageTheorem
import PNP.ComparatorCircuitValueRobustnessCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Cavalar–Lu (2022) Comparator Circuit Shrinkage, Average-Case Bounds, & `#SAT` Synthesis Atlas

This zero-Mathlib synthesis atlas completes our five-module formalization of Bruno P. Cavalar and
Zhenjian Lu, *Algorithms and Lower Bounds for Comparator Circuits from Shrinkage* (Proc. 13th
Innovations in Theoretical Computer Science Conference, ITCS 2022, LIPIcs vol. 215, pp. 34:1–34:22,
`https://doi.org/10.4230/LIPIcs.ITCS.2022.34`; *Algorithmica* 85 (2023), pp. 2441–2465,
`https://doi.org/10.1007/s00453-022-01091-y`), covering Sections 2–5 and Appendices A–B with zero
black-box assumptions (explicitly excluding the omitted conditional PRG Section 6 and external
learning Section 7):

1. **Average-Case Nečiporuk, `#SAT`, Pseudorandom Shrinkage, & `CC` Landscape Bridges (`Section 1`):**
   - `cl22_avg_case_and_nechiporuk_bridge`: unites explicit cyclotomic trinomial irreducibility
     `Φ_{3^{r+1}}(T) = T^{2·3^r} + T^{3^r} + 1`, the concatenated `RS ∘ Hadamard` list-decodable
     encoder (`cl22Enc`), clocked `BinaryMachine` `InP` realization of both `cl22EncWord` and
     `cl22AndreevWord`, Repaired `Lemma 20`, Kolmogorov-free `Theorem 12`, comparator circuit lower
     bounds (`Theorem 11`, `Theorem 1`, live `CompCircuit` bridge), deterministic branching programs
     (`DetBP`), and general `B₂` / De Morgan formulas.
   - `cl22_sharpSAT_and_pseudorandom_shrinkage_bridge`: unites `Lemma 13` permutation-tracked
     simplification trees, `Theorem 14` wire-parameterized `#SAT`, `Theorem 2` gate-parameterized
     `#SAT`, `Lemmas 21–22` `K`-wise independent tail bounds, Repaired `Lemma 23`, the explicit
     `𝔽_q` polynomial-hash `K`-wise selection generator `polyHashSelection`, and Repaired
     `Lemma 15` / `Lemma 24`.
   - `cl22_vs_gr20_and_ccv_landscape_bridge`: links `CL '22` to `Gál–Robere (2020)` comparator
     circuit theory (`parity_formula_vs_comparator_separation`, `DetBP.toCompCircuit_eval`) and the
     `ComparatorCircuitValueRobustnessCore` complexity landscape (`NL ⊆ CC ⊆ P`, `AC⁰(CCV) = CC`).
2. **Kernel `decide` Witnesses & Complete Eight-Defect Structural Repair Audit (`Section 2`):**
   - `cl22_decide_witnesses`: kernel-checked `decide` checkpoints for cyclotomic degree selection,
     `[CL22-E1]` TYPE-2 wire-swap failure, `Lemma 13` query checks, `[CL22-E6]` parameter gap, and
     `[CL22-E7]` Appendix A counterexample.
   - `cl22_all_structural_repairs_audit`: bundles all eight verified counterexamples and structural
     repairs (`[CL22-E1]` through `[CL22-E8]`) across Modules 1–4.
3. **Peano-Free Four-Barrier Fence & Master `CL '22` Package (`Section 3`):**
   - `cl22_four_barriers_peano_free`, `CL22ComparatorShrinkagePackage`, and
     `cl22_peano_free_master_atlas` over standard Lean foundations with zero Peano hypotheses.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `cl22_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all five
     `CL '22` modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Bruno P. Cavalar and Zhenjian Lu (2022), *Algorithms and Lower Bounds for Comparator Circuits
  from Shrinkage*, Proc. 13th Innovations in Theoretical Computer Science Conference (ITCS 2022),
  LIPIcs vol. 215, pp. 34:1–34:22, `https://doi.org/10.4230/LIPIcs.ITCS.2022.34`.
- Bruno P. Cavalar and Zhenjian Lu (2023), *Algorithms and Lower Bounds for Comparator Circuits
  from Shrinkage*, Algorithmica 85, pp. 2441–2465, `https://doi.org/10.1007/s00453-022-01091-y`.
- Anna Gál and Robert Robere (2020), *Lower Bounds for (Non-Monotone) Comparator Circuits*,
  ITCS 2020, LIPIcs vol. 151, pp. 58:1–58:13, `https://doi.org/10.4230/LIPIcs.ITCS.2020.58`.
-/

set_option autoImplicit false

namespace PNP.CL22ComparatorShrinkageAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.CL22NechiporukAvgCaseCore
open PNP.CL22AvgCaseCorollariesCore
open PNP.CL22ComparatorSharpSATCore
open PNP.CL22PseudorandomWireShrinkageTheorem
open PNP.GR20ComparatorCircuitLowerBoundsCore
open PNP.GR20NechiporukLowerBoundsAndModelsCore
open PNP.ComparatorCircuitValueRobustnessCore

/-! ## Section 1: Comparative Average-Case, `#SAT`, Shrinkage, & `CC` Landscape Bridges -/

section ComparativeBridges

/-- **Average-Case Nečiporuk & Uniform `InP` Realization Bridge (`CL '22` §§3–4 & Appendix A):**
unites cyclotomic trinomial irreducibility (`cycloTri_irreducible`, `orderOf_two_zmod_three_pow`),
the concatenated `RS ∘ Hadamard` list-decoding bound (`cl22Enc_list_decode_bound`), clocked
`BinaryMachine` `InP` compilation of `cl22EncWord` and `cl22AndreevWord`, Repaired `Lemma 20`,
Kolmogorov-free `Theorem 12`, comparator circuit wire/gate/`CompCircuit` lower bounds (`Theorem 11`,
`Theorem 1`), deterministic branching programs (`DetBP`), and general `B₂` / De Morgan formulas. -/
theorem cl22_avg_case_and_nechiporuk_bridge :
    (type_of% @orderOf_two_zmod_three_pow) ∧
    (type_of% @cycloTri_irreducible) ∧
    (type_of% @vecToF2Cyclo_bijective) ∧
    (type_of% @vecToF2Cyclo_hornerTriVec) ∧
    (type_of% @cl22Enc_signed_corr_le) ∧
    (type_of% @johnson_list_decode_bound.{0, 0}) ∧
    (type_of% @cl22Enc_list_decode_bound) ∧
    (type_of% @cl22EncWord_ofFn) ∧
    (type_of% @cl22EncWord_bmPolyTimeFn) ∧
    (type_of% @cl22AndreevWord_ofFn) ∧
    (type_of% @cl22AndreevWord_inP) ∧
    (type_of% @cl22_lemma20_repaired) ∧
    (type_of% @cl22_theorem12_avg_nechiporuk) ∧
    (type_of% @cl22_theorem11_comp_wire_avg_lb) ∧
    (type_of% @cl22_theorem1_comp_gate_avg_lb) ∧
    (type_of% @cl22_compCircuit_avg_lb) ∧
    (type_of% @cl22_section4_detBP_avg_lb) ∧
    (type_of% @cl22_section4_b2Formula_avg_lb) ∧
    (type_of% @cl22_section4_dmFormula_avg_lb) :=
  ⟨@orderOf_two_zmod_three_pow,
   @cycloTri_irreducible,
   @vecToF2Cyclo_bijective,
   @vecToF2Cyclo_hornerTriVec,
   @cl22Enc_signed_corr_le,
   @johnson_list_decode_bound.{0, 0},
   @cl22Enc_list_decode_bound,
   @cl22EncWord_ofFn,
   cl22EncWord_bmPolyTimeFn,
   @cl22AndreevWord_ofFn,
   cl22AndreevWord_inP,
   @cl22_lemma20_repaired,
   @cl22_theorem12_avg_nechiporuk,
   @cl22_theorem11_comp_wire_avg_lb,
   @cl22_theorem1_comp_gate_avg_lb,
   @cl22_compCircuit_avg_lb,
   @cl22_section4_detBP_avg_lb,
   @cl22_section4_b2Formula_avg_lb,
   @cl22_section4_dmFormula_avg_lb⟩

/-- **Deterministic `#SAT` & High-Probability Pseudorandom Wire Shrinkage Bridge (`CL '22` §5 &
Appendix B):**
unites single-pass constant-wire elimination (`elimConstRun_sound`), height-indexed `Lemma 13`
simplification trees (`buildSimpTree_bound`, `cl22_lemma13_simpTree_sound`), exact wire- and
gate-parameterized deterministic `#SAT` algorithms (`cl22_theorem14_sharpSAT_wires`,
`pruneToConnected_spec`, `cl22_theorem2_sharpSAT_gates`), `K`-wise independent concentration
(`cl22_lemma21_kwise_weighted_tail`, `cl22_lemma22_kwise_binom_tail`), Repaired `Lemma 23`,
constructive `𝔽_q` polynomial-hash `K`-wise selection (`polyHashSelection_kwise_indep`), and
Repaired `Lemma 15` / `Lemma 24` (`cl22_lemma15_24_pseudorandom_wire_shrinkage`,
`cl22_lemma15_24_averaged_over_beta`, `cl22_lemma15_explicit_polyHash_instantiation`). -/
theorem cl22_sharpSAT_and_pseudorandom_shrinkage_bridge :
    (type_of% @elimConstRun_sound) ∧
    (type_of% @buildSimpTree_bound) ∧
    (type_of% @cl22_lemma13_simpTree_sound) ∧
    (type_of% @countSatCompCircuit_eq_satCount) ∧
    (type_of% @cl22_theorem14_sharpSAT_wires) ∧
    (type_of% @pruneToConnected_spec) ∧
    (type_of% @cl22_theorem2_sharpSAT_gates) ∧
    (type_of% @cl22_lemma21_kwise_weighted_tail.{0}) ∧
    (type_of% @cl22_lemma22_kwise_binom_tail.{0}) ∧
    (type_of% @cl22_lemma23_repaired) ∧
    (type_of% @minLitWires_restrictBy_le) ∧
    (type_of% @polyHashSelection_kwise_indep) ∧
    (type_of% @cl22_lemma15_24_pseudorandom_wire_shrinkage.{0}) ∧
    (type_of% @cl22_lemma15_24_averaged_over_beta.{0}) ∧
    (type_of% @cl22_lemma15_explicit_polyHash_instantiation) :=
  ⟨@elimConstRun_sound,
   @buildSimpTree_bound,
   @cl22_lemma13_simpTree_sound,
   @countSatCompCircuit_eq_satCount,
   @cl22_theorem14_sharpSAT_wires,
   @pruneToConnected_spec,
   @cl22_theorem2_sharpSAT_gates,
   @cl22_lemma21_kwise_weighted_tail.{0},
   @cl22_lemma22_kwise_binom_tail.{0},
   @cl22_lemma23_repaired,
   @minLitWires_restrictBy_le,
   @polyHashSelection_kwise_indep,
   @cl22_lemma15_24_pseudorandom_wire_shrinkage.{0},
   @cl22_lemma15_24_averaged_over_beta.{0},
   @cl22_lemma15_explicit_polyHash_instantiation⟩

/-- **Comparative `Gál–Robere (2020)` & `CC` Complexity-Class Landscape Bridge:**
couples `CL '22`'s average-case lower bounds and `#SAT` algorithms with `Gál–Robere (2020)`'s
quadratic parity separation (`parity_formula_vs_comparator_separation`), linear-size `DetBP`
simulation (`DetBP.toCompCircuit_eval`), fixed-labeling counting (`lemma6_fixed_labeling_count`),
and the `ComparatorCircuitValueRobustnessCore` structural inclusions (`NL ⊆ CC ⊆ P`,
`AC⁰(CCV) = CC`). -/
theorem cl22_vs_gr20_and_ccv_landscape_bridge :
    (type_of% @lemma6_fixed_labeling_count) ∧
    (type_of% @exists_connected_equiv_circuit) ∧
    (type_of% @parity_formula_vs_comparator_separation) ∧
    (type_of% @DetBP.toCompCircuit_eval) ∧
    (type_of% @cc_robustness_and_containment_synthesis) ∧
    (type_of% @cl22_compCircuit_avg_lb) ∧
    (type_of% @cl22_theorem2_sharpSAT_gates) :=
  ⟨@lemma6_fixed_labeling_count,
   @exists_connected_equiv_circuit,
   @parity_formula_vs_comparator_separation,
   @DetBP.toCompCircuit_eval,
   cc_robustness_and_containment_synthesis,
   @cl22_compCircuit_avg_lb,
   @cl22_theorem2_sharpSAT_gates⟩

end ComparativeBridges

/-! ## Section 2: Kernel `decide` Witnesses & Complete Eight-Defect Structural Repair Audit -/

section DecideAndStructuralAudit

/-- Kernel-checked `decide` checkpoints verifying concrete algebraic, combinatorial, and algorithmic
invariants across Modules 1–4:
1. Cyclotomic extension degree selector values `triDeg 4 = 2`, `triDeg 12 = 6`, `triDeg 36 = 18`;
2. `[CL22-E1]` `n = 1, ℓ = 2` TYPE-2 wire-swap failure counterexample (`cl22_e1_counterexample_witness`);
3. `Lemma 13` executable `#SAT` and simplification tree query checkpoints (`cl22_lemma13_decide_witnesses`);
4. `[CL22-E6]` parameter-gap arithmetic witness (`9 > 2 * 2^2`, `h = 3 > 2 = k`);
5. `[CL22-E7]` `Lemma 20` `n = 6, k = 2` counterexample (`cl22_e7_lemma20_paper_bound_false`);
6. Exact `n = 49, k = 10` overflow arithmetic (`49 = 4 * 12 + 1`, `13 > 10 + 1`). -/
theorem cl22_decide_witnesses :
    (triDeg 4 = 2 ∧ triDeg 12 = 6 ∧ triDeg 36 = 18) ∧
    (type_of% @cl22_e1_counterexample_witness) ∧
    (type_of% @cl22_lemma13_decide_witnesses) ∧
    (type_of% @cl22_e6_k_lt_h_counterexample) ∧
    (type_of% @cl22_e7_lemma20_paper_bound_false) ∧
    (49 / 10 = 4 ∧ 4 * 12 < 49 ∧ 13 > 10 + 1 ∧ 9 * (326 - 256) > 512) :=
  ⟨by decide,
   cl22_e1_counterexample_witness,
   cl22_lemma13_decide_witnesses,
   cl22_e6_k_lt_h_counterexample,
   cl22_e7_lemma20_paper_bound_false,
   by decide⟩

/-- **Complete Eight-Defect Structural Repair & Falsification-Closure Audit
(`cl22_all_structural_repairs_audit`):**
bundles every verified counterexample and structural repair across Modules 1–4:
1. **`[CL22-E1]` (`Prop 6` / `Lemma 13`):** TYPE-2 useless-gate removal requires output-wire swap
   (`cl22_e1_counterexample_witness`, repaired by permutation-tracked `cl22_lemma13_simpTree_sound`);
2. **`[CL22-E2]` (`Theorem 9`):** `O(1/ε)` list size refuted by `Maj_9` over `9` Hadamard characters
   (`cl22_e2_hadamard_maj9_counterexample`), repaired via explicit irreducible cyclotomic trinomial
   `Φ_{3^{r+1}}(T)` (`cycloTri_irreducible`) and Cauchy–Schwarz Johnson bound
   (`cl22Enc_list_decode_bound`);
3. **`[CL22-E3]` (`Theorem 11` / `Theorem 12`):** exact divisibility eliminated by pairwise-disjoint
   exact-`k` block families (`ExactBlockFamily.block_props`, `cl22_theorem12_avg_nechiporuk`);
4. **`[CL22-E4]` (`Theorem 14`):** `n = 49, k = 10` balanced-partition overflow
   (`cl22_e4_partition_overflow_49_10`), repaired by exact-`k` disjoint blocks leaving `n % k`
   remainder variables outside (`sharpSatBlock_card_and_disjoint`, `cl22_theorem14_sharpSAT_wires`);
5. **`[CL22-E5]` (`Lemma 24` L1609/L1615):** zero-wire collapse refuted by `minLitWires (x₀ ⊕ x₁) = 4
   > 2^3 * 0` (`cl22_e5_xor2_minLitWires_eq_four`), repaired by preserving `Lemma 23`'s additive `+ |H|`
   term (`cl22_lemma23_repaired`);
6. **`[CL22-E6]` (`Lemma 24` L1601 vs L1623):** `k < h` gap (`cl22_e6_k_lt_h_counterexample`) and
   pairwise-independent `𝔽₅²` violation of `Lemma 22` (`cl22_e6_pairwise_indep_violates_lemma22`),
   repaired via `K_ind = max k h` (`cl22_lemma15_24_pseudorandom_wire_shrinkage`);
7. **`[CL22-E7]` (`Appendix A` `Lemma 20`):** `n = 6, k = 2` counterexample
   (`cl22_e7_lemma20_paper_bound_false`), repaired for `|H'| ≤ 2^(n/2 + k)` (`cl22_lemma20_repaired`);
8. **`[CL22-E8]` (`Section 4` L789–824):** class-uniform (`∃ H, ∀ φ`) formula dictionary
   impossibility at size `n² / O(k)` (`cl22_e8_class_uniform_formula_dict_impossible`), repaired by
   circuit-fixed (`x`-independent) `Theorem 12` + negation-closed subfunction bound
   (`b2Formula_subfuncSet_card_le`, `cl22_section4_b2Formula_avg_lb`). -/
theorem cl22_all_structural_repairs_audit :
    (type_of% @cl22_e1_counterexample_witness) ∧
    (type_of% @cl22_lemma13_simpTree_sound) ∧
    (type_of% @cl22_e2_hadamard_maj9_counterexample) ∧
    (type_of% @cycloTri_irreducible) ∧
    (type_of% @cl22Enc_list_decode_bound) ∧
    (type_of% @ExactBlockFamily.block_props) ∧
    (type_of% @cl22_e4_partition_overflow_49_10) ∧
    (type_of% @sharpSatBlock_card_and_disjoint) ∧
    (type_of% @cl22_e5_xor2_minLitWires_eq_four) ∧
    (type_of% @cl22_lemma23_repaired) ∧
    (type_of% @cl22_e6_k_lt_h_counterexample) ∧
    (type_of% @cl22_e6_pairwise_indep_violates_lemma22) ∧
    (type_of% @cl22_e7_lemma20_paper_bound_false) ∧
    (type_of% @cl22_lemma20_repaired) ∧
    (type_of% @cl22_e8_class_uniform_formula_dict_impossible) ∧
    (type_of% @b2Formula_subfuncSet_card_le) :=
  ⟨cl22_e1_counterexample_witness,
   @cl22_lemma13_simpTree_sound,
   cl22_e2_hadamard_maj9_counterexample,
   @cycloTri_irreducible,
   @cl22Enc_list_decode_bound,
   @ExactBlockFamily.block_props,
   @cl22_e4_partition_overflow_49_10,
   @sharpSatBlock_card_and_disjoint,
   cl22_e5_xor2_minLitWires_eq_four,
   @cl22_lemma23_repaired,
   cl22_e6_k_lt_h_counterexample,
   cl22_e6_pairwise_indep_violates_lemma22,
   cl22_e7_lemma20_paper_bound_false,
   @cl22_lemma20_repaired,
   @cl22_e8_class_uniform_formula_dict_impossible,
   @b2Formula_subfuncSet_card_le⟩

end DecideAndStructuralAudit

/-! ## Section 3: Peano-Free Four-Barrier Fence & Master `CL '22` Package -/

section PeanoFreeAtlas

/-- **Peano-Free Four-Barrier Fence (`cl22_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem cl22_four_barriers_peano_free :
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

/-- Master **Cavalar–Lu (2022) Comparator Circuit Shrinkage, Average-Case Bounds, & `#SAT`**
package uniting all core theorems across Modules 1–5 (average-case Nečiporuk meta-theorem,
explicit `InP` Andreev function, comparator/BP/formula corollaries, deterministic `#SAT` for wires
and gates, high-probability pseudorandom wire shrinkage with explicit polynomial-hash generator,
all eight structural repairs `[CL22-E1]`..`[CL22-E8]`, `decide` witnesses, and Peano-free
four-barrier fence). -/
structure CL22ComparatorShrinkagePackage : Prop where
  -- Module 1: Explicit cyclotomic trinomial field, `RS ∘ Hadamard`, `InP` Andreev, `Theorem 12`.
  cycloTriIrreducible : type_of% @cycloTri_irreducible
  cl22EncListDecode : type_of% @cl22Enc_list_decode_bound
  cl22EncWordInP : type_of% @cl22EncWord_bmPolyTimeFn
  cl22AndreevWordInP : type_of% @cl22AndreevWord_inP
  lemma20Repaired : type_of% @cl22_lemma20_repaired
  theorem12AvgNechiporuk : type_of% @cl22_theorem12_avg_nechiporuk
  -- Module 1B: `Theorem 11`, `Theorem 1`, live `CompCircuit`, `DetBP`, `B₂`/`DMFormula`, `[CL22-E8]`.
  theorem11CompWireAvgLb : type_of% @cl22_theorem11_comp_wire_avg_lb
  theorem1CompGateAvgLb : type_of% @cl22_theorem1_comp_gate_avg_lb
  compCircuitAvgLb : type_of% @cl22_compCircuit_avg_lb
  detBPAvgLb : type_of% @cl22_section4_detBP_avg_lb
  b2FormulaAvgLb : type_of% @cl22_section4_b2Formula_avg_lb
  dmFormulaAvgLb : type_of% @cl22_section4_dmFormula_avg_lb
  e8ClassUniformImpossible : type_of% @cl22_e8_class_uniform_formula_dict_impossible
  -- Module 2: Deterministic `#SAT` (`Lemma 13`, `Theorem 14`, `Theorem 2`).
  lemma13SimpTree : type_of% @cl22_lemma13_simpTree_sound
  theorem14SharpSATWires : type_of% @cl22_theorem14_sharpSAT_wires
  theorem2SharpSATGates : type_of% @cl22_theorem2_sharpSAT_gates
  -- Module 3: Pseudorandom wire shrinkage (`Lemmas 15, 21–24`, `polyHashSelection`).
  lemma21KWiseWeighted : type_of% @cl22_lemma21_kwise_weighted_tail.{0}
  lemma22KWiseBinom : type_of% @cl22_lemma22_kwise_binom_tail.{0}
  lemma23Repaired : type_of% @cl22_lemma23_repaired
  polyHashKWiseIndep : type_of% @polyHashSelection_kwise_indep
  lemma15PseudorandomShrinkage : type_of% @cl22_lemma15_24_averaged_over_beta.{0}
  lemma15ExplicitPolyHash : type_of% @cl22_lemma15_explicit_polyHash_instantiation
  -- Module 4: Bridges, `decide` witnesses, 8-defect audit, and Peano-free 4-barrier fence.
  avgCaseBridge : type_of% @cl22_avg_case_and_nechiporuk_bridge
  sharpSATAndShrinkageBridge : type_of% @cl22_sharpSAT_and_pseudorandom_shrinkage_bridge
  gr20AndCcvBridge : type_of% @cl22_vs_gr20_and_ccv_landscape_bridge
  decideWitnesses : type_of% @cl22_decide_witnesses
  structuralRepairsAudit : type_of% @cl22_all_structural_repairs_audit
  fourBarriersPeanoFree : type_of% @cl22_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`cl22_peano_free_master_atlas`):**
verified inhabitant of `CL22ComparatorShrinkagePackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem cl22_peano_free_master_atlas : CL22ComparatorShrinkagePackage where
  cycloTriIrreducible := @cycloTri_irreducible
  cl22EncListDecode := @cl22Enc_list_decode_bound
  cl22EncWordInP := cl22EncWord_bmPolyTimeFn
  cl22AndreevWordInP := cl22AndreevWord_inP
  lemma20Repaired := @cl22_lemma20_repaired
  theorem12AvgNechiporuk := @cl22_theorem12_avg_nechiporuk
  theorem11CompWireAvgLb := @cl22_theorem11_comp_wire_avg_lb
  theorem1CompGateAvgLb := @cl22_theorem1_comp_gate_avg_lb
  compCircuitAvgLb := @cl22_compCircuit_avg_lb
  detBPAvgLb := @cl22_section4_detBP_avg_lb
  b2FormulaAvgLb := @cl22_section4_b2Formula_avg_lb
  dmFormulaAvgLb := @cl22_section4_dmFormula_avg_lb
  e8ClassUniformImpossible := @cl22_e8_class_uniform_formula_dict_impossible
  lemma13SimpTree := @cl22_lemma13_simpTree_sound
  theorem14SharpSATWires := @cl22_theorem14_sharpSAT_wires
  theorem2SharpSATGates := @cl22_theorem2_sharpSAT_gates
  lemma21KWiseWeighted := @cl22_lemma21_kwise_weighted_tail.{0}
  lemma22KWiseBinom := @cl22_lemma22_kwise_binom_tail.{0}
  lemma23Repaired := @cl22_lemma23_repaired
  polyHashKWiseIndep := @polyHashSelection_kwise_indep
  lemma15PseudorandomShrinkage := @cl22_lemma15_24_averaged_over_beta.{0}
  lemma15ExplicitPolyHash := @cl22_lemma15_explicit_polyHash_instantiation
  avgCaseBridge := cl22_avg_case_and_nechiporuk_bridge
  sharpSATAndShrinkageBridge := cl22_sharpSAT_and_pseudorandom_shrinkage_bridge
  gr20AndCcvBridge := cl22_vs_gr20_and_ccv_landscape_bridge
  decideWitnesses := cl22_decide_witnesses
  structuralRepairsAudit := cl22_all_structural_repairs_audit
  fourBarriersPeanoFree := cl22_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`cl22_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all five `CL '22` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cl22_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CL22ComparatorShrinkagePackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨cl22_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CL22ComparatorShrinkageAtlas
