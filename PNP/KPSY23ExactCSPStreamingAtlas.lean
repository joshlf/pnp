/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPSY23DegreeAndNonnegReductionCore
import PNP.KPSY23DisjToMaxCSPLowerBoundCore
import PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem
import PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
import PNP.GraphStreamingSpaceBarriersAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# KPSY '23 Exact Boolean `Max-CSP` Multi-Pass Streaming Dichotomy & Unconditional Simple `Max-CUT` Atlas

Capstone synthesis of Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu,
*Characterizing the Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *14th
Innovations in Theoretical Computer Science Conference (ITCS 2023)*, LIPIcs Vol. 251, Art. 80,
pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`), covering Sections 1–5 and
Corollary 6 with all four verified repairs (`[KPSY23-E1]`–`[KPSY23-E3]` and `[P2-KPSY23-QUANT]`) and
zero direct Mathlib imports in this atlas module:

1. **Pillar 1 — Multilinear Möbius Degree, `1`-Pass `O_k(n^{deg(f)} log m)` Upper Bound, & Repaired
   Nonnegative `Max-AND` Reduction (`PNP.KPSY23DegreeAndNonnegReductionCore`):**
   - Formalizes `CSPLiteral`, `CSPClause`, `MaxCSPVal`, `MaxPosCSPVal`, `mobiusCoeff`, and
     `predicateDegree` (`predicateDegree_eq_zero_iff_const`, `predicateDegree_andPred`), together
     with the deterministic `1`-pass streaming solver `onePassCSPDegreeAlgo` (`onePassCSPSpace_le`,
     `onePassCSPDegreeAlgo_correct`).
   - Proves the complete nonnegative rational and unweighted clause-list reduction from `Max-AND_d^d`
     to `Max-CSP_d^f` (`kpsy23_theorem4_nonneg_and_reduction`, `[KPSY23-E3]`), derives deterministic
     and `BPP` communication reductions (`kpsy23_corollary5_maxand_to_maxcsp_det`,
     `kpsy23_corollary5_maxand_to_maxcsp_bpp`), witnesses the `52 / 25 > 2` two-sided overshoot bug
     in published Corollary 6 (`kpsy23_cor6_published_formula_overshoots`), and proves the repaired
     one-sided `(1 - (1 + α 2^d) ε')` preservation theorem and streaming compiler
     (`kpsy23_corollary6_repaired_onesided_approx`, `compileApproxMaxANDStream_solves`, `[KPSY23-E2]`).
2. **Pillar 2 — Balanced `DISJ`, `g_k` `OR`-Triple Gadget, `[KPSY23-E1]` `k = 1` Counterexample, &
   Repaired `Lemmas 8–9` and `Theorem 7` (`PNP.KPSY23DisjToMaxCSPLowerBoundCore`):**
   - Formalizes `BalancedVec`, `balancedDisj`, and `Lemma 3` (`kpsy23_lemma3_balancedDisj_bpp_lb`)
     directly from Razborov's `disj_bpp_lb` (`GPWQueryToCommClassLiftingCore`).
   - Formalizes `gPred k` (`Section 4.1`), proves BOTH the `O(log m)` deterministic/`BPP`
     counterexample showing published `Lemma 9` is false at `k = 1` (`kpsy23_lemma9_k1_det_log_ub`,
     `kpsy23_lemma9_false_at_k1_counterexample`, `[KPSY23-E1]`) AND repaired `Lemma 9` for all
     `k ≥ 2` (`kpsy23_lemma9_repaired_maxposcsp_bpp_lb`), proves `Lemma 8` for ALL `k ≥ 1` via direct
     negated-literal `Max-AND_n^1` at `k = 1` (`kpsy23_lemma8_k1_maxand_bpp_lb`,
     `kpsy23_lemma8_maxand_bpp_lb`), and derives `Theorem 7` (`kpsy23_theorem7_maxcsp_bpp_lb`,
     `kpsy23_theorem7_maxcsp_pow_bpp_lb`).
3. **Pillar 3 — `[P2-KPSY23-QUANT]` Streaming-to-`BPP` Compilation, `Theorem 1` Dichotomy, Inline
   Mantel's Theorem, & Unconditional `Ω(N^2 / p)` Simple `Max-CUT` (`PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem`):**
   - Quantizes discrete real seed distributions `μ : Fin seeds → ℝ` at `M = 27 * seeds` (`1`-copy
     error `≤ 10 / 27`) with 3-copy majority on `Fin (M ^ 3)` (`error ≤ 6100 / 19683 < 1 / 3`) to
     compile `RandMultiPassStreamAlgo` into `HasBPPCost` (`randMultiPassStream_to_hasBPPCost`),
     yielding `Theorem 1` (`kpsy23_theorem1_exact_csp_streaming_dichotomy`).
   - Proves `Theorem 11` (`DISJ → 3IND-SET_{3n}` with deterministic edge count, eliminating Footnote
     13's `O(log n)` communication, `kpsy23_theorem11_threeIndSet_bpp_lb`), proves Mantel's Theorem
     inline (`mantel_triangle_free_edges_le`, `no_three_indep_induced_edges_lb`), proves the exact
     `21N`-vertex 3-edge frame cut `100 N^2 + |T| + 2(|E| - |E_T|)` (`frameGraph_canonicalCut_eq`,
     `frameGraph_maxCut_ge_iff_threeIndep`, `[KPSY23-E3]`), and proves `Repaired Theorem 10` and
     `Theorem 2` (`kpsy23_theorem10_maxcut_bpp_lb`, `kpsy23_theorem2_maxcut_multipass_streaming_lb`,
     `kpsy23_theorem2_maxcut_quadratic_over_passes_lb`).
4. **Comparative Graph-Streaming Bridge, Choice-Free `decide` Witnesses, & Four-Barrier Fence:**
   - Contrasts KPSY '23's exact multi-pass `Ω(N^2 / p)` simple `Max-CUT` wall and `Θ̃(n^{deg(f)})`
     `Max-CSP` dichotomy against `1/2`-approximate `O(log m)` and `(1/2 + ε)`-approximate `Ω(√n)`
     `Max-CUT` streaming (`BooleanHiddenHypermatchingAndMaxCutLBCore`,
     `GraphStreamingSpaceBarriersAtlas`), packages choice-free `decide` kernel checks of
     `[KPSY23-E1..E3]` and `[P2-KPSY23-QUANT]`, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.

## References

- Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu (2023), *Characterizing the
  Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251,
  Art. 80, pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`).
- Michael Kapralov, Sanjeev Khanna, and Madhu Sudan (2015), *Streaming lower bounds for
  approximating MAX-CUT*, *SODA 2015*, pp. 1263–1282 (`https://doi.org/10.1137/1.9781611973730.84`).
- Willem Mantel (1907), *Vraagstuk XXVIII*, *Wiskundige Opgaven* 10:60–61.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPSY23ExactCSPStreamingAtlas

/-! ## Section 1: Pillars 1–3 & Flagship KPSY '23 Headline Synthesis -/

/-- **Pillar 1 (`kpsy23_pillar1_degree_ub_and_nonneg_and_reduction`):**
multilinear Möbius representation (`mobiusCoeff_eval`), degree characterizations
(`predicateDegree_eq_zero_iff_const`, `predicateDegree_andPred`), `1`-pass deterministic
`O_k(n^{deg(f)} log m)` exact `Max-CSP_n^f` streaming algorithm (`onePassCSPSpace_le`,
`onePassCSPDegreeAlgo_correct`), repaired nonnegative `Theorem 4` (`[KPSY23-E3]`), `Corollary 5`
(`BPP` and deterministic), and `[KPSY23-E2]` `52 / 25 > 2` overshoot witness + repaired one-sided
`Corollary 6` and streaming compiler. -/
theorem kpsy23_pillar1_degree_ub_and_nonneg_and_reduction :
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.mobiusCoeff_eval) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.predicateDegree_eq_zero_iff_const) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.predicateDegree_andPred) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.onePassCSPSpace_le) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.onePassCSPDegreeAlgo_correct) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_theorem4_nonneg_and_reduction) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_bpp) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_det) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_cor6_published_formula_overshoots) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary6_repaired_onesided_approx) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.compileApproxMaxANDStream_solves) :=
  ⟨@PNP.KPSY23DegreeAndNonnegReductionCore.mobiusCoeff_eval,
   @PNP.KPSY23DegreeAndNonnegReductionCore.predicateDegree_eq_zero_iff_const,
   @PNP.KPSY23DegreeAndNonnegReductionCore.predicateDegree_andPred,
   @PNP.KPSY23DegreeAndNonnegReductionCore.onePassCSPSpace_le,
   @PNP.KPSY23DegreeAndNonnegReductionCore.onePassCSPDegreeAlgo_correct,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_theorem4_nonneg_and_reduction,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_bpp,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_det,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_cor6_published_formula_overshoots,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary6_repaired_onesided_approx,
   @PNP.KPSY23DegreeAndNonnegReductionCore.compileApproxMaxANDStream_solves⟩

/-- **Pillar 2 (`kpsy23_pillar2_disj_gadget_and_repaired_lemma8_lemma9`):**
balanced `DISJ` `BPP` lower bound (`Lemma 3`), `[KPSY23-E1]` `k = 1` identity collapse and
`O(log m)` counterexample to published `Lemma 9`, `g_k` `OR`-triple gadget and negation identities
for `k ≥ 2`, repaired `Lemma 9` (`k ≥ 2`), direct `k = 1` negated-literal `Max-AND_n^1` lower bound
and general DNF expansion proving `Lemma 8` for all `k ≥ 1`, and `Theorem 7`. -/
theorem kpsy23_pillar2_disj_gadget_and_repaired_lemma8_lemma9 :
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma3_balancedDisj_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_one) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.MaxPosCSPVal_gPred_one) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_k1_det_log_ub) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_false_at_k1_counterexample) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_triple_gadget_eq) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_ones_neg) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.lemma9_assignVal_identity) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.lemma9_opt_lt_iff_disj) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_repaired_maxposcsp_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_k1_maxand_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.dnfExpandPosStream_MaxANDVal_eq) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_maxand_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_pow_bpp_lb) :=
  ⟨@PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma3_balancedDisj_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_one,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.MaxPosCSPVal_gPred_one,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_k1_det_log_ub,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_false_at_k1_counterexample,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_triple_gadget_eq,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred_ones_neg,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.lemma9_assignVal_identity,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.lemma9_opt_lt_iff_disj,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_repaired_maxposcsp_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_k1_maxand_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.dnfExpandPosStream_MaxANDVal_eq,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_maxand_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_pow_bpp_lb⟩

/-- **Pillar 3 (`kpsy23_pillar3_multipass_dichotomy_and_simple_maxcut`):**
deterministic and `[P2-KPSY23-QUANT]` randomized multi-pass streaming-to-`BPP` compilers, `Theorem 1`
(`Θ̃(n^{deg(f)})` exact `Max-CSP_n^f` multi-pass streaming dichotomy), `Theorem 11` (`DISJ →
3IND-SET_{3n}` with deterministic edge count), inline Mantel's Theorem and induced-edge lower
bounds, exact `21N`-vertex frame-cut identity (`[KPSY23-E3]`), `Repaired Theorem 10`, and
`Theorem 2` (`Ω(N^2 / p)` multi-pass simple unweighted `Max-CUT`). -/
theorem kpsy23_pillar3_multipass_dichotomy_and_simple_maxcut :
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.multiPassStream_to_detComm_eval) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.multiPassStream_to_detComm_ccCost_le) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.randMultiPassStream_to_hasBPPCost) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_multipass_streaming_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.ind3Graph_edges_card_eq) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.ind3Graph_hasThreeIndepSet_iff) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem11_threeIndSet_bpp_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.mantel_triangle_free_edges_le.{0}) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.no_three_indep_induced_edges_lb.{0}) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.frameGraph_canonicalCut_eq) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.frameGraph_maxCut_ge_iff_threeIndep) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem10_maxcut_bpp_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_multipass_streaming_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb) :=
  ⟨@PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.multiPassStream_to_detComm_eval,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.multiPassStream_to_detComm_ccCost_le,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.randMultiPassStream_to_hasBPPCost,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_multipass_streaming_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.ind3Graph_edges_card_eq,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.ind3Graph_hasThreeIndepSet_iff,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem11_threeIndSet_bpp_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.mantel_triangle_free_edges_le.{0},
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.no_three_indep_induced_edges_lb.{0},
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.frameGraph_canonicalCut_eq,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.frameGraph_maxCut_ge_iff_threeIndep,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem10_maxcut_bpp_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_multipass_streaming_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb⟩

/-- **Flagship KPSY '23 Headline Theorem (`kpsy23_flagship_exact_csp_and_maxcut_headline`):**
flat projection uniting `Theorem 1` (`Θ̃(n^{deg(f)})` exact CSP dichotomy), `Theorem 2`
(`Ω(N^2 / p)` multi-pass simple unweighted `Max-CUT`), `Repaired Theorem 4`, `Corollary 5`,
`Repaired Corollary 6` + `[KPSY23-E2]` overshoot witness, `Theorem 7`, `Repaired Lemma 8` (all
`k ≥ 1`), `Repaired Lemma 9` (`k ≥ 2`) + `[KPSY23-E1]` `k = 1` `O(log m)` counterexample,
`Repaired Theorem 10` + `[KPSY23-E3]` frame cut, `Theorem 11`, and `[P2-KPSY23-QUANT]`. -/
theorem kpsy23_flagship_exact_csp_and_maxcut_headline :
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_theorem4_nonneg_and_reduction) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_bpp) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_cor6_published_formula_overshoots) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary6_repaired_onesided_approx) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_maxand_bpp_lb) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_false_at_k1_counterexample) ∧
    (type_of% @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_repaired_maxposcsp_bpp_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem10_maxcut_bpp_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem11_threeIndSet_bpp_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.mantel_triangle_free_edges_le.{0}) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.randMultiPassStream_to_hasBPPCost) :=
  ⟨@PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_theorem4_nonneg_and_reduction,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary5_maxand_to_maxcsp_bpp,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_cor6_published_formula_overshoots,
   @PNP.KPSY23DegreeAndNonnegReductionCore.kpsy23_corollary6_repaired_onesided_approx,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_theorem7_maxcsp_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma8_maxand_bpp_lb,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_false_at_k1_counterexample,
   @PNP.KPSY23DisjToMaxCSPLowerBoundCore.kpsy23_lemma9_repaired_maxposcsp_bpp_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem10_maxcut_bpp_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem11_threeIndSet_bpp_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.mantel_triangle_free_edges_le.{0},
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.randMultiPassStream_to_hasBPPCost⟩

/-! ## Section 2: Comparative Graph-Streaming & Approximate-vs-Exact `Max-CUT` Bridge -/

/-- **Comparative Exact-vs-Approximate `Max-CUT` & Graph-Streaming Bridge
(`kpsy23_vs_graph_streaming_maxcut_comparative_bridge`):**
places KPSY '23's exact `p`-pass `Ω(N^2 / p)` simple unweighted `Max-CUT` lower bound, exact
`Θ̃(n^{deg(f)})` `Max-CSP_n^f` dichotomy, and repaired one-sided `Max-CSP → Max-AND` streaming
compiler side-by-side with the repository's approximate `Max-CUT` and graph-streaming anchors:
1. `BooleanHiddenHypermatchingAndMaxCutLBCore.half_approx_maxcut_trivial_stream` (`O(log m)` `1`-pass
   trivial `1 / 2`-approximation for `Max-CUT`),
2. `BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_bhm_to_maxcut_gap_reduction` &
   `kks15_maxcut_sqrt_streaming_lb` (`KKS '15` `1`-pass `Ω(√N)` `(1 / 2 + ε)`-approx `Max-CUT`),
3. `GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas` (`VY '11`,
   `GKK '12`, `LNW '14`, and multi-pass pointer-chasing halving tradeoffs). -/
theorem kpsy23_vs_graph_streaming_maxcut_comparative_bridge :
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb) ∧
    (type_of% @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy) ∧
    (type_of% @PNP.KPSY23DegreeAndNonnegReductionCore.compileApproxMaxANDStream_solves) ∧
    (type_of% @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.half_approx_maxcut_trivial_stream) ∧
    (type_of% @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_bhm_to_maxcut_gap_reduction) ∧
    (type_of% @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_maxcut_sqrt_streaming_lb) ∧
    (type_of% @PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas) :=
  ⟨@PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem2_maxcut_quadratic_over_passes_lb,
   @PNP.KPSY23MultiPassMaxCutAndDichotomyTheorem.kpsy23_theorem1_exact_csp_streaming_dichotomy,
   @PNP.KPSY23DegreeAndNonnegReductionCore.compileApproxMaxANDStream_solves,
   @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.half_approx_maxcut_trivial_stream,
   @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_bhm_to_maxcut_gap_reduction,
   @PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.kks15_maxcut_sqrt_streaming_lb,
   @PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas⟩

/-! ## Section 3: Choice-Free `decide` Kernel Witnesses of `[KPSY23-E1..E3]` & `[P2-KPSY23-QUANT]` -/

/-- **Choice-Free `decide` Witnesses for `[KPSY23-E1]` (`kpsy23_e1_gadget_decide_witnesses`):**
1. At `k = 1`, `g_1(b) = b` is the unary identity, so `g_1(1^0, true) = true ≠ !true` (explaining
   why `Max-Pos-CSP_n^{g_1}` cannot simulate negated literals and collapses to `O(log m)`);
2. At `k = 2` and `k = 3`, `g_k(1^{k-1}, b) = !b` recovers exact Boolean negation;
3. Across all `w ∈ {0, 1}^2` and `w ∈ {0, 1}^3`, the 3-clause `OR` gadget sum of Eq. (3) evaluates
   to `2 · OR(w)` (`2` on every nonzero input and `0` on `0^k`). -/
theorem kpsy23_e1_gadget_decide_witnesses :
    (∀ b : Bool, PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 1 (fun _ => b) = b) ∧
    (PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 1
      (PNP.KPSY23DisjToMaxCSPLowerBoundCore.onesThen 1 true) = true) ∧
    (∀ b : Bool,
      PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 2
        (PNP.KPSY23DisjToMaxCSPLowerBoundCore.onesThen 2 b) = !b) ∧
    (∀ b : Bool,
      PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 3
        (PNP.KPSY23DisjToMaxCSPLowerBoundCore.onesThen 3 b) = !b) ∧
    (∀ w : Fin 2 → Bool,
      (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 2 w then 1 else 0) +
        (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 2
            (PNP.KPSY23DisjToMaxCSPLowerBoundCore.dropLastZero w) then 1 else 0) +
        (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 2
            (PNP.KPSY23DisjToMaxCSPLowerBoundCore.onlyLast w) then 1 else 0) =
        if (w 0 || w 1) then 2 else 0) ∧
    (∀ w : Fin 3 → Bool,
      (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 3 w then 1 else 0) +
        (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 3
            (PNP.KPSY23DisjToMaxCSPLowerBoundCore.dropLastZero w) then 1 else 0) +
        (if PNP.KPSY23DisjToMaxCSPLowerBoundCore.gPred 3
            (PNP.KPSY23DisjToMaxCSPLowerBoundCore.onlyLast w) then 1 else 0) =
        if (w 0 || w 1 || w 2) then 2 else 0) := by
  decide

/-- **Choice-Free `decide` Arithmetic & Frame-Cut Witnesses for `[KPSY23-E2]`, `[KPSY23-E3]`, &
`[P2-KPSY23-QUANT]` (`kpsy23_e2_e3_and_quant_decide_witnesses`):**
1. `[KPSY23-E2]` published Corollary 6 overshoot `52 / 25 > 2` (`2 * 25 < 52`) vs. repaired
   one-sided factor `1 + (13 / 25) · 2^2 = 77 / 25` (`25 + 13 * 2 ^ 2 = 77`);
2. `[KPSY23-E3]` Theorem 10 canonical frame cut `100 N^2 + |T| + 2(|E| - |E_T|)` at `N = 3` on
   `E_3` (`|E| = 0`, `3`-independent set reaches `903 ≥ 903`) vs. `3IND-SET`-free `P_3` (`|E| = 2`,
   every subset cut `< 907`) and `K_3` (`|E| = 3`, every subset cut `< 909`);
3. `[P2-KPSY23-QUANT]` 3-copy majority quantized error ceiling at `M = 27`
   (`3 * 6100 = 18300 < 19683 = 27^3`, i.e., `6100 / 19683 < 1 / 3`) vs. failure of coarse `M = 9`
   quantization (`9^3 = 729 < 912 = 3 * (4^3 + 3 * 4^2 * (9 - 4))`). -/
theorem kpsy23_e2_e3_and_quant_decide_witnesses :
    (2 * 25 < 52) ∧
    (25 + 13 * 2 ^ 2 = 77) ∧
    (100 * 3 ^ 2 + 3 + 2 * (0 - 0) = 903) ∧
    (100 * 3 ^ 2 + 2 * 0 + 3 ≤ 903) ∧
    (100 * 3 ^ 2 + 2 + 2 * (2 - 0) < 100 * 3 ^ 2 + 2 * 2 + 3) ∧
    (100 * 3 ^ 2 + 3 + 2 * (2 - 2) < 100 * 3 ^ 2 + 2 * 2 + 3) ∧
    (100 * 3 ^ 2 + 2 + 2 * (3 - 1) < 100 * 3 ^ 2 + 2 * 3 + 3) ∧
    (100 * 3 ^ 2 + 3 + 2 * (3 - 3) < 100 * 3 ^ 2 + 2 * 3 + 3) ∧
    (3 * (10 ^ 3 + 3 * 10 ^ 2 * (27 - 10)) < 27 ^ 3) ∧
    (9 ^ 3 < 3 * (4 ^ 3 + 3 * 4 ^ 2 * (9 - 4))) := by
  decide

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Package, & Isolated Peano Capstone -/

/-- **Peano-Free Four-Barrier Fence (`kpsy23_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem kpsy23_four_barriers_peano_free :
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

/-- Master **KPSY '23 Exact Boolean `Max-CSP` Multi-Pass Streaming & Simple `Max-CUT` Atlas**
package uniting Pillars 1–3, the flagship headline projection, the comparative graph-streaming
bridge, the choice-free `decide` witnesses, and the Peano-free four-barrier fence. -/
structure KPSY23ExactCSPStreamingAtlasPackage : Prop where
  -- Pillar 1: Möbius degree, `1`-pass `O_k(n^{deg(f)} log m)` UB, repaired `Theorem 4`, `Cor 5–6`.
  pillar1DegreeAndNonnegReduction : type_of% @kpsy23_pillar1_degree_ub_and_nonneg_and_reduction
  -- Pillar 2: balanced `DISJ`, `g_k` gadget, `[KPSY23-E1]`, repaired `Lemmas 8–9`, `Theorem 7`.
  pillar2DisjAndRepairedLemmas : type_of% @kpsy23_pillar2_disj_gadget_and_repaired_lemma8_lemma9
  -- Pillar 3: `[P2-KPSY23-QUANT]`, `Theorem 1`, `Theorem 11`, inline Mantel, `Theorems 10 & 2`.
  pillar3MultipassAndSimpleMaxCut : type_of% @kpsy23_pillar3_multipass_dichotomy_and_simple_maxcut
  -- Flat flagship projection of the main KPSY '23 theorems and all four verified fixes.
  headline : type_of% @kpsy23_flagship_exact_csp_and_maxcut_headline
  -- Side-by-side bridge with `KKS '15` and `GraphStreamingSpaceBarriersAtlas`.
  graphStreamingBridge : type_of% @kpsy23_vs_graph_streaming_maxcut_comparative_bridge
  -- Choice-free `decide` witnesses for `[KPSY23-E1]`.
  e1GadgetDecideWitnesses : type_of% @kpsy23_e1_gadget_decide_witnesses
  -- Choice-free `decide` witnesses for `[KPSY23-E2]`, `[KPSY23-E3]`, and `[P2-KPSY23-QUANT]`.
  e2E3QuantDecideWitnesses : type_of% @kpsy23_e2_e3_and_quant_decide_witnesses
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @kpsy23_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`kpsy23_peano_free_master_atlas`):**
constructive witness of `KPSY23ExactCSPStreamingAtlasPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem kpsy23_peano_free_master_atlas : KPSY23ExactCSPStreamingAtlasPackage where
  pillar1DegreeAndNonnegReduction := kpsy23_pillar1_degree_ub_and_nonneg_and_reduction
  pillar2DisjAndRepairedLemmas := kpsy23_pillar2_disj_gadget_and_repaired_lemma8_lemma9
  pillar3MultipassAndSimpleMaxCut := kpsy23_pillar3_multipass_dichotomy_and_simple_maxcut
  headline := kpsy23_flagship_exact_csp_and_maxcut_headline
  graphStreamingBridge := kpsy23_vs_graph_streaming_maxcut_comparative_bridge
  e1GadgetDecideWitnesses := kpsy23_e1_gadget_decide_witnesses
  e2E3QuantDecideWitnesses := kpsy23_e2_e3_and_quant_decide_witnesses
  fourBarriersPeanoFree := kpsy23_four_barriers_peano_free

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`kpsy23_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the four-module KPSY '23 suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem kpsy23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @kpsy23_peano_free_master_atlas) ∧
    (type_of% @PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@kpsy23_peano_free_master_atlas,
   @PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.KPSY23ExactCSPStreamingAtlas
