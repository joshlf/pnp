/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKW21LinearCircuitRigidityCore
import PNP.GKW21B2CircuitRewiringCore
import PNP.GKW21UnboundedDepth3ReductionCore
import PNP.GKW21VarietyDisperserAndIPBoundsTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GKW '21 Circuit Depth Reductions, Linear Rigidity, Inline `[PPZ97]`, & `3.9n` Variety-Disperser Atlas

Capstone synthesis of Alexander Golovnev, Alexander S. Kulikov, and R. Ryan Williams, *Circuit Depth
Reductions*, *12th Innovations in Theoretical Computer Science Conference (ITCS 2021)*, LIPIcs
Vol. 185, Art. 24 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.24`; full `arXiv:1811.04828`,
`https://arxiv.org/abs/1811.04828`), with zero external black-boxes and zero direct Mathlib imports
in this atlas module:

1. **Pillar 1 — `F_2` Linear-Circuit Rigidity, `Claim 4.1`, `Theorem 1.2`, `Remark 4.3`, &
   Parametric + Existential GV `Lemma 5.6` (`PNP.GKW21LinearCircuitRigidityCore`):**
   - Formalizes `F_2` linear circuits (`LinearCircuit`, `RowRigidityLe`), proves repaired
     `Claim 4.1` (`gkw21_claim_4_1`, repairing the Case 1 acyclicity guard `wHigh > wLow`),
     unconditional `Theorem 1.2` (`gkw21_theorem_1_2`: `R_M(⌊s / 4⌋) ≤ 16`), and `Remark 4.3`
     (`gkw21_remark_4_3_outer_dimension`).
   - Proves parametric `Lemma 5.6` (`gkw21_lemma_5_6_parametric`, `gkw21_lemma_5_6_rigidity_lb`)
     together with a self-contained existential Gilbert–Varshamov `(200, 30, 16)` code and infinite
     `(200t, 30t, 16t)` family (`exists_gv_code_200_30_16`, `exists_gv_infinite_family`,
     `gkw21_lemma_5_6_gv_infinite_rigidity`: infinite explicit-parameter `¬ RowRigidityLe A (57q) 16`
     at `n = 3300q`, `57q > n / 58 > n / 64`, avoiding any Justesen black-box).
2. **Pillar 2 — `B_2` Circuit Rewiring, Lex-Optimal Reordering, Subcircuits, & CNF Translation
   (`PNP.GKW21B2CircuitRewiringCore`):**
   - Proves topological depth sorting (`depthSort_spec`), depth-1 front-loading
     (`reorder_depth1_before_gate`), well-founded lex-optimal equivalence (`exists_lexOptimal_equiv`,
     `lexOptimal_reduced`, `lexOptimal_no_shared_AB_successor`), bounded-depth subcircuit size
     `≤ 2^d - 1` (`subcircuit_spec`, giving `≤ 15` at depth `≤ 4`), cascaded 5-gate elimination in
     the `(2, 2, 2)` branch (`cascaded_elim_case_2_2_2`), and paired-coordinate `B_2 → CNF`
     translation (`b2Circuit_to_cnf`).
3. **Pillar 3 — Unbounded-Depth `B_2` Depth-3 Reductions (`Lemma 1.3`, `Theorem 4.4`, `Theorem 1.1`,
   `Remark 4.5`) & Verified Errata Repairs/Refutations (`PNP.GKW21UnboundedDepth3ReductionCore`):**
   - Proves `Remark 4.5` unique-accepting sum representations (`gkw21_remark_4_5_orAndCirc`,
     `gkw21_remark_4_5_depth3OrKCNF`) and `Lemma 1.3` (`gkw21_lemma_1_3_formula_reduction`) together
     with the `s = 1` strict-inequality boundary witness (`gkw21_lemma_1_3_strict_lt_fails_at_s1`).
   - Proves ceiling-free pure-`Nat` `3/5` branching (`gkw21_branch_3_5_nat`: `p^39 ≤ 2^(10*s)`) and
     falsifies the paper's ceiling-wrapped IH finitely and infinitely often
     (`gkw21_thm_4_4_part2_ceiling_ih_fails`,
     `gkw21_thm_4_4_part2_ceiling_ih_fails_infinitely_often`).
   - Proves repaired `Theorem 4.4(1–2)` (`gkw21_theorem_4_4_part1`, `gkw21_theorem_4_4_part2`) and
     repaired `Theorem 1.1(1–2)` (`gkw21_theorem_1_1_part1`, `gkw21_theorem_1_1_part2`), paired with
     sharp counterexamples refuting the paper's unadjusted `AND_{⌈s/2⌉} ◦ C(1)` and `AND_s ◦ OR_2`
     claims (`isolated_cnf_clauses_ge_n`, `gkw21_thm_4_4_part1_paper_bound_false_at_s2`,
     `gkw21_thm_1_1_part1_paper_bound_false_at_s2`, `gkw21_thm_1_1_part1_paper_bound_false_at_s1`).
4. **Pillar 4 — Inline `[PPZ97]`, Depth-3 `⊕_n`/`IP_n` Bounds (`Lemmas 4.6–4.7`), `3.9n` Variety
   Dispersers (`Theorem 5.2(1)`, `Lemma 5.3`), & Fourier Correlation (`Lemma 5.4` + Parseval)
   (`PNP.GKW21VarietyDisperserAndIPBoundsTheorem`):**
   - Proves the `[PPZ97]` Satisfiability Coding Lemma completely inline
     (`ppz97_satisfiability_coding_lemma`: `|isoSatSet cnf n|^k ≤ 2^(n * (k - 1))`) via prefix-free
     Kraft inequality and weighted AM-GM.
   - Proves `Lemma 4.6` (`gkw21_lemma_4_6_alpha_lb`, `gkw21_alpha_2_exact`: exact `α(2) = 1 / 2`)
     and repaired `Lemma 4.7` (`gkw21_lemma_4_7_ip_kcnf_lb`, `gkw21_lemma_4_7_part1_ub`,
     `gkw21_lemma_4_7_part2_ub`), paired with sharp errata witnesses for the missing factor-2 in
     `2^m ≤ (2 * p)^k` (`gkw21_lemma_4_7_erratum_parity_factor2_sharp`) and the repaired `IP_4`
     splitting identity (`gkw21_lemma_4_7_erratum_ip4_repaired_and_refuted`).
   - Proves `Theorem 5.2(1)` (`gkw21_theorem_5_2_part1_nat`, `gkw21_theorem_5_2_part1_real`: the
     `3.9n` `B_2` lower bound from `F_2` variety dispersers), `Lemma 5.3`
     (`gkw21_lemma_5_3_random_variety_disperser`), and `Lemma 5.4` + exact Parseval identity
     (`gkw21_lemma_5_4_cor_to_disperser`, `gkw21_parseval_exact_int`,
     `gkw21_parseval_linear_cor_lb`).
5. **Comparative `FGHK16`/`NearMax` `B_2` Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Bridges GKW '21's `3.9n` variety-disperser frontier directly alongside `FGHK16`'s `3n - 4d` /
     `3.1n` LP bounds and `NearMaxCircuitAndLinearBounds`'s `3n` affine-disperser and `4n`
     gate-elimination potential barrier, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `gkw21_peano_consistent_grand_barrier_capstone`.

## References

- Alexander Golovnev, Alexander S. Kulikov, and R. Ryan Williams (2021), *Circuit Depth Reductions*,
  *ITCS 2021*, LIPIcs Vol. 185, Art. 24 (`https://doi.org/10.4230/LIPIcs.ITCS.2021.24`;
  `arXiv:1811.04828`, `https://arxiv.org/abs/1811.04828`).
- Ramamohan Paturi, Pavel Pudlák, and Francis Zane (1997), *Satisfiability Coding Lemma*, *FOCS
  1997*, pp. 566–574 (`https://doi.org/10.1109/SFCS.1997.646146`; journal version *Chicago J.
  Theor. Comput. Sci.* 1999).
- Magnus Gausdal Find, Alexander Golovnev, Edward A. Hirsch, and Alexander S. Kulikov (2016), *A
  Better-Than-3n Lower Bound for the Circuit Complexity of an Explicit Function*, *FOCS 2016*,
  pp. 89–98 (`https://doi.org/10.1109/FOCS.2016.19`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GKW21CircuitDepthReductionAtlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & `FGHK16`/`NearMax` Comparative Bridge -/

/-- **Pillar 1 (`gkw21_pillar1_linear_rigidity_and_gv`):**
repaired `Claim 4.1`, `Theorem 1.2` (`R_M(⌊s / 4⌋) ≤ 16`), `Remark 4.3` outer-dimension bound,
parametric `Lemma 5.6`, and self-contained existential Gilbert–Varshamov `(200, 30, 16)` + infinite
`n = 3300q` rigidity lower bound (`¬ RowRigidityLe A (57q) 16`). -/
theorem gkw21_pillar1_linear_rigidity_and_gv :
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_claim_4_1) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_thm_1_2_and_remark_4_3) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_remark_4_3_outer_dimension) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_parametric) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_rigidity_lb) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.exists_gv_code_200_30_16) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.exists_gv_infinite_family) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_gv_infinite_rigidity) :=
  ⟨@PNP.GKW21LinearCircuitRigidityCore.gkw21_claim_4_1,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_thm_1_2_and_remark_4_3,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_remark_4_3_outer_dimension,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_parametric,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_rigidity_lb,
   @PNP.GKW21LinearCircuitRigidityCore.exists_gv_code_200_30_16,
   @PNP.GKW21LinearCircuitRigidityCore.exists_gv_infinite_family,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_gv_infinite_rigidity⟩

/-- **Pillar 2 (`gkw21_pillar2_b2_circuit_rewiring`):**
depth sorting, depth-1 gate front-loading, well-founded lex-optimal equivalence and shared-successor
exclusion, bounded-depth subcircuits (`≤ 2^d - 1`, giving `≤ 15` at depth `≤ 4`), cascaded 5-gate
elimination in the `(2, 2, 2)` branch, and paired-coordinate `B_2 → CNF` translation. -/
theorem gkw21_pillar2_b2_circuit_rewiring :
    (type_of% @PNP.GKW21B2CircuitRewiringCore.depthSort_spec) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.reorder_depth1_before_gate) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.exists_lexOptimal_equiv) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.lexOptimal_reduced) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.lexOptimal_no_shared_AB_successor) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.subcircuit_spec) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.cascaded_elim_case_2_2_2) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.b2Circuit_to_cnf) ∧
    (type_of% @PNP.GKW21B2CircuitRewiringCore.pairedCoordCNF_decide_witnesses) :=
  ⟨@PNP.GKW21B2CircuitRewiringCore.depthSort_spec,
   @PNP.GKW21B2CircuitRewiringCore.reorder_depth1_before_gate,
   @PNP.GKW21B2CircuitRewiringCore.exists_lexOptimal_equiv,
   @PNP.GKW21B2CircuitRewiringCore.lexOptimal_reduced,
   @PNP.GKW21B2CircuitRewiringCore.lexOptimal_no_shared_AB_successor,
   @PNP.GKW21B2CircuitRewiringCore.subcircuit_spec,
   @PNP.GKW21B2CircuitRewiringCore.cascaded_elim_case_2_2_2,
   @PNP.GKW21B2CircuitRewiringCore.b2Circuit_to_cnf,
   @PNP.GKW21B2CircuitRewiringCore.pairedCoordCNF_decide_witnesses⟩

/-- **Pillar 3 (`gkw21_pillar3_depth3_reductions_and_errata`):**
`Remark 4.5` unique-accepting sum representations, `Lemma 1.3` formula reduction and `s = 1`
boundary witness, ceiling-free pure-`Nat` `3/5` branching (`p^39 ≤ 2^(10*s)`) and ceiling-IH
falsifications, repaired `Theorem 4.4(1–2)` and `Theorem 1.1(1–2)`, and sharp counterexamples
refuting the paper's unadjusted `AND_{⌈s/2⌉} ◦ C(1)` and `AND_s ◦ OR_2` claims. -/
theorem gkw21_pillar3_depth3_reductions_and_errata :
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_remark_4_5_orAndCirc) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_remark_4_5_depth3OrKCNF) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_formula_reduction) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_strict_lt_fails_at_s1) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_branch_3_5_nat) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part2_ceiling_ih_fails) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part2_ceiling_ih_fails_infinitely_often) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part1) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part2) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part1) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part2) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.isolated_cnf_clauses_ge_n) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part1_paper_bound_false_at_s2) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_1_1_part1_paper_bound_false_at_s2) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_1_1_part1_paper_bound_false_at_s1) :=
  ⟨@PNP.GKW21UnboundedDepth3ReductionCore.gkw21_remark_4_5_orAndCirc,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_remark_4_5_depth3OrKCNF,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_formula_reduction,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_strict_lt_fails_at_s1,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_branch_3_5_nat,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part2_ceiling_ih_fails,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part2_ceiling_ih_fails_infinitely_often,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part1,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part2,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part1,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part2,
   @PNP.GKW21UnboundedDepth3ReductionCore.isolated_cnf_clauses_ge_n,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_4_4_part1_paper_bound_false_at_s2,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_1_1_part1_paper_bound_false_at_s2,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_thm_1_1_part1_paper_bound_false_at_s1⟩

/-- **Pillar 4 (`gkw21_pillar4_ppz97_ip_disperser_and_fourier`):**
inline `[PPZ97]` Satisfiability Coding Lemma, `Lemma 4.6` (`α(2) = 1 / 2`), repaired `Lemma 4.7`
(`IP_n` lower and upper bounds + factor-2 sharpness and `IP_4` errata witnesses), `Theorem 5.2(1)`
(`3.9n` variety-disperser frontier), `Lemma 5.3` existential random variety dispersers, and
`Lemma 5.4` + exact Parseval identity (`Cor(f, 1) ≥ 2^{-n / 2}`). -/
theorem gkw21_pillar4_ppz97_ip_disperser_and_fourier :
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.ppz97_satisfiability_coding_lemma) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.parity_depth3_kcnf_lb) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_6_alpha_lb) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_alpha_2_exact) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_ip_kcnf_lb) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_erratum_parity_factor2_sharp) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_part1_ub) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_erratum_ip4_repaired_and_refuted) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_part2_ub) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_nat) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_real) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_3_random_variety_disperser) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_4_cor_to_disperser) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_exact_int) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_linear_cor_lb) :=
  ⟨@PNP.GKW21VarietyDisperserAndIPBoundsTheorem.ppz97_satisfiability_coding_lemma,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.parity_depth3_kcnf_lb,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_6_alpha_lb,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_alpha_2_exact,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_ip_kcnf_lb,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_erratum_parity_factor2_sharp,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_part1_ub,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_erratum_ip4_repaired_and_refuted,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_part2_ub,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_nat,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_real,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_3_random_variety_disperser,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_4_cor_to_disperser,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_exact_int,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_linear_cor_lb⟩

/-- **Flagship GKW '21 Headline Theorem (`gkw21_flagship_depth_reductions_headline`):**
flat projection uniting `Theorem 1.1(1–2)`, `Theorem 1.2` (`R_M(⌊s / 4⌋) ≤ 16`), `Lemma 1.3`,
`Theorem 4.4(1–2)`, `Lemma 4.6` (`α(2) = 1 / 2`), repaired `Lemma 4.7` + inline `[PPZ97]`,
`Theorem 5.2(1)` (`3.9n`), `Lemma 5.3`, `Lemma 5.4` + Parseval, and `Lemma 5.6` + infinite GV
rigidity. -/
theorem gkw21_flagship_depth_reductions_headline :
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part1) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part2) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_formula_reduction) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part1) ∧
    (type_of% @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part2) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.ppz97_satisfiability_coding_lemma) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_alpha_2_exact) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_ip_kcnf_lb) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_real) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_3_random_variety_disperser) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_4_cor_to_disperser) ∧
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_linear_cor_lb) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_gv_infinite_rigidity) :=
  ⟨@PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part1,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_1_1_part2,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_lemma_1_3_formula_reduction,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part1,
   @PNP.GKW21UnboundedDepth3ReductionCore.gkw21_theorem_4_4_part2,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.ppz97_satisfiability_coding_lemma,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_alpha_2_exact,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_4_7_ip_kcnf_lb,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_theorem_5_2_part1_real,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_3_random_variety_disperser,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_lemma_5_4_cor_to_disperser,
   @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_parseval_linear_cor_lb,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_lemma_5_6_gv_infinite_rigidity⟩

/-- **Comparative `FGHK16` / `NearMax` `B_2` Bridge (`gkw21_vs_fghk16_nearmax_b2_bridge`):**
pairs GKW '21's `3.9n` variety-disperser frontier and linear-circuit rigidity reduction directly
alongside the repository's upstream `B_2` lower-bound milestones:
1. `GKW21VarietyDisperserAndIPBoundsTheorem` (`gkw21_vs_fghk16_3_9n_frontier`),
2. `FGHK16ExplicitDisperserAndSharpnessTheorem` (`fghk20_better_than_3n_lower_bound`,
   `fghk16_exact_86_potential_lower_bound`, `exists_b2_lower_bound_3n_sub_4d`,
   `fghk16_quantitative_separations`),
3. `NearMaxCircuitAndLinearBounds` (`demenkov_kulikov_affine_disperser_3n_bound`,
   `mishra_santhanam_4n_gate_elimination_theorem`, `gate_elimination_potential_barrier`). -/
theorem gkw21_vs_fghk16_nearmax_b2_bridge :
    (type_of% @PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_vs_fghk16_3_9n_frontier) ∧
    (type_of% @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2) ∧
    (type_of% @PNP.FGHK16.fghk20_better_than_3n_lower_bound) ∧
    (type_of% @PNP.FGHK16.fghk16_exact_86_potential_lower_bound) ∧
    (type_of% @PNP.FGHK16.exists_b2_lower_bound_3n_sub_4d) ∧
    (type_of% @PNP.FGHK16.fghk16_quantitative_separations) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.demenkov_kulikov_affine_disperser_3n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.mishra_santhanam_4n_gate_elimination_theorem) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier) :=
  ⟨@PNP.GKW21VarietyDisperserAndIPBoundsTheorem.gkw21_vs_fghk16_3_9n_frontier,
   @PNP.GKW21LinearCircuitRigidityCore.gkw21_theorem_1_2,
   @PNP.FGHK16.fghk20_better_than_3n_lower_bound,
   @PNP.FGHK16.fghk16_exact_86_potential_lower_bound,
   @PNP.FGHK16.exists_b2_lower_bound_3n_sub_4d,
   @PNP.FGHK16.fghk16_quantitative_separations,
   @PNP.NearMaxCircuitAndLinearBounds.demenkov_kulikov_affine_disperser_3n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.mishra_santhanam_4n_gate_elimination_theorem,
   @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`gkw21_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem gkw21_four_barriers_peano_free :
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

/-- Master **GKW '21 Circuit Depth Reductions Atlas** package uniting Pillars 1–4, the flagship
headline projection, the `FGHK16`/`NearMax` `B_2` comparative bridge, and the Peano-free
four-barrier fence. -/
structure GKW21CircuitDepthReductionAtlasPackage : Prop where
  -- Pillar 1: `Claim 4.1`, `Theorem 1.2`, `Remark 4.3`, and parametric + GV `Lemma 5.6`.
  pillar1LinearRigidityAndGV : type_of% @gkw21_pillar1_linear_rigidity_and_gv
  -- Pillar 2: `B_2` depth sort, lex-optimal rewiring, subcircuits, `(2,2,2)` elimination, CNF.
  pillar2B2CircuitRewiring : type_of% @gkw21_pillar2_b2_circuit_rewiring
  -- Pillar 3: `Remark 4.5`, `Lemma 1.3`, `Theorem 4.4`, `Theorem 1.1`, and errata refutations.
  pillar3Depth3ReductionsAndErrata : type_of% @gkw21_pillar3_depth3_reductions_and_errata
  -- Pillar 4: inline `[PPZ97]`, `Lemmas 4.6–4.7`, `Theorem 5.2(1)`, `Lemma 5.3`, `Lemma 5.4`.
  pillar4PPZ97IPDisperserAndFourier : type_of% @gkw21_pillar4_ppz97_ip_disperser_and_fourier
  -- Flat flagship projection of the main GKW '21 theorems across the four core modules.
  headline : type_of% @gkw21_flagship_depth_reductions_headline
  -- Side-by-side bridge with `FGHK16` (`3n - 4d`, `3.1n`) and `NearMaxCircuitAndLinearBounds`.
  fghk16NearMaxBridge : type_of% @gkw21_vs_fghk16_nearmax_b2_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @gkw21_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`gkw21_peano_free_master_atlas`):**
constructive witness of `GKW21CircuitDepthReductionAtlasPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem gkw21_peano_free_master_atlas : GKW21CircuitDepthReductionAtlasPackage where
  pillar1LinearRigidityAndGV := gkw21_pillar1_linear_rigidity_and_gv
  pillar2B2CircuitRewiring := gkw21_pillar2_b2_circuit_rewiring
  pillar3Depth3ReductionsAndErrata := gkw21_pillar3_depth3_reductions_and_errata
  pillar4PPZ97IPDisperserAndFourier := gkw21_pillar4_ppz97_ip_disperser_and_fourier
  headline := gkw21_flagship_depth_reductions_headline
  fghk16NearMaxBridge := gkw21_vs_fghk16_nearmax_b2_bridge
  fourBarriersPeanoFree := gkw21_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying the tight GKW '21 errata and parameter
checkpoints:
1. Ceiling-free `3/5` branching (`D = 17, U = 10, V = 7`): `17^13 ≤ 2^10 * 10^13`,
   `17^13 ≤ 103000 * 7^13`, and `103000^3 ≤ 2^50` (`p^39 ≤ 2^(10*s)`);
2. Ceiling-wrapped IH falsification at `s = 7` (`4 + 2 > 4`) and `s = 39` (`1024 + 512 > 1024`);
3. Depth-4 base case (`2^4 - 1 = 15` gates, `≤ 16` inputs) and repaired `Theorem 4.4(1)` at `s = 2`
   (`2 / 2 + 1 = 2 > (2 + 1) / 2 = 1`);
4. `Lemma 4.7` factor-2 sharpness (`2^3 ≤ (2 * 1)^3` vs `2^3 > 1^3`);
5. Existential GV `Lemma 5.6` rigidity rate (`57 * 58 > 3300`, so `57q > n / 58 > n / 64` at
   `n = 3300q`) and `Theorem 5.2(1)` `3.9n` frontier (`39 > 31 > 30`). -/
theorem gkw21_numerical_and_errata_decide_witnesses :
    (17 ^ 13 ≤ 2 ^ 10 * 10 ^ 13) ∧
    (17 ^ 13 ≤ 103000 * 7 ^ 13) ∧
    (103000 ^ 3 ≤ 2 ^ 50) ∧
    (2 ^ ((10 * 5 + 38) / 39) + 2 ^ ((10 * 2 + 38) / 39) > 2 ^ ((10 * 7 + 38) / 39)) ∧
    (2 ^ ((10 * 37 + 38) / 39) + 2 ^ ((10 * 34 + 38) / 39) > 2 ^ ((10 * 39 + 38) / 39)) ∧
    (2 ^ 4 - 1 = 15) ∧
    (2 / 2 + 1 = 2) ∧
    (2 ^ 3 ≤ (2 * 1) ^ 3 ∧ 2 ^ 3 > 1 ^ 3) ∧
    (57 * 58 > 3300) ∧
    (39 > 31 ∧ 31 > 30) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`gkw21_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the GKW '21 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem gkw21_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @gkw21_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@gkw21_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GKW21CircuitDepthReductionAtlas
