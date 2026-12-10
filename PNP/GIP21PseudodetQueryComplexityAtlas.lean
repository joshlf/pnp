/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GIP21PseudodetSearchAndFind1Core
import PNP.GIP21ExpanderXORAndColoringCore
import PNP.GIP21PseudodetTreeResCore
import PNP.GIP21PseudodetAvgCaseCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.ExpanderCNFProofComplexityAtlas
import PNP.QueryTFNPProofComplexityResBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GIP '21 Pseudodeterministic Query Complexity, `psTreeRes`, & Average-Case Simulations Atlas

Capstone synthesis of Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam,
*On the Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational
Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22
(`https://doi.org/10.4230/LIPIcs.CCC.2021.36`), incorporating all seven verified repairs and
counterexample witnesses (`[GIP21-E1]` through `[GIP21-E7]`) with zero direct Mathlib imports in
this atlas module and zero external black-boxes:

1. **Pillar 1 — Multi-Output Search Query Models, `FIND1` Completeness (`Theorem 3`), &
   Nullstellensatz / Polynomial Calculus Bridge (`Lemma 12`)
   (`PNP.GIP21PseudodetSearchAndFind1Core`):**
   - Multi-output `PromiseSearchRel`, `VerifDT`, `HasRandSearchDT`, `HasPseudodetSearchDT`, and
     `PseudodetQuantumQuery`, together with `find1Rel` (`BPP^{dt}` depth `≤ 2` via `find1_rand_ub`),
     `cnfSearchRel`, and `xorSearchRel`.
   - **`[GIP21-E3]` repair (`Theorem 3`):** Pure finite-product MGF Chernoff subsampling at
     `m = 51 * n` (`2 * 4913 ^ 17 < 5120 ^ 17`, `exists_subfamily_51n`) and explicit `+ r` final
     tree evaluation term (`p * (r + v) + r` in `theorem3_find1_completeness` and
     `theorem3_find1_completeness_from_third`), plus `find1_pad_false_reduction` to all input sizes.
   - **`[GIP21-E2]` repair (`Lemma 12`):** Degree-preserving multilinear `AlgNS → PC` compilation
     (`algNS_to_pc_deg_le`), exact `NS_tot(C) ≤ d(S_C) + k` forward transfer (`lemma12_forward_cnf`,
     `lemma12_forward_f2Xor`, `lemma12_forward_f2Xor_tuples`), and `𝔽₂` bit-prefix binary-search
     converse `d_{𝔽₂}(S_C) ≤ π.deg * ⌈log₂ m⌉` (`lemma12_converse_f2_binary_search`).

2. **Pillar 2 — `(k = 12, Δ = 72)`-Biregular Boundary-Expander `k`-XOR Lower Bounds (`Theorem 7`,
   `Corollary 8`), `FIND1` `O(1)` vs `Ω(√M)` Separation (`Theorem 4`), & Hypercube Proper Coloring
   (`Theorem 14`) (`PNP.GIP21ExpanderXORAndColoringCore`):**
   - **`[GIP21-E1]` repair:** Replaces the broken `c = k / 2` zero-boundary claim with an explicit
     `(k = 12, Δ = 72)`-biregular `(⌊n / 23000⌋, 6)`-boundary-expanding `6n × n` configuration
     model (`C_base = 258280326 < 23000 ^ 2 / 2`, `u_1 ≥ 6 |S| ≥ 2 |S|` with zero `ZMod 2`
     self-cancellation, `exists_good_biregular_expander`) paired with a `t = 3` random-RHS Chernoff
     bound (`16384 < 19683`, `exists_highly_unsat_rhs`, `exists_gip21_expander_xor`).
   - Invokes `AlekhnovichRazborovExpanderPC.f2LinearSystem_pc_pcr_deg_lb` together with Huang's
     sensitivity theorem and `ABKRT21` / `BBCMW` polynomial-method bridges to prove `Theorem 7`
     (`theorem7_expander_xor_lb`), `Corollary 8` (`corollary8_biregular_xor_separation`), and
     `Theorem 4` (`theorem4_find1_separation`: `BPP^{dt}(FIND1 M) ≤ 2` vs
     `psP^{dt}(FIND1 M), psQ^{dt}(FIND1 M) = Ω(√M)`).
   - **`[GIP21-E4]` repair (`Theorem 14`):** `1 / 793` greedy independent set over conflict degree
     `≤ 72 * 11 = 792` (`greedy_independent_set_bounded_deg`) proving `bs_β(c) = Ω(√m)` for every
     proper coloring of the `m`-dimensional hypercube (`theorem14_hypercube_proper_coloring_bs`).

3. **Pillar 3 — `psTreeRes` vs `Random TreeRes` Exponential Separation (`Theorem 19(4)`,
   `Theorem 22`) (`PNP.GIP21PseudodetTreeResCore`):**
   - Leaf-preserving `TreeResProof ↔ QueryDT` equivalence (`treeRes_leaves_iff_queryDT`),
     `PsTreeResProof`, and `RandomTreeResRefutation`.
   - **`[GIP21-E5]` repair:** Replaces `g(a, b) = a ∨ b` with `g(a, b) = a ⊕ b` (`twinLiftMatrix`,
     `twinXor_embedTwin`, `card_twin_survives_le_threshold`) and 5-way majority amplification
     (`17 / 81 < 1 / 4` vs failing 3-way `7 / 27 > 1 / 4`, `psTreeRes_amp5`).
   - **`[GIP21-E6]` repair:** Samples `t = 5` constraints per `E_r` (`(3 / 4) ^ 5 = 243 / 1024 < 1 / 4`)
     across `q = 8000 * n` tuples (`exists_block_boost_tuples`), proving `Theorem 22`
     (`theorem22_random_vs_psTreeRes_separation`: `O(n)` `Random TreeRes` vs `2^{Ω(√n)}` `psTreeRes`).

4. **Pillar 4 — Average-Case Pseudodeterministic Simulations (`Proposition 25`, `Theorem 26`,
   `Theorem 27`, `Theorem 28`, `Proposition 29`) (`PNP.GIP21PseudodetAvgCaseCore`):**
   - Proves `Proposition 25` (`proposition25_find1_avg_det`: `D^{avg}(FIND1) ≤ ⌈log₂ n⌉ + 1`),
     repaired `Theorem 26` (`theorem26_zero_error_avg_collapse`: `4 ⌈log₂ n⌉` interleaving with
     `625 / 1296 < 1 / 2` and exact dyadic `μ ∈ {1, 2}` handling, `[GIP21-E7]`), `Theorem 27`
     (`theorem27_hwe_avg_pseudodet`: `O(log(n) / ε^2)` via `cosh_le_exp_half_sq` and
     `hoeffding_sample_count_le`), repaired `ε / 12` `Theorem 28` (`theorem28_metric_avg_pseudodet`
     plus 3-point `3×`-loss counterexample `gip21_e7_metric_ball_counterexample`, `[GIP21-E7]`), and
     `Proposition 29` (`proposition29_hwe_zero_error_avg_lb`: `Ω(n)` zero-error lower bound).

5. **Comparative `GGR13` & `ExpanderCNFProofComplexityAtlas` Bridge, Peano-Free Four-Barrier Fence,
   & Isolated Peano Grand Capstone (`Sections 1–3`):**
   - Connects GIP '21 directly to `GGR13PseudodeterministicQueryAndClassCore` and
     `ExpanderCNFProofComplexityAtlas`, packages the Peano-free four-barrier fence, verifies all
     seven errata checkpoints by `decide`, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `gip21_peano_consistent_grand_barrier_capstone`.

## References

- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational Complexity
  Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22
  (`https://doi.org/10.4230/LIPIcs.CCC.2021.36`).
-/

set_option autoImplicit false

namespace PNP.GIP21PseudodetQueryComplexityAtlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & `GGR13` / Expander-PC Comparative Bridge -/

/-- **Pillar 1 (`gip21_pillar1_find1_completeness_and_lemma12`):**
`FIND1` 2-query randomized upper bound, `m = 51 * n` MGF Chernoff subsampling, repaired `Theorem 3`
(`p * (r + v) + r` depth bound and padding to arbitrary input lengths, `[GIP21-E3]`), degree-preserving
`AlgNS → PC` compilation, and `Lemma 12` forward (`NS/PC ≤ d(S_C) + k`) plus `𝔽₂` binary-search
converse (`d_{𝔽₂}(S_C) ≤ π.deg * ⌈log₂ m⌉`, `[GIP21-E2]`). -/
theorem gip21_pillar1_find1_completeness_and_lemma12 :
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.find1_rand_ub) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.chernoff_4913_5120_witness) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.randSearchDT_amp_third_to_quarter) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.exists_subfamily_51n) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness_from_third) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.find1_pad_false_reduction) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.algNS_to_pc_deg_le) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_cnf) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_f2Xor) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_f2Xor_tuples) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_converse_f2_binary_search) :=
  ⟨@PNP.GIP21PseudodetSearchAndFind1Core.find1_rand_ub,
   @PNP.GIP21PseudodetSearchAndFind1Core.chernoff_4913_5120_witness,
   @PNP.GIP21PseudodetSearchAndFind1Core.randSearchDT_amp_third_to_quarter,
   @PNP.GIP21PseudodetSearchAndFind1Core.exists_subfamily_51n,
   @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness,
   @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness_from_third,
   @PNP.GIP21PseudodetSearchAndFind1Core.find1_pad_false_reduction,
   @PNP.GIP21PseudodetSearchAndFind1Core.algNS_to_pc_deg_le,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_cnf,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_f2Xor,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_f2Xor_tuples,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_converse_f2_binary_search⟩

/-- **Pillar 2 (`gip21_pillar2_biregular_expander_xor_find1_and_coloring`):**
`(k = 12, Δ = 72)`-biregular `(⌊n / 23000⌋, 6)`-boundary-expanding configuration model and `t = 3`
random-RHS Chernoff bound (`[GIP21-E1]`), `Theorem 7` (`psP^{dt}` and `psQ^{dt}` `Ω(√n)` lower
bounds), `Corollary 8` (`BPP^{dt} ≤ 60` vs `psQ^{dt} = Ω(√n)` for `1 - o(1)` random pairs),
`Theorem 4` (`BPP^{dt}(FIND1 M) ≤ 2` vs `psP^{dt}, psQ^{dt} = Ω(√M)`), and `Theorem 14` (`1 / 793`
greedy independent-set `bs = Ω(√m)` lower bound for hypercube proper colorings, `[GIP21-E4]`). -/
theorem gip21_pillar2_biregular_expander_xor_find1_and_coloring :
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.gip21_e1_cbase_witness) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.exists_good_biregular_expander) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.bad_config_total_prob_le) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.gip21_e1_rhs_chernoff_witness) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.exists_highly_unsat_rhs) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.exists_gip21_expander_xor) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem7_expander_xor_lb) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.xor_t5_rand_ub) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.greedy_independent_set_bounded_deg) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs) :=
  ⟨@PNP.GIP21ExpanderXORAndColoringCore.gip21_e1_cbase_witness,
   @PNP.GIP21ExpanderXORAndColoringCore.exists_good_biregular_expander,
   @PNP.GIP21ExpanderXORAndColoringCore.bad_config_total_prob_le,
   @PNP.GIP21ExpanderXORAndColoringCore.gip21_e1_rhs_chernoff_witness,
   @PNP.GIP21ExpanderXORAndColoringCore.exists_highly_unsat_rhs,
   @PNP.GIP21ExpanderXORAndColoringCore.exists_gip21_expander_xor,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem7_expander_xor_lb,
   @PNP.GIP21ExpanderXORAndColoringCore.xor_t5_rand_ub,
   @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation,
   @PNP.GIP21ExpanderXORAndColoringCore.greedy_independent_set_bounded_deg,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs⟩

/-- **Pillar 3 (`gip21_pillar3_psTreeRes_vs_random_treeRes`):**
leaf-preserving `TreeResProof ↔ QueryDT` equivalence (`Theorem 19(4)`), 5-way majority amplification
(`17 / 81 < 1 / 4`, `psTreeRes_amp5`), `a ⊕ b` twin-XOR lifting and pure-`ℕ` path-survival bound
(`[GIP21-E5]`), `t = 5` block-boost subsampling (`[GIP21-E6]`), and `Theorem 22` (`Random TreeRes`
size `O(n)` vs `psTreeRes` size `2^{Ω(√n)}`). -/
theorem gip21_pillar3_psTreeRes_vs_random_treeRes :
    (type_of% @PNP.GIP21PseudodetTreeResCore.gip21_e5_majority_witness) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.gip21_e6_block_boost_witness) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.treeRes_leaves_iff_queryDT) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.psTreeRes_amp5) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.f2Dot_twinLiftMatrix) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.twinXor_embedTwin) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.card_twin_survives_le_threshold) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.exists_block_boost_tuples) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.theorem22_random_vs_psTreeRes_separation) :=
  ⟨@PNP.GIP21PseudodetTreeResCore.gip21_e5_majority_witness,
   @PNP.GIP21PseudodetTreeResCore.gip21_e6_block_boost_witness,
   @PNP.GIP21PseudodetTreeResCore.treeRes_leaves_iff_queryDT,
   @PNP.GIP21PseudodetTreeResCore.psTreeRes_amp5,
   @PNP.GIP21PseudodetTreeResCore.f2Dot_twinLiftMatrix,
   @PNP.GIP21PseudodetTreeResCore.twinXor_embedTwin,
   @PNP.GIP21PseudodetTreeResCore.card_twin_survives_le_threshold,
   @PNP.GIP21PseudodetTreeResCore.exists_block_boost_tuples,
   @PNP.GIP21PseudodetTreeResCore.theorem22_random_vs_psTreeRes_separation⟩

/-- **Pillar 4 (`gip21_pillar4_average_case_pseudodet_simulations`):**
`Proposition 25` (`D^{avg}(FIND1) ≤ ⌈log₂ n⌉ + 1`), repaired `Theorem 26` (`R_0^{avg} ↔ psP_0^{avg}
↔ D^{avg}` up to `O(log^2 n)` via `4 ⌈log₂ n⌉` interleaving, `[GIP21-E7]`), elementary Hoeffding
concentration (`cosh_le_exp_half_sq`, `hoeffding_sample_count_le`), `Theorem 27` (`ε`-HWE in
`O(log(n) / ε^2)` pseudodeterministic queries), repaired `ε / 12` `Theorem 28` plus 3-point metric
counterexample (`[GIP21-E7]`), and `Proposition 29` (`Ω(n)` zero-error `ε`-HWE lower bound). -/
theorem gip21_pillar4_average_case_pseudodet_simulations :
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.gip21_e7_amp_witness) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.proposition25_find1_avg_det) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem26_zero_error_avg_collapse) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.cosh_le_exp_half_sq) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.hoeffding_sample_count_le) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.metric_avg_pseudodet_of_amp_sampler) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem27_hwe_avg_pseudodet) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.gip21_e7_metric_ball_counterexample) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem28_metric_avg_pseudodet) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.proposition29_hwe_zero_error_avg_lb) :=
  ⟨@PNP.GIP21PseudodetAvgCaseCore.gip21_e7_amp_witness,
   @PNP.GIP21PseudodetAvgCaseCore.proposition25_find1_avg_det,
   @PNP.GIP21PseudodetAvgCaseCore.theorem26_zero_error_avg_collapse,
   @PNP.GIP21PseudodetAvgCaseCore.cosh_le_exp_half_sq,
   @PNP.GIP21PseudodetAvgCaseCore.hoeffding_sample_count_le,
   @PNP.GIP21PseudodetAvgCaseCore.metric_avg_pseudodet_of_amp_sampler,
   @PNP.GIP21PseudodetAvgCaseCore.theorem27_hwe_avg_pseudodet,
   @PNP.GIP21PseudodetAvgCaseCore.gip21_e7_metric_ball_counterexample,
   @PNP.GIP21PseudodetAvgCaseCore.theorem28_metric_avg_pseudodet,
   @PNP.GIP21PseudodetAvgCaseCore.proposition29_hwe_zero_error_avg_lb⟩

/-- **Flagship GIP '21 Headline Theorem (`gip21_flagship_pseudodet_query_headline`):**
flat projection uniting `Theorem 3`, `Theorem 4`, `Theorem 7`, `Corollary 8`, `Lemma 12` (forward
and `𝔽₂` converse), `Theorem 14`, `Theorem 19(4)`, `Theorem 22`, `Proposition 25`, `Theorem 26`,
`Theorem 27`, `Theorem 28`, `Proposition 29`, and the `[GIP21-E7]` metric counterexample. -/
theorem gip21_flagship_pseudodet_query_headline :
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem7_expander_xor_lb) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_cnf) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_converse_f2_binary_search) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.treeRes_leaves_iff_queryDT) ∧
    (type_of% @PNP.GIP21PseudodetTreeResCore.theorem22_random_vs_psTreeRes_separation) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.proposition25_find1_avg_det) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem26_zero_error_avg_collapse) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem27_hwe_avg_pseudodet) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.theorem28_metric_avg_pseudodet) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.proposition29_hwe_zero_error_avg_lb) ∧
    (type_of% @PNP.GIP21PseudodetAvgCaseCore.gip21_e7_metric_ball_counterexample) :=
  ⟨@PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem7_expander_xor_lb,
   @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_forward_cnf,
   @PNP.GIP21PseudodetSearchAndFind1Core.lemma12_converse_f2_binary_search,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs,
   @PNP.GIP21PseudodetTreeResCore.treeRes_leaves_iff_queryDT,
   @PNP.GIP21PseudodetTreeResCore.theorem22_random_vs_psTreeRes_separation,
   @PNP.GIP21PseudodetAvgCaseCore.proposition25_find1_avg_det,
   @PNP.GIP21PseudodetAvgCaseCore.theorem26_zero_error_avg_collapse,
   @PNP.GIP21PseudodetAvgCaseCore.theorem27_hwe_avg_pseudodet,
   @PNP.GIP21PseudodetAvgCaseCore.theorem28_metric_avg_pseudodet,
   @PNP.GIP21PseudodetAvgCaseCore.proposition29_hwe_zero_error_avg_lb,
   @PNP.GIP21PseudodetAvgCaseCore.gip21_e7_metric_ball_counterexample⟩

/-- **Comparative `GGR13` & `ExpanderCNFProofComplexityAtlas` Bridge
(`gip21_vs_ggr13_and_expander_pc_bridge`):**
pairs GIP '21's multi-output `TFNP^{dt}` and promise separations (`BPP^{dt} = O(1)` vs
`psP^{dt}, psQ^{dt} = Ω(√n)` on expander `k`-XOR and `FIND1`) directly alongside:
1. `GGR13PseudodeterministicQueryAndClassCore` (embedding `ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT`,
   total-function `O(q^4)` collapse `ggr13_total_pseudodet_det_query_o_q4` when output is unique,
   and 2-query promise sharpness `promiseGap_2query_vs_det_lb`);
2. `AlekhnovichRazborovExpanderPC.f2LinearSystem_pc_pcr_deg_lb` and
   `ExpanderCNFProofComplexityAtlas.expander_cnf_proof_complexity_grand_atlas`. -/
theorem gip21_vs_ggr13_and_expander_pc_bridge :
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT) ∧
    (type_of% @PNP.GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4) ∧
    (type_of% @PNP.GGR13PseudodeterministicQueryAndClassCore.promiseGap_2query_vs_det_lb) ∧
    (type_of% @PNP.AlekhnovichRazborovExpanderPC.f2LinearSystem_pc_pcr_deg_lb) ∧
    (type_of% @PNP.ExpanderCNFProofComplexityAtlas.expander_cnf_proof_complexity_grand_atlas) :=
  ⟨@PNP.GIP21PseudodetSearchAndFind1Core.ggr13_pseudodetQueryAlg_to_hasPseudodetSearchDT,
   @PNP.GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4,
   @PNP.GGR13PseudodeterministicQueryAndClassCore.promiseGap_2query_vs_det_lb,
   @PNP.AlekhnovichRazborovExpanderPC.f2LinearSystem_pc_pcr_deg_lb,
   @PNP.ExpanderCNFProofComplexityAtlas.expander_cnf_proof_complexity_grand_atlas⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`gip21_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem gip21_four_barriers_peano_free :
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

/-- Master **GIP '21 Pseudodeterministic Query Complexity Atlas** package uniting Pillars 1–4, the
flagship headline projection, the `GGR13` and `ExpanderCNFProofComplexityAtlas` comparative bridge,
and the Peano-free four-barrier fence. -/
structure GIP21PseudodetQueryAtlasPackage : Prop where
  -- Pillar 1: multi-output search query models, FIND1 completeness (Theorem 3), & Lemma 12.
  pillar1Find1AndLemma12 : type_of% @gip21_pillar1_find1_completeness_and_lemma12
  -- Pillar 2: (12, 72)-biregular expander XOR, Theorem 7, Corollary 8, Theorem 4, & Theorem 14.
  pillar2ExpanderXorAndColoring : type_of% @gip21_pillar2_biregular_expander_xor_find1_and_coloring
  -- Pillar 3: psTreeRes vs Random TreeRes exponential separation (Theorem 19(4) & Theorem 22).
  pillar3PsTreeResSeparation : type_of% @gip21_pillar3_psTreeRes_vs_random_treeRes
  -- Pillar 4: Section 6 average-case simulations (Propositions 25 & 29, Theorems 26, 27, & 28).
  pillar4AverageCaseSimulations : type_of% @gip21_pillar4_average_case_pseudodet_simulations
  -- Flat flagship projection of main GIP '21 theorems and counterexample witness.
  headline : type_of% @gip21_flagship_pseudodet_query_headline
  -- Side-by-side bridge with GGR '13 and Boundary-Expander Proof Complexity.
  ggr13AndExpanderPCBridge : type_of% @gip21_vs_ggr13_and_expander_pc_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @gip21_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`gip21_peano_free_master_atlas`):**
constructive witness of `GIP21PseudodetQueryAtlasPackage` over standard Lean foundations with zero
Peano consistency assumptions. -/
theorem gip21_peano_free_master_atlas : GIP21PseudodetQueryAtlasPackage where
  pillar1Find1AndLemma12 := gip21_pillar1_find1_completeness_and_lemma12
  pillar2ExpanderXorAndColoring := gip21_pillar2_biregular_expander_xor_find1_and_coloring
  pillar3PsTreeResSeparation := gip21_pillar3_psTreeRes_vs_random_treeRes
  pillar4AverageCaseSimulations := gip21_pillar4_average_case_pseudodet_simulations
  headline := gip21_flagship_pseudodet_query_headline
  ggr13AndExpanderPCBridge := gip21_vs_ggr13_and_expander_pc_bridge
  fourBarriersPeanoFree := gip21_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying every numerical checkpoint across
`[GIP21-E1]` through `[GIP21-E7]`:
1. `[GIP21-E1]` `(k = 12, Δ = 72)`-biregular boundary-expander union-bound base constant
   `18 * 3 ^ 9 * 9 ^ 3 = 258280326`, `2 * 258280326 < 23000 ^ 2`, unique-neighbor margin
   `2 * 9 - 12 = 6 ≥ 2`, and `t = 3` random-RHS Chernoff ratio `4 ^ 7 = 16384 < 19683 = 3 ^ 9`;
2. `[GIP21-E2]` & `[GIP21-E3]` `1/3 → 1/9 ≤ 1/4` amplification (`4 * 1 < 9`) and `m = 51 * n` MGF
   Chernoff inequality `2 * 4913 ^ 17 < 5120 ^ 17`;
3. `[GIP21-E4]` hypercube proper-coloring conflict-graph independent-set divisor `72 * 11 + 1 = 793`;
4. `[GIP21-E5]` 3-way majority failure `4 * 7 > 27` (`7 / 27 > 1 / 4`), 5-way majority success
   `4 * 17 < 81` (`17 / 81 < 1 / 4`), and twin-XOR doubleton survival `2 * 16 < 4 * 9`
   (`2 / 4 < (3 / 4) ^ 2`);
5. `[GIP21-E6]` `t = 5` block-boost `(3 / 4) ^ 5 < 1 / 4` (`4 * 3 ^ 5 < 4 ^ 5`) and `u = 16 / 15`
   MGF Chernoff inequality `5201 ^ 4 * 15 * 1000 < 5120 ^ 4 * 16 * 999`;
6. `[GIP21-E7]` Theorem 26 `4 log n` interleaving `2 * 5 ^ 4 < 6 ^ 4` (`625 / 1296 < 1 / 2`) and
   Theorem 28 `ε / 12` metric ball-center amplification `2 * 8 ^ 6 < 9 ^ 6` (`3 * 4 = 12`). -/
theorem gip21_numerical_and_errata_decide_witnesses :
    (18 * 3 ^ 9 * 9 ^ 3 = 258280326) ∧
    (2 * 258280326 < 23000 ^ 2) ∧
    (2 * 9 - 12 = 6) ∧
    (4 ^ 7 = 16384) ∧
    (3 ^ 9 = 19683) ∧
    (16384 < 19683) ∧
    (4 * 1 < 9) ∧
    (2 * 4913 ^ 17 < 5120 ^ 17) ∧
    (72 * 11 + 1 = 793) ∧
    (4 * 7 > 27) ∧
    (4 * 17 < 81) ∧
    (2 * 16 < 4 * 9) ∧
    (4 * 3 ^ 5 < 4 ^ 5) ∧
    (5201 ^ 4 * 15 * 1000 < 5120 ^ 4 * 16 * 999) ∧
    (2 * 5 ^ 4 < 6 ^ 4) ∧
    (2 * 8 ^ 6 < 9 ^ 6) ∧
    (3 * 4 = 12) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`gip21_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the GIP '21 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem gip21_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @gip21_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@gip21_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GIP21PseudodetQueryComplexityAtlas
