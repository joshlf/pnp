/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGT22UniversalityZykovCore
import PNP.FGT22TwoCNFProjectionCore
import PNP.FGT22Depth3AffineDisperserLBTheorem
import PNP.FGT22InnerProductExtremalTwoCNFTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# FGT '22 `d`-Universality, `2`-CNF Projections, Depth-3 `Σ₃²`/`Σ₃³` Lower Bounds, & IP Uniqueness Atlas

Capstone synthesis of Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard, *A Variant of the
VC-Dimension with Applications to Depth-3 Circuits*, *13th Innovations in Theoretical Computer
Science Conference (ITCS 2022)*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
(`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; preprint `https://arxiv.org/abs/2111.09671`),
incorporating all six verified errata (`[FGT22-E1]`–`[FGT22-E6]`) with zero direct Mathlib imports
in this atlas module:

1. **Pillar 1 — `d`-Universality, Frankl Squashing, Zykov Symmetrization, & Hypergraph Independent
   Sets (`PNP.FGT22UniversalityZykovCore`):**
   - Formalizes `Shattered`, `vcDim`, raw vs repaired `IsDUniversal` / `uDim` (`[FGT22-E1]`
     counterexample on `VC = 1`), Frankl squashing (`Lemma 4`), exact reduction to hypergraph
     cliques and independent sets (`Lemma 5`, `Eq. 1`), self-contained Zykov symmetrization
     (`Theorem 6`), exact `u(n, r, 2)` and Sauer–Shelah separation (`Theorem 7`), repaired
     non-increasing Chebyshev double sum (`Lemma 11`, `[FGT22-E2]` non-decreasing counterexample),
     downward-monotone expectation (`Claim 10`, `Lemma 9`), vertex/edge deletion (`Lemma 12`),
     exact hypergraph independent-set ceiling (`Theorem 8`), large-`r` universality (`Theorem 13`),
     and conditional `Conjecture 14 → Theorem 15`.
2. **Pillar 2 — `2`-CNF Projection Dimension, Affine Dimension, & Implication Digraph
   (`PNP.FGT22TwoCNFProjectionCore`):**
   - Formalizes `Projection`, `prDim`, `afDim`, linear/affine shattering (`Lemma 18`), the full
     implication-digraph 4-case projection construction (`Lemma 17`), the four-way dimension
     collapse `PR = AF = VC = U_2` (`Theorem 19`, `Lemmas 16 & 17`), the sharp `2`-CNF solution
     ceiling (`Lemma 20`), and the explicit `[FGT22-E1]` `2`-CNF witness (`VC = 1`, `U_2 = 1`,
     raw `Def 3` `= 2`).
3. **Pillar 3 — `Σ₃²` & `Σ₃³` Affine-Disperser Lower Bounds, Inlined PPZ Coding Lemma, & Degree-2
   `𝔽₂`-Polynomial Lower Bounds (`PNP.FGT22Depth3AffineDisperserLBTheorem`):**
   - Proves `k`-CNF hitting sets (`Lemma 21`), repaired `3`-CNF linear projections (`Lemma 22`,
     `[FGT22-E3]` `n = 4` `3 ∤ n` gap witness `u(4, 3, 3) = 14`, explicit rational `δ = 1 / 4`,
     and `log 7 / (3 log 2) < 936 / 1000 < 29 / 30` beating the Switching Lemma), `Theorem 23`
     (`Σ₃²` disperser LB + direct `GPT22` `quadTraceFn` instantiation), and `Theorem 24` (`Σ₃³`
     sublinear disperser LB).
   - Proves the PPZ Satisfiability Coding Lemma (`ppz_kraft_ineq`, `ppz_kcnf_isolated_sat_bound`,
     `ppz_sigma3t_affineParity_lb`) together with the `[FGT22-E4]` `XOR₂` counterexample (`1 < 2`),
     repaired `Lemma 25`, inlined degree-2 `𝔽₂` Schwartz–Zippel, repaired `Lemma 26` (`n ≥ 800`,
     `2^n ≤ C.size^10`, `2^{n/10} ≤ C.size`), and the `[FGT22-E5]` degenerate `x₀ x₁` counterexample.
4. **Pillar 4 — Inner Product `IP_k`, `3^k` Extremal `2`-CNF Ceiling, & Uniqueness Stability
   (`PNP.FGT22InnerProductExtremalTwoCNFTheorem`):**
   - Proves via symplectic polarization that `innerProdCube k` and `ipZero k` are `(k + 1)`-affine
     dispersers, establishes `Lemma 27` (`Σ₃²`/`Σ₃³` parity LBs), `Theorem 28` on *both* polarities
     (`ipZero k` and `innerProdCube k`) with exact `3^k` tightness witness `extremalIPTwoCNF k`,
     `Fact 29`, pair-orientation involution (`[FGT22-E6]`), repaired `Lemma 30` (aligned and
     swap-oriented), `Claim 32`, and `Theorem 31` (Uniqueness Stability) + concrete `k = 2` witness.
5. **Comparative `IPZ`/`GPT22`/`CGJWX` Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Couples FGT '22 side-by-side with `IPZSparsificationCore`, `GPT22DirectionalAffineExtractorCore`,
     and `CGJWXDepth4IPLowerBoundTheorem`, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `fgt22_peano_consistent_grand_barrier_capstone`.

## References

- Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard (2022), *A Variant of the VC-Dimension
  with Applications to Depth-3 Circuits*, *ITCS 2022*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
  (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; `https://arxiv.org/abs/2111.09671`).
- Ramamohan Paturi, Pavel Pudlák, and Francis Zane (1997), *Satisfiability coding lemma*,
  *FOCS 1997*, pp. 566–574 (`https://doi.org/10.1109/SFCS.1997.646146`).
- Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard (2022), *Linear Branching Programs and
  Directional Affine Extractors*, *CCC 2022*, LIPIcs Vol. 234, Art. 4, pp. 4:1–4:16
  (`https://doi.org/10.4230/LIPIcs.CCC.2022.4`).
- Mahdi Cheraghchi, Elena Grigorescu, Brendan Juba, Karl Wimmer, and Ning Xie (2016),
  *AC⁰ ∘ MOD₂ Lower Bounds for the Boolean Inner Product*, *ICALP 2016*, LIPIcs Vol. 55,
  pp. 35:1–35:14 (`https://doi.org/10.4230/LIPIcs.ICALP.2016.35`).
- Russell Impagliazzo, Ramamohan Paturi, and Francis Zane (2001), *Which problems have strongly
  exponential complexity?*, *J. Comput. Syst. Sci.* 63(4):512–530
  (`https://doi.org/10.1006/jcss.2001.1774`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGT22Depth3Atlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & `IPZ`/`GPT22`/`CGJWX` Comparative Bridge -/

/-- **Pillar 1 (`fgt22_pillar1_universality_zykov_and_hypergraphs`):**
repaired `d`-universality (`[FGT22-E1]`), Frankl squashing (`Lemma 4`), clique/independent-set
reduction (`Lemma 5`, `Eq. 1`), Zykov symmetrization (`Theorem 6`), exact `u(n, r, 2)` and
Sauer–Shelah separation (`Theorem 7`), repaired Chebyshev double sum (`Lemma 11`, `[FGT22-E2]`),
downward-monotone expectation (`Claim 10`, `Lemma 9`), deletion (`Lemma 12`), exact independent
sets (`Theorem 8`), large-`r` universality (`Theorem 13`), and conditional `Theorem 15`. -/
theorem fgt22_pillar1_universality_zykov_and_hypergraphs :
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_e1_raw_def3_vc1_counterexample) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_lemma4_downward_closed_extremal) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_lemma5_u_eq_k) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_eq1_i_eq_k) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem6_zykov_clique_bound) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem7_u2_exact) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem7_family_bound) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_sauer_shelah_half_ball_separation) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_lemma11_chebyshev_prefix) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_e2_nondecreasing_counterexample) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_claim10_level_avg_antitone) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_lemma9_downward_monotone_expectation) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_lemma12_edge_vertex_deletion) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_exact_indep_sets) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_iExtremal_eq) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_u_exact_large_r) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_family_bound) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem15_conditional_u_bound) :=
  ⟨@PNP.FGT22UniversalityZykovCore.fgt22_e1_raw_def3_vc1_counterexample,
   @PNP.FGT22UniversalityZykovCore.fgt22_lemma4_downward_closed_extremal,
   @PNP.FGT22UniversalityZykovCore.fgt22_lemma5_u_eq_k,
   @PNP.FGT22UniversalityZykovCore.fgt22_eq1_i_eq_k,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem6_zykov_clique_bound,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem7_u2_exact,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem7_family_bound,
   @PNP.FGT22UniversalityZykovCore.fgt22_sauer_shelah_half_ball_separation,
   @PNP.FGT22UniversalityZykovCore.fgt22_lemma11_chebyshev_prefix,
   @PNP.FGT22UniversalityZykovCore.fgt22_e2_nondecreasing_counterexample,
   @PNP.FGT22UniversalityZykovCore.fgt22_claim10_level_avg_antitone,
   @PNP.FGT22UniversalityZykovCore.fgt22_lemma9_downward_monotone_expectation,
   @PNP.FGT22UniversalityZykovCore.fgt22_lemma12_edge_vertex_deletion,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_exact_indep_sets,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_iExtremal_eq,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_u_exact_large_r,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_family_bound,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem15_conditional_u_bound⟩

/-- **Pillar 2 (`fgt22_pillar2_twocnf_projection_and_dimensions`):**
linear/affine shattering (`Lemma 18`), implication-digraph projection (`Lemma 17`), four-way
dimension equality `PR = AF = VC = U_2` (`Theorem 19`, `Lemmas 16 & 17`), sharp `2`-CNF solution
ceiling (`Lemma 20`), and `[FGT22-E1]` `2`-CNF witness (`VC = 1`, `U_2 = 1`, raw `Def 3` `= 2`). -/
theorem fgt22_pillar2_twocnf_projection_and_dimensions :
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma18_linear_subspace_shatter_set) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma18_affine_vc_dim) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma17_implication_digraph_projection) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_theorem19_twocnf_dim_eq) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma16_twocnf_pr_eq_vc) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma17_twocnf_vc_eq_u2) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma20_twocnf_size_bound) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma20_twocnf_pr_zero) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_e1_twocnf_vc1_counterexample) :=
  ⟨@PNP.FGT22TwoCNFProjectionCore.fgt22_lemma18_linear_subspace_shatter_set,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma18_affine_vc_dim,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma17_implication_digraph_projection,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_theorem19_twocnf_dim_eq,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma16_twocnf_pr_eq_vc,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma17_twocnf_vc_eq_u2,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma20_twocnf_size_bound,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_lemma20_twocnf_pr_zero,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_e1_twocnf_vc1_counterexample⟩

/-- **Pillar 3 (`fgt22_pillar3_depth3_dispersers_ppz_and_deg2`):**
`k`-CNF hitting sets (`Lemma 21`), repaired `3`-CNF linear projections (`Lemma 22`, `[FGT22-E3]`),
`Σ₃²` and `Σ₃³` affine-disperser lower bounds (`Theorems 23 & 24`, plus `GPT22` `quadTraceFn`
instantiation), inlined PPZ Satisfiability Coding Lemma (`[FGT22-E4]` `XOR₂` witness), repaired
`Lemma 25`, degree-2 `𝔽₂` Schwartz–Zippel, and repaired `Lemma 26` (`n ≥ 800`, `[FGT22-E5]`). -/
theorem fgt22_pillar3_depth3_dispersers_ppz_and_deg2 :
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma21_kcnf_hitting_set) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_divisibility_gap_witness) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_c3_beats_switching_lemma) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma22_3cnf_linear_projection) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_sigma32_affine_disperser_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_gpt22_quad_trace_instantiation) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem24_sigma33_affine_disperser_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_kraft_ineq) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_kcnf_isolated_sat_bound) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_sigma3t_affineParity_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e4_xor2_counterexample) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma25_deg2_indep_set_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_deg2_schwartz_zippel) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma26_deg2_sigma32_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e5_degenerate_poly_counterexample) :=
  ⟨@PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma21_kcnf_hitting_set,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_divisibility_gap_witness,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_c3_beats_switching_lemma,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma22_3cnf_linear_projection,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_sigma32_affine_disperser_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_gpt22_quad_trace_instantiation,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem24_sigma33_affine_disperser_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_kraft_ineq,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_kcnf_isolated_sat_bound,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.ppz_sigma3t_affineParity_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e4_xor2_counterexample,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma25_deg2_indep_set_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_deg2_schwartz_zippel,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma26_deg2_sigma32_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e5_degenerate_poly_counterexample⟩

/-- **Pillar 4 (`fgt22_pillar4_inner_product_and_uniqueness`):**
symplectic `(k + 1)`-affine disperser proofs for `innerProdCube k` and `ipZero k`, `Lemma 27`
(`Σ₃²`/`Σ₃³` parity LBs), `Theorem 28` on both polarities + `3^k` tightness witness
`extremalIPTwoCNF k`, `Fact 29`, `[FGT22-E6]` pair-orientation & repaired `Lemma 30`, and
`Theorem 31` (Uniqueness Stability) + concrete `IP₂` witness. -/
theorem fgt22_pillar4_inner_product_and_uniqueness :
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.innerProdCube_isAffineDisperser) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.ipZero_isAffineDisperser) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma27_ip_parity_sigma3t_lb) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma27_ipZero_sigma32_and_sigma33_lb) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipZero_card_le) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipOne_card_le) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.card_satSet_extremalIPTwoCNF) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_fact29_tc_width_two) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_aligned_disagree_dichotomy) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_general_pairType_collision) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_ip2_concrete_witness) :=
  ⟨@PNP.FGT22InnerProductExtremalTwoCNFTheorem.innerProdCube_isAffineDisperser,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.ipZero_isAffineDisperser,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma27_ip_parity_sigma3t_lb,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma27_ipZero_sigma32_and_sigma33_lb,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipZero_card_le,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipOne_card_le,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.card_satSet_extremalIPTwoCNF,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_fact29_tc_width_two,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_aligned_disagree_dichotomy,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_general_pairType_collision,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_ip2_concrete_witness⟩

/-- **Flagship FGT '22 Headline Theorem (`fgt22_flagship_depth3_headline`):**
flat projection uniting `Theorem 7`, `Theorem 8`, `Theorem 13`, `Theorem 19`, `Lemma 22`,
`Theorem 23`, `Theorem 24`, `Lemma 25`, `Lemma 26`, `Theorem 28`, `Theorem 31`, and all six
verified errata witnesses (`[FGT22-E1]`–`[FGT22-E6]`). -/
theorem fgt22_flagship_depth3_headline :
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem7_u2_exact) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_exact_indep_sets) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_u_exact_large_r) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_theorem19_twocnf_dim_eq) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma22_3cnf_linear_projection) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_sigma32_affine_disperser_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem24_sigma33_affine_disperser_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma25_deg2_indep_set_lb) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma26_deg2_sigma32_lb) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipZero_card_le) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique) ∧
    (type_of% @PNP.FGT22TwoCNFProjectionCore.fgt22_e1_twocnf_vc1_counterexample) ∧
    (type_of% @PNP.FGT22UniversalityZykovCore.fgt22_e2_nondecreasing_counterexample) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_divisibility_gap_witness) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e4_xor2_counterexample) ∧
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e5_degenerate_poly_counterexample) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_general_pairType_collision) :=
  ⟨@PNP.FGT22UniversalityZykovCore.fgt22_theorem7_u2_exact,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem8_exact_indep_sets,
   @PNP.FGT22UniversalityZykovCore.fgt22_theorem13_u_exact_large_r,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_theorem19_twocnf_dim_eq,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma22_3cnf_linear_projection,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_sigma32_affine_disperser_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem24_sigma33_affine_disperser_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma25_deg2_indep_set_lb,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_lemma26_deg2_sigma32_lb,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem28_ipZero_card_le,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique,
   @PNP.FGT22TwoCNFProjectionCore.fgt22_e1_twocnf_vc1_counterexample,
   @PNP.FGT22UniversalityZykovCore.fgt22_e2_nondecreasing_counterexample,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e3_divisibility_gap_witness,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e4_xor2_counterexample,
   @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_e5_degenerate_poly_counterexample,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_lemma30_general_pairType_collision⟩

/-- **Comparative `IPZ` / `GPT22` / `CGJWX` Bridge (`fgt22_vs_ipz_gpt22_cgjwx_comparative_bridge`):**
pairs FGT '22's depth-3 `Σ₃²`/`Σ₃³` and inner-product results directly alongside their upstream
repository anchors:
1. `IPZSparsificationCore` (`sparsify_holds_iff`, `sparsify_kcnf`),
2. `GPT22DirectionalAffineExtractorCore` (`gpt22_lemma14_quad_trace_extractor`,
   `gpt22_thm15_cubic_trace_disperser`),
3. `CGJWXDepth4IPLowerBoundTheorem` (`card_innerProdCube_eq_ge_quarter`,
   `cgjwx_thm3_depth4_ac0_mod2_ip_lb`). -/
theorem fgt22_vs_ipz_gpt22_cgjwx_comparative_bridge :
    (type_of% @PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_gpt22_quad_trace_instantiation) ∧
    (type_of% @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique) ∧
    (type_of% @PNP.IPZSparsificationCore.sparsify_holds_iff) ∧
    (type_of% @PNP.IPZSparsificationCore.sparsify_kcnf) ∧
    (type_of% @PNP.GPT22DirectionalAffineExtractorCore.gpt22_lemma14_quad_trace_extractor) ∧
    (type_of% @PNP.GPT22DirectionalAffineExtractorCore.gpt22_thm15_cubic_trace_disperser) ∧
    (type_of% @PNP.CGJWXDepth4IPLowerBoundTheorem.card_innerProdCube_eq_ge_quarter) ∧
    (type_of% @PNP.CGJWXDepth4IPLowerBoundTheorem.cgjwx_thm3_depth4_ac0_mod2_ip_lb) :=
  ⟨@PNP.FGT22Depth3AffineDisperserLBTheorem.fgt22_theorem23_gpt22_quad_trace_instantiation,
   @PNP.FGT22InnerProductExtremalTwoCNFTheorem.fgt22_theorem31_extremal_twocnf_unique,
   @PNP.IPZSparsificationCore.sparsify_holds_iff,
   @PNP.IPZSparsificationCore.sparsify_kcnf,
   @PNP.GPT22DirectionalAffineExtractorCore.gpt22_lemma14_quad_trace_extractor,
   @PNP.GPT22DirectionalAffineExtractorCore.gpt22_thm15_cubic_trace_disperser,
   @PNP.CGJWXDepth4IPLowerBoundTheorem.card_innerProdCube_eq_ge_quarter,
   @PNP.CGJWXDepth4IPLowerBoundTheorem.cgjwx_thm3_depth4_ac0_mod2_ip_lb⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`fgt22_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem fgt22_four_barriers_peano_free :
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

/-- Master **FGT '22 Depth-3 Circuits & `d`-Universality Atlas** package uniting Pillars 1–4,
the flagship headline projection, the `IPZ`/`GPT22`/`CGJWX` comparative bridge, and the
Peano-free four-barrier fence. -/
structure FGT22Depth3AtlasPackage : Prop where
  -- Pillar 1: `d`-universality, squashing, Zykov symmetrization, hypergraph independent sets.
  pillar1UniversalityZykov : type_of% @fgt22_pillar1_universality_zykov_and_hypergraphs
  -- Pillar 2: `2`-CNF projections, affine dimension, implication digraph, `Theorem 19`, `Lemma 20`.
  pillar2TwoCNFProjections : type_of% @fgt22_pillar2_twocnf_projection_and_dimensions
  -- Pillar 3: `Lemma 21–22`, `Theorems 23–24`, inlined PPZ, `Lemmas 25–26`, Schwartz–Zippel.
  pillar3Depth3DispersersAndDeg2 : type_of% @fgt22_pillar3_depth3_dispersers_ppz_and_deg2
  -- Pillar 4: `IP_k` symplectic disperser, `Lemma 27`, `Theorem 28`, `Lemma 30`, `Theorem 31`.
  pillar4InnerProductUniqueness : type_of% @fgt22_pillar4_inner_product_and_uniqueness
  -- Flat flagship projection of the main FGT '22 theorems and all six errata witnesses.
  headline : type_of% @fgt22_flagship_depth3_headline
  -- Side-by-side bridge with `IPZ`, `GPT22`, and `CGJWX`.
  ipzGpt22CgjwxBridge : type_of% @fgt22_vs_ipz_gpt22_cgjwx_comparative_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @fgt22_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`fgt22_peano_free_master_atlas`):**
constructive witness of `FGT22Depth3AtlasPackage` over standard Lean foundations with zero Peano
consistency assumptions. -/
theorem fgt22_peano_free_master_atlas : FGT22Depth3AtlasPackage where
  pillar1UniversalityZykov := fgt22_pillar1_universality_zykov_and_hypergraphs
  pillar2TwoCNFProjections := fgt22_pillar2_twocnf_projection_and_dimensions
  pillar3Depth3DispersersAndDeg2 := fgt22_pillar3_depth3_dispersers_ppz_and_deg2
  pillar4InnerProductUniqueness := fgt22_pillar4_inner_product_and_uniqueness
  headline := fgt22_flagship_depth3_headline
  ipzGpt22CgjwxBridge := fgt22_vs_ipz_gpt22_cgjwx_comparative_bridge
  fourBarriersPeanoFree := fgt22_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying the tight FGT '22 errata and parameter
checkpoints across all six fixes:
1. `[FGT22-E3]` `3 ∤ n` edge case at `n = 4` (`u(4, 3, 3) = 14`, `7⁴ < 14³`) and rational `δ = 1 / 4`
   (`16 · 5³ < 7⁴`, `25 · 2000³ ≤ 16 · 2401³`, `936 · 30 < 29 · 1000`);
2. `[FGT22-E4]` PPZ parity `XOR₂` boundary (`1 < 2 ^ (2 / 2)` and tight `2 ^ (2 / 2) ≤ 2 · 1`);
3. `[FGT22-E5]` non-degeneracy & finite-`n` threshold (`1 < 2 ^ (20 / 10)` at `n = 20`, exact
   `n = 800` balance `800 + 359 · 800 + 40 · 800 ≤ 400 · 800`);
4. `[FGT22-E6]` Theorem 31 stability margins at `k = 2` and `k = 3` (`8 · 3⁰ < 3²`,
   `2 · 5 = 3² + 1`, `8 · 3¹ < 3³`, `2 · 14 = 3³ + 1`). -/
theorem fgt22_numerical_and_errata_decide_witnesses :
    (7 ^ 4 < 14 ^ 3) ∧
    (16 * 5 ^ 3 < 7 ^ 4) ∧
    (25 * 2000 ^ 3 ≤ 16 * 2401 ^ 3) ∧
    (936 * 30 < 29 * 1000) ∧
    (1 < 2 ^ (2 / 2)) ∧
    (2 ^ (2 / 2) ≤ 2 * 1) ∧
    (1 < 2 ^ (20 / 10)) ∧
    (800 + 359 * 800 + 40 * 800 ≤ 400 * 800) ∧
    (8 * 3 ^ 0 < 3 ^ 2) ∧
    (2 * 5 = 3 ^ 2 + 1) ∧
    (8 * 3 ^ 1 < 3 ^ 3) ∧
    (2 * 14 = 3 ^ 3 + 1) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`fgt22_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the FGT '22 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem fgt22_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @fgt22_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@fgt22_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.FGT22Depth3Atlas
