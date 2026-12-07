/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKRRobustSunflowerMonotoneLB
import PNP.CGRSSMatchingSunflowerMonotoneLB
import PNP.PitassiRobereAnyFieldSpanLifting
import PNP.RobustSunflowerEncodingLemma
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneKCliqueRandomGraphAtlas
import PNP.RossmanAverageCaseKCliqueMonotoneLB
import PNP.PitassiRobereStronglyExpMonoLB
import PNP.StronglyExpMonotoneSpanAtlas
import PNP.GKRSTFNPBlackBoxAndMonotoneSeps
import PNP.PerfectMatchingPrincipleCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Modern Monotone Circuit Lower Bounds, Span Lifting, and Barrier Synthesis Atlas

This capstone atlas unifies the four pillars of modern monotone circuit complexity, matching
sunflower lower bounds, unconditional any-field Nullstellensatz-to-span-program lifting, and
complexity-theoretic barrier evasion across:

1. **Pillar 1 — CKR ('22) & Harnik–Raz ('00) Robust-Sunflower Monotone Approximation:**
   Reuses `PNP.RobustSunflowerEncodingLemma` (`alwz_rao_spread_lemma`,
   `alwz_robust_sunflower_bound`, `alwz_improved_sunflower_lemma`, `alwz_beats_erdos_rado`) and
   packages `PNP.CKRRobustSunflowerMonotoneLB`: the concrete `(1/2, 1/4)`-robust sunflower
   witness (`twoTrianglesFamily`), layer-wise spread-free plucking
   (`ckr_layerwise_spread_free_pluck`, `ckr_and_discard_error_le`), `exp(n^{1/2 - o(1)})` monotone
   Boolean circuit lower bounds (`ckr_hr_reed_solomon_exp_sqrt_lb`), `exp(Ω(n))` monotone
   arithmetic circuit lower bounds (`expanderQuadFamily_exp_monotone_lb`,
   `expanderQuadFamily_not_inMVP`), and `n^{Ω(√k)}` monotone `CLIQUE_{k,n}` lower bounds for
   `k ≤ n^{1/3 - o(1)}` (`ckr_alwz_clique_one_third_lb`, `ckr_alwz_clique_one_third_comparison`),
   contrasting directly with `PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound` and
   `PNP.MonotoneKCliqueRandomGraphAtlas` / `PNP.RossmanAverageCaseKCliqueMonotoneLB`.

2. **Pillar 2 — CGRSS ('26) Odd-Cut Matching Sunflowers & `Match`, `Odd`, `f_k` Lower Bounds:**
   Packages `PNP.CGRSSMatchingSunflowerMonotoneLB`: the odd-cut distribution `𝒟₀` guarded by
   `IsOddColoring` (`|c⁻¹(1)|` odd, `oddCutBipAssign_no_pm`) with exhaustive `decide` witnesses on
   `K_{3,3}` and `K_{4,4}` (`k33_odd_coloring_zero_pm`, `k33_even_coloring_twenty_pm`,
   `k44_odd_zero_vs_even_seventy_pm`), the Matching Sunflower Lemma (`matching_sunflower_lemma`),
   `Match ≥ 2^{n^{1/3 - o(1)}}` strictly beating Razborov ('85) (`cgrss_bipPM_monotone_exp_lb`,
   `cgrss_pm_general_monotone_exp_lb`, `cgrss_match_beats_razborov85_quasipoly`), `Odd ∈ L` under
   `USTCON ∈ L` (`oddFactor_in_L_of_ustcon_in_L`), unconditional `Odd ∈ L/poly` and `Odd ∈ NC² ⊆
   DSPACE(log² n)` vs. `2^{n^{1/3 - o(1)}}` monotone lower bounds (`oddFactor_monotone_exp_lb`),
   Grigni–Sipser's `f_k ∈ AC⁰` vs. `n^{Ω(log^k n)}` monotone hierarchy (`grigniSipserFn_in_AC0`,
   `grigniSipserFn_monotone_quasipoly_hierarchy_lb`), and `PNP.PerfectMatchingPrincipleCore`
   (`pmCNF_unsat`, `pm_entails_tseitin`, `pm_f2_linear_ns_refutation`, `pm_f2_cnf_ns_refutation`).

3. **Pillar 3 — Pitassi–Robere ('18) & Beimel–Weinreb ('05) Unconditional Any-Field Span Lifting:**
   Packages `PNP.PitassiRobereAnyFieldSpanLifting`: complete all-field refutation of the constant-
   restriction hypothesis `PNP.PitassiRobereStronglyExpMonoLB.NSGapStep` (`not_nsGapStep`), the
   unconditional variable-restriction formulation `NSGapStepVar` (`nsGapStepVar_unconditional`),
   bidirectional degree ↔ gap equivalence (`gap_degree_equiv_ns_degree`), arbitrary-`B`
   unconditional lifting `q^{d+1} ≤ P.size · B · 4^N` (`pr18_anyField_ns_to_msp_lifting`),
   explicit `2^{Ω(n)}` any-field lower bounds and symmetric `mSP_{𝔽_p} ⋈ mSP_{𝔽_q}`
   incomparability (`explicit_tseitin_msp_lb_anyField`, `explicit_mod2_vs_mod3_msp_separation`,
   `explicit_distinct_prime_msp_separation`, `explicit_expander_f2_ub_vs_any_nonchar2_lb`),
   choice-free `decide` witnesses for `Tseitin(K_4, odd)` over `𝔽₂` vs. `𝔽₃` and `U_{2,4}` / Fano
   (`tseitinK4_unsat`, `tseitinK4_f2_deg1_ns_refutation`, `tseitinK4_f3_no_deg1_ns`,
   `k4_u24_fano_decide_witnesses`), plus `PNP.StronglyExpMonotoneSpanAtlas` (`pitassi_robere_atlas`)
   and `PNP.GKRSTFNPBlackBoxAndMonotoneSeps` (`gkrs_blackbox_tfnp_separations`,
   `liftedTseitin_msp_poly_vs_monotoneCircuit_exp`, `gkrs_monotone_landscape_corollaries`).

4. **Pillar 4 — Monotone Negation Barriers & Peano-Free Natural-Proofs Evasion:**
   Isolates why all monotone circuit and monotone span lower bounds above evade general `P vs NP`
   barriers without resolving `Match ∈ NC`, `Odd ∈ L`, `f_k ∈ AC⁰`, or `P/poly`: connects
   `approximator_cannot_close_under_negation`, `parity_linear_interp_vs_monotone_inapprox`,
   `monotone_kw_razborov_barrier_synthesis`, CGRSS negation barriers (`bipPM_negation_barrier`,
   `oddFactor_negation_barrier`, `grigniSipser_negation_barrier`), `NaturalProofsBarrier`
   (`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`,
   `compileTableauWord_non_extensional`), and Peano-free anchors from `PNP.GrandBarrierSynthesis`
   (`unconditional_constructive_separations_choice_free`, `seven_way_not_inP_satWord_equivalence`).

5. **Final Capstone Synthesis (`Section 5`, isolating `[FFL.Entailment.Consistent Peano]`):**
   Unites Pillars 1–4 cleanly with `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`,
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
   `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat`, and
   `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger` while isolating the `Peano`
   consistency hypothesis strictly to this single final capstone theorem.

## Prior Art & Attribution

Related Lean 4 combinatorics, sunflower, and span-program developments appear in the open-source
repositories `https://github.com/cslib-community/cslib-frontier` (`Computability/Circuit/*`,
`SpanProgram/*`) and `https://github.com/google-deepmind/formal-papers` (`RobustSunflower.lean`).
This atlas reuses and composes live `PNP` modules without duplicating existing infrastructure.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModernMonotoneAndSpanLiftingAtlas

open PNP.RobustSunflowerEncodingLemma
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneKCliqueRandomGraphAtlas
open PNP.RossmanAverageCaseKCliqueMonotoneLB
open PNP.PitassiRobereStronglyExpMonoLB
open PNP.StronglyExpMonotoneSpanAtlas
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.PerfectMatchingPrincipleCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.CKRRobustSunflowerMonotoneLB
open PNP.CGRSSMatchingSunflowerMonotoneLB
open PNP.PitassiRobereAnyFieldSpanLifting

/-! ## Section 1: Pillar 1 — CKR ('22) & Harnik–Raz ('00) Robust-Sunflower Monotone Bounds -/

/-- Structured synthesis of Pillar 1 (Peano-free): ALWZ/Rao spread & robust-sunflower foundation,
concrete `(1/2, 1/4)`-robust sunflower `decide` witness, layer-wise spread-free plucking,
`exp(n^{1/2 - o(1)})` monotone Boolean circuit LB, `exp(Ω(n))` monotone arithmetic circuit LB
outside `mVP`, and `CLIQUE_{k,n}` lower bounds up to `k ≤ n^{1/3 - o(1)}` alongside Razborov–Alon–
Boppana and Rossman ('14) random-graph `k`-clique separations. -/
structure CKRRobustSunflowerPillar : Prop where
  -- ALWZ / Rao spread lemma.
  alwz_spread : type_of% @alwz_rao_spread_lemma.{0}
  -- Improved robust sunflower bound.
  alwz_robust_sunflower : type_of% @alwz_robust_sunflower_bound.{0}
  -- Improved classical sunflower lemma.
  alwz_improved_sunflower : type_of% @alwz_improved_sunflower_lemma.{0}
  -- Asymptotic Erdős–Rado improvement.
  alwz_vs_erdos_rado : type_of% @alwz_beats_erdos_rado
  -- Exhaustive `decide` verification that `twoTrianglesFamily` has no `3`-sunflower.
  witness_no_3sunflower : type_of% @twoTrianglesFamily_no_three_sunflower
  -- Exhaustive `decide` verification that `twoTrianglesFamily` is `(1/2, 1/4)`-robust.
  witness_robust_sunflower : type_of% @twoTrianglesFamily_robust_sunflower
  -- Robust-sunflower link plucking error bound.
  robust_pluck_error : type_of% @robust_pluck_error_le.{0}
  -- Layer-wise spread-free plucking theorem.
  layerwise_pluck : type_of% @ckr_layerwise_spread_free_pluck.{0}
  -- Monotone `AND`-discard error bound under spread-freeness.
  and_discard_error : type_of% @ckr_and_discard_error_le.{0, 0}
  -- Harnik–Raz / CKR Reed–Solomon `exp(n^{1/2 - o(1)})` monotone Boolean circuit LB.
  hr_ckr_exp_sqrt_lb : type_of% @ckr_hr_reed_solomon_exp_sqrt_lb
  -- Explicit `exp(Ω(n))` monotone arithmetic circuit LB.
  expander_quad_exp_lb : type_of% @expanderQuadFamily_exp_monotone_lb
  -- Explicit separation outside Valiant's monotone arithmetic class `mVP`.
  expander_quad_not_in_mvp : type_of% @expanderQuadFamily_not_inMVP
  -- CKR `n^{Ω(√k)}` monotone `CLIQUE` LB in the `k ≤ n^{1/3 - o(1)}` regime.
  ckr_clique_one_third_lb : type_of% @ckr_alwz_clique_one_third_lb
  -- Quantitative three-way clique comparison: Alon–Boppana vs. CKR vs. Rossman ('14).
  ckr_vs_ab_vs_rossman : type_of% @ckr_alwz_clique_one_third_comparison
  -- Razborov–Alon–Boppana `2^{Ω(√k)}` baseline up to `k ≤ n^{1/4}`.
  razborov_ab_baseline : type_of% @razborov_alon_boppana_exp_bound
  -- Rossman (2014) monotone `k`-clique random-graph atlas structure.
  rossman_atlas : RossmanKCliqueRandomGraphAtlas
  -- Concrete `k = 4` superlinear `Ω(n^{9/8}) > n` average-case lower bound.
  rossman_k4_superlinear : type_of% @rossman_k4_monotone_superlinear_lb
  -- Fixed-`k` monotone clique size hierarchy (`k₁` vs. `k₂ ≥ 4 k₁ + 1`).
  rossman_fixed_k_hierarchy : type_of% @fixed_k_monotone_clique_hierarchy
  -- Rossman monotone `k`-clique grand atlas (including `mNC`, `MLK`/`MEF`, `PARITY ∉ AC⁰`).
  rossman_grand_atlas : type_of% @monotone_kclique_random_graph_grand_atlas

/-- Proof of Pillar 1 (`pillar1_ckr_robust_sunflower_synthesis`, zero Peano consistency hypotheses). -/
theorem pillar1_ckr_robust_sunflower_synthesis : CKRRobustSunflowerPillar where
  alwz_spread := @alwz_rao_spread_lemma.{0}
  alwz_robust_sunflower := @alwz_robust_sunflower_bound.{0}
  alwz_improved_sunflower := @alwz_improved_sunflower_lemma.{0}
  alwz_vs_erdos_rado := @alwz_beats_erdos_rado
  witness_no_3sunflower := @twoTrianglesFamily_no_three_sunflower
  witness_robust_sunflower := @twoTrianglesFamily_robust_sunflower
  robust_pluck_error := @robust_pluck_error_le.{0}
  layerwise_pluck := @ckr_layerwise_spread_free_pluck.{0}
  and_discard_error := @ckr_and_discard_error_le.{0, 0}
  hr_ckr_exp_sqrt_lb := @ckr_hr_reed_solomon_exp_sqrt_lb
  expander_quad_exp_lb := @expanderQuadFamily_exp_monotone_lb
  expander_quad_not_in_mvp := @expanderQuadFamily_not_inMVP
  ckr_clique_one_third_lb := @ckr_alwz_clique_one_third_lb
  ckr_vs_ab_vs_rossman := @ckr_alwz_clique_one_third_comparison
  razborov_ab_baseline := @razborov_alon_boppana_exp_bound
  rossman_atlas := rossmanKCliqueRandomGraphAtlas
  rossman_k4_superlinear := @rossman_k4_monotone_superlinear_lb
  rossman_fixed_k_hierarchy := @fixed_k_monotone_clique_hierarchy
  rossman_grand_atlas := @monotone_kclique_random_graph_grand_atlas

/-! ## Section 2: Pillar 2 — CGRSS ('26) Matching Sunflowers, `Odd ∈ L`, & Grigni–Sipser -/

/-- Structured synthesis of Pillar 2 (Peano-free): odd-cut distribution `𝒟₀` with mandatory
`IsOddColoring` guard and `decide` witnesses on `K_{3,3}` and `K_{4,4}`, the blocky matching
sunflower lemma, `Match ≥ 2^{n^{1/3 - o(1)}}` beating Razborov ('85), `Odd` in `L` / `L/poly` /
`NC²` vs. `2^{n^{1/3 - o(1)}}` monotone LB, Grigni–Sipser `f_k ∈ AC⁰` vs. `n^{Ω(log^k n)}` monotone
hierarchy, and `PNP.PerfectMatchingPrincipleCore` anchors. -/
structure CGRSSMatchingSunflowerPillar : Prop where
  -- Every odd vertex coloring induces an edge-cut graph with no bipartite perfect matching.
  odd_cut_no_pm : type_of% @oddCutBipAssign_no_pm
  -- Exact count `(n - |M|)!` of `𝒟₁`-permutations containing matching `M`.
  perm_containing_matching_card : type_of% @card_perm_containing_matching
  -- Exact count `2^{2n - |M| - 1}` of `𝒟₀`-odd colorings containing matching `M`.
  odd_colorings_containing_matching_card : type_of% @card_oddColorings_containing_matching
  -- Exhaustive `decide` witness on `K_{3,3}` (`32` odd colorings, `0` perfect matchings).
  k33_odd_zero_pm : type_of% @k33_odd_coloring_zero_pm
  -- Exhaustive `decide` witness on `K_{3,3}` (`20` even matchings vs. `0` half-cuts).
  k33_even_twenty_pm : type_of% @k33_even_coloring_twenty_pm
  -- Exhaustive `decide` witness on `K_{4,4}` (`0` odd matchings vs. `70` even matchings).
  k44_odd_vs_even : type_of% @k44_odd_zero_vs_even_seventy_pm
  -- Double-counting reduction from arbitrary matchings to block-consistent subfamilies.
  blocky_subfamily : type_of% @exists_blocky_matching_subfamily
  -- CGRSS ('26) Matching Sunflower Lemma over odd-cut distribution `𝒟₀`.
  matching_sunflower : type_of% @matching_sunflower_lemma
  -- Exponential `2^{n^{1/3 - o(1)}}` monotone LB for bipartite perfect matching `bipPMFn`.
  bip_pm_exp_lb : type_of% @cgrss_bipPM_monotone_exp_lb
  -- Exponential `2^{n^{1/3 - o(1)}}` monotone LB for general perfect matching `pmFn`.
  general_pm_exp_lb : type_of% @cgrss_pm_general_monotone_exp_lb
  -- Explicit beating of Razborov's (1985) `n^{Ω(log n)}` quasipolynomial matching barrier.
  match_beats_razborov85 : type_of% @cgrss_match_beats_razborov85_quasipoly
  -- Deterministic logspace reduction `USTCON ∈ L ⇒ Odd ∈ L`.
  odd_in_L_of_ustcon : type_of% @oddFactor_in_L_of_ustcon_in_L
  -- Unconditional polynomial-advice logspace membership `Odd ∈ L/poly`.
  odd_in_L_poly : type_of% @oddFactor_in_L_poly
  -- Unconditional `Odd ∈ NC² ⊆ DSPACE(log² n)` circuit/space upper bounds.
  odd_in_NC2_and_dspace : type_of% @oddFactor_in_NC2_and_DSPACE_log_sq
  -- Exponential `2^{n^{1/3 - o(1)}}` monotone circuit LB for `oddFactorFn`.
  odd_monotone_exp_lb : type_of% @oddFactor_monotone_exp_lb
  -- Unconditional Grigni–Sipser constant-depth membership `f_k ∈ AC⁰`.
  grigni_sipser_in_AC0 : type_of% @grigniSipserFn_in_AC0
  -- Strict monotone quasipolynomial hierarchy `n^{Ω(log^k n)}` for `grigniSipserFn k`.
  grigni_sipser_monotone_lb : type_of% @grigniSipserFn_monotone_quasipoly_hierarchy_lb
  -- Unsatisfiability of `pmCNF` on odd-vertex graphs.
  pm_cnf_unsat : type_of% @pmCNF_unsat
  -- Semantic implication from `pmCNF` to all-ones Tseitin parity.
  pm_entails_tseitin_fn : type_of% @pm_entails_tseitin
  -- Degree-`1` `𝔽₂` Nullstellensatz refutation of linear and CNF perfect-matching encodings.
  pm_f2_ns_refutations : (type_of% @pm_f2_linear_ns_refutation) ∧ (type_of% @pm_f2_cnf_ns_refutation)
  -- Integer Cutting-Planes sum-of-degrees parity identity on `pmCNF`.
  pm_sum_of_degrees : type_of% @pm_sum_of_degrees_int

/-- Proof of Pillar 2 (`pillar2_cgrss_matching_sunflower_synthesis`, zero Peano hypotheses). -/
theorem pillar2_cgrss_matching_sunflower_synthesis : CGRSSMatchingSunflowerPillar where
  odd_cut_no_pm := @oddCutBipAssign_no_pm
  perm_containing_matching_card := @card_perm_containing_matching
  odd_colorings_containing_matching_card := @card_oddColorings_containing_matching
  k33_odd_zero_pm := @k33_odd_coloring_zero_pm
  k33_even_twenty_pm := @k33_even_coloring_twenty_pm
  k44_odd_vs_even := @k44_odd_zero_vs_even_seventy_pm
  blocky_subfamily := @exists_blocky_matching_subfamily
  matching_sunflower := @matching_sunflower_lemma
  bip_pm_exp_lb := @cgrss_bipPM_monotone_exp_lb
  general_pm_exp_lb := @cgrss_pm_general_monotone_exp_lb
  match_beats_razborov85 := @cgrss_match_beats_razborov85_quasipoly
  odd_in_L_of_ustcon := @oddFactor_in_L_of_ustcon_in_L
  odd_in_L_poly := @oddFactor_in_L_poly
  odd_in_NC2_and_dspace := @oddFactor_in_NC2_and_DSPACE_log_sq
  odd_monotone_exp_lb := @oddFactor_monotone_exp_lb
  grigni_sipser_in_AC0 := @grigniSipserFn_in_AC0
  grigni_sipser_monotone_lb := @grigniSipserFn_monotone_quasipoly_hierarchy_lb
  pm_cnf_unsat := @pmCNF_unsat
  pm_entails_tseitin_fn := @pm_entails_tseitin
  pm_f2_ns_refutations := ⟨@pm_f2_linear_ns_refutation, @pm_f2_cnf_ns_refutation⟩
  pm_sum_of_degrees := @pm_sum_of_degrees_int

/-! ## Section 3: Pillar 3 — Unconditional Any-Field `NS → mSP_𝔽` Lifting & GKRS Landscape -/

/-- Structured synthesis of Pillar 3 (Peano-free): direct all-field refutation of
`PitassiRobereStronglyExpMonoLB.NSGapStep`, true unconditional variable-restriction lifting
`NSGapStepVar` over every field `F`, explicit `2^{Ω(n)}` bounds & symmetric
`mSP_{𝔽_p} ⋈ mSP_{𝔽_q}` field-characteristic incomparability, `Tseitin(K_4, odd)` / `U_{2,4}` /
Fano `decide` witnesses, plus live `PitassiRobereAtlas` and `GKRSTFNPBlackBoxAndMonotoneSeps`. -/
structure PitassiRobereSpanLiftingPillar : Prop where
  -- Direct refutation `¬ NSGapStep F a b M` for every field `F` and every `(a, b, M)`.
  refutes_const_ns_gap_step : type_of% @not_nsGapStep
  -- True variable-restriction `NSGapStepVar F Φ d` holds unconditionally over every field `F`.
  var_ns_gap_step_unconditional : type_of% @nsGapStepVar_unconditional
  -- Bidirectional correspondence between Nullstellensatz degree and algebraic gap degree.
  gap_equiv_ns_degree : type_of% @gap_degree_equiv_ns_degree
  -- Unconditional any-field `NS → mSP_𝔽` lifting (`q^{d+1} ≤ P.size · (B · 4^N)`).
  pr18_any_field_lifting : type_of% @pr18_anyField_ns_to_msp_lifting
  -- Index-3 (`q = 2`) specialization of unconditional any-field `NS → mSP_𝔽` lifting.
  pr18_any_field_lifting_ind3 : type_of% @pr18_anyField_ns_to_msp_ind3
  -- Unconditional explicit `2^{Ω(n)}` monotone span lower bound over every non-`p` field `F`.
  explicit_tseitin_any_field_lb : type_of% @explicit_tseitin_msp_lb_anyField
  -- Explicit symmetric `mSP_{𝔽₂} ⋈ mSP_{𝔽₃}` incomparability.
  explicit_mod2_vs_mod3_sep : type_of% @explicit_mod2_vs_mod3_msp_separation
  -- General distinct-prime `mSP_{𝔽_p} ⋈ mSP_{𝔽_q}` incomparability.
  explicit_distinct_prime_sep : type_of% @explicit_distinct_prime_msp_separation
  -- Explicit `𝔽₂`-cubic (`P/poly`) upper bound vs. `2^{Ω(n)}` over every field of char `≠ 2`.
  explicit_f2_ppoly_vs_nonchar2_lb : type_of% @explicit_expander_f2_ub_vs_any_nonchar2_lb
  -- Exhaustive `decide` unsatisfiability and formal `Unsat` of `Tseitin(K_4, odd)`.
  tseitin_k4_unsat : type_of% @tseitinK4_unsat
  -- Explicit degree-`1` Nullstellensatz refutation of `Tseitin(K_4, odd)` over `𝔽₂`.
  tseitin_k4_f2_deg1 : type_of% @tseitinK4_f2_deg1_ns_refutation
  -- Proof that `Tseitin(K_4, odd)` admits NO degree-`1` Nullstellensatz refutation over `𝔽₃`.
  tseitin_k4_f3_no_deg1 : type_of% @tseitinK4_f3_no_deg1_ns
  -- Choice-free `decide` coalition/threshold witnesses (`K_4`, `U_{2,3}`/`U_{2,4}`, Fano).
  k4_u24_fano_witnesses : type_of% @k4_u24_fano_decide_witnesses
  -- Live Pitassi–Robere span-lifting atlas (`StronglyExpMonotoneSpanAtlas`).
  pr_atlas : PitassiRobereAtlas
  -- Counting existence of monotone functions requiring `2^{Ω(n)}` span rows over finite fields.
  counting_msp_lb : type_of% @exists_monotone_msp_size_gt_of_le
  -- Live GKRS black-box TFNP separations (`FP ⊊ PLS, PPAD, PPA, PPP` and algebraic sys).
  gkrs_tfnp_separations : type_of% @gkrs_blackbox_tfnp_separations
  -- Unconditional exponential `mSP_{𝔽₂}` vs. `mP` separation on lifted grid Tseitin.
  lifted_tseitin_msp_vs_mp : type_of% @liftedTseitin_msp_poly_vs_monotoneCircuit_exp
  -- Complete 4-row GKRS monotone landscape (`TreeRes/mNC¹`, `DAGRes/mP`, `CP/mRealP`, `NS/mSP`).
  gkrs_landscape : type_of% @gkrs_monotone_landscape_corollaries

/-- Proof of Pillar 3 (`pillar3_pitassi_robere_span_lifting_synthesis`, zero Peano hypotheses). -/
theorem pillar3_pitassi_robere_span_lifting_synthesis : PitassiRobereSpanLiftingPillar where
  refutes_const_ns_gap_step := @not_nsGapStep
  var_ns_gap_step_unconditional := @nsGapStepVar_unconditional
  gap_equiv_ns_degree := @gap_degree_equiv_ns_degree
  pr18_any_field_lifting := @pr18_anyField_ns_to_msp_lifting
  pr18_any_field_lifting_ind3 := @pr18_anyField_ns_to_msp_ind3
  explicit_tseitin_any_field_lb := @explicit_tseitin_msp_lb_anyField
  explicit_mod2_vs_mod3_sep := @explicit_mod2_vs_mod3_msp_separation
  explicit_distinct_prime_sep := @explicit_distinct_prime_msp_separation
  explicit_f2_ppoly_vs_nonchar2_lb := @explicit_expander_f2_ub_vs_any_nonchar2_lb
  tseitin_k4_unsat := @tseitinK4_unsat
  tseitin_k4_f2_deg1 := @tseitinK4_f2_deg1_ns_refutation
  tseitin_k4_f3_no_deg1 := @tseitinK4_f3_no_deg1_ns
  k4_u24_fano_witnesses := @k4_u24_fano_decide_witnesses
  pr_atlas := pitassi_robere_atlas
  counting_msp_lb := @exists_monotone_msp_size_gt_of_le
  gkrs_tfnp_separations := @gkrs_blackbox_tfnp_separations
  lifted_tseitin_msp_vs_mp := @liftedTseitin_msp_poly_vs_monotoneCircuit_exp
  gkrs_landscape := @gkrs_monotone_landscape_corollaries

/-! ## Section 4: Pillar 4 — Monotone Negation Barriers & Peano-Free Natural Proofs Evasion -/

/-- Structured synthesis of Pillar 4 (strictly Peano-free): unites the monotone negation barriers
(`PARITY` linear general vs. monotone inapprox, approximator closure breakdown, CGRSS barriers for
`Match`, `Odd`, `f_k`) with choice-free `NaturalProofsBarrier` evasion (`isFirstHardProp` anti-
largeness, non-extensional tableau compilation) and Peano-free `GrandBarrierSynthesis` cores. -/
structure NegationAndNaturalProofsBarrierPillar : Prop where
  -- Synthesis of classical sunflower, `CLIQUE` LB, Karchmer–Wigderson depth, and `PARITY`.
  monotone_kw_barrier : type_of% @monotone_kw_razborov_barrier_synthesis
  -- Approximator closure breakdown under negation.
  approximator_negation_break : type_of% @approximator_cannot_close_under_negation
  -- Negation barrier on bipartite perfect matching `bipPMFn`.
  match_negation_barrier : type_of% @bipPM_negation_barrier
  -- Negation barrier on `oddFactorFn` (`Odd ∈ NC² ⊆ DSPACE(log² n)`).
  odd_negation_barrier : type_of% @oddFactor_negation_barrier
  -- Negation barrier on Grigni–Sipser (`f_k ∈ AC⁰`).
  grigni_sipser_negation_barrier : type_of% @grigniSipser_negation_barrier
  -- Natural Proofs coexistence with `InAC0 (grigniSipserFn k)` and `InDSPACE_log_sq`.
  cgrss_natural_proofs_coexistence : type_of% @cgrss_monotone_vs_natural_proofs_barrier
  -- Razborov–Rudich natural proofs barrier (`PRFSecure` rules out constructive+large+useful).
  razborov_rudich_barrier : type_of% @razborov_rudich_natural_proofs_barrier
  -- `isFirstHardProp` is useful yet anti-large (`uniformHits = 1`).
  first_hard_anti_large : type_of% @firstHardTable_useful_yet_anti_large
  -- Non-extensionality of white-box Cook–Levin tableau compilation (`compileTableauWord`).
  tableau_non_extensional : type_of% @compileTableauWord_non_extensional
  -- Choice-free `[propext, Quot.sound]` unconditional constructive circuit lower bounds.
  constructive_separations_core : type_of% @unconditional_constructive_separations_choice_free
  -- Seven-way equivalence around `¬ InP satWord` keeping `InP satWord` open.
  seven_way_sat_equivalence : type_of% @seven_way_not_inP_satWord_equivalence

/-- Proof of Pillar 4 (`pillar4_negation_and_natural_proofs_barrier_synthesis`, zero Peano
consistency hypotheses). -/
theorem pillar4_negation_and_natural_proofs_barrier_synthesis :
    NegationAndNaturalProofsBarrierPillar where
  monotone_kw_barrier := @monotone_kw_razborov_barrier_synthesis
  approximator_negation_break := @approximator_cannot_close_under_negation
  match_negation_barrier := @bipPM_negation_barrier
  odd_negation_barrier := @oddFactor_negation_barrier
  grigni_sipser_negation_barrier := @grigniSipser_negation_barrier
  cgrss_natural_proofs_coexistence := @cgrss_monotone_vs_natural_proofs_barrier
  razborov_rudich_barrier := @razborov_rudich_natural_proofs_barrier
  first_hard_anti_large := @firstHardTable_useful_yet_anti_large
  tableau_non_extensional := @compileTableauWord_non_extensional
  constructive_separations_core := @unconditional_constructive_separations_choice_free
  seven_way_sat_equivalence := @seven_way_not_inP_satWord_equivalence

/-! ## Section 5: Grand Capstone Unification (Isolating `[Entailment.Consistent Peano]`) -/

/-- **Grand Capstone Synthesis (`modern_monotone_and_span_lifting_grand_capstone`):**
Unites all four Peano-free pillars (`CKRRobustSunflowerPillar`, `CGRSSMatchingSunflowerPillar`,
`PitassiRobereSpanLiftingPillar`, `NegationAndNaturalProofsBarrierPillar`) with the repository's
global conservativity, barrier-synthesis, and `Peano`-unprovability capstones — isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final theorem. -/
theorem modern_monotone_and_span_lifting_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CKRRobustSunflowerPillar ∧
    CGRSSMatchingSunflowerPillar ∧
    PitassiRobereSpanLiftingPillar ∧
    NegationAndNaturalProofsBarrierPillar ∧
    (type_of% @unconditional_proved_separations_and_conservativity_panorama) ∧
    (type_of% @four_barrier_and_escape_route_synthesis) ∧
    (type_of% @switchedHardTable_genuinely_hard_in_nat) ∧
    (type_of% @pa_cannot_prove_no_contradiction_trigger) :=
  ⟨pillar1_ckr_robust_sunflower_synthesis,
   pillar2_cgrss_matching_sunflower_synthesis,
   pillar3_pitassi_robere_span_lifting_synthesis,
   pillar4_negation_and_natural_proofs_barrier_synthesis,
   @unconditional_proved_separations_and_conservativity_panorama,
   @four_barrier_and_escape_route_synthesis,
   @switchedHardTable_genuinely_hard_in_nat,
   @pa_cannot_prove_no_contradiction_trigger⟩

end PNP.ModernMonotoneAndSpanLiftingAtlas
