/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RD06MLNGroundingGibbsCore
import PNP.BVGS15FO2CellPartitionLiftCore
import PNP.Kuzelka21C2WFOMCAndFO3SharpP1Theorem
import PNP.BijectivePebbleGameAndCountingLogicCore
import PNP.EnumerationReliabilityValiant79Atlas
import PNP.AW93TodaToranPHCollapseCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Markov Logic Networks, `FO²`/`C²` WFOMC Domain Liftability & `FO³` `#P₁`-Hardness

This zero-direct-Mathlib synthesis module integrates our three new first-order probabilistic
inference and weighted model counting modules:

1. `PNP.RD06MLNGroundingGibbsCore` (Richardson–Domingos *Machine Learning* **62**(1–2):107–136,
   2006, `doi:10.1007/s10994-006-5833-1`): finite relational first-order grounding over named
   domains, syntactic atom-support locality (`boundedFormula_realize_iff_of_eq_on_atomSupport`,
   `indicator_dependsOn_atomSupport`), complete 17-conjunct discharge of
   `gibbsFactorization_probability` (`facebookresearch/atlas-lean`
   `WantedExt/ComputerScience/MarkovLogicNetworkWanted.lean`, lines 102–132), log-odds and
   quantitative hard-constraint suppression (`mln_prob_ratio_eq_exp_diff`,
   `mln_hard_limit_prob_le_exp_neg`), domain permutation invariance of symmetric `WFOMC`
   (`wfomc_domain_equiv_invariant`), and the exact auxiliary-predicate MLN-to-WFOMC partition
   function identity (`mlnPartitionFn_eq_wfomc_aux`).

2. `PNP.BVGS15FO2CellPartitionLiftCore` (Beame–Van den Broeck–Gribkoff–Suciu *PODS* '15,
   pp. 313–328, `doi:10.1145/2745754.2745760`): `1`-type (cell) and `2`-table decomposition of
   relational `FO²` worlds (`card_cellType`, `card_pairTable`, `fo2_universal_iff_cell_and_pair`),
   exact histogram-fiber multinomial counting (`card_fun_with_hist`), the cell-partition
   multinomial formula (`wfomcFO2_eq_multinomial_sum`), exact stars-and-bars polynomial summand
   bound (`card_cellCompositions_eq_choose`, `card_cellCompositions_le_poly`), and exact
   negative-weight Skolemization for full Scott-normal-form `FO²`
   (`wfomcFO2Scott_eq_universal_skolem`, `fo2_scott_domain_liftable_multinomial`).

3. `PNP.Kuzelka21C2WFOMCAndFO3SharpP1Theorem` (Kuželka *JAIR* **70**:1281–1307, 2021,
   `doi:10.1613/jair.1.12320`; Beame–Van den Broeck–Gribkoff–Suciu *PODS* '15, pp. 313–328,
   `doi:10.1145/2745754.2745760`): polynomial-weight cardinality interpolation over `ℚ`
   (`kuzelka_poly_interpolation_recovery`, `kuzelka_single_binary_card_wfomc`), functional
   characterization (`kuzelka_exists_eq_one_iff`), exact `(k!) ^ n` overcounting recovery for
   `∃^{=k}` (`kuzelka_c2_eq_k_domain_liftable`), unified single-variable minimum-degree signed
   inverse-factorial cancellation for `∃^{≤k}` and `∃^{≥k}`
   (`kuzelka_degree_filter_local_identity`, `kuzelka_c2_le_and_ge_indicators`), the fixed-sentence
   `FO³` linear-order + local-tableau `#P₁`-hardness theorem
   (`bvgs15_fo3_fomc_eq_factorial_mul_acceptCount`, `bvgs15_sharpP1_reduces_to_fo3_fomc`),
   concrete witness `bitCopy_fo3_fomc_exact`, and the full `FO²`/`C²` vs. `FO³` liftability
   dichotomy (`wfomc_fo2_c2_vs_fo3_dichotomy`).

with live `PNP.BijectivePebbleGameAndCountingLogicCore` (Hella's bijective `k`-pebble game,
`C^k`, and `k`-WL), `PNP.EnumerationReliabilityValiant79Atlas` (Valiant `#P`-completeness and
Vandermonde interpolation), `PNP.AW93TodaToranPHCollapseCore` (Toda's `PH ⊆ BP_{exp} · ⊕P`),
all four live Peano-free classical complexity barriers, and a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Prior art credit & deduction:** Propositional Markov random fields, Hammersley–Clifford
  factorization, factor graphs, and bucket elimination are strictly credited to prior Lean
  formalizations in `atlas-lean` (`MarkovRandomField.lean`), `formal-papers`, and `TauCeti`.
  This four-module chain discharges `facebookresearch/atlas-lean`
  `WantedExt/ComputerScience/MarkovLogicNetworkWanted.lean` (lines 102–132) and builds the full
  first-order relational grounding, `FO²`/`C²` domain-liftable `WFOMC`, and `FO³` `#P₁`-hardness
  theory strictly beyond the propositional MRF layer.
- **Scope fence:** This atlas covers symmetric `WFOMC` domain liftability for `FO²`/`C²` and
  `#P₁`-hardness for `FO³` over finite domains. It is strictly disjoint from `C²` satisfiability
  and finite-model-property decidability questions, and leaves unrelativized `P` versus `NP`,
  `FP` versus `#P`, and `P₁` versus `#P₁` completely open and neutral.
- **Primary peer-reviewed literature:**
  - M. Richardson and P. Domingos, *Markov Logic Networks*, *Machine Learning* **62**(1–2):107–136
    (2006), `doi:10.1007/s10994-006-5833-1`.
  - P. Beame, G. Van den Broeck, E. Gribkoff, and D. Suciu, *Symmetric Weighted First-Order Model
    Counting*, *PODS 2015*, pp. 313–328 (2015), `doi:10.1145/2745754.2745760`.
  - O. Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment With Counting
    Quantifiers*, *Journal of Artificial Intelligence Research* **70**:1281–1307 (2021),
    `doi:10.1613/jair.1.12320`.
  - Supporting reference: G. Van den Broeck and J. Davis, *Conditioning in First-Order Knowledge
    Compilation and Lifted Probabilistic Inference*, *AAAI 2012* (2012),
    `doi:10.1609/aaai.v26i1.8404`.
-/

set_option autoImplicit false

namespace PNP.WFOMCDomainLiftabilityAtlas

open PNP.RD06MLNGroundingGibbsCore
open PNP.BVGS15FO2CellPartitionLiftCore
open PNP.Kuzelka21C2WFOMCAndFO3SharpP1Theorem

/-! ## Section 1: Richardson–Domingos (2006) MLN Grounding & WFOMC Bridge (Peano-Free) -/

/-- **Richardson–Domingos (2006) MLN Grounding, Gibbs Factorization & WFOMC Atlas (Peano-Free):**
packages world-independent term evaluation, syntactic atom-support locality, the complete
17-conjunct discharge of `gibbsFactorization_probability`, log-odds and zero-weight invariance,
quantitative hard-constraint suppression, domain permutation invariance of symmetric `WFOMC`,
and the exact auxiliary-predicate MLN-to-WFOMC partition-function equivalence. -/
theorem rd06_mln_grounding_and_wfomc_atlas :
    (type_of% @termValue_eq_realize) ∧
    (type_of% @boundedFormula_realize_iff_of_eq_on_atomSupport) ∧
    (type_of% @indicator_dependsOn_atomSupport) ∧
    (type_of% @groundGraph_isClique_support) ∧
    (type_of% @gibbsFactorization_const_mul) ∧
    (type_of% @gibbsFactorization_of_indexed_cliques) ∧
    (type_of% @gibbsFactorization_probability) ∧
    (type_of% @mln_prob_ratio_eq_exp_diff) ∧
    (type_of% @mln_zero_weight_invariance) ∧
    (type_of% @mln_hard_limit_prob_le_exp_neg) ∧
    (type_of% @worldWeight_permAction) ∧
    (type_of% @wfomc_domain_equiv_invariant) ∧
    (type_of% @mlnPartitionFn_eq_wfomc_aux) :=
  ⟨@termValue_eq_realize,
   @boundedFormula_realize_iff_of_eq_on_atomSupport,
   @indicator_dependsOn_atomSupport,
   @groundGraph_isClique_support,
   @gibbsFactorization_const_mul,
   @gibbsFactorization_of_indexed_cliques,
   @gibbsFactorization_probability,
   @mln_prob_ratio_eq_exp_diff,
   @mln_zero_weight_invariance,
   @mln_hard_limit_prob_le_exp_neg,
   @worldWeight_permAction,
   @wfomc_domain_equiv_invariant,
   @mlnPartitionFn_eq_wfomc_aux⟩

/-! ## Section 2: BVGS (2015) `FO²`/`FO³` & Kuželka (2021) `C²` Liftability Atlas (Peano-Free) -/

/-- **BVGS (2015) & Kuželka (2021) Domain Liftability & `#P₁`-Hardness Atlas (Peano-Free):**
packages `FO²` cell/pair decomposition, exact multinomial cell-partition counting, stars-and-bars
polynomial summand bounds, full Scott-normal-form negative-weight Skolemization, Kuželka's
polynomial cardinality interpolation over `ℚ`, `C²` exact/bounded counting quantifiers
(`∃^{=1}`, `∃^{=k}`, `∃^{≤k}`, `∃^{≥k}`), `FO³` linear-order permutation bijection, fixed-sentence
`FO³` local-tableau `#P₁`-hardness (`n! * M.acceptCount n`), concrete witness `n! * 2 ^ (n - 1)`,
and the unified `FO²`/`C²` vs. `FO³` dichotomy. -/
theorem bvgs15_kuzelka21_fo2_c2_fo3_liftability_atlas :
    (type_of% @card_cellType) ∧
    (type_of% @card_pairTable) ∧
    (type_of% @fo2_universal_iff_cell_and_pair) ∧
    (type_of% @fo2WorldWeight_eq_cell_mul_pairs) ∧
    (type_of% @pairFactor_symm) ∧
    (type_of% @wfomcFO2_eq_sum_cellAssign) ∧
    (type_of% @card_fun_with_hist) ∧
    (type_of% @wfomcFO2_eq_multinomial_sum) ∧
    (type_of% @card_cellCompositions_eq_choose) ∧
    (type_of% @card_cellCompositions_le_poly) ∧
    (type_of% @wfomcFO2Scott_eq_universal_skolem) ∧
    (type_of% @fo2_scott_domain_liftable_multinomial) ∧
    (type_of% @kuzelka_poly_interpolation_recovery) ∧
    (type_of% @kuzelka_single_binary_card_wfomc) ∧
    (type_of% @kuzelka_exists_eq_one_iff) ∧
    (type_of% @card_k_functional_partitions) ∧
    (type_of% @kuzelka_c2_eq_k_domain_liftable) ∧
    (type_of% @kuzelka_degree_filter_local_identity) ∧
    (type_of% @kuzelka_c2_le_and_ge_indicators) ∧
    (type_of% @strictLinearOrder_equiv_perm) ∧
    (type_of% @bvgs15_fo3_fomc_eq_factorial_mul_acceptCount) ∧
    (type_of% @bitCopy_fo3_fomc_exact) ∧
    (type_of% @wfomc_fo2_c2_vs_fo3_dichotomy) :=
  ⟨@card_cellType,
   @card_pairTable,
   @fo2_universal_iff_cell_and_pair,
   @fo2WorldWeight_eq_cell_mul_pairs,
   @pairFactor_symm,
   @wfomcFO2_eq_sum_cellAssign,
   @card_fun_with_hist,
   @wfomcFO2_eq_multinomial_sum,
   @card_cellCompositions_eq_choose,
   @card_cellCompositions_le_poly,
   @wfomcFO2Scott_eq_universal_skolem,
   @fo2_scott_domain_liftable_multinomial,
   @kuzelka_poly_interpolation_recovery,
   @kuzelka_single_binary_card_wfomc,
   @kuzelka_exists_eq_one_iff,
   @card_k_functional_partitions,
   @kuzelka_c2_eq_k_domain_liftable,
   @kuzelka_degree_filter_local_identity,
   @kuzelka_c2_le_and_ge_indicators,
   @strictLinearOrder_equiv_perm,
   @bvgs15_fo3_fomc_eq_factorial_mul_acceptCount,
   @bitCopy_fo3_fomc_exact,
   wfomc_fo2_c2_vs_fo3_dichotomy⟩

/-! ## Section 3: Live Counting-Logic, `#P` & Classical Barrier Bridges (Peano-Free) -/

/-- **Live Counting-Logic & `#P` Complexity Bridge (`live_counting_logic_and_sharpP_anchors_bridge`):**
connects `C²` domain-liftable `WFOMC` and `FO³` `#P₁`-hardness directly to live
`PNP.BijectivePebbleGameAndCountingLogicCore` (`C^k` ↔ bijective `k`-pebble game ↔ `k`-WL),
`PNP.EnumerationReliabilityValiant79Atlas` (Valiant `#P`-completeness reductions, Vandermonde
interpolation, and `APX₁`), and `PNP.AW93TodaToranPHCollapseCore` (`PH ⊆ BP_{exp} · ⊕P`). -/
theorem live_counting_logic_and_sharpP_anchors_bridge :
    (type_of% @PNP.BijectivePebbleGameAndCountingLogicCore.countingLogic_bijPebble_kwl_equiv) ∧
    (type_of% @PNP.EnumerationReliabilityValiant79Atlas.valiant79_enumeration_reliability_atlas) ∧
    (type_of% @PNP.AW93TodaToranPHCollapseCore.ph_subset_bpExpParityP) :=
  ⟨@PNP.BijectivePebbleGameAndCountingLogicCore.countingLogic_bijPebble_kwl_equiv,
   PNP.EnumerationReliabilityValiant79Atlas.valiant79_enumeration_reliability_atlas,
   @PNP.AW93TodaToranPHCollapseCore.ph_subset_bpExpParityP⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_barriers_peano_free_fence`):**
fences the MLN / `WFOMC` domain-liftability atlas against all four live classical `P` vs. `NP`
barriers without assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant` and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`;
paired with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free MLN & `WFOMC` Domain-Liftability Master Atlas
(`wfomc_domain_liftability_peano_free_atlas`):**
combines the Richardson–Domingos (2006) MLN grounding/WFOMC atlas, the BVGS (2015) and Kuželka
(2021) `FO²`/`C²` domain-liftability and `FO³` `#P₁`-hardness atlas, the live counting-logic and
`#P`/Toda anchors bridge, and the Peano-free four-barrier fence. -/
theorem wfomc_domain_liftability_peano_free_atlas :
    (type_of% @rd06_mln_grounding_and_wfomc_atlas) ∧
    (type_of% @bvgs15_kuzelka21_fo2_c2_fo3_liftability_atlas) ∧
    (type_of% @live_counting_logic_and_sharpP_anchors_bridge) ∧
    (type_of% @four_barriers_peano_free_fence) :=
  ⟨rd06_mln_grounding_and_wfomc_atlas,
   bvgs15_kuzelka21_fo2_c2_fo3_liftability_atlas,
   live_counting_logic_and_sharpP_anchors_bridge,
   four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`wfomc_domain_liftability_grand_capstone`):**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`wfomc_domain_liftability_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, keeping unrelativized
`P` vs. `NP`, `FP` vs. `#P`, and `P₁` vs. `#P₁` completely neutral. -/
theorem wfomc_domain_liftability_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @wfomc_domain_liftability_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨wfomc_domain_liftability_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.WFOMCDomainLiftabilityAtlas
