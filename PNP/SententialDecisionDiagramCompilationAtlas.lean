/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DM02KnowledgeCompilationMapCore
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.VBD15Bova16SDDExponentialSeparationsTheorem
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ROBDDCanonicityBryant86Atlas
import PNP.OBDDProofSystemCore
import PNP.BIPSFBDDAndCachingLowerBounds
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Knowledge Compilation Map, Vtree-Respecting SDDs & Exponential Separations

This zero-direct-Mathlib synthesis module integrates our three knowledge-compilation and Sentential
Decision Diagram (`SDD`) verification modules:

1. `PNP.DM02KnowledgeCompilationMapCore` (A. Darwiche & P. Marquis, *"A Knowledge Compilation Map"*,
   *JAIR* **17**:229–264, 2002, `doi:10.1613/jair.989`): Negation Normal Form (`NNF`) DAGs,
   decomposability (`DNNF`), determinism (`d-DNNF`), smoothness (`sd-DNNF`), polynomial-time
   conditioning (`CD`), consistency/satisfiability (`CO`), clausal entailment (`CE`), forgetting
   (`FO`), exact model counting (`CT`), validity (`VA`), implicant checking (`IM`), quadratic
   smoothing, linear-size `OBDD → d-DNNF` compilation (`obddToDDNNF_spec`), the polynomial
   succinctness preorder `NNF ≤_s DNNF ≤_s d-DNNF ≡_s sd-DNNF ≤_s OBDD`, unconditional `DNF ∥_s CNF`
   incomparability (`dnf_cnf_incomparable`), strict succinctness `DNNF <_s DNF`
   (`dnnf_strictly_more_succinct_dnf`), and the conditional SAT complexity link
   (`succinct_of_cnf_and_co_gives_poly_sat_witness`).
2. `PNP.XCD12SDDCanonicityAndApplyCore` (Y. Xue, A. Choi, & A. Darwiche, *"Basing Decisions on
   Sentences in Decision Diagrams"*, *AAAI* '12, pp. 842–849, `doi:10.1609/aaai.v26i1.8221`):
   full binary vtrees (`Vtree`), right-linear vtrees (`rightLinearVtree`), unique lowest vtree cover
   of essential variables, vtree-respecting `SDD` DAGs (`IsSDDRespecting`), compression
   (`IsCompressedSDD`), trimming (`IsTrimmedSDD`), normalization (`IsNormalizedSDD`), exact
   partition-cofactor characterization (`compressed_partition_size_eq_cofactors`), unique
   canonicality up to rooted semantic DAG isomorphism for both compressed trimmed SDDs
   (`xcd12_compressed_trimmed_sdd_canonicity`) and compressed normalized SDDs
   (`xcd12_compressed_normalized_sdd_canonicity`), linear-size `OBDD → SDD_c`
   (`robddToCompressedTrimmedSDD_spec`) and `SDD → d-DNNF` (`sddToDDNNF_spec`) compilations
   yielding `d-DNNF ≤_s SDD ≤_s SDD_c ≤_s OBDD`, exact `CO`/`CT` queries, linear-size negation
   preserving compression and trimming (`sddNot_preserves_compressed_trimmed`), linear-size
   uncompressed conditioning (`sddConditionUncompressed_spec`), and quadratic-size uncompressed
   `APPLY` (`xcd12_uncompressed_apply_poly_size`).
3. `PNP.VBD15Bova16SDDExponentialSeparationsTheorem` (G. Van den Broeck & A. Darwiche, *"On the
   Role of Canonicity in Knowledge Compilation"*, *AAAI* '15, `doi:10.1609/aaai.v29i1.9423`;
   S. Bova, *"SDDs Are Exponentially More Succinct than OBDDs"*, *AAAI* '16,
   `doi:10.1609/aaai.v30i1.10107`):
   - **Van den Broeck–Darwiche (`2015`) Theorem 3 & Supplemental Theorems 6–7:** explicit `n`-bit
     base function family with `O(n²)` uncompressed SDD (`vbdUncompressedConjSDD`) and `O(n²)`
     compressed conditioned/conjunct SDD (`vbdCompressedSDD`), yet `2^n` lower bound for every
     compressed SDD respecting the **same** vtree (`vbd15_thm3_uncompressed_vs_compressed_same_vtree`),
     yielding exponential `2^n` blowups for both compressed single-literal conditioning
     (`vbd15_supp_thm6_conditioning_blowup`) and compressed binary conjunction `APPLY`
     (`vbd15_supp_thm7_apply_conjunction_blowup`).
   - **Bova (`2016`) Strict Exponential Separation `SDD_c <_s OBDD`:** explicit cubic `≤ 30 * n ^ 3`
     compressed trimmed SDD (`bova16_ghwb_sddc_cubic_ub`) versus order-independent exponential
     `Nat.choose (n / 5) (n / 10)` and `2 ^ (n / 6)` lower bounds for every well-ordered OBDD
     (`bova16_ghwb_obdd_exp_lb`) on Generalized Hidden Weighted Bit `generalizedHWB n`, proving
     both `StrictlyMoreSuccinct sddcLang obddLang` (`bova16_sddc_strictly_more_succinct_obdd`) and
     `StrictlyMoreSuccinct sddLang obddLang` (`bova16_sdd_strictly_more_succinct_obdd`).

with live `PNP.Bryant86*`, `PNP.ROBDDCanonicityBryant86Atlas`, `PNP.OBDDProofSystemCore`,
`PNP.BIPSFBDDAndCachingLowerBounds`, and all four Peano-free classical complexity barriers,
culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence (Bova '16 separation boundary):** Our exponential succinctness separation
  `bova16_sddc_strictly_more_succinct_obdd` faithfully formalizes Bova (*AAAI* '16) separating
  compressed, trimmed Sentential Decision Diagrams (`SDD_c`, cubic `O(n³)` upper bound) from
  Ordered Binary Decision Diagrams (`OBDD`, order-independent `2^{Ω(n)}` lower bound) via
  Generalized Hidden Weighted Bit `generalizedHWB n`. It does **not** separate `SDD` from general
  unstructured `d-DNNF` (separating `d-DNNF` from `SDD` is a distinct later result outside this
  module's scope). No unrelativized separation of `P` from `NP`, `NP` from `PSPACE`, or collapse
  of classical complexity classes is asserted or implied; unrelativized `P` versus `NP` remains
  completely open and neutral.
- **Prior mechanized art credit & deduction:** We explicitly credit and deduct prior external
  mechanizations of `d-DNNF` fragments — specifically `complexitylib` (`DDNNFNegation`, proving
  decomposability/determinism negation bounds on `d-DNNF`) and `alanoursland/arithmetic_ddnnf`
  (arithmetic `d-DNNF` evaluation). Neither covers the full Darwiche–Marquis query/transformation
  map, vtree-respecting compressed/trimmed SDD canonicity, Van den Broeck–Darwiche compression /
  conditioning / `APPLY` exponential blowups, or Bova's `SDD_c <_s OBDD` separation formalized
  here.
-/

set_option autoImplicit false

namespace PNP.SententialDecisionDiagramCompilationAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.VBD15Bova16SDDExponentialSeparationsTheorem

/-! ## Section 1: Darwiche–Marquis (`2002`) Knowledge Compilation Map Atlas (Peano-Free) -/

/-- **Darwiche–Marquis (*JAIR* 2002) Knowledge Compilation Map Atlas (Peano-Free):**
packages NNF/DNNF/d-DNNF/sd-DNNF polynomial-time queries (`CD`, `CO`, `CE`, `FO`, `CT`, `VA`, `IM`),
quadratic smoothing (`smoothDDNNF_spec`), linear `OBDD → d-DNNF` compilation (`obddToDDNNF_spec`),
the succinctness chain `NNF ≤_s DNNF ≤_s d-DNNF ≡_s sd-DNNF ≤_s OBDD`, unconditional
`DNF ∥_s CNF` incomparability (`dnf_cnf_incomparable`), strict succinctness `DNNF <_s DNF`
(`dnnf_strictly_more_succinct_dnf`), conditional SAT link, and kernel-verified concrete witnesses. -/
theorem dm02_knowledge_compilation_map_atlas :
    (type_of% @conditionNNF_size) ∧
    (type_of% @conditionNNF_isDNNF) ∧
    (type_of% @conditionNNF_isDDNNF) ∧
    (type_of% @evalNNF_conditionNNF) ∧
    (type_of% @conditionList_isDNNF) ∧
    (type_of% @conditionList_isDDNNF) ∧
    (type_of% @evalNNF_conditionList) ∧
    (type_of% @dnnf_consistent_iff_sat) ∧
    (type_of% @dnnf_entailsClause_iff) ∧
    (type_of% @dnnf_forgetVar_spec) ∧
    (type_of% @ddnnf_modelCount_eq_card) ∧
    (type_of% @ddnnf_valid_iff) ∧
    (type_of% @ddnnf_implicant_iff) ∧
    (type_of% @smoothDDNNF_spec) ∧
    (type_of% @obddToDDNNF_spec) ∧
    (type_of% @nnf_le_dnnf) ∧
    (type_of% @dnnf_le_ddnnf) ∧
    (type_of% @ddnnf_le_sddnnf) ∧
    (type_of% @ddnnf_le_obdd) ∧
    (type_of% @ddnnf_equiv_sddnnf) ∧
    (type_of% @dnf_cnf_incomparable) ∧
    (type_of% @dnf_not_le_obdd) ∧
    (type_of% @dnf_not_le_ddnnf) ∧
    (type_of% @dnf_not_le_dnnf) ∧
    (type_of% @dnf_le_dnnf) ∧
    (type_of% @dnnf_strictly_more_succinct_dnf) ∧
    (type_of% @dnnf_supports_CO) ∧
    (type_of% @succinct_of_cnf_and_co_gives_poly_sat_witness) ∧
    (type_of% @witness_dm02_queries_n2) ∧
    (type_of% @witness_dm02_dualDisjConj_models_n2) :=
  ⟨@conditionNNF_size,
   @conditionNNF_isDNNF,
   @conditionNNF_isDDNNF,
   @evalNNF_conditionNNF,
   @conditionList_isDNNF,
   @conditionList_isDDNNF,
   @evalNNF_conditionList,
   @dnnf_consistent_iff_sat,
   @dnnf_entailsClause_iff,
   @dnnf_forgetVar_spec,
   @ddnnf_modelCount_eq_card,
   @ddnnf_valid_iff,
   @ddnnf_implicant_iff,
   @smoothDDNNF_spec,
   @obddToDDNNF_spec,
   nnf_le_dnnf,
   dnnf_le_ddnnf,
   ddnnf_le_sddnnf,
   ddnnf_le_obdd,
   ddnnf_equiv_sddnnf,
   dnf_cnf_incomparable,
   dnf_not_le_obdd,
   dnf_not_le_ddnnf,
   dnf_not_le_dnnf,
   dnf_le_dnnf,
   dnnf_strictly_more_succinct_dnf,
   dnnf_supports_CO,
   @succinct_of_cnf_and_co_gives_poly_sat_witness,
   witness_dm02_queries_n2,
   witness_dm02_dualDisjConj_models_n2⟩

/-! ## Section 2: Xue–Choi–Darwiche (`2012`) SDD Canonicity & `APPLY` Atlas (Peano-Free) -/

/-- **Xue–Choi–Darwiche (*AAAI* 2012) SDD Canonicity & `APPLY` Atlas (Peano-Free):**
packages full vtrees, right-linear vtrees, unique lowest vtree covers, exact compressed-partition
cofactor characterization, rooted semantic DAG isomorphism canonicity for both compressed trimmed
(`xcd12_compressed_trimmed_sdd_canonicity`) and compressed normalized
(`xcd12_compressed_normalized_sdd_canonicity`) SDDs, linear `OBDD → SDD_c` and `SDD → d-DNNF`
compilations (`d-DNNF ≤_s SDD ≤_s SDD_c ≤_s OBDD`), exact `CO`/`CT` queries, compression- and
trimming-preserving negation (`sddNot_preserves_compressed_trimmed`), linear uncompressed
conditioning (`sddConditionUncompressed_spec`), quadratic uncompressed `APPLY`
(`xcd12_uncompressed_apply_poly_size`), and concrete witnesses. -/
theorem xcd12_sdd_canonicity_and_apply_atlas :
    (type_of% @rightLinearVtree_spec) ∧
    (type_of% @Vtree.lowestCover_spec) ∧
    (type_of% @partition_size_ge_distinct_cofactors) ∧
    (type_of% @compressed_partition_size_eq_cofactors) ∧
    (type_of% @compressed_partition_unique) ∧
    (type_of% @xcd12_compressed_trimmed_sdd_canonicity) ∧
    (type_of% @xcd12_compressed_normalized_sdd_canonicity) ∧
    (type_of% @robddToCompressedTrimmedSDD_spec) ∧
    (type_of% @sddToDDNNF_spec) ∧
    (type_of% @ddnnf_le_sdd) ∧
    (type_of% @ddnnf_le_sddc) ∧
    (type_of% @sdd_le_sddc) ∧
    (type_of% @sddc_le_obdd) ∧
    (type_of% @sdd_le_obdd) ∧
    (type_of% @sdd_consistent_iff_sat) ∧
    (type_of% @sdd_modelCount_eq_card) ∧
    (type_of% @sddNot_spec) ∧
    (type_of% @sddNot_preserves_compressed_trimmed) ∧
    (type_of% @sddConditionUncompressed_spec) ∧
    (type_of% @xcd12_uncompressed_apply_poly_size) ∧
    (type_of% @witness_xcd12_sdd_core_n2) :=
  ⟨@rightLinearVtree_spec,
   @Vtree.lowestCover_spec,
   @partition_size_ge_distinct_cofactors,
   @compressed_partition_size_eq_cofactors,
   @compressed_partition_unique,
   @xcd12_compressed_trimmed_sdd_canonicity,
   @xcd12_compressed_normalized_sdd_canonicity,
   @robddToCompressedTrimmedSDD_spec,
   @sddToDDNNF_spec,
   ddnnf_le_sdd,
   ddnnf_le_sddc,
   sdd_le_sddc,
   sddc_le_obdd,
   sdd_le_obdd,
   @sdd_consistent_iff_sat,
   @sdd_modelCount_eq_card,
   @sddNot_spec,
   @sddNot_preserves_compressed_trimmed,
   @sddConditionUncompressed_spec,
   @xcd12_uncompressed_apply_poly_size,
   witness_xcd12_sdd_core_n2⟩

/-! ## Section 3: Van den Broeck–Darwiche (`2015`) & Bova (`2016`) Separations Atlas (Peano-Free) -/

/-- **Van den Broeck–Darwiche (*AAAI* 2015) & Bova (*AAAI* 2016) Separations Atlas (Peano-Free):**
packages:
1. VBD '15 Theorem 3 (`vbd15_thm3_uncompressed_vs_compressed_same_vtree`): `O(n²)` uncompressed SDD
   versus `≥ 2 ^ n` compressed SDD on the **same** vtree.
2. VBD '15 Supplemental Theorem 6 (`vbd15_supp_thm6_conditioning_blowup`): `O(n²)` compressed SDD
   blowing up to `≥ 2 ^ n` under single-literal compressed conditioning.
3. VBD '15 Supplemental Theorem 7 (`vbd15_supp_thm7_apply_conjunction_blowup`): `O(n²)` compressed
   SDD conjoined with a `1`-node literal blowing up to `≥ 2 ^ n` under compressed `APPLY`.
4. Bova '16 Cubic Upper Bound (`bova16_ghwb_sddc_cubic_ub`): `≤ 30 * n ^ 3` compressed, trimmed SDD
   for `generalizedHWB n`.
5. Bova '16 Order-Independent OBDD Lower Bound (`bova16_ghwb_obdd_exp_lb`):
   `Nat.choose (n / 5) (n / 10) ≤ G.size` and `2 ^ (n / 6) ≤ G.size` for every ordering `π`.
6. Bova '16 Strict Succinctness (`bova16_sddc_strictly_more_succinct_obdd`,
   `bova16_sdd_strictly_more_succinct_obdd`): `SDD_c <_s OBDD` and `SDD <_s OBDD`. -/
theorem vbd15_bova16_sdd_separations_atlas :
    (type_of% @vbd15_thm3_uncompressed_vs_compressed_same_vtree) ∧
    (type_of% @vbd15_supp_thm6_conditioning_blowup) ∧
    (type_of% @vbd15_supp_thm7_apply_conjunction_blowup) ∧
    (type_of% @bova16_ghwb_sddc_cubic_ub) ∧
    (type_of% @bova16_ghwb_obdd_exp_lb) ∧
    (type_of% @bova16_sddc_strictly_more_succinct_obdd) ∧
    (type_of% @bova16_sdd_strictly_more_succinct_obdd) ∧
    (type_of% @witness_vbd15_bova16_concrete) :=
  ⟨vbd15_thm3_uncompressed_vs_compressed_same_vtree,
   vbd15_supp_thm6_conditioning_blowup,
   vbd15_supp_thm7_apply_conjunction_blowup,
   bova16_ghwb_sddc_cubic_ub,
   bova16_ghwb_obdd_exp_lb,
   bova16_sddc_strictly_more_succinct_obdd,
   bova16_sdd_strictly_more_succinct_obdd,
   witness_vbd15_bova16_concrete⟩

/-! ## Section 4: Live OBDD, FBDD & Proof-Complexity Bridges (Peano-Free) -/

/-- **Live OBDD, FBDD & Proof-Complexity Bridge (Peano-Free):**
directly connects our compiled knowledge-compilation succinctness hierarchy
(`NNF ≤_s DNNF ≤_s d-DNNF ≡_s sd-DNNF ≤_s SDD ≤_s SDD_c <_s OBDD`, `DNNF <_s DNF`, `DNF ∥_s CNF`)
to the repository's live branching-program and propositional proof-complexity foundations:
1. **`PNP.Bryant86*` & `PNP.ROBDDCanonicityBryant86Atlas`:** ROBDD canonicity, exact cofactor
   level-width, `O(|G₁|·|G₂|)` `APPLY`, exact `#SAT`, `2 ^ n` ordering separation, and
   order-independent `HWB_n` lower bounds powering our `projectYTrue` reduction in
   `bova16_ghwb_obdd_exp_lb`, together with all five Peano-free cross-module bridges (Myhill–Nerode
   DFA state complexity, CKS `APTIME = PSPACE`, `TQBF^A` non-uniformity, indirect-diagonalization
   ceiling, and general circuit lower bounds).
2. **`PNP.OBDDProofSystemCore`:** Choice-free soundness of `OBDD(∧)`, `OBDD(∧, ∃)`, and
   `OBDD(∧, ∃, reorder)`, `p`-simulation of `DAGRes`, and polynomial Tseitin refutations
   exponentially separating `OBDD(∧)`/`OBDD(∧, ∃)` from `DAGRes`.
3. **`PNP.BIPSFBDDAndCachingLowerBounds`:** Exact size-preserving `FBDD`/`FullCache` embeddings
   into `RegularRes`/`PoolRes`/`DAGRes`, Ben-Sasson–Wigderson width-size bottlenecks, and six
   `2^{Ω(n)}` lower-bound benchmark families. -/
theorem live_obdd_fbdd_proof_complexity_bridge :
    (AtLeastAsSuccinct nnfLang dnnfLang ∧
      AtLeastAsSuccinct dnnfLang ddnnfLang ∧
      (type_of% @ddnnf_equiv_sddnnf) ∧
      AtLeastAsSuccinct ddnnfLang sddLang ∧
      AtLeastAsSuccinct sddLang sddcLang ∧
      StrictlyMoreSuccinct sddcLang obddLang ∧
      StrictlyMoreSuccinct dnnfLang dnfLang ∧
      (type_of% @dnf_cnf_incomparable)) ∧
    (type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity) ∧
    (type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_level_width_eq_subfunctions) ∧
    (type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_apply_poly_size) ∧
    (type_of% @PNP.Bryant86CanonicityAndApplyCore.bryant86_satCount_eq_card) ∧
    (type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_ordering_separation) ∧
    (type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_choose_lb) ∧
    (type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb) ∧
    (type_of% @PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb) ∧
    (type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge1_finiteAutomata_myhill_nerode_robdd) ∧
    (type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge2_cks_alternation_and_bddExists) ∧
    (type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge3_robdd_canonicity_sharpSAT_vs_qbf_nonuniformity) ∧
    (type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge4_read_once_exp_lb_vs_indirect_diag_ceiling) ∧
    (type_of% @PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis) ∧
    (type_of% @PNP.OBDDProofSystemCore.obddConj_sound) ∧
    (type_of% @PNP.OBDDProofSystemCore.obddProj_sound) ∧
    (type_of% @PNP.OBDDProofSystemCore.obddReorder_sound) ∧
    (type_of% @PNP.OBDDProofSystemCore.obddProj_p_simulates_dagRes) ∧
    (type_of% @PNP.OBDDProofSystemCore.tseitin_obddConj_poly_refutation) ∧
    (type_of% @PNP.OBDDProofSystemCore.obddProj_exponentially_separates_from_dagRes) ∧
    (type_of% @PNP.BIPSFBDDAndCachingLowerBounds.fbdd_bsw_width_size_tradeoff) ∧
    (type_of% @PNP.BIPSFBDDAndCachingLowerBounds.bips_fbdd_and_caching_lower_bounds_summary) :=
  ⟨⟨nnf_le_dnnf, dnnf_le_ddnnf, ddnnf_equiv_sddnnf, ddnnf_le_sdd, sdd_le_sddc,
    bova16_sddc_strictly_more_succinct_obdd, dnnf_strictly_more_succinct_dnf, dnf_cnf_incomparable⟩,
   @PNP.Bryant86CanonicityAndApplyCore.bryant86_robdd_canonicity,
   @PNP.Bryant86CanonicityAndApplyCore.bryant86_level_width_eq_subfunctions,
   @PNP.Bryant86CanonicityAndApplyCore.bryant86_apply_poly_size,
   @PNP.Bryant86CanonicityAndApplyCore.bryant86_satCount_eq_card,
   PNP.Bryant86OrderingSeparationTheorem.bryant86_ordering_separation,
   PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_choose_lb,
   PNP.Bryant86OrderingSeparationTheorem.bryant91_hwb_exp_lb,
   PNP.Bryant86OrderingSeparationTheorem.bryant86_order_independent_exp_lb,
   PNP.ROBDDCanonicityBryant86Atlas.bridge1_finiteAutomata_myhill_nerode_robdd,
   PNP.ROBDDCanonicityBryant86Atlas.bridge2_cks_alternation_and_bddExists,
   PNP.ROBDDCanonicityBryant86Atlas.bridge3_robdd_canonicity_sharpSAT_vs_qbf_nonuniformity,
   PNP.ROBDDCanonicityBryant86Atlas.bridge4_read_once_exp_lb_vs_indirect_diag_ceiling,
   PNP.ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis,
   @PNP.OBDDProofSystemCore.obddConj_sound,
   @PNP.OBDDProofSystemCore.obddProj_sound,
   @PNP.OBDDProofSystemCore.obddReorder_sound,
   PNP.OBDDProofSystemCore.obddProj_p_simulates_dagRes,
   PNP.OBDDProofSystemCore.tseitin_obddConj_poly_refutation,
   PNP.OBDDProofSystemCore.obddProj_exponentially_separates_from_dagRes,
   @PNP.BIPSFBDDAndCachingLowerBounds.fbdd_bsw_width_size_tradeoff,
   PNP.BIPSFBDDAndCachingLowerBounds.bips_fbdd_and_caching_lower_bounds_summary⟩

/-! ## Section 5: Four Classical Complexity Barriers Fence (Peano-Free) -/

/-- **Peano-Free Classical Complexity Barrier Fence (`four_classical_barriers_peano_free_fence`):**
fences our structured-decomposability and decision-diagram lower bounds (`SDD_c <_s OBDD`,
`SDD_c` compression/conditioning/`APPLY` `2^n` blowups, `DNNF <_s DNF`, `DNF ∥_s CNF`) against all
live classical `P` vs. `NP` barriers **without** assuming `[FFL.Entailment.Consistent Peano]`:
1. **Relativization & Algebrization:** `algebrization_prevents_p_eq_np_and_p_neq_np`,
   `three_barriers_p_vs_np_synthesis`.
2. **Natural Proofs:** `razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`.
3. **Bounded Arithmetic Unprovability:** `v0_cannot_prove_witnessed_lb_unconditional`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
   `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`,
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
4. **Constructive Separations & Seven-Way `¬InP satWord` Equivalence:**
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`,
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem four_classical_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
   @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-! ## Section 6: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free SDD & Knowledge Compilation Master Atlas
(`sdd_vtree_compilation_peano_free_atlas`):**
combines the Darwiche–Marquis (`2002`) knowledge compilation map, the Xue–Choi–Darwiche (`2012`)
vtree-respecting SDD canonicity and `APPLY` atlas, the Van den Broeck–Darwiche (`2015`) & Bova
(`2016`) exponential separations atlas, the live OBDD/FBDD/proof-complexity bridge, and the
Peano-free four-barrier fence. -/
theorem sdd_vtree_compilation_peano_free_atlas :
    (type_of% @dm02_knowledge_compilation_map_atlas) ∧
    (type_of% @xcd12_sdd_canonicity_and_apply_atlas) ∧
    (type_of% @vbd15_bova16_sdd_separations_atlas) ∧
    (type_of% @live_obdd_fbdd_proof_complexity_bridge) ∧
    (type_of% @four_classical_barriers_peano_free_fence) :=
  ⟨dm02_knowledge_compilation_map_atlas,
   xcd12_sdd_canonicity_and_apply_atlas,
   vbd15_bova16_sdd_separations_atlas,
   live_obdd_fbdd_proof_complexity_bridge,
   four_classical_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`sdd_vtree_compilation_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` completely neutral and open. -/
theorem sdd_vtree_compilation_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @sdd_vtree_compilation_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨sdd_vtree_compilation_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SententialDecisionDiagramCompilationAtlas
