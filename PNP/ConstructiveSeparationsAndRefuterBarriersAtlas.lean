/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CountingAndParityConstructiveSepTheorem
import PNP.UniformSATRefuter
import PNP.ClockedGSTRefuter
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Constructive Separations, Constant-Size List Refuters & Classical Barriers

This zero-direct-Mathlib synthesis module packages the three core modules formalizing Lijie Chen,
Ce Jin, Rahul Santhanam, and R. Ryan Williams, *"Constructive Separations and Their Consequences"*,
*TheoretiCS* **3**:3 (2024), `doi:10.46298/theoretics.24.3`:

1. `PNP.ConstantSizeListRefuterCore`: the operational `OracleProg` model, `P` / `ZPP` / `BPP` refuters
   (`HasRefuter`, `ConstructiveSeparation`), constant-size list refuters with Lemma 5.2
   (`cjsw24_lemma52_p`, `cjsw24_lemma52_zpp_pseudodet`, `cjsw24_lemma52_bpp_pseudodet`), and the
   two-query search-to-decision procedure (Algorithm 2: `alg2Run_refutes_direct`, `alg2_polyTimeFn`,
   `alg2_pseudodet_zpp`, `alg2_pseudodet_bpp`).
2. `PNP.QuantifierClosedAndPHConstructiveSepCore`: Theorem 5.3 for quantifier-closed classes
   (`cjsw24_thm53_quantifier_closed_constructive_sep`) and Corollary 5.4 for `PSPACE`, `EXP`, `NEXP`,
   and `EXP^{NP}` (`cjsw24_cor54_constructive_sep`).
3. `PNP.CountingAndParityConstructiveSepTheorem`: Theorem 5.5 for downward self-reducible languages,
   Corollary 5.6 for `Σ_k^P`, Theorem 5.7 for `PP`, the Valiant–Vazirani isolation lemma, the
   exact-refuter form of Theorem 5.8 for `⊕P`, and the unified Theorem 1.2
   (`cjsw24_thm12_separations_are_constructive`).

It then bridges them to the live `D = NP`, `C = P` refuter characterizations of
`PNP.UniformSATRefuter` and `PNP.ClockedGSTRefuter`, to `PNP.UniformRefutersUnconditionalIS12Atlas`,
and to the four live Peano-free classical barriers, ending in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence:** every statement is an implication of the form "if `D ⊈ C`, then every paddable
  `D`-complete language has a refuter against each `C`-algorithm", in this development's own
  operational `OracleProg` model of `P`, `ZPP`, `BPP`, `Σ_k^P`, `PP`, `⊕P`, `PSPACE`, `EXP`, `NEXP`, and
  `EXP^{NP}`. No separation `D ⊈ C` is proved; `P` versus `NP` stays completely open and neutral.
- **Cases of Theorem 1.2 covered only conditionally:** (i) `D = NP` with `C = BPP` carries the extra
  hypothesis `BPP ⊆ NP`; (ii) for `D = ⊕P`, the unconditional `BPP`-constructive separation of the
  paper (a randomized Valiant–Vazirani search, given there as a proof sketch) is **not** formalized:
  only the isolation lemma and the exact-refuter form under `NP ⊆ ⊕P` or `Σ₂^P ⊆ ⊕P` are proved.
- **External target:** `facebookresearch/atlas-lean @ f9d99453`
  `WantedExt/TheoryOfComputation/ConstructiveSeparationWanted.lean` (`separations_are_constructive`)
  states Theorem 1.2 over a different machine model. This atlas proves the corresponding statements in
  the `OracleProg` model, up to the two conditional cases above; it does not transport them to that
  model.
- **Lean prior art credit:** the `D = NP`, `C = P` case is already live in `PNP.UniformSATRefuter` and
  `PNP.ClockedGSTRefuter`; earlier Lean 4 refuter formalizations are credited in
  `PNP.UniformRefutersUnconditionalIS12Atlas`.
-/

set_option autoImplicit false

namespace PNP.ConstructiveSeparationsAndRefuterBarriersAtlas

open PNP.ConstantSizeListRefuterCore
open PNP.QuantifierClosedAndPHConstructiveSepCore
open PNP.CountingAndParityConstructiveSepTheorem

/-! ## Section 1: Constant-Size List Refuters, Lemma 5.2, and Algorithm 2 (Peano-Free) -/

/-- **Constant-Size List Refuters & Algorithm 2 Atlas (Peano-Free):**
packages refuter soundness (`hasRefuter_not_eq`, `constructiveSeparation_not_mem`), the `P → ZPP → BPP`
refuter lifts, CJSW '24 Lemma 5.2 in its deterministic, zero-error, and pseudo-deterministic
bounded-error forms, the weak single-string refuter extracted from any constant-size `BPP` list
refuter, the sharpness witness for the pseudo-determinism hypothesis, and the two-query
search-to-decision procedure (Algorithm 2) with its `P`, `ZPP`, and `BPP` compilations. -/
theorem cjsw24_list_refuter_and_algorithm2_atlas :
    (type_of% @hasRefuter_not_eq) ∧
    (type_of% @constructiveSeparation_not_mem) ∧
    (type_of% @hasRefuter_P_to_ZPP) ∧
    (type_of% @hasRefuter_ZPP_to_BPP) ∧
    (type_of% @cjsw24_lemma52_p) ∧
    (type_of% @cjsw24_lemma52_zpp_pseudodet) ∧
    (type_of% @cjsw24_lemma52_bpp_pseudodet) ∧
    (type_of% @constSize_bpp_list_refuter_weak_single) ∧
    (type_of% @lemma52_pseudodet_necessity_sharpness) ∧
    (type_of% @alg2Run_refutes_direct) ∧
    (type_of% @alg2_polyTimeFn) ∧
    (type_of% @alg2_pseudodet_zpp) ∧
    (type_of% @alg2_pseudodet_bpp) ∧
    (type_of% @alg2_toy_witness_decide) :=
  ⟨@hasRefuter_not_eq,
   @constructiveSeparation_not_mem,
   @hasRefuter_P_to_ZPP,
   @hasRefuter_ZPP_to_BPP,
   @cjsw24_lemma52_p,
   @cjsw24_lemma52_zpp_pseudodet,
   @cjsw24_lemma52_bpp_pseudodet,
   @constSize_bpp_list_refuter_weak_single,
   @lemma52_pseudodet_necessity_sharpness,
   @alg2Run_refutes_direct,
   @alg2_polyTimeFn,
   @alg2_pseudodet_zpp,
   @alg2_pseudodet_bpp,
   @alg2_toy_witness_decide⟩

/-! ## Section 2: Quantifier-Closed Classes, `PH`, and Downward Self-Reducibility (Peano-Free) -/

/-- **Quantifier-Closed, `PSPACE` / `EXP` / `NEXP` / `EXP^{NP}`, and `PH` Atlas (Peano-Free):**
packages CJSW '24 Theorem 5.3, the four quantifier-closure instances and Corollary 5.4, the
Sipser–Gács–Lautemann inclusion `BPP ⊆ Σ₂^P`, the fixed-length padded reduction, Theorem 5.5 for
downward self-reducible languages, the prefix-closure construction of a downward self-reducible hard
language at every level of `PH`, and Corollary 5.6 (whose `NP`-versus-`BPP` case assumes `BPP ⊆ NP`). -/
theorem cjsw24_quantifier_closed_and_ph_atlas :
    (type_of% @cjsw24_thm53_quantifier_closed_constructive_sep) ∧
    (type_of% @inPSPACE_quantifierClosed) ∧
    (type_of% @inEXP_quantifierClosed) ∧
    (type_of% @inNEXP_quantifierClosed) ∧
    (type_of% @inEXPWithNP_quantifierClosed) ∧
    (type_of% @cjsw24_cor54_constructive_sep) ∧
    (type_of% @inBPP_subset_inSigmaK2) ∧
    (type_of% @paddable_fixed_length_reduction_le) ∧
    (type_of% @cjsw24_thm55_dsr_constructive_sep) ∧
    (type_of% @exists_dsr_of_inPHLevel) ∧
    (type_of% @cjsw24_cor56_ph_constructive_sep) :=
  ⟨@cjsw24_thm53_quantifier_closed_constructive_sep,
   @inPSPACE_quantifierClosed,
   @inEXP_quantifierClosed,
   @inNEXP_quantifierClosed,
   @inEXPWithNP_quantifierClosed,
   @cjsw24_cor54_constructive_sep,
   @inBPP_subset_inSigmaK2,
   @paddable_fixed_length_reduction_le,
   @cjsw24_thm55_dsr_constructive_sep,
   @exists_dsr_of_inPHLevel,
   @cjsw24_cor56_ph_constructive_sep⟩

/-! ## Section 3: `PP`, `⊕P`, Valiant–Vazirani Isolation, and Unified Theorem 1.2 (Peano-Free) -/

/-- **Counting, Parity, and Unified Theorem 1.2 Atlas (Peano-Free):**
packages the exact counting and parity self-reduction identities for CNF formulas, `NP ⊆ PP`,
Vereshchagin's `MA ⊆ PP`, closure of `⊕P` under reductions, complement, and polynomial-arity OR, the
three-query counting contradiction, the threshold-counting language behind CJSW '24 Theorem 5.7 and
Theorem 5.7 itself (`PP`, unconditional for `P`, `ZPP`, and `BPP` refuters), the Valiant–Vazirani
isolation lemma, the prefix-parity language and the exact-refuter form of Theorem 5.8 (`⊕P`, under
`NP ⊆ ⊕P` or `Σ₂^P ⊆ ⊕P`; the unconditional randomized `⊕P` refuter is not formalized), and the unified
Theorem 1.2. -/
theorem cjsw24_counting_and_parity_atlas :
    (type_of% @countSatCNF_succ) ∧
    (type_of% @paritySatCNF_succ) ∧
    (type_of% @inNP_subset_inPP) ∧
    (type_of% @inMA_subset_inPP) ∧
    (type_of% @inParityP_red_closed) ∧
    (type_of% @inParityP_comp) ∧
    (type_of% @inParityP_poly_or) ∧
    (type_of% @pp_three_query_contradiction) ∧
    (type_of% @pp_three_query_contradiction_toy_decide) ∧
    (type_of% @countThresh_inPP) ∧
    (type_of% @countThresh_isDSR) ∧
    (type_of% @inPP_red_countThresh) ∧
    (type_of% @cjsw24_thm57_pp_constructive_sep) ∧
    (type_of% @valiant_vazirani_isolation) ∧
    (type_of% @parityPrefLang_inParityP) ∧
    (type_of% @parityPrefLang_isDSR) ∧
    (type_of% @inParityP_red_parityPrefLang) ∧
    (type_of% @cjsw24_thm58_parityP_constructive_sep) ∧
    (type_of% @cjsw24_thm12_separations_are_constructive) :=
  ⟨@countSatCNF_succ,
   @paritySatCNF_succ,
   @inNP_subset_inPP,
   @inMA_subset_inPP,
   @inParityP_red_closed,
   @inParityP_comp,
   @inParityP_poly_or,
   @pp_three_query_contradiction,
   @pp_three_query_contradiction_toy_decide,
   @countThresh_inPP,
   @countThresh_isDSR,
   @inPP_red_countThresh,
   @cjsw24_thm57_pp_constructive_sep,
   @valiant_vazirani_isolation,
   @parityPrefLang_inParityP,
   @parityPrefLang_isDSR,
   @inParityP_red_parityPrefLang,
   @cjsw24_thm58_parityP_constructive_sep,
   @cjsw24_thm12_separations_are_constructive⟩

/-! ## Section 4: Live Refuter Anchors & Four Classical Complexity Barriers Bridge (Peano-Free) -/

/-- **Live Refuter Anchors Bridge (`live_gst_refuter_and_is12_anchors_bridge`):**
places the constructive-separation atlas next to the live `D = NP`, `C = P` refuter
characterizations of `¬ InP satWord` (`PNP.UniformSATRefuter`, `PNP.ClockedGSTRefuter`) and the
Peano-free uniform-refuter and intuitionistic bounded-arithmetic atlas
`PNP.UniformRefutersUnconditionalIS12Atlas`. -/
theorem live_gst_refuter_and_is12_anchors_bridge :
    (type_of% @PNP.UniformSATRefuter.gst_self_reduction_refuter) ∧
    (type_of% @PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter) ∧
    (type_of% @PNP.ClockedGSTRefuter.not_inP_satWord_iff_clocked_single_gst_refuter) ∧
    (type_of% @PNP.ClockedGSTRefuter.not_inP_satWord_iff_clocked_list_gst_refuter) ∧
    (type_of% @PNP.ClockedGSTRefuter.upgraded_not_inP_satWord_equivalence) ∧
    (type_of%
      @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) :=
  ⟨@PNP.UniformSATRefuter.gst_self_reduction_refuter,
   @PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter,
   @PNP.ClockedGSTRefuter.not_inP_satWord_iff_clocked_single_gst_refuter,
   @PNP.ClockedGSTRefuter.not_inP_satWord_iff_clocked_list_gst_refuter,
   @PNP.ClockedGSTRefuter.upgraded_not_inP_satWord_equivalence,
   @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas⟩

/-- **Peano-Free Classical Complexity Barrier Fence
(`constructive_separations_four_barriers_peano_free_fence`):**
fences the constructive-separation atlas against all four live classical `P` vs. `NP` barriers without
assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`;
paired with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem constructive_separations_four_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 5: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Constructive Separations Master Atlas
(`constructive_separations_and_refuter_barriers_peano_free_atlas`):**
combines the list-refuter and Algorithm 2 atlas, the quantifier-closed and `PH` atlas, the counting,
parity, and unified Theorem 1.2 atlas, the live refuter anchors bridge, and the Peano-free four-barrier
fence. -/
theorem constructive_separations_and_refuter_barriers_peano_free_atlas :
    (type_of% @cjsw24_list_refuter_and_algorithm2_atlas) ∧
    (type_of% @cjsw24_quantifier_closed_and_ph_atlas) ∧
    (type_of% @cjsw24_counting_and_parity_atlas) ∧
    (type_of% @live_gst_refuter_and_is12_anchors_bridge) ∧
    (type_of% @constructive_separations_four_barriers_peano_free_fence) :=
  ⟨cjsw24_list_refuter_and_algorithm2_atlas,
   cjsw24_quantifier_closed_and_ph_atlas,
   cjsw24_counting_and_parity_atlas,
   live_gst_refuter_and_is12_anchors_bridge,
   constructive_separations_four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`constructive_separations_and_refuter_barriers_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, and
`PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone` while
keeping unrelativized `P` versus `NP` completely neutral. -/
theorem constructive_separations_and_refuter_barriers_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @constructive_separations_and_refuter_barriers_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of%
      @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone) :=
  ⟨constructive_separations_and_refuter_barriers_peano_free_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_grand_capstone⟩

end PNP.ConstructiveSeparationsAndRefuterBarriersAtlas
