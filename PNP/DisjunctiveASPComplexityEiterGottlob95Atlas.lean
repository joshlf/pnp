/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GL91DisjunctiveStableModelCore
import PNP.BED94HeadCycleFreeShiftCore
import PNP.EG95DisjunctiveStableSigma2Theorem
import PNP.VGRS91WellFoundedAndStableTheorem
import PNP.Wrathall76QBFkCompletenessCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Disjunctive ASP Complexity (`NP` / `coNP` / `Σ₂ᴾ` / `Π₂ᴾ`), HCF Shifting & Barriers

This zero-direct-Mathlib synthesis module integrates our three new disjunctive answer-set
programming (ASP) complexity modules:

1. `PNP.GL91DisjunctiveStableModelCore` (Gelfond–Lifschitz 1991 disjunctive reduct and stable
   models, exact normal-program coincidence `isDisjStableModel_ofNormal_iff`, odd/even negative
   cycle parity witnesses, Fages–Marek–Truszczyński level-mapping equivalence, polynomial-time
   codec/model checker, and Marek–Truszczyński 1991 `NP`-completeness of normal stable-model
   existence `mt91_normal_stable_exist_np_complete`),
2. `PNP.BED94HeadCycleFreeShiftCore` (Ben-Eliyahu–Dechter 1994 positive dependency SCC rank,
   head-cycle-free `IsHeadCycleFree` level-map characterization, shifting translation `shiftProg`,
   exact stable-model equivalence `bed94_hcf_shift_equiv` for HCF programs, non-HCF separation
   `nonHCFWitness_separates_shift`, all five canonical BED '94 corner cases `bed94_five_corner_cases`,
   and `NP`-completeness of HCF disjunctive stable-model existence `bed94_hcf_stable_exist_np_complete`),
3. `PNP.EG95DisjunctiveStableSigma2Theorem` (positive-program stable-model existence and `w ← ¬w`
   necessity boundary `eg95_dropping_constraint_always_has_stableModel` / `eg95_probe_witnesses`,
   Cadoli 1992 `coNP`-completeness of minimal-model checking `cadoli92_pos_min_model_check_conp_complete`,
   Eiter–Gottlob 1995 `coNP`-completeness of disjunctive stable-model checking
   `eg95_disj_stable_check_conp_complete`, `Σ₂ᴾ`-completeness of disjunctive stable-model existence
   `eg95_disj_stable_exist_sigma2_complete`, `Σ₂ᴾ`-completeness of brave reasoning
   `eg95_brave_reasoning_sigma2_complete`, and Eiter–Gottlob 1993/1995 `Π₂ᴾ`-completeness of
   cautious negation / circumscriptive reasoning `eg93_eg95_cautious_neg_reasoning_pi2_complete`),

with live `PNP.VGRS91WellFoundedAndStableTheorem`, live `PNP.Wrathall76QBFkCompletenessCore`,
and all four Peano-free classical complexity barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence:** All complexity theorems quantify over finite ground propositional normal and
  disjunctive logic programs via fixed-width binary encodings and polynomial-time many-one
  reductions (`PolyTimeReducible`). No separation of `P` from `NP`, `NP` from `coNP`, or collapse
  of the polynomial hierarchy (`Σ₁ᴾ` vs. `Σ₂ᴾ`) is asserted or implied; unrelativized `P` versus
  `NP` remains completely open and neutral.
- **Primary literature (verified DOIs):**
  - M. Gelfond & V. Lifschitz, *New Generation Computing* **9**(3–4):365–385 (1991),
    `doi:10.1007/bf03037169`.
  - W. Marek & M. Truszczyński, *Journal of the ACM* **38**(3):587–618 (1991),
    `doi:10.1145/116825.116836`.
  - M. Cadoli, *Information Processing Letters* **44**(3):113–118 (1992),
    `doi:10.1016/0020-0190(92)90049-2`.
  - T. Eiter & G. Gottlob, *Theoretical Computer Science* **114**(2):231–245 (1993),
    `doi:10.1016/0304-3975(93)90073-3`.
  - R. Ben-Eliyahu & R. Dechter, *Annals of Mathematics and Artificial Intelligence*
    **12**(1–2):53–87 (1994), `doi:10.1007/bf01530761`.
  - T. Eiter & G. Gottlob, *Annals of Mathematics and Artificial Intelligence* **15**(3–4):289–323
    (1995), `doi:10.1007/bf01536399`.
  - E. Dantsin, T. Eiter, G. Gottlob, & A. Voronkov, *ACM Computing Surveys* **33**(3):374–425
    (2001), `doi:10.1145/502807.502810`.
- **Lean prior art:** Credits `google-deepmind/formal-papers @ e40841e3`
  `Logic/AnswerSet/{Defs,Basic}.lean` for prior Lean 4 definitions of disjunctive stable models
  (definitions only; no complexity, HCF shifting, or saturation proofs).
-/

set_option autoImplicit false

namespace PNP.DisjunctiveASPComplexityEiterGottlob95Atlas

open PNP.GL91DisjunctiveStableModelCore
open PNP.BED94HeadCycleFreeShiftCore
open PNP.EG95DisjunctiveStableSigma2Theorem

/-! ## Section 1: GL '91 Semantics, MT '91 `NP`-Completeness & BED '94 HCF Shifting (Peano-Free) -/

/-- **GL '91, MT '91, and BED '94 First-Level ASP Atlas (Peano-Free):**
packages Gelfond–Lifschitz disjunctive stable-model foundations (`isDisjStableModel_ofNormal_iff`,
minimality/antichain/supportedness, odd/even negative cycle parity, level-mapping equivalence),
Marek–Truszczyński `'91` `NP`-completeness of normal stable-model existence, and
Ben-Eliyahu–Dechter `'94` HCF level-map characterization, shifting equivalence, non-HCF separation,
all five BED `'94` corner cases, and `NP`-completeness of HCF disjunctive stable-model existence. -/
theorem gl91_mt91_bed94_first_level_asp_atlas :
    (type_of% @isDisjStableModel_ofNormal_iff) ∧
    (type_of% @isDisjStableModel_minimal_classical) ∧
    (type_of% @isDisjStableModel_antichain) ∧
    (type_of% @isDisjStableModel_supported) ∧
    (type_of% @oddNegCycle_no_stableModel) ∧
    (type_of% @evenNegCycle_two_stableModels) ∧
    (type_of% @isStableModel_iff_model_and_levelMap) ∧
    (type_of% @mt91_normal_stable_exist_np_complete) ∧
    (type_of% @isHeadCycleFree_iff_levelMap) ∧
    (type_of% @bed94_hcf_shift_equiv) ∧
    (type_of% @nonHCFWitness_separates_shift) ∧
    (type_of% @bed94_five_corner_cases) ∧
    (type_of% @bed94_hcf_stable_exist_np_complete) :=
  ⟨@isDisjStableModel_ofNormal_iff,
   @isDisjStableModel_minimal_classical,
   @isDisjStableModel_antichain,
   @isDisjStableModel_supported,
   @oddNegCycle_no_stableModel,
   @evenNegCycle_two_stableModels,
   @isStableModel_iff_model_and_levelMap,
   mt91_normal_stable_exist_np_complete,
   @isHeadCycleFree_iff_levelMap,
   @bed94_hcf_shift_equiv,
   nonHCFWitness_separates_shift,
   bed94_five_corner_cases,
   bed94_hcf_stable_exist_np_complete⟩

/-! ## Section 2: Cadoli '92 `coNP` & Eiter–Gottlob '93/'95 `Σ₂ᴾ` / `Π₂ᴾ` Atlas (Peano-Free) -/

/-- **Cadoli '92 and Eiter–Gottlob '93/'95 Second-Level Disjunctive ASP Atlas (Peano-Free):**
packages positive-program minimal-model existence, the `w ← ¬w` necessity boundary and concrete
true/false 3-DNF `QBF_2` probes, `coNP`-completeness of positive minimal-model checking (Cadoli
1992) and disjunctive stable-model checking (Eiter–Gottlob 1995), `Σ₂ᴾ`-completeness of
disjunctive stable-model existence and brave reasoning (Eiter–Gottlob 1995), and
`Π₂ᴾ`-completeness of cautious negation / circumscriptive reasoning (Eiter–Gottlob 1993/1995). -/
theorem cadoli92_eg93_eg95_second_level_asp_atlas :
    (type_of% @exists_disjStableModel_of_isPositive) ∧
    (type_of% @eg95_dropping_constraint_always_has_stableModel) ∧
    (type_of% @eg95_probe_witnesses) ∧
    (type_of% @cadoli92_pos_min_model_check_conp_complete) ∧
    (type_of% @eg95_disj_stable_check_conp_complete) ∧
    (type_of% @evalQBFk2_iff_exists_posDisjStableModel_with_w) ∧
    (type_of% @evalQBFk2_iff_exists_disjStableModel) ∧
    (type_of% @eg95_disj_stable_exist_sigma2_complete) ∧
    (type_of% @eg95_brave_reasoning_sigma2_complete) ∧
    (type_of% @eg93_eg95_cautious_neg_reasoning_pi2_complete) :=
  ⟨@exists_disjStableModel_of_isPositive,
   @eg95_dropping_constraint_always_has_stableModel,
   eg95_probe_witnesses,
   cadoli92_pos_min_model_check_conp_complete,
   eg95_disj_stable_check_conp_complete,
   @evalQBFk2_iff_exists_posDisjStableModel_with_w,
   @evalQBFk2_iff_exists_disjStableModel,
   eg95_disj_stable_exist_sigma2_complete,
   eg95_brave_reasoning_sigma2_complete,
   eg93_eg95_cautious_neg_reasoning_pi2_complete⟩

/-! ## Section 3: Live `VGRS91`, `Wrathall76` & Four Classical Barriers Bridge (Peano-Free) -/

/-- **Live `VGRS91` Well-Founded Semantics & `Wrathall76` `QBF_k` Hierarchy Bridge (Peano-Free):**
connects the disjunctive ASP complexity hierarchy directly to live `VGRS91WellFoundedAndStableTheorem`
(well-founded cautious/brave bracketing, stratified uniqueness, odd/even loop and win-move sharpness)
and live `Wrathall76QBFkCompletenessCore` (`QBF_k` / `co-QBF_k` completeness for all `k ≥ 1` and
level-1 `3SAT` / `3-DNF-TAUT` completeness). -/
theorem live_vgrs91_wrathall76_bridge :
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.isStableModel_minimal_model) ∧
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.isStableModel_antichain) ∧
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.WFS_cautious_brave_bracket) ∧
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.stratified_unique_stableModel) ∧
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.vgrs91_stable_and_stratified_theorem) ∧
    (type_of% @PNP.VGRS91WellFoundedAndStableTheorem.vgrs91_loops_and_winmove_sharpness) ∧
    (type_of% @PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k) ∧
    (type_of% @PNP.Wrathall76QBFkCompletenessCore.wrathall76_level1_3sat_and_3dnf_taut_complete) :=
  ⟨@PNP.VGRS91WellFoundedAndStableTheorem.isStableModel_minimal_model,
   @PNP.VGRS91WellFoundedAndStableTheorem.isStableModel_antichain,
   @PNP.VGRS91WellFoundedAndStableTheorem.WFS_cautious_brave_bracket,
   @PNP.VGRS91WellFoundedAndStableTheorem.stratified_unique_stableModel,
   @PNP.VGRS91WellFoundedAndStableTheorem.vgrs91_stable_and_stratified_theorem,
   PNP.VGRS91WellFoundedAndStableTheorem.vgrs91_loops_and_winmove_sharpness,
   PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k,
   PNP.Wrathall76QBFkCompletenessCore.wrathall76_level1_3sat_and_3dnf_taut_complete⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_classical_barriers_peano_free_fence`):**
fences the full `NP` / `coNP` / `Σ₂ᴾ` / `Π₂ᴾ` disjunctive ASP completeness hierarchy against all
live classical `P` vs. `NP` barriers **without** assuming `[FFL.Entailment.Consistent Peano]`:
1. **Relativization & Algebrization:** `algebrization_prevents_p_eq_np_and_p_neq_np`,
   `three_barriers_p_vs_np_synthesis`.
2. **Natural Proofs:** `razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`.
3. **Bounded Arithmetic Unprovability:** `v0_cannot_prove_witnessed_lb_unconditional`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
   `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`,
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
4. **Choice-Free Constructive Separation Synthesis:**
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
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
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
   @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Disjunctive ASP Complexity Master Atlas
(`disjunctive_asp_complexity_peano_free_atlas`):**
combines the GL '91 / MT '91 / BED '94 first-level ASP atlas (`NP`-complete normal and HCF
stable-model existence + shifting equivalence + five corner cases), the Cadoli '92 / Eiter–Gottlob
'93/'95 second-level ASP atlas (`coNP`-complete minimal-model and disjunctive stable-model checking,
`Σ₂ᴾ`-complete disjunctive stable-model existence and brave reasoning, `Π₂ᴾ`-complete cautious
negation reasoning, and the `w ← ¬w` boundary), the live `VGRS91` / `Wrathall76` bridge, and the
Peano-free four-barrier fence. -/
theorem disjunctive_asp_complexity_peano_free_atlas :
    (type_of% @gl91_mt91_bed94_first_level_asp_atlas) ∧
    (type_of% @cadoli92_eg93_eg95_second_level_asp_atlas) ∧
    (type_of% @live_vgrs91_wrathall76_bridge) ∧
    (type_of% @four_classical_barriers_peano_free_fence) :=
  ⟨gl91_mt91_bed94_first_level_asp_atlas,
   cadoli92_eg93_eg95_second_level_asp_atlas,
   live_vgrs91_wrathall76_bridge,
   four_classical_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`disjunctive_asp_complexity_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and `PH` separation completely neutral and open. -/
theorem disjunctive_asp_complexity_eiter_gottlob95_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @disjunctive_asp_complexity_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨disjunctive_asp_complexity_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.DisjunctiveASPComplexityEiterGottlob95Atlas
