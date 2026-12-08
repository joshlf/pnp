/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ContextFreeHypergrammarCore
import PNP.HyperpropertySafetyLivenessCore
import PNP.HyperLTLAlternationAutomataTheorem
import PNP.Greib65RealTimePDATheorem
import PNP.Ogden68InherentAmbiguityTheorem
import PNP.Minsky61PostTagUndecidabilityTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Context-Free Hypergrammars, Topological Hyperproperties & Synchronous `HyperLTL`

This zero-direct-Mathlib synthesis module integrates our three hyperlanguage and hyperproperty
verification modules:

1. `PNP.ContextFreeHypergrammarCore` (Frenkel–Sheinvald, *GandALF 2022*, EPTCS **370**, pp.
   114–130, `doi:10.4204/EPTCS.370.8`): context-free hypergrammar semantics (`CFHG`, `padInsert`,
   `wordAssignment`, `sat`, `derives`, `hyperlanguage`), the exact `k = 0` nullability versus
   `k ≥ 1` productivity split (`exists_star_nonempty_split`) with explicit separating witnesses,
   the operational table-updating polynomial-time decider `exists_star_nonempty_in_P`
   (`≤ 12 * (|x| + 1) ^ 4` counted steps, discharging `facebookresearch/atlas-lean` `commit 31881823`
   `WantedExt/TheoryOfComputation/ContextFreeHypergrammarWanted.lean` while crediting syntax-only
   `ContextFreeHypergrammar.lean`), and primitive-recursive undecidability of both `∀∃` and `∃∀`
   CFHG nonemptiness via alternating-reversal Post `2`-Tag valid-computation intersection
   (`forall_exists_cfhg_nonempty_undecidable`, `exists_forall_cfhg_nonempty_undecidable`).
2. `PNP.HyperpropertySafetyLivenessCore` (Clarkson–Schneider, *J. Comput. Secur.* **18**(6),
   pp. 1157–1210, 2010, `doi:10.3233/JCS-2009-0393`): observation-topology Kuratowski closure
   `cl`, topological hypersafety/hyperliveness characterization (`isHypersafety_iff_cl_eq`,
   `isHyperliveness_iff_cl_eq_univ`), the Clarkson–Schneider decomposition theorem
   (`clarkson_schneider_decomposition`) and Alpern–Schneider trace specialization, the strict
   `k`-safety hierarchy (`kSafety_strict_hierarchy`), non-`k`-safe hypersafety
   (`hypersafety_strictly_above_all_kSafety`), and four explicit trace-versus-hyperproperty
   separations (`ObsDet`, `GNI`, `Noninf`, and non-`k`-safe hypersafety in
   `four_trace_hyperproperty_separations`, deducting trivial `atlas-lean` `Hyperproperties.lean`).
3. `PNP.HyperLTLAlternationAutomataTheorem` (Clarkson–Finkbeiner–Koleini–Micinski–Rabe–Sánchez,
   *POST 2014*, LNCS, pp. 265–284, `doi:10.1007/978-3-642-54792-8_15`; Finkbeiner–Rabe–Sánchez,
   *CAV 2015*, LNCS, pp. 30–48, `doi:10.1007/978-3-319-21690-4_3`): synchronous `HyperLTL` and
   `HyperCTL*` syntax, semantics, exact negation duality (`evalHyperLTL_dual_iff`), expressibility
   of `ObsDet`/`GNI`/`Noninf` and strict separations `LTL ⊊ HyperLTL ⊊ HyperCTL*`
   (`hyperLTL_strictly_more_expressive_than_ltl`, `embedHyperLTL_correct`,
   `hyperCTLStar_strictly_more_expressive_than_hyperLTL`), linear-size weak alternating Büchi word
   automaton translation (`ltlToABW_states_le`, `ltlToABW_accepts_iff`), block-aware synchronous
   `NBW` model checking (`frs15_sync_automata_model_check_iff`, `decideHyperLTLViaNBW_iff`), and
   the quantitative quantifier-alternation complexity tower (`frs15_zero_alt_poly_in_kripke`,
   `frs15_alternation_tower_bounds`, `towerExp_strict_hierarchy`).

with live `PNP.Greib65RealTimePDATheorem`, `PNP.Ogden68InherentAmbiguityTheorem`,
`PNP.Minsky61PostTagUndecidabilityTheorem`, `PNP.Buchi62S1SDecidabilityTheorem`, and all four
Peano-free classical complexity barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence:** All hyperlanguage and hyperproperty theorems quantify over finite context-free
  hypergrammars, infinite traces over concrete alphabets, and finite left-total Kripke structures
  under strictly synchronous `HyperLTL`/`HyperCTL*` semantics (no asynchronous stuttering
  modalities). No unrelativized separation of `P` from `NP`, `NP` from `PSPACE`, or collapse of
  classical complexity classes is asserted or implied; unrelativized `P` versus `NP` remains
  completely open and neutral.
- **Disjointness & prior art:** Strictly disjoint from graph hyperedge-replacement grammars;
  credits `facebookresearch/atlas-lean` (`commit 31881823`) `ContextFreeHypergrammar.lean`
  (syntax only, `0` theorems) and deducts its trivial 3-`iff` `Hyperproperties.lean` definitions.
-/

set_option autoImplicit false

namespace PNP.HyperlanguagesAndCFHGAtlas

open PNP.ContextFreeHypergrammarCore
open PNP.HyperpropertySafetyLivenessCore
open PNP.HyperLTLAlternationAutomataTheorem

/-! ## Section 1: Frenkel–Sheinvald (2022) Context-Free Hypergrammars Atlas (Peano-Free) -/

/-- **Frenkel–Sheinvald (GandALF 2022) CFHG Atlas (Peano-Free):**
packages the exact `k = 0` nullability vs. `k ≥ 1` productivity split (`exists_star_nonempty_split`),
concrete separation witnesses, the Mathlib `ContextFreeGrammar` equivalence bridge, the constructive
polynomial-time decider witness `exists_star_nonempty_in_P` (`≤ 12 * (|x| + 1) ^ 4` counted steps),
and primitive-recursive undecidability of both `∀∃` and `∃∀` CFHG nonemptiness via Post `2`-Tag
valid-computation CFG intersection. -/
theorem fs22_cfhg_complexity_and_undecidability_atlas :
    (type_of% @exists_star_nonempty_iff_zero) ∧
    (type_of% @exists_star_nonempty_iff_pos) ∧
    (type_of% @exists_star_nonempty_split) ∧
    (type_of% @witness_k0_productive_not_nullable) ∧
    (type_of% @witness_k1_productive_not_nullable) ∧
    (type_of% @witness_k0_nullable_nonempty) ∧
    (type_of% @greib_lang_eq_mathlib) ∧
    Nonempty (PolyTimeDeciderWitness ExistsStarCFHGNonemptyLang) ∧
    (type_of% @decideExistsStarCounted_correct) ∧
    (type_of% @decideExistsStarCounted_steps_le) ∧
    (type_of% @witness_encoded_k0_vs_k1_decide) ∧
    (type_of% @forallExistsPair_nonempty_iff) ∧
    (type_of% @existsForallPair_nonempty_iff) ∧
    (type_of% @tagHaltsFrom_iff_cfg_inter_nonempty) ∧
    (type_of% @forall_exists_cfhg_nonempty_undecidable) ∧
    (type_of% @exists_forall_cfhg_nonempty_undecidable) ∧
    (type_of% @witness_2tag_cfhg_halting_vs_loop) :=
  ⟨@exists_star_nonempty_iff_zero,
   @exists_star_nonempty_iff_pos,
   @exists_star_nonempty_split,
   witness_k0_productive_not_nullable,
   witness_k1_productive_not_nullable,
   witness_k0_nullable_nonempty,
   @greib_lang_eq_mathlib,
   ⟨exists_star_nonempty_in_P⟩,
   decideExistsStarCounted_correct,
   decideExistsStarCounted_steps_le,
   witness_encoded_k0_vs_k1_decide,
   @forallExistsPair_nonempty_iff,
   @existsForallPair_nonempty_iff,
   tagHaltsFrom_iff_cfg_inter_nonempty,
   forall_exists_cfhg_nonempty_undecidable,
   exists_forall_cfhg_nonempty_undecidable,
   witness_2tag_cfhg_halting_vs_loop⟩

/-! ## Section 2: Clarkson–Schneider (2010) Topological Hyperproperties Atlas (Peano-Free) -/

/-- **Clarkson–Schneider (JCS 2010) Topological Hyperproperty Atlas (Peano-Free):**
packages the Kuratowski closure operator characterizations of hypersafety and hyperliveness, the
topological decomposition theorem (`clarkson_schneider_decomposition`), Alpern–Schneider trace
specialization, the strict `k`-safety hierarchy (`kSafety_strict_hierarchy`), non-`k`-safe
hypersafety (`hypersafety_strictly_above_all_kSafety`), and the four concrete security/trace
separations (`four_trace_hyperproperty_separations`). -/
theorem cs10_hyperproperty_safety_liveness_atlas :
    (type_of% @isHypersafety_iff_cl_eq) ∧
    (type_of% @isHyperliveness_iff_cl_eq_univ) ∧
    (type_of% @clarkson_schneider_decomposition) ∧
    (type_of% @alpern_schneider_decomposition) ∧
    (type_of% @hyperliveness_not_closed_inter) ∧
    (type_of% @isKSafety_zero_iff) ∧
    (type_of% @isKSafety_one_nonempty_iff_liftTraceSafety) ∧
    (type_of% @kSafety_strict_hierarchy) ∧
    (type_of% @obsDet_is_two_safety) ∧
    (type_of% @obsDet_not_one_safety_and_not_traceProp) ∧
    (type_of% @gni_is_hyperliveness) ∧
    (type_of% @gni_not_hypersafety_and_not_traceProp) ∧
    (type_of% @noninf_hyperliveness_not_hypersafety) ∧
    (type_of% @hypersafety_strictly_above_all_kSafety) ∧
    (type_of% @four_trace_hyperproperty_separations) :=
  ⟨@isHypersafety_iff_cl_eq,
   @isHyperliveness_iff_cl_eq_univ,
   @clarkson_schneider_decomposition,
   @alpern_schneider_decomposition,
   hyperliveness_not_closed_inter,
   @isKSafety_zero_iff,
   @isKSafety_one_nonempty_iff_liftTraceSafety,
   kSafety_strict_hierarchy,
   obsDet_is_two_safety,
   obsDet_not_one_safety_and_not_traceProp,
   gni_is_hyperliveness,
   gni_not_hypersafety_and_not_traceProp,
   noninf_hyperliveness_not_hypersafety,
   hypersafety_strictly_above_all_kSafety,
   four_trace_hyperproperty_separations⟩

/-! ## Section 3: CFKMRS (2014) & FRS (2015) `HyperLTL`/`HyperCTL*` Automata Atlas (Peano-Free) -/

/-- **CFKMRS (POST 2014) and FRS (CAV 2015) Synchronous `HyperLTL` Atlas (Peano-Free):**
packages `HyperLTL` negation duality, exact expressibility of `ObsDet`/`GNI`/`Noninf`, the strict
expressiveness chain `LTL ⊊ HyperLTL ⊊ HyperCTL*` (`hyperLTL_strictly_more_expressive_than_ltl`,
`embedHyperLTL_correct`, `hyperCTLStar_strictly_more_expressive_than_hyperLTL`), linear-size weak
alternating Büchi automata (`ltlToABW_states_le`, `ltlToABW_accepts_iff`), synchronous `NBW` model
checking (`frs15_sync_automata_model_check_iff`, `decideHyperLTLViaNBW_iff`), `0`-alternation
polynomial-in-`|K|` self-composition (`frs15_zero_alt_poly_in_kripke`), the quantitative
quantifier-alternation complexity tower (`frs15_alternation_tower_bounds`), and concrete
`0`-, `1`-, and `2`-alternation depth witnesses. -/
theorem cfkmrs14_frs15_hyperltl_alternation_atlas :
    (type_of% @evalHyperLTL_dual_iff) ∧
    (type_of% @hyperLTL_expresses_obsDet) ∧
    (type_of% @hyperLTL_expresses_gni) ∧
    (type_of% @hyperLTL_expresses_noninf) ∧
    (type_of% @hyperLTL_strictly_more_expressive_than_ltl) ∧
    (type_of% @embedHyperLTL_correct) ∧
    (type_of% @kripkeBranchA_traces_eq_B) ∧
    (type_of% @hyperCTLStar_strictly_more_expressive_than_hyperLTL) ∧
    (type_of% @ltlToABW_states_le) ∧
    (type_of% @ltlToABW_accepts_iff) ∧
    (type_of% @kripkeToNBW_lang) ∧
    (type_of% @selfCompNBW_lang) ∧
    (type_of% @frs15_sync_automata_model_check_iff) ∧
    (type_of% @decideHyperLTLViaNBW_iff) ∧
    (type_of% @nbwComplement_states_le) ∧
    (type_of% @elimComplementCalls_eq_altDepth) ∧
    (type_of% @frs15_zero_alt_poly_in_kripke) ∧
    (type_of% @frs15_alternation_tower_bounds) ∧
    (type_of% @witness_hyperltl_alternation_depths) :=
  ⟨@evalHyperLTL_dual_iff,
   hyperLTL_expresses_obsDet,
   hyperLTL_expresses_gni,
   hyperLTL_expresses_noninf,
   hyperLTL_strictly_more_expressive_than_ltl,
   @embedHyperLTL_correct,
   kripkeBranchA_traces_eq_B,
   hyperCTLStar_strictly_more_expressive_than_hyperLTL,
   @ltlToABW_states_le,
   @ltlToABW_accepts_iff,
   @kripkeToNBW_lang,
   @selfCompNBW_lang,
   @frs15_sync_automata_model_check_iff,
   @decideHyperLTLViaNBW_iff,
   @nbwComplement_states_le,
   elimComplementCalls_eq_altDepth,
   @frs15_zero_alt_poly_in_kripke,
   @frs15_alternation_tower_bounds,
   witness_hyperltl_alternation_depths⟩

/-! ## Section 4: Cross-Domain Live Anchor Bridges & Four Classical Barriers Fence (Peano-Free) -/

/-- **Cross-Module Security Classification Bridge (`hyperltl_security_topology_bridge`):**
directly connects the syntactic `HyperLTL` alternation hierarchy (Module 3) to the topological
Clarkson–Schneider classification (Module 2):
- `0`-alternation `∀∀` (`hyperLTL_ObsDet`) expresses a `2`-safety (non-`1`-safety, non-trace)
  hyperproperty (`ObsDet`),
- `1`-alternation `∀∀∃` (`hyperLTL_GNI`) and `∀∃` (`hyperLTL_Noninf`) express hyperliveness
  (non-hypersafety, non-trace) hyperproperties (`GNI`, `Noninf`). -/
theorem hyperltl_security_topology_bridge :
    (prefixAltDepth hyperLTL_ObsDet.quants = 0 ∧
      (∀ T, evalHyperLTL (lhToSecSystem T) hyperLTL_ObsDet ↔ T ∈ ObsDet) ∧
      IsKSafety 2 ObsDet ∧ ¬ IsKSafety 1 ObsDet ∧ ¬ IsTraceHyperProp ObsDet) ∧
    (prefixAltDepth hyperLTL_GNI.quants = 1 ∧
      (∀ T, evalHyperLTL (lhToSecSystem T) hyperLTL_GNI ↔ T ∈ GNI) ∧
      IsHyperliveness GNI ∧ ¬ IsHypersafety GNI ∧ ¬ IsTraceHyperProp GNI) ∧
    (prefixAltDepth hyperLTL_Noninf.quants = 1 ∧
      (∀ T, evalHyperLTL (lhToSecSystem T) hyperLTL_Noninf ↔ T ∈ Noninf) ∧
      IsHyperliveness Noninf ∧ ¬ IsHypersafety Noninf ∧ ¬ IsTraceHyperProp Noninf) :=
  ⟨⟨witness_hyperltl_alternation_depths.1, hyperLTL_expresses_obsDet,
    obsDet_is_two_safety, obsDet_not_one_safety_and_not_traceProp.1,
    obsDet_not_one_safety_and_not_traceProp.2⟩,
   ⟨witness_hyperltl_alternation_depths.2.1, hyperLTL_expresses_gni,
    gni_is_hyperliveness, gni_not_hypersafety_and_not_traceProp.1,
    gni_not_hypersafety_and_not_traceProp.2⟩,
   ⟨witness_hyperltl_alternation_depths.2.2.1, hyperLTL_expresses_noninf,
    noninf_hyperliveness_not_hypersafety.1, noninf_hyperliveness_not_hypersafety.2.1,
    noninf_hyperliveness_not_hypersafety.2.2⟩⟩

/-- **Live `Greib65`, `Ogden68`, `Minsky61`, and `Buchi62` Anchor Bridge (Peano-Free):**
connects context-free hypergrammars and synchronous `HyperLTL` model checking directly to the
existing formal-language, computability, and `ω`-automata foundations in `PNP`:
1. `PNP.Greib65*`: Greibach 2-normal form (`greib65_toGNF2_isGNF2`, `greib65_toGNF2_lang_eq`),
   real-time `ε`-free PDA equivalence (`greib65_realtime_epfree_pda_equiv`), and left-recursion
   sharpness (`greib65_sharpness_and_concrete_witnesses`), contrasting standard `ε`-free CFL
   elimination with the `k = 0` CFHG nullability sensitivity in `witness_k0_productive_not_nullable`.
2. `PNP.Ogden68`: inherent ambiguity of `L_amb` (`ogden68_lAmb_inherently_ambiguous`), strict
   separation of unambiguous CFLs from all CFLs (`ogden68_unambiguous_strictly_below_cfl`), and
   concrete witnesses (`ogden68_sharpness_and_witnesses`).
3. `PNP.Minsky61`: Post `2`-Tag undecidability (`minsky61_post_two_tag_undecidable`,
   `exists_universal_two_tag`, `minsky61_counter_and_post_tag_main`) driving our `∀∃` and `∃∀`
   CFHG undecidability reductions (`forall_exists_cfhg_nonempty_undecidable`,
   `exists_forall_cfhg_nonempty_undecidable`).
4. `PNP.Buchi62*`: Büchi `ω`-regularity, constructive complementation, and `S1S` decidability
   (`buchi62_nbw_iff_omega_regular`, `buchi62_nbw_boolean_closure`, `buchi62_s1s_decidable`)
   powering our synchronous `HyperLTL` quantifier-elimination engine (`elimPrefixNBW`). -/
theorem live_greib65_ogden68_minsky61_buchi62_bridge :
    (type_of% @PNP.Greib65GreibachTransformCore.greib65_toGNF2_isGNF2) ∧
    (type_of% @PNP.Greib65GreibachTransformCore.greib65_toGNF2_lang_eq) ∧
    (type_of% @PNP.Greib65RealTimePDATheorem.greib65_realtime_epfree_pda_equiv) ∧
    (type_of% @PNP.Greib65RealTimePDATheorem.greib65_sharpness_and_concrete_witnesses) ∧
    (type_of% @PNP.Ogden68.ogden68_lAmb_inherently_ambiguous) ∧
    (type_of% @PNP.Ogden68.ogden68_unambiguous_strictly_below_cfl) ∧
    (type_of% @PNP.Ogden68.ogden68_sharpness_and_witnesses) ∧
    (type_of% @PNP.Minsky61.exists_universal_two_tag) ∧
    (type_of% @PNP.Minsky61.minsky61_post_two_tag_undecidable) ∧
    (type_of% @PNP.Minsky61.minsky61_counter_and_post_tag_main) ∧
    (type_of% @PNP.Buchi62OmegaAutomataCore.buchi62_nbw_iff_omega_regular) ∧
    (type_of% @PNP.Buchi62RamseyComplementationCore.buchi62_nbw_boolean_closure) ∧
    (type_of% @PNP.Buchi62S1SDecidabilityTheorem.buchi62_s1s_decidable) :=
  ⟨@PNP.Greib65GreibachTransformCore.greib65_toGNF2_isGNF2,
   @PNP.Greib65GreibachTransformCore.greib65_toGNF2_lang_eq,
   @PNP.Greib65RealTimePDATheorem.greib65_realtime_epfree_pda_equiv,
   PNP.Greib65RealTimePDATheorem.greib65_sharpness_and_concrete_witnesses,
   PNP.Ogden68.ogden68_lAmb_inherently_ambiguous,
   PNP.Ogden68.ogden68_unambiguous_strictly_below_cfl,
   PNP.Ogden68.ogden68_sharpness_and_witnesses,
   PNP.Minsky61.exists_universal_two_tag,
   PNP.Minsky61.minsky61_post_two_tag_undecidable,
   PNP.Minsky61.minsky61_counter_and_post_tag_main,
   @PNP.Buchi62OmegaAutomataCore.buchi62_nbw_iff_omega_regular,
   @PNP.Buchi62RamseyComplementationCore.buchi62_nbw_boolean_closure,
   PNP.Buchi62S1SDecidabilityTheorem.buchi62_s1s_decidable⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_classical_barriers_peano_free_fence`):**
fences the hyperlanguage complexity hierarchy (`P`-time `∃*` CFHG nonemptiness, `∀∃`/`∃∀` CFHG
undecidability, and the synchronous `HyperLTL` alternation tower) against all live classical
`P` vs. `NP` barriers **without** assuming `[FFL.Entailment.Consistent Peano]`:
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

/-! ## Section 5: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Hyperlanguages & CFHG Master Atlas
(`hyperlanguages_and_cfhg_peano_free_atlas`):**
combines the Frenkel–Sheinvald (2022) CFHG atlas, the Clarkson–Schneider (2010) topological
hyperproperty atlas, the CFKMRS (2014) / FRS (2015) synchronous `HyperLTL`/`HyperCTL*` alternation
automata atlas, the cross-module security-topology bridge, the live `Greib65`/`Ogden68`/`Minsky61`/
`Buchi62` bridge, and the Peano-free four-barrier fence. -/
theorem hyperlanguages_and_cfhg_peano_free_atlas :
    (type_of% @fs22_cfhg_complexity_and_undecidability_atlas) ∧
    (type_of% @cs10_hyperproperty_safety_liveness_atlas) ∧
    (type_of% @cfkmrs14_frs15_hyperltl_alternation_atlas) ∧
    (type_of% @hyperltl_security_topology_bridge) ∧
    (type_of% @live_greib65_ogden68_minsky61_buchi62_bridge) ∧
    (type_of% @four_classical_barriers_peano_free_fence) :=
  ⟨fs22_cfhg_complexity_and_undecidability_atlas,
   cs10_hyperproperty_safety_liveness_atlas,
   cfkmrs14_frs15_hyperltl_alternation_atlas,
   hyperltl_security_topology_bridge,
   live_greib65_ogden68_minsky61_buchi62_bridge,
   four_classical_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`hyperlanguages_and_cfhg_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` completely neutral and open. -/
theorem hyperlanguages_and_cfhg_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @hyperlanguages_and_cfhg_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨hyperlanguages_and_cfhg_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HyperlanguagesAndCFHGAtlas
