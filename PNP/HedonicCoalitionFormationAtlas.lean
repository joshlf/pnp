/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HedonicStabilityLatticeAndPotentialCore
import PNP.HedonicCoreNPCompleteReductionCore
import PNP.AdditiveHedonicPLSAndSigma2PCore
import PNP.T12PLSCore
import PNP.Wrathall76QBFkCompletenessCore
import PNP.Stockmeyer76CollapseAndPSpaceCore
import PNP.SubramanianStableMarriageCCCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Hedonic Coalition Formation: Stability Lattice, `NP` / `PLS` / `Σ₂ᵖ`-Completeness, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three core hedonic-game formalizations
(`PNP.HedonicStabilityLatticeAndPotentialCore`, `PNP.HedonicCoreNPCompleteReductionCore`, and
`PNP.AdditiveHedonicPLSAndSigma2PCore`) and bridges them into bounded arithmetic for `PLS`
(`PNP.T12PLSCore`), the polynomial-time hierarchy and `PSPACE`
(`PNP.Wrathall76QBFkCompletenessCore`, `PNP.Stockmeyer76CollapseAndPSpaceCore`), two-sided
stable matching `CC`-completeness (`PNP.SubramanianStableMarriageCCCore`), and all complexity-
theoretic and bounded-arithmetic barrier results in the repository:

1. **Stability Inclusion Lattice, Top-Coalition Core Existence, & Symmetric ASHG Potential
   (`Banerjee, Konishi, & Sönmez 2001`; `Bogomolnaia & Jackson 2002`;
   `hedonic_stability_lattice_and_potential_pillar`):**
   - `Banerjee–Konishi–Sönmez '01` (*Soc. Choice Welf.* **18**(1):135–153,
     `doi:10.1007/s003550000067`): Top-Coalition property guarantees nonempty core
     (`bks01_topCoalition_implies_nonempty_core`), and Strict Top-Coalition guarantees a unique
     strictly core-stable partition (`bks01_strictTopCoalition_implies_unique_strictCore`).
   - `Bogomolnaia–Jackson '02` (*Games Econ. Behav.* **38**(2):201–230,
     `doi:10.1006/game.2001.0877`): complete stability inclusion lattice
     (`SC ⊆ C ⊆ IR`, `NS ⊆ IS ⊆ CIS`, `IS ⊆ IR`, `bj02_stability_lattice_inclusions`), strict
     separations (`strictCore_strictSubset_core`, `symmetric_ashg_core_vs_nash_incomparable`),
     symmetric ASHG exact potential `Φ(π) = ½ ∑ uᵢ(π(i))` with finite-improvement property and
     guaranteed Nash stability (`ASHG.bj02_symmetric_ashg_exact_potential_move`,
     `ASHG.bj02_symmetric_ashg_fip`, `ASHG.bj02_symmetric_ashg_has_nash_stable`), the 3-player
     asymmetric Nash cycle (`bj02_asymmetric_3player_nash_cycle_and_no_ns`), and the 5-player
     asymmetric empty-core `C₅` cycle (`c5_asymmetric_ashg_empty_core`).
2. **General & Strict-Preference Hedonic Core `NP`-Completeness (`Ballester 2004`;
   `hedonic_core_np_complete_pillar`):**
   - `Ballester '04` (*Games Econ. Behav.* **49**(1):1–30,
     `doi:10.1016/j.geb.2003.10.003`): exact equivalence between individually rational listing
     instances and `HedonicGame` (`wellFormed_toHedonicGame_core_iff`), strict-vs.-weak variable
     gadget separation (`onePlayer_gadget_fails_strict_prefs`,
     `onePlayer_gadget_works_weak_ties`, `twoPlayer_gadget_strict_prefs_both_core`), concrete
     `Σ₁ᵖ = NP` membership (`hedonicCoreExist_in_sigma1`, `strictHedonicCoreExist_in_sigma1`),
     polynomial-time many-one reductions from `3-SAT` (`qbf1_polyManyOneRed_hedonicCoreExist`,
     `qbf1_polyManyOneRed_strictHedonicCoreExist`), and full `NP`-completeness
     (`ballester04_hedonic_core_np_complete`).
   - Credits `https://github.com/facebookresearch/atlas-lean`
     (`HedonicCoreStablePartitionDefs.lean`, commit `ecdb4691`, definitions-only) and discharges
     the open specification in
     `WantedExt/Complexity/NPComplete/HedonicCoreStablePartitionWanted.lean#L63-L79`; deducts
     `https://github.com/cslib-community/complexitylib` (`Roommates.lean`, commit `6992f3ef`,
     restricted to 2-person `Even n` matchings rather than arbitrary `Finpartition` coalitions).
3. **Symmetric ASHG Nash-Stability `PLS` Reduction & ASHG Core `Σ₂ᵖ`-Completeness
   (`Gairing & Savani 2019`; `Woeginger 2013`; `additive_hedonic_pls_and_sigma2p_pillar`):**
   - `Gairing–Savani '19` (*Math. Oper. Res.* **44**(3):1101–1121,
     `doi:10.1287/moor.2018.0960`): tight `LocalMaxCut ↔ Symmetric ASHG` Nash-stability reduction
     (`gs19_maxCut_iff_symASHG_nashStable`, `gs19_nashStable_proj_localMaxCut`), explicit
     negative-weight necessity (`gs19_nonneg_weights_trivial_o1_ns`), and concrete `T¹₂`
     `PV1PLSInstance` totality proof (`symASHGCutFlipPLS_localOpt_iff_nashStable`,
     `gs19_symASHG_t12_pls_bridge`).
   - `Woeginger '13` (*Math. Soc. Sci.* **65**(2):101–104,
     `doi:10.1016/j.mathsocsci.2012.10.001`): fixed-width signed ASHG codec and concrete `Σ₂ᵖ`
     membership (`ashgCoreExist_in_sigma2`), polynomial-time many-one reduction
     `QBF₂ ≤_m^p ASHGCoreExistLang` reusing the `C₅` empty-core guardian
     (`woegingerASHG_core_iff`, `qbf2_polyTimeReducible_ashgCoreExist`), full `Σ₂ᵖ`-completeness
     (`woeginger13_ashg_core_sigma2_complete`), and `Stockmeyer76` `PH`/`PSPACE` bridge
     (`woeginger13_stockmeyer76_ph_and_pspace_bridge`).
4. **Honest Scope Boundaries & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Unrelativized `P vs NP`, `FP vs PLS`, and `PH` collapse remain open and are not claimed.
   - Across all four modules, `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
     isolated **solely** to `hedonic_coalition_formation_grand_barrier_peano_capstone`.
-/

namespace PNP.HedonicCoalitionFormationAtlas

open PNP.HedonicStabilityLatticeAndPotentialCore
open PNP.HedonicCoreNPCompleteReductionCore
open PNP.AdditiveHedonicPLSAndSigma2PCore

/-! ## Section 1: Three Core Pillar Syntheses -/

/-- **Pillar 1 (`hedonic_stability_lattice_and_potential_pillar`):**
bundles the Bogomolnaia–Jackson stability inclusion lattice and strict separations, the
Banerjee–Konishi–Sönmez top-coalition and strict top-coalition core existence/uniqueness theorems,
the symmetric ASHG exact potential `Φ(π) = ½ ∑ uᵢ`, the 3-player asymmetric Nash cycle,
Core-vs.-Nash incomparability, and the 5-player empty-core `C₅` cycle. -/
theorem hedonic_stability_lattice_and_potential_pillar :
    (type_of% @bj02_stability_lattice_inclusions) ∧
    (type_of% @bks01_topCoalition_implies_nonempty_core) ∧
    (type_of% @bks01_strictTopCoalition_implies_unique_strictCore) ∧
    (type_of% @ASHG.bj02_symmetric_ashg_exact_potential_move) ∧
    (type_of% @ASHG.bj02_symmetric_ashg_fip) ∧
    (type_of% @ASHG.bj02_symmetric_ashg_has_nash_stable) ∧
    (type_of% strictCore_strictSubset_core) ∧
    (type_of% bj02_asymmetric_3player_nash_cycle_and_no_ns) ∧
    (type_of% symmetric_ashg_core_vs_nash_incomparable) ∧
    (type_of% c5_asymmetric_ashg_empty_core) ∧
    (type_of% hedonic_stability_lattice_and_potential_synthesis) :=
  ⟨@bj02_stability_lattice_inclusions,
   @bks01_topCoalition_implies_nonempty_core,
   @bks01_strictTopCoalition_implies_unique_strictCore,
   @ASHG.bj02_symmetric_ashg_exact_potential_move,
   @ASHG.bj02_symmetric_ashg_fip,
   @ASHG.bj02_symmetric_ashg_has_nash_stable,
   strictCore_strictSubset_core,
   bj02_asymmetric_3player_nash_cycle_and_no_ns,
   symmetric_ashg_core_vs_nash_incomparable,
   c5_asymmetric_ashg_empty_core,
   hedonic_stability_lattice_and_potential_synthesis⟩

/-- **Pillar 2 (`hedonic_core_np_complete_pillar`):**
bundles the individually rational listing ↔ `HedonicGame` equivalence, strict-vs.-weak variable
gadget separation, concrete `Σ₁ᵖ = NP` membership, Ballester (2004) `3-SAT ≤_m^p` reductions
discharging `HedonicCoreStablePartitionWanted`, and full `NP`-completeness for both general and
strict-preference hedonic core existence. -/
theorem hedonic_core_np_complete_pillar :
    (type_of% @wellFormed_toHedonicGame_core_iff) ∧
    (type_of% @onePlayer_gadget_fails_strict_prefs) ∧
    (type_of% onePlayer_gadget_works_weak_ties) ∧
    (type_of% twoPlayer_gadget_strict_prefs_both_core) ∧
    (type_of% hedonicCoreExist_in_sigma1) ∧
    (type_of% strictHedonicCoreExist_in_sigma1) ∧
    (type_of% qbf1_polyManyOneRed_hedonicCoreExist) ∧
    (type_of% qbf1_polyManyOneRed_strictHedonicCoreExist) ∧
    (type_of% ballester04_hedonic_core_np_complete) ∧
    (type_of% hedonic_core_np_complete_synthesis) :=
  ⟨@wellFormed_toHedonicGame_core_iff,
   @onePlayer_gadget_fails_strict_prefs,
   onePlayer_gadget_works_weak_ties,
   twoPlayer_gadget_strict_prefs_both_core,
   hedonicCoreExist_in_sigma1,
   strictHedonicCoreExist_in_sigma1,
   qbf1_polyManyOneRed_hedonicCoreExist,
   qbf1_polyManyOneRed_strictHedonicCoreExist,
   ballester04_hedonic_core_np_complete,
   hedonic_core_np_complete_synthesis⟩

/-- **Pillar 3 (`additive_hedonic_pls_and_sigma2p_pillar`):**
bundles Gairing–Savani (2019) `LocalMaxCut ↔ SymASHG` Nash-stability `PLS` reduction, negative-
weight necessity, and `T¹₂` provability together with Woeginger (2013) `Σ₂ᵖ`-completeness of
ASHG core stability and the `Stockmeyer76` `PH`/`PSPACE` bridge. -/
theorem additive_hedonic_pls_and_sigma2p_pillar :
    (type_of% @gs19_maxCut_iff_symASHG_nashStable) ∧
    (type_of% @gs19_nashStable_proj_localMaxCut) ∧
    (type_of% gs19_nonneg_weights_trivial_o1_ns) ∧
    (type_of% @symASHGCutFlipPLS_localOpt_iff_nashStable) ∧
    (type_of% gs19_symASHG_t12_pls_bridge) ∧
    (type_of% ashgCoreExist_in_sigma2) ∧
    (type_of% c5EmptyCoreASHGWord_not_in_lang) ∧
    (type_of% @woegingerASHG_core_iff) ∧
    (type_of% qbf2_polyTimeReducible_ashgCoreExist) ∧
    (type_of% woeginger13_ashg_core_sigma2_complete) ∧
    (type_of% woeginger13_stockmeyer76_ph_and_pspace_bridge) ∧
    (type_of% additive_hedonic_pls_and_sigma2p_synthesis) :=
  ⟨@gs19_maxCut_iff_symASHG_nashStable,
   @gs19_nashStable_proj_localMaxCut,
   gs19_nonneg_weights_trivial_o1_ns,
   @symASHGCutFlipPLS_localOpt_iff_nashStable,
   gs19_symASHG_t12_pls_bridge,
   ashgCoreExist_in_sigma2,
   c5EmptyCoreASHGWord_not_in_lang,
   @woegingerASHG_core_iff,
   qbf2_polyTimeReducible_ashgCoreExist,
   woeginger13_ashg_core_sigma2_complete,
   woeginger13_stockmeyer76_ph_and_pspace_bridge,
   additive_hedonic_pls_and_sigma2p_synthesis⟩

/-! ## Section 2: Cross-Trunk Bridges & Classical / Bounded-Arithmetic Barriers -/

/-- **Bridge 1 — `T¹₂` Bounded-Arithmetic `PLS` Totality & Symmetric ASHG Local Search
(`bridge_t12_pls_and_bounded_arithmetic`):**
connects the symmetric ASHG exact potential (`ASHG.bj02_symmetric_ashg_has_nash_stable`) and the
Gairing–Savani `LocalMaxCut → SymASHG` `PV1PLSInstance` (`gs19_symASHG_t12_pls_bridge`) directly
to the core `PNP.T12PLSCore` `PLS` totality theorem (`pls_has_local_opt`) and `T¹₂` soundness
(`t12BasicAx_sound`). -/
theorem bridge_t12_pls_and_bounded_arithmetic :
    (type_of% @ASHG.bj02_symmetric_ashg_has_nash_stable) ∧
    (type_of% gs19_symASHG_t12_pls_bridge) ∧
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.pls_has_local_opt) ∧
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.pls_compiles_to_bm) ∧
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.t12BasicAx_sound) :=
  ⟨@ASHG.bj02_symmetric_ashg_has_nash_stable,
   gs19_symASHG_t12_pls_bridge,
   @PNP.KPTStudentTeacherAndT12PLS.pls_has_local_opt,
   @PNP.KPTStudentTeacherAndT12PLS.pls_compiles_to_bm,
   @PNP.KPTStudentTeacherAndT12PLS.t12BasicAx_sound⟩

/-- **Bridge 2 — Wrathall '76 `QBFₖ` & Stockmeyer '76 `PH`/`PSPACE` Escalation
(`bridge_wrathall76_stockmeyer76_ph_pspace`):**
contrasts level-1 `Σ₁ᵖ = NP` completeness of general/strict IR-listing hedonic core existence
(`ballester04_hedonic_core_np_complete`, anchored on `wrathall76_level1_3sat_and_3dnf_taut_complete`)
against level-2 `Σ₂ᵖ` completeness of succinct additively separable hedonic core existence
(`woeginger13_ashg_core_sigma2_complete`, anchored on `wrathall76_qbfk_complete_for_all_k 2`),
paired with Stockmeyer's alternating-quantifier characterization, `PH` collapse criteria, and
`PH ⊆ PSPACE`. -/
theorem bridge_wrathall76_stockmeyer76_ph_pspace :
    (type_of% ballester04_hedonic_core_np_complete) ∧
    (type_of% woeginger13_ashg_core_sigma2_complete) ∧
    (type_of% PNP.Wrathall76QBFkCompletenessCore.wrathall76_level1_3sat_and_3dnf_taut_complete) ∧
    (type_of% PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k) ∧
    (type_of% (PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_4_1_sigma 1)) ∧
    (type_of% (PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_4_1_sigma 2)) ∧
    (type_of% PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_3_2_collapses) ∧
    (type_of% @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_subset_inPSPACE) ∧
    (type_of% @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_complete_implies_collapse) ∧
    (type_of% @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_eq_pspace_of_complete_implies_collapse) :=
  ⟨ballester04_hedonic_core_np_complete,
   woeginger13_ashg_core_sigma2_complete,
   PNP.Wrathall76QBFkCompletenessCore.wrathall76_level1_3sat_and_3dnf_taut_complete,
   PNP.Wrathall76QBFkCompletenessCore.wrathall76_qbfk_complete_for_all_k,
   PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_4_1_sigma 1,
   PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_4_1_sigma 2,
   PNP.Stockmeyer76CollapseAndPSpaceCore.stockmeyer76_theorem_3_2_collapses,
   @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_subset_inPSPACE,
   @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_complete_implies_collapse,
   @PNP.Stockmeyer76CollapseAndPSpaceCore.ph_eq_pspace_of_complete_implies_collapse⟩

/-- **Bridge 3 — Two-Sided Stable Marriage (`CC`-Complete) vs. Arbitrary-Coalition Hedonic Games
(`bridge_subramanian94_stable_marriage_contrast`):**
contrasts guaranteed-existence, polynomial-time `CC`-complete bipartite 2-person stable matching
(`PNP.SubramanianStableMarriageCCCore.subramanian_stable_marriage_cc_synthesis`) against
arbitrary-coalition hedonic games, where core existence can fail (`c5_asymmetric_ashg_empty_core`),
becomes `NP`-complete under individually rational listings (`ballester04_hedonic_core_np_complete`),
jumps to `Σ₂ᵖ`-complete under additive valuations (`woeginger13_ashg_core_sigma2_complete`), and
yields `PLS`-hard Nash-stable local search under symmetric additive valuations
(`gs19_symASHG_t12_pls_bridge`). -/
theorem bridge_subramanian94_stable_marriage_contrast :
    (type_of% PNP.SubramanianStableMarriageCCCore.subramanian_stable_marriage_cc_synthesis) ∧
    (type_of% c5_asymmetric_ashg_empty_core) ∧
    (type_of% ballester04_hedonic_core_np_complete) ∧
    (type_of% woeginger13_ashg_core_sigma2_complete) ∧
    (type_of% gs19_symASHG_t12_pls_bridge) :=
  ⟨PNP.SubramanianStableMarriageCCCore.subramanian_stable_marriage_cc_synthesis,
   c5_asymmetric_ashg_empty_core,
   ballester04_hedonic_core_np_complete,
   woeginger13_ashg_core_sigma2_complete,
   gs19_symASHG_t12_pls_bridge⟩

/-- **Bridge 4 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`bridge_classical_and_bounded_arith_barriers`):**
connects the hedonic coalition-formation complexity hierarchy directly to all four Peano-free
barrier modules (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
and `GrandBarrierSynthesis`). -/
theorem bridge_classical_and_bounded_arith_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% (fun {n : Nat} =>
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n))) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   fun {n} =>
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n),
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 3: Master Peano-Free Unconditional Hedonic Coalition Formation Atlas -/

/-- **Master Peano-Free Hedonic Coalition Formation Atlas
(`hedonic_coalition_formation_unconditional_atlas`):**
unites all three core hedonic-game pillars and all four cross-trunk bridges into a single
unconditional theorem **without** any Peano-arithmetic consistency hypothesis. -/
theorem hedonic_coalition_formation_unconditional_atlas :
    (type_of% hedonic_stability_lattice_and_potential_pillar) ∧
    (type_of% hedonic_core_np_complete_pillar) ∧
    (type_of% additive_hedonic_pls_and_sigma2p_pillar) ∧
    (type_of% bridge_t12_pls_and_bounded_arithmetic) ∧
    (type_of% bridge_wrathall76_stockmeyer76_ph_pspace) ∧
    (type_of% bridge_subramanian94_stable_marriage_contrast) ∧
    (type_of% bridge_classical_and_bounded_arith_barriers) :=
  ⟨hedonic_stability_lattice_and_potential_pillar,
   hedonic_core_np_complete_pillar,
   additive_hedonic_pls_and_sigma2p_pillar,
   bridge_t12_pls_and_bounded_arithmetic,
   bridge_wrathall76_stockmeyer76_ph_pspace,
   bridge_subramanian94_stable_marriage_contrast,
   bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`hedonic_coalition_formation_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`hedonic_coalition_formation_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP` and
`FP vs PLS` remain open and are not claimed. -/
theorem hedonic_coalition_formation_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% hedonic_coalition_formation_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hedonic_coalition_formation_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.HedonicCoalitionFormationAtlas
