/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DepthBoundedPiCalculusCore
import PNP.HierarchicalPiTypeForestTheorem
import PNP.DepthBoundedPiForwardIdealCore
import PNP.MPW92PiCalculusSyntaxCore
import PNP.MPW92ReductionAndStructCongCore
import PNP.MPW92MobilityAndEncodingTheorem
import PNP.PiCalculusMobileMPW92Atlas
import PNP.WSTSBackwardCoverabilityCore
import PNP.MailboxWSTSAndCSPSynchronizabilityAtlas
import PNP.CoverabilityTreeKarpMiller69Atlas
import PNP.Minsky61TwoCounterUniversalCore
import PNP.Minsky61PostTagUndecidabilityTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Hierarchical & Depth-Bounded `π`-Calculus, Nested-Multiset Tree Ideals, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three core formalizations
(`PNP.DepthBoundedPiCalculusCore`, `PNP.HierarchicalPiTypeForestTheorem`, and
`PNP.DepthBoundedPiForwardIdealCore`) covering four peer-reviewed foundations and bridges them
into the repository's monadic `π`-calculus, WSTS/mailbox synchronizability, Karp–Miller coverability
tree, Minsky two-counter and Post `2`-Tag undecidability, and complexity-theoretic / bounded-arithmetic
barrier results:

1. **Depth-Bounded `π`-Calculus Core, Active Restriction Hypergraphs, & Meyer '08 WSTS
   (`R. Meyer`, *IFIP TCS* '08, IFIP 273, pp. 477–489, `doi:10.1007/978-0-387-09680-3_32`;
   `depth_bounded_pi_calculus_core_synthesis`):**
   - Guarded annotated `π`-calculus syntax (`Proc T`, `Term := Proc Unit`, `Cong`, `Reduces`),
     structural-congruence-invariant depth (`Term.depth`, `Term.depth_congr`, `Term.depth_achieved`),
     and `DepthBounded` (`depthBounded_iff_exists_k`).
   - Labeled active restriction hypergraphs (`Proc.NuPos`, `Proc.activeEdges`, `Cong.activeGraphEquiv`,
     `Proc.activeEdges_cooccur_encloses`), strict depth hierarchy (`depth_exactDepthTerm`,
     `strict_depth_hierarchy`), and constructive unbounded-depth separation
     (`simplePath_len_lt_two_pow_nestNu`, `depth_gt_of_simplePath`, `not_depthBounded_chainGen`).
   - Nested-multiset restriction forests (`NestedForest Alph k`, `NestedEmb`), well-quasi-ordering
     at every depth ceiling (`multisetEmb_isWQO`, `nestedEmb_isWQO`), strong upward compatibility
     (`DepthKPiSystem.stronglyCompatible`), and WSTS instantiation
     (`DepthKPiSystem.toWSTS`, `DepthKPiSystem.canCover_iff_mem_predStar`).
2. **Hierarchical `π`-Calculus Type-Forest Depth-Boundedness & Strict Separation
   (`E. D'Osualdo & C.-H. Luke Ong`, *ESOP* '16, LNCS 9632, pp. 149–175,
   `doi:10.1007/978-3-662-49498-1_7`; `hierarchical_pi_type_forest_theorem_synthesis`):**
   - Finite acyclic type forests (`Hierarchy T`, `Hierarchy.Lt`), `𝒯`-compatibility (`TCompatible`),
     depth bound `TCompatible.depth_le_card`, and **exact discharge of the open external
     specification in `https://github.com/facebookresearch/atlas-lean`
     (`WantedExt/ComputerScience/HierarchicalPiTermsWanted.lean#L339`, commit
     `318818235c2ad117413fb337069da2550ba04241`)** (`Hierarchical.depthBounded` and
     `ReachHierarchical.depthBounded`), paired with tight depth-`k` hierarchical realizations
     (`exactDepthTerm_reachHierarchical`).
   - Star Pigeonhole Lemma (`tCompatible_star_forces_child`) and explicit `2`-depth-bounded
     non-hierarchical process witness `nonHierProc` (`nonHierProc_isKDepthBounded`,
     `nonHierProc_depthBounded`, `nonHierProc_not_reachHierarchical`,
     `nonHierProc_not_hierarchical`), establishing strict separations
     `ReachHierarchical ⊊ DepthBounded` (`reachHierarchical_ssubset_depthBounded`) and
     `Hierarchical ⊊ DepthBounded` (`hierarchical_ssubset_depthBounded`).
3. **Coverability Decidability, Nested-Multiset Tree Ideals, & Decidability/Undecidability Frontier
   (`T. Wies, D. Zufferey, & T. A. Henzinger`, *FoSSaCS* '10, pp. 94–108,
   `doi:10.1007/978-3-642-12032-9_8`; `R. Hüchting, R. Majumdar, & R. Meyer`, *CONCUR* '13,
   pp. 182–196, `doi:10.1007/978-3-642-40184-8_14`; `depth_bounded_pi_forward_ideal_core_synthesis`):**
   - Effective finite predecessor basis (`DepthKPiSystem.predBasis`, `DepthKPiSystem.hasPredBasis`)
     and unconditional depth-`k` coverability decidability (`DepthKPiSystem.coverability_decidable`,
     `depthK_backwardCoverDecide_iff`).
   - Wies–Zufferey–Henzinger nested-multiset / tree-ideal forward analysis and ideal closure:
     order-theoretic ideal axioms (`NestedIdeal.isOrderIdeal`), principal ideals
     (`mem_denotes_principalIdeal_iff`), parallel composition (`nestedPar_mem_denotes_idealPar`),
     sound syntactic inclusion (`idealSub_sound`), exact pumpable-orbit ideal acceleration
     (`mem_denotes_pumpIdeal_iff_exists_iterPar`), sound forward post-operator (`postIdeal_sound`),
     and finite-ideal / downward-closed inductive coverability refutation
     (`ideal_invariant_refutes_coverability`, `ideal_cert_refutes_coverability`,
     `not_canCover_iff_exists_lowerSet_invariant`).
   - Hüchting–Majumdar–Meyer depth-`0` equivalence with Place/Transition Petri nets and VAS
     (`hmm13_depth0_exact_reachability_iff_ptNet`, `hmm13_depth0_coverability_iff_ptNet`,
     `hmm13_depth0_equiv_kmvas`), fixed-`k` depth-boundedness decidability via overflow-sentinel
     coverability (`overflowSentinel_le_iff_scopeDepth_gt`,
     `hmm13_fixed_k_depthBounded_iff_not_cover_overflow`,
     `hmm13_fixed_k_depthBounded_decidable`, `hmm13_fixed_k_depthBounded_witnesses`), and
     existential depth-boundedness undecidability (`controlledPiDepthBounded_iff_not_twoCounterHalting`,
     `hmm13_controlled_pi_existential_depthBounded_undecidable`, `minsky2Bounded_undecidable`,
     `hmm13_counter_chain_depthBounded_undecidable`).
4. **Prior-Art Credit & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Credits live monadic `π`-calculus syntax, Harmony Lemma, mobility, and secrecy theorems
     (`PNP.MPW92PiCalculusSyntaxCore`, `PNP.MPW92ReductionAndStructCongCore`,
     `PNP.MPW92MobilityAndEncodingTheorem`, `PNP.PiCalculusMobileMPW92Atlas`), the WSTS and
     mailbox synchronizability modules (`PNP.WSTSBackwardCoverabilityCore`,
     `PNP.MailboxWSTSAndCSPSynchronizabilityAtlas`), and the `atlas-lean` `PiCalculus` and `WSTS`
     foundations (`https://github.com/facebookresearch/atlas-lean`).
   - Across all four modules, `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
     isolated **solely** to `hierarchical_depth_bounded_pi_grand_barrier_peano_capstone`.
-/

namespace PNP.HierarchicalDepthBoundedPiAtlas

open PNP.DepthBoundedPiCalculusCore
open PNP.HierarchicalPiTypeForest
open PNP.DepthBoundedPiForwardIdealCore
open PNP.WSTSBackwardCoverability

/-! ## Section 1: Three Core Pillar Syntheses -/

/-- Verified total computable coverability decider equivalence for every finite-alphabet depth-`k`
`π`-forest system via `PNP.WSTSBackwardCoverability.backwardCoverDecide_eq_true_iff`. -/
theorem depthK_backwardCoverDecide_iff {Alph : Type} [Finite Alph] [DecidableEq Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph k) (s t : NestedForest Alph k) :
    backwardCoverDecide sys.toWSTS sys.predBasis s t = true ↔ WSTS.CanCover sys.Step s t :=
  backwardCoverDecide_eq_true_iff sys.toWSTS sys.hasPredBasis s t

/-- **Pillar 1 (`depth_bounded_pi_calculus_core_synthesis`):**
bundles congruence-invariant depth, active restriction hypergraph isomorphism under `Cong`,
the strict depth hierarchy, the unbounded-depth `chainGen` separation, and Meyer '08 depth-`k`
nested-multiset WQO and WSTS instantiation. -/
theorem depth_bounded_pi_calculus_core_synthesis :
    (type_of% @Term.depth_congr) ∧
    (type_of% @Term.depth_achieved) ∧
    (type_of% @depthBounded_iff_exists_k) ∧
    (type_of% @Proc.activeEdges_cooccur_encloses) ∧
    (type_of% @Cong.activeGraphEquiv) ∧
    (type_of% @simplePath_len_lt_two_pow_nestNu) ∧
    (type_of% @depth_gt_of_simplePath) ∧
    (type_of% depth_exactDepthTerm) ∧
    (type_of% strict_depth_hierarchy) ∧
    (type_of% not_depthBounded_chainGen) ∧
    (type_of% @multisetEmb_isWQO) ∧
    (type_of% @nestedEmb_isWQO) ∧
    (type_of% @DepthKPiSystem.stronglyCompatible) ∧
    (type_of% @DepthKPiSystem.canCover_iff_mem_predStar) :=
  ⟨@Term.depth_congr,
   @Term.depth_achieved,
   @depthBounded_iff_exists_k,
   @Proc.activeEdges_cooccur_encloses,
   @Cong.activeGraphEquiv,
   @simplePath_len_lt_two_pow_nestNu,
   @depth_gt_of_simplePath,
   depth_exactDepthTerm,
   strict_depth_hierarchy,
   not_depthBounded_chainGen,
   @multisetEmb_isWQO,
   @nestedEmb_isWQO,
   @DepthKPiSystem.stronglyCompatible,
   @DepthKPiSystem.canCover_iff_mem_predStar⟩

/-- **Pillar 2 (`hierarchical_pi_type_forest_theorem_synthesis`):**
bundles D'Osualdo & Ong (*ESOP* '16) finite type-forest depth-boundedness discharging
`Hierarchical.depthBounded`, tight depth-`k` hierarchical realizations, the Star Pigeonhole
Lemma, and the strict separations `Hierarchical ⊊ DepthBounded` and
`ReachHierarchical ⊊ DepthBounded` witnessed by `nonHierProc`. -/
theorem hierarchical_pi_type_forest_theorem_synthesis :
    (type_of% @TCompatible.of_cong) ∧
    (type_of% @TCompatible.depth_le_card) ∧
    (type_of% @ReachHierarchical.depthBounded) ∧
    (type_of% @Hierarchical.depthBounded) ∧
    (type_of% exactDepthTerm_reachHierarchical) ∧
    (type_of% hierarchical_nil) ∧
    (type_of% @tCompatible_star_forces_child) ∧
    (type_of% nonHierProc_isKDepthBounded) ∧
    (type_of% nonHierProc_depthBounded) ∧
    (type_of% nonHierProc_not_reachHierarchical) ∧
    (type_of% nonHierProc_not_hierarchical) ∧
    (type_of% reachHierarchical_ssubset_depthBounded) ∧
    (type_of% hierarchical_ssubset_depthBounded) :=
  ⟨@TCompatible.of_cong,
   @TCompatible.depth_le_card,
   @ReachHierarchical.depthBounded,
   @Hierarchical.depthBounded,
   exactDepthTerm_reachHierarchical,
   hierarchical_nil,
   @tCompatible_star_forces_child,
   nonHierProc_isKDepthBounded,
   nonHierProc_depthBounded,
   nonHierProc_not_reachHierarchical,
   nonHierProc_not_hierarchical,
   reachHierarchical_ssubset_depthBounded,
   hierarchical_ssubset_depthBounded⟩

/-- **Pillar 3 (`depth_bounded_pi_forward_ideal_core_synthesis`):**
bundles effective depth-`k` `PredBasis` and coverability decider soundness, Wies–Zufferey–Henzinger
(*FoSSaCS* '10) nested-multiset tree-ideal axioms, exact pumpable-orbit ideal acceleration, and
inductive refutation, together with Hüchting–Majumdar–Meyer (*CONCUR* '13) depth-`0` Petri-net/VAS
equivalences, fixed-`k` depth-boundedness decidability, and existential depth-boundedness
undecidability. -/
theorem depth_bounded_pi_forward_ideal_core_synthesis :
    (type_of% @DepthKPiSystem.hasPredBasis) ∧
    (type_of% @depthK_backwardCoverDecide_iff) ∧
    (type_of% @NestedIdeal.isOrderIdeal) ∧
    (type_of% @mem_denotes_principalIdeal_iff) ∧
    (type_of% @nestedPar_mem_denotes_idealPar) ∧
    (type_of% @idealSub_sound) ∧
    (type_of% @mem_denotes_pumpIdeal_iff_exists_iterPar) ∧
    (type_of% @postIdeal_sound) ∧
    (type_of% @ideal_invariant_refutes_coverability) ∧
    (type_of% @ideal_cert_refutes_coverability) ∧
    (type_of% @not_canCover_iff_exists_lowerSet_invariant) ∧
    (type_of% @hmm13_depth0_exact_reachability_iff_ptNet) ∧
    (type_of% @hmm13_depth0_coverability_iff_ptNet) ∧
    (type_of% @hmm13_depth0_equiv_kmvas) ∧
    (type_of% @overflowSentinel_le_iff_scopeDepth_gt) ∧
    (type_of% @hmm13_fixed_k_depthBounded_iff_not_cover_overflow) ∧
    (type_of% hmm13_fixed_k_depthBounded_witnesses) ∧
    (type_of% controlledPiDepthBounded_iff_not_twoCounterHalting) ∧
    (type_of% hmm13_controlled_pi_existential_depthBounded_undecidable) ∧
    (type_of% minsky2Bounded_undecidable) ∧
    (type_of% hmm13_counter_chain_depthBounded_undecidable) :=
  ⟨@DepthKPiSystem.hasPredBasis,
   @depthK_backwardCoverDecide_iff,
   @NestedIdeal.isOrderIdeal,
   @mem_denotes_principalIdeal_iff,
   @nestedPar_mem_denotes_idealPar,
   @idealSub_sound,
   @mem_denotes_pumpIdeal_iff_exists_iterPar,
   @postIdeal_sound,
   @ideal_invariant_refutes_coverability,
   @ideal_cert_refutes_coverability,
   @not_canCover_iff_exists_lowerSet_invariant,
   @hmm13_depth0_exact_reachability_iff_ptNet,
   @hmm13_depth0_coverability_iff_ptNet,
   @hmm13_depth0_equiv_kmvas,
   @overflowSentinel_le_iff_scopeDepth_gt,
   @hmm13_fixed_k_depthBounded_iff_not_cover_overflow,
   hmm13_fixed_k_depthBounded_witnesses,
   controlledPiDepthBounded_iff_not_twoCounterHalting,
   hmm13_controlled_pi_existential_depthBounded_undecidable,
   minsky2Bounded_undecidable,
   hmm13_counter_chain_depthBounded_undecidable⟩

/-! ## Section 2: Cross-Trunk Bridges & Classical / Bounded-Arithmetic Barriers -/

/-- **Bridge 1 — Monadic Mobile `π`-Calculus (`PNP.MPW92*`, `bridge_mpw92_mobile_picalculus`):**
bridges hierarchical and depth-bounded `π`-calculus separations (`Hierarchical.depthBounded`,
`hierarchical_ssubset_depthBounded`, `not_depthBounded_chainGen`) directly into Milner–Parrow–Walker
(1992) Harmony Lemma, dynamic link-passing mobility, private-channel secrecy, static-scope deadlock
separation, and the full monadic `π`-calculus grand atlas (`mpw92_grand_atlas_synthesis`). -/
theorem bridge_mpw92_mobile_picalculus :
    (type_of% @Hierarchical.depthBounded) ∧
    (type_of% hierarchical_ssubset_depthBounded) ∧
    (type_of% not_depthBounded_chainGen) ∧
    (type_of% PNP.MPW92ReductionAndStructCongCore.harmony_lemma) ∧
    (type_of% PNP.MPW92MobilityAndEncodingTheorem.linkPassing_mobility) ∧
    (type_of% PNP.MPW92MobilityAndEncodingTheorem.nu_blocks_external_listener) ∧
    (type_of% PNP.MPW92MobilityAndEncodingTheorem.staticPiRed_scope_extrusion_deadlock) ∧
    (type_of% PNP.PiCalculusMobileMPW92Atlas.mpw92_grand_atlas_synthesis) :=
  ⟨@Hierarchical.depthBounded,
   hierarchical_ssubset_depthBounded,
   not_depthBounded_chainGen,
   PNP.MPW92ReductionAndStructCongCore.harmony_lemma,
   PNP.MPW92MobilityAndEncodingTheorem.linkPassing_mobility,
   PNP.MPW92MobilityAndEncodingTheorem.nu_blocks_external_listener,
   PNP.MPW92MobilityAndEncodingTheorem.staticPiRed_scope_extrusion_deadlock,
   PNP.PiCalculusMobileMPW92Atlas.mpw92_grand_atlas_synthesis⟩

/-- **Bridge 2 — WSTS Coverability, Mailbox Synchronizability, Karp–Miller VAS, & Minsky/Post
Undecidability (`bridge_wsts_mailbox_km69_minsky61`):**
connects depth-`k` `π`-forest backward coverability, depth-`0` Petri-net/VAS equivalences, and
existential depth-boundedness undecidability with `PNP.MailboxWSTSAndCSPSynchronizabilityAtlas`,
Karp–Miller coverability trees (`CoverabilityTreeKarpMiller69Atlas`), and Minsky two-counter and
Post `2`-Tag undecidability (`Minsky61`). -/
theorem bridge_wsts_mailbox_km69_minsky61 :
    (type_of% @depthK_backwardCoverDecide_iff) ∧
    (type_of% @hmm13_depth0_equiv_kmvas) ∧
    (type_of% hmm13_controlled_pi_existential_depthBounded_undecidable) ∧
    (type_of% PNP.MailboxWSTSAndCSPSynchronizabilityAtlas.mailbox_wsts_and_csp_synchronizability_unconditional_atlas) ∧
    (type_of% @PNP.CoverabilityTreeKarpMiller69Atlas.boundedVas_language_regular) ∧
    (type_of% PNP.CoverabilityTreeKarpMiller69Atlas.bridge1_finite_automata_vs_unbounded_vas) ∧
    (type_of% PNP.Minsky61.minsky61_tm_iff_two_counter) ∧
    (type_of% PNP.Minsky61.twoCounterHalting_undecidable) ∧
    (type_of% PNP.Minsky61.minsky61_post_two_tag_undecidable) :=
  ⟨@depthK_backwardCoverDecide_iff,
   @hmm13_depth0_equiv_kmvas,
   hmm13_controlled_pi_existential_depthBounded_undecidable,
   PNP.MailboxWSTSAndCSPSynchronizabilityAtlas.mailbox_wsts_and_csp_synchronizability_unconditional_atlas,
   @PNP.CoverabilityTreeKarpMiller69Atlas.boundedVas_language_regular,
   PNP.CoverabilityTreeKarpMiller69Atlas.bridge1_finite_automata_vs_unbounded_vas,
   PNP.Minsky61.minsky61_tm_iff_two_counter,
   PNP.Minsky61.twoCounterHalting_undecidable,
   PNP.Minsky61.minsky61_post_two_tag_undecidable⟩

/-- **Bridge 3 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`bridge_classical_and_bounded_arith_barriers`):**
connects the hierarchical and depth-bounded `π`-calculus formalization directly to all four
Peano-free barrier modules (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
`PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`). -/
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

/-! ## Section 3: Master Peano-Free Unconditional Hierarchical & Depth-Bounded `π`-Calculus Atlas -/

/-- **Master Peano-Free Hierarchical & Depth-Bounded `π`-Calculus Atlas
(`hierarchical_depth_bounded_pi_unconditional_atlas`):**
unites all three core pillars and all three cross-trunk bridges into a single unconditional theorem
**without** any Peano-arithmetic consistency hypothesis. -/
theorem hierarchical_depth_bounded_pi_unconditional_atlas :
    (type_of% depth_bounded_pi_calculus_core_synthesis) ∧
    (type_of% hierarchical_pi_type_forest_theorem_synthesis) ∧
    (type_of% depth_bounded_pi_forward_ideal_core_synthesis) ∧
    (type_of% bridge_mpw92_mobile_picalculus) ∧
    (type_of% bridge_wsts_mailbox_km69_minsky61) ∧
    (type_of% bridge_classical_and_bounded_arith_barriers) :=
  ⟨depth_bounded_pi_calculus_core_synthesis,
   hierarchical_pi_type_forest_theorem_synthesis,
   depth_bounded_pi_forward_ideal_core_synthesis,
   bridge_mpw92_mobile_picalculus,
   bridge_wsts_mailbox_km69_minsky61,
   bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`hierarchical_depth_bounded_pi_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`hierarchical_depth_bounded_pi_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem hierarchical_depth_bounded_pi_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% hierarchical_depth_bounded_pi_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hierarchical_depth_bounded_pi_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.HierarchicalDepthBoundedPiAtlas
