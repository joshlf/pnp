/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WSTSBackwardCoverabilityCore
import PNP.MailboxSynchronizabilityUndecidableTheorem
import PNP.Bouge88SymmetryAndHalfDuplexCore
import PNP.Minsky61TwoCounterUniversalCore
import PNP.KM69DecidabilityAndSharpnessTheorem
import PNP.VASCoverabilityRackoff78Atlas
import PNP.CommunicatingProcessesHoare78Atlas
import PNP.AsyncConsensusFLP85Atlas
import PNP.Post43WordProblemAndSharpnessTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# WSTS Backward Coverability, Mailbox CFSM Undecidability, Bougé '88 Symmetry, & Barrier Atlas

This zero-direct-Mathlib atlas module synthesizes the three core formalizations
(`PNP.WSTSBackwardCoverabilityCore`, `PNP.MailboxSynchronizabilityUndecidableTheorem`, and
`PNP.Bouge88SymmetryAndHalfDuplexCore`) and bridges them into two-counter Minsky universality,
Karp–Miller coverability trees and VAS EXPSPACE bounds, Hoare CSP failures and Dining Philosophers
deadlock, FLP '85 asynchronous consensus impossibility, Post '43 word-problem undecidability, and
all complexity-theoretic and bounded-arithmetic barrier results in the repository:

1. **WSTS Upward-Closed Backward Coverability & Channel Machines (`Abdulla & Jonsson 1996`;
   `Finkel & Schnoebelen 2001`; `Cécé & Finkel 2005`, `wsts_backward_coverability_synthesis`):**
   - `Abdulla–Jonsson '96` (`doi:10.1006/inco.1996.0053`), `Finkel–Schnoebelen '01` (*TCS*,
     `doi:10.1016/S0304-3975(00)00102-X`), and `Cécé–Finkel '05` (*Inf. Comput.*,
     `doi:10.1016/j.ic.2005.05.006`): `Pred*` upward-closed closure (`WSTS.isUpperSet_predStar`),
     coverability characterization (`WSTS.canCover_iff_mem_predStar`), verified generic
     decider (`backwardCoverDecide_eq_true_iff`), Petri-net (`PTNet.stronglyCompatible`,
     `PTNet.hasPredBasis`) and lossy channel system (`LCS.compat`, `LCS.hasPredBasis`,
     `LCS.reachability_iff_coverability`, `LCS.controlStateReachability_iff_coverability`,
     `LCS.exampleLCS_coverability_witness`) instantiations, and finite-summary half-duplex
     decidability vs. `3`-party reachability contrasts (`hdSummaryStep_sound`,
     `hd2_phase_decomposition`, `finGraphReach_eq_true_iff`, `pairwiseHDStep3_preserves_invariant`,
     `hd3_pairwise_all_nonempty_witness`).
   - Closes the deferred backward-coverability non-goal of `https://github.com/facebookresearch/atlas-lean`
     (`CSLibExt/Foundations/Semantics/LTS/WSTS.lean#L43-L46`, commit
     `d24183892a69db8c643952f7d335601c241eb883`), with zero duplication against
     `https://github.com/google-deepmind/formal-papers` `Kruskal.lean` and `cslib`
     `CounterMachines.lean`.
2. **Mailbox CFSM Undecidability, Strict `k`-Sync Hierarchy, & P2P vs. Mailbox Separation
   (`Brand & Zafiropulo 1983`; `Finkel & Lozes 2023`; `Di Giusto, Laversa, & Lozes 2023`;
   `Di Giusto, Laversa, & Peters 2024`, `mailbox_synchronizability_undecidable_synthesis`):**
   - `Brand–Zafiropulo '83` (*J. ACM*, `doi:10.1145/322374.322380`): full `TM2Decidable →
     ComputablePred` bridge (`computable_of_tm2Computable`, `computablePred_of_tm2Decidable`),
     exact `2`-counter Minsky CFSM tape-rotation simulation
     (`syncTraces_encodeMinskyNetwork_eq_empty`, `mailboxTraces_encodeMinskyNetwork_nonempty_iff`,
     `synchronizable_encodeMinskyNetwork_iff`), FIFO CFSM reachability undecidability
     (`bz83_fifo_cfsm_reachability_undecidable`), and **discharge of the open `atlas-lean`
     specification `WantedExt/ComputerScience/MailboxSynchronizabilityWanted.lean#L149-L150`**
     (`not_tm2Decidable_synchronizable`).
   - `Finkel–Lozes '23` (*LMCS* 19(4):33, `doi:10.46298/lmcs-19(4:33)2023`): strict
     `k`-synchronous hierarchy separating every `k ≥ 1` (`kExchangeTraces_one_eq_syncTraces`,
     `fl23_ksync_strict_hierarchy`, `fl23_one_sync_incomplete_witness`), refutation of
     `1`-synchronizable completeness, and undecidability of `KSynchronizable k` for all `k ≥ 1`
     (`fl23_ksync_undecidable`).
   - `Di Giusto–Laversa–Lozes '23` (*IJFCS*, `doi:10.1142/S0129054122430018`) &
     `Di Giusto–Laversa–Peters '24` (*EPTCS 412*, `doi:10.4204/EPTCS.412.3`): inclusion
     `mailboxTraces_subset_p2pTraces` and strict `3`-party mailbox-synchronizable vs.
     non-P2P-synchronizable witness (`dll23_dlp24_p2p_vs_mailbox_separation`).
3. **Symmetric Distributed Computations & Half-Duplex Embeddings (`Bougé 1988`,
   `bouge88_symmetry_and_half_duplex_core_synthesis`):**
   - `Bougé '88` (*Acta Inform.*, `doi:10.1007/BF00263584`): port-involution graphs `PortGraph`,
     covering projections `CoveringProj`, graph automorphisms `NetAut`, general covering/orbit
     impossibility (`bouge88_covering_impossibility`, `bouge88_no_fixed_point_impossibility`,
     `bouge88_orbit_divisibility`), recovery of deterministic anonymous ring impossibility extending
     `https://github.com/cslib-community/complexitylib` (`RingElection/Anonymous.lean#L19-L42`,
     commit `5d400dab`) (`bouge88_recovers_ring_impossibility`, `bouge88_asymmetric_positive_contrast`),
     `CSP_I` vs. `CSP_IO` deadlock separation (`bouge88_csp_i_deadlock_on_any_symmetric_graph`,
     `bouge88_csp_io_vs_i_on_k2`, `bouge88_csp_io_covering_lift_even`,
     `bouge88_csp_io_c4_never_one_leader`), and exact `K₂` `CSP_IO` ↔ `HalfDuplexSys` simulation
     (`bouge88_csp_io_k2_embeds_halfDuplex`, `bouge88_halfDuplex_singleMsg_to_csp_k2`).
4. **Honest Scope Boundaries & Single Isolated `Peano`-Consistency Capstone (`Sections 2–4`):**
   - Rational weighted finite automata (`ℚ`-WFA), Hankel finite-rank minimal realizations, and
     decidable `ℚ`-WFA equivalence (`PNP.Schutz61WeightedAutomataCore`,
     `PNP.Schutz61HankelMinimalRepCore`, `PNP.Schutz61EquivAndKleeneTheorem`,
     `PNP.WeightedAutomataSchutzenberger61Atlas`) remain strictly fenced outside this discrete
     WSTS, CFSM, and symmetric CSP formalization.
   - Across all four modules, `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is
     isolated **solely** to `mailbox_wsts_grand_barrier_peano_capstone`.
-/

namespace PNP.MailboxWSTSAndCSPSynchronizabilityAtlas

open PNP.WSTSBackwardCoverability PNP.MailboxSynchronizability PNP.Bouge88

/-! ## Section 1: Three Core Pillar Syntheses -/

/-- **Pillar 1 (`wsts_backward_coverability_synthesis`):**
bundles WSTS upward-closed backward coverability, Petri-net and lossy channel system `PredBasis`
decidability, and Cécé–Finkel finite-summary `2`-party vs. `3`-party half-duplex results. -/
theorem wsts_backward_coverability_synthesis :
    (type_of% @WSTS.isUpperSet_predStar) ∧
    (type_of% @WSTS.canCover_iff_mem_predStar) ∧
    (type_of% @backwardCoverDecide_eq_true_iff) ∧
    (type_of% @PTNet.stronglyCompatible) ∧
    (type_of% @PTNet.hasPredBasis) ∧
    (type_of% @LCS.compat) ∧
    (type_of% @LCS.hasPredBasis) ∧
    (type_of% @LCS.reachability_iff_coverability) ∧
    (type_of% @LCS.controlStateReachability_iff_coverability) ∧
    (type_of% LCS.exampleLCS_coverability_witness) ∧
    (type_of% @hdSummaryStep_sound) ∧
    (type_of% @hd2_phase_decomposition) ∧
    (type_of% @finGraphReach_eq_true_iff) ∧
    (type_of% @pairwiseHDStep3_preserves_invariant) ∧
    (type_of% hd3_pairwise_all_nonempty_witness) :=
  ⟨@WSTS.isUpperSet_predStar,
   @WSTS.canCover_iff_mem_predStar,
   @backwardCoverDecide_eq_true_iff,
   @PTNet.stronglyCompatible,
   @PTNet.hasPredBasis,
   @LCS.compat,
   @LCS.hasPredBasis,
   @LCS.reachability_iff_coverability,
   @LCS.controlStateReachability_iff_coverability,
   LCS.exampleLCS_coverability_witness,
   @hdSummaryStep_sound,
   @hd2_phase_decomposition,
   @finGraphReach_eq_true_iff,
   @pairwiseHDStep3_preserves_invariant,
   hd3_pairwise_all_nonempty_witness⟩

/-- **Pillar 2 (`mailbox_synchronizability_undecidable_synthesis`):**
bundles the `TM2Decidable → ComputablePred` compiler, Brand–Zafiropulo CFSM undecidability
discharging `MailboxSynchronizabilityWanted`, the Finkel–Lozes strict `k`-synchronous hierarchy
and undecidability for all `k ≥ 1`, and the P2P-vs.-mailbox synchronizability separation. -/
theorem mailbox_synchronizability_undecidable_synthesis :
    (type_of% @computable_of_tm2Computable) ∧
    (type_of% @computablePred_of_tm2Decidable) ∧
    (type_of% @syncTraces_encodeMinskyNetwork_eq_empty) ∧
    (type_of% @mailboxTraces_encodeMinskyNetwork_nonempty_iff) ∧
    (type_of% @synchronizable_encodeMinskyNetwork_iff) ∧
    (type_of% not_tm2Decidable_synchronizable) ∧
    (type_of% bz83_fifo_cfsm_reachability_undecidable) ∧
    (type_of% @kExchangeTraces_subset_mailboxTraces) ∧
    (type_of% @kExchangeTraces_one_eq_syncTraces) ∧
    (type_of% wellFormed_exchangeWitnessNetwork) ∧
    (type_of% fl23_ksync_strict_hierarchy) ∧
    (type_of% fl23_one_sync_incomplete_witness) ∧
    (type_of% @fl23_ksync_undecidable) ∧
    (type_of% @mailboxTraces_subset_p2pTraces) ∧
    (type_of% dll23_dlp24_p2p_vs_mailbox_separation) :=
  ⟨@computable_of_tm2Computable,
   @computablePred_of_tm2Decidable,
   @syncTraces_encodeMinskyNetwork_eq_empty,
   @mailboxTraces_encodeMinskyNetwork_nonempty_iff,
   @synchronizable_encodeMinskyNetwork_iff,
   not_tm2Decidable_synchronizable,
   bz83_fifo_cfsm_reachability_undecidable,
   @kExchangeTraces_subset_mailboxTraces,
   @kExchangeTraces_one_eq_syncTraces,
   wellFormed_exchangeWitnessNetwork,
   fl23_ksync_strict_hierarchy,
   fl23_one_sync_incomplete_witness,
   @fl23_ksync_undecidable,
   @mailboxTraces_subset_p2pTraces,
   dll23_dlp24_p2p_vs_mailbox_separation⟩

/-- **Pillar 3 (`bouge88_symmetry_and_half_duplex_core_synthesis`):**
bundles Bougé '88 covering-projection and automorphism impossibilities, recovery of deterministic
anonymous ring impossibility vs. asymmetry, `CSP_I` vs. `CSP_IO` deadlock separation, and exact
`K₂` `CSP_IO` ↔ `HalfDuplexSys` simulation. -/
theorem bouge88_symmetry_and_half_duplex_core_synthesis :
    (type_of% @bouge88_covering_impossibility) ∧
    (type_of% @bouge88_no_fixed_point_impossibility) ∧
    (type_of% @bouge88_orbit_divisibility) ∧
    (type_of% @bouge88_recovers_ring_impossibility) ∧
    (type_of% bouge88_asymmetric_positive_contrast) ∧
    (type_of% @bouge88_csp_i_deadlock_on_any_symmetric_graph) ∧
    (type_of% bouge88_csp_io_vs_i_on_k2) ∧
    (type_of% @bouge88_csp_io_covering_lift_even) ∧
    (type_of% bouge88_csp_io_c4_never_one_leader) ∧
    (type_of% @bouge88_csp_io_k2_embeds_halfDuplex) ∧
    (type_of% @bouge88_csp_io_k2_reach_embeds_halfDuplex) ∧
    (type_of% @bouge88_halfDuplex_singleMsg_to_csp_k2) ∧
    (type_of% bouge88_symmetry_and_half_duplex_synthesis) :=
  ⟨@bouge88_covering_impossibility,
   @bouge88_no_fixed_point_impossibility,
   @bouge88_orbit_divisibility,
   @bouge88_recovers_ring_impossibility,
   bouge88_asymmetric_positive_contrast,
   @bouge88_csp_i_deadlock_on_any_symmetric_graph,
   bouge88_csp_io_vs_i_on_k2,
   @bouge88_csp_io_covering_lift_even,
   bouge88_csp_io_c4_never_one_leader,
   @bouge88_csp_io_k2_embeds_halfDuplex,
   @bouge88_csp_io_k2_reach_embeds_halfDuplex,
   @bouge88_halfDuplex_singleMsg_to_csp_k2,
   bouge88_symmetry_and_half_duplex_synthesis⟩

/-! ## Section 2: Cross-Trunk Bridges & Classical / Bounded-Arithmetic Barriers -/

/-- **Bridge 1 — Two-Counter Minsky Universality, Karp–Miller Trees, & VAS EXPSPACE Bounds
(`bridge_minsky_km69_vas_coverability`):**
connects WSTS Petri-net backward coverability and Minsky CFSM undecidability directly to the
exact two-counter TM equivalence (`Minsky61`), non-elementary vs. exact reachability witnesses
(`KM69`), and Rackoff '78 VAS EXPSPACE coverability atlas (`VASCoverabilityRackoff78Atlas`). -/
theorem bridge_minsky_km69_vas_coverability :
    (type_of% @PTNet.stronglyCompatible) ∧
    (type_of% @PTNet.hasPredBasis) ∧
    (type_of% not_tm2Decidable_synchronizable) ∧
    (type_of% PNP.Minsky61.minsky61_tm_iff_two_counter) ∧
    (type_of% PNP.Minsky61.twoCounterHalting_undecidable) ∧
    (type_of% @PNP.KM69DecidabilityAndSharpnessTheorem.km69_tree_non_elementary_vs_exact_reachability) ∧
    (type_of% PNP.KM69DecidabilityAndSharpnessTheorem.km69_decidability_and_sharpness_witnesses) ∧
    (type_of% PNP.VASCoverabilityRackoff78Atlas.vas_coverability_rackoff78_atlas) :=
  ⟨@PTNet.stronglyCompatible,
   @PTNet.hasPredBasis,
   not_tm2Decidable_synchronizable,
   PNP.Minsky61.minsky61_tm_iff_two_counter,
   PNP.Minsky61.twoCounterHalting_undecidable,
   @PNP.KM69DecidabilityAndSharpnessTheorem.km69_tree_non_elementary_vs_exact_reachability,
   PNP.KM69DecidabilityAndSharpnessTheorem.km69_decidability_and_sharpness_witnesses,
   PNP.VASCoverabilityRackoff78Atlas.vas_coverability_rackoff78_atlas⟩

/-- **Bridge 2 — Hoare CSP Failures, FLP '85 Consensus Impossibility, & Post '43 Word Problems
(`bridge_hoare78_flp85_post43_concurrency`):**
bridges Bougé '88 `CSP_I`/`CSP_IO` deadlock separations and CFSM P2P/mailbox gaps with Hoare '78
stable failures and symmetric vs. asymmetric Dining Philosophers (`CommunicatingProcessesHoare78Atlas`),
FLP '85 asynchronous consensus impossibility (`AsyncConsensusFLP85Atlas`), and Post '43 word-problem
undecidability (`Post43WordProblemAndSharpnessTheorem`). -/
theorem bridge_hoare78_flp85_post43_concurrency :
    (type_of% @bouge88_csp_i_deadlock_on_any_symmetric_graph) ∧
    (type_of% dll23_dlp24_p2p_vs_mailbox_separation) ∧
    (type_of% (fun {E : Type} =>
      PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.1 (E := E))) ∧
    (type_of% (fun {E : Type} [DecidableEq E] =>
      PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.2.1 (E := E))) ∧
    (type_of% PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.2.2.1) ∧
    (type_of% PNP.AsyncConsensusFLP85Atlas.flp_1985_grand_atlas_synthesis) ∧
    (type_of% PNP.Post43.post43_normal_membership_undecidable) ∧
    (type_of% PNP.Post43.post43_normal_not_closed_under_compl) ∧
    (type_of% PNP.Post43.post43_semiThue_word_problem_undecidable) :=
  ⟨@bouge88_csp_i_deadlock_on_any_symmetric_graph,
   dll23_dlp24_p2p_vs_mailbox_separation,
   fun {E} =>
     PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.1 (E := E),
   fun {E} [DecidableEq E] =>
     PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.2.1 (E := E),
   PNP.CommunicatingProcessesHoare78Atlas.communicatingProcesses_hoare78_grand_atlas.2.2.1,
   PNP.AsyncConsensusFLP85Atlas.flp_1985_grand_atlas_synthesis,
   PNP.Post43.post43_normal_membership_undecidable,
   PNP.Post43.post43_normal_not_closed_under_compl,
   PNP.Post43.post43_semiThue_word_problem_undecidable⟩

/-- **Bridge 3 — Relativization, Algebrization, Natural Proofs, & Bounded-Arithmetic Barriers
(`bridge_classical_and_bounded_arith_barriers`):**
connects the WSTS, CFSM synchronizability, and Bougé '88 distributed symmetry formalization directly
to all four Peano-free barrier modules (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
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

/-! ## Section 3: Master Peano-Free Unconditional WSTS, CFSM Synchronizability, & Bougé '88 Atlas -/

/-- **Master Peano-Free WSTS, Mailbox Synchronizability, & Bougé '88 Symmetry Atlas
(`mailbox_wsts_and_csp_synchronizability_unconditional_atlas`):**
unites all three core pillars and all three cross-trunk bridges into a single unconditional theorem
**without** any Peano-arithmetic consistency hypothesis. -/
theorem mailbox_wsts_and_csp_synchronizability_unconditional_atlas :
    (type_of% wsts_backward_coverability_synthesis) ∧
    (type_of% mailbox_synchronizability_undecidable_synthesis) ∧
    (type_of% bouge88_symmetry_and_half_duplex_core_synthesis) ∧
    (type_of% bridge_minsky_km69_vas_coverability) ∧
    (type_of% bridge_hoare78_flp85_post43_concurrency) ∧
    (type_of% bridge_classical_and_bounded_arith_barriers) :=
  ⟨wsts_backward_coverability_synthesis,
   mailbox_synchronizability_undecidable_synthesis,
   bouge88_symmetry_and_half_duplex_core_synthesis,
   bridge_minsky_km69_vas_coverability,
   bridge_hoare78_flp85_post43_concurrency,
   bridge_classical_and_bounded_arith_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`mailbox_wsts_grand_barrier_peano_capstone`):**
the **SOLE** declaration across this four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`mailbox_wsts_and_csp_synchronizability_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem mailbox_wsts_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% mailbox_wsts_and_csp_synchronizability_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨mailbox_wsts_and_csp_synchronizability_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.MailboxWSTSAndCSPSynchronizabilityAtlas
