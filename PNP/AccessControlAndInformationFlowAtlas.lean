/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HRU76SafetyAndTakeGrantLinearCore
import PNP.VolpanoSmith97TSNINoninterferenceCore
import PNP.MSZ06RobustDeclassificationTheorem
import PNP.Rice53RicesTheoremCore
import PNP.HoareCompletenessCook78Atlas
import PNP.ParallelHoareOwickiGries76Atlas
import PNP.GuardedCommandsDijkstra75Atlas
import PNP.ABNP22SecretSharingMonotoneRealBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Access Control, Noninterference, Robust Declassification & Complexity Barriers Atlas

Cross-cutting synthesis uniting all three Wave 51 Access Control & Information-Flow cores with
live formalizations across the repository:
1. **Access Control Safety & Linear Take–Grant (`PNP.HRU76SafetyAndTakeGrantLinearCore`):**
   `Harrison–Ruzzo–Ullman '76` (`doi:10.1145/360303.360333`) safety undecidability discharging
   `HRUSafetyUndecidabilityWanted.lean`, mono-operational decidability collapse, `EnterOnly`
   `NP`-completeness, `Lipton–Snyder '77` (`doi:10.1145/322017.322025`), `Snyder '81`
   (`doi:10.1109/TC.1981.1675753`), and `Bishop '95/'96` (`doi:10.3233/JCS-1994/1995-3405`,
   `doi:10.3233/JCS-1996-4404`) closing `TakeGrant.lean#L33` with explicit `.create` transfers,
   alongside `BellLaPadula`, `LatticeBased`, and `RBAC0`.
2. **Termination-Sensitive Noninterference (`PNP.VolpanoSmith97TSNINoninterferenceCore`):**
   `Volpano–Irvine–Smith '96` (`doi:10.3233/JCS-1996-42-304`) and `Volpano–Smith '97`
   (`doi:10.1109/CSFW.1997.596807`) discharging `TerminationSensitiveNoninterferenceWanted.lean`,
   plus `TINI \ TSNI` witness and `Rushby '92` unwinding.
3. **Robust Declassification & Delimited Release (`PNP.MSZ06RobustDeclassificationTheorem`):**
   `Zdancewic–Myers '01` (`doi:10.1109/CSFW.2001.930133`), `Sabelfeld–Myers '03`
   (`doi:10.1109/JSAC.2002.806121`), `Myers–Sabelfeld–Zdancewic '06`
   (`doi:10.3233/JCS-2006-14203`), and `Askarov–Sabelfeld '07` (`doi:10.1109/SP.2007.22`)
   discharging `RobustDeclassificationWanted.lean`, plus delimited release, attacker knowledge,
   location-trace compatibility, observational determinism, and output noninterference.
4. **Live Program-Logic, Span-Program & Barrier Bridges:**
   Unconditional bridges to `PNP.Rice53`, `PNP.HoareCompletenessCook78Atlas`,
   `PNP.ParallelHoareOwickiGries76Atlas`, `PNP.Dijkstra75.Atlas`,
   `PNP.ABNP22SecretSharingMonotoneRealBridge`, and all four Peano-free complexity barriers,
   with one isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.
-/

set_option autoImplicit false

namespace PNP.AccessControlAndInformationFlowAtlas

/-! ## Section 1: Access-Control Safety, Noninterference & Robust Declassification Core Atlas -/

/-- **Access-Control Core Synthesis:**
Packages HRU '76 safety undecidability (`not_tm2Decidable_safety`), mono-operational decidability,
finite-domain `EnterOnly` `NP`-completeness (`enterOnly_npVerifier` and
`threeSAT_to_enterOnly_red`), the `TakeGrant.lean#L33` linear `O(|V| + |E|)` island–bridge
theorem exercising `.create` (`canShare_iff_islandBridge`, `tgBFS_work_le`,
`subjectGraph_canShare_iff_tgBFS`), Bishop '95/'96 de facto/conspiracy/separation witnesses, and
Bell–LaPadula / Lattice / RBAC0 soundness. -/
theorem access_control_hru_takegrant_models_atlas :
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.not_tm2Decidable_safety) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.monoOp_unsafe_iff_finite_domain) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnly_bounded_reach) ∧
    (Nonempty
      (PNP.GJS76PlanarAndDegreeGraphCore.NPVerifier
        PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnlyUnsafeLang) ∧
      Nonempty (PNP.Fortune79.PolyManyOneRed
        PNP.GJS76PlanarAndDegreeGraphCore.threeSATLang
        PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnlyUnsafeLang)) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.take_reverse_via_create) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.grant_reverse_via_create) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.canShare_iff_islandBridge) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgBFS_work_le) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.subjectGraph_canShare_iff_tgBFS) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.deFacto_sound_of_deJure) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.take_grant_conspiracy_create_witness) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.take_take_nonsubject_not_share_witness) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.blp_tranquility_safety) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.latticeBased_specializes_blp) ∧
    (type_of% @PNP.HRU76SafetyAndTakeGrantLinearCore.rbac0_session_access_sound) :=
  ⟨@PNP.HRU76SafetyAndTakeGrantLinearCore.not_tm2Decidable_safety,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.monoOp_unsafe_iff_finite_domain,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnly_bounded_reach,
   ⟨⟨PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnly_npVerifier⟩,
    ⟨PNP.HRU76SafetyAndTakeGrantLinearCore.threeSAT_to_enterOnly_red⟩⟩,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.take_reverse_via_create,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.grant_reverse_via_create,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.canShare_iff_islandBridge,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgBFS_work_le,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.subjectGraph_canShare_iff_tgBFS,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.deFacto_sound_of_deJure,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.take_grant_conspiracy_create_witness,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.take_take_nonsubject_not_share_witness,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.blp_tranquility_safety,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.latticeBased_specializes_blp,
   @PNP.HRU76SafetyAndTakeGrantLinearCore.rbac0_session_access_sound⟩

/-- **Information-Flow Core Synthesis (`VS '96/'97`, `Rushby '92`, `ZM '01`, `SM '03`, `MSZ '06`, `AS '07`):**
Combines termination-sensitive noninterference soundness, poset generalization, `TINI \ TSNI`
separation witnesses, Rushby unwinding, robust declassification (`robustDeclassification` and
`robust_of_typed`), fair-attack laundering separation witnesses, delimited release, gradual
release, location-trace compatibility, observational determinism, and output noninterference. -/
theorem information_flow_tsni_and_robust_declassification_atlas :
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.TerminationSensitive.termination_sensitive_noninterference) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.tini_of_vis96_typed) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.poset_tini_sound) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.loopLeakProg_tini_not_tsni) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.branchLoopLeakProg_tini_not_tsni) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.DomainMachine.rushby_unwinding) ∧
    (type_of% @PNP.VolpanoSmith97TSNINoninterferenceCore.tsni_induces_unwinding_equiv) ∧
    (Nonempty (type_of% @PNP.MSZ06RobustDeclassificationTheorem.robustDeclassification.{0, 0})) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.robust_of_typed) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.expr_laundering_not_robust) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.cf_laundering_not_robust) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.secret_hole_not_robust) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_of_noninterference) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_separates_noninterference) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_of_typed) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.AttackerKnowledge.gradual_release_prefix_knowledge) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.AttackerKnowledge.gradual_release_nonrelease_invariant) ∧
    (type_of%
      @PNP.MSZ06RobustDeclassificationTheorem.LocationTraceCompatibility.locationTraceCompatible_of_highStutter) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.ObservationalDeterminism.obsDeterministic_of_weakIndist) ∧
    (type_of% @PNP.MSZ06RobustDeclassificationTheorem.OutputNoninterference.outputNoninterfering_of_robust_closed) :=
  ⟨@PNP.VolpanoSmith97TSNINoninterferenceCore.TerminationSensitive.termination_sensitive_noninterference,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.tini_of_vis96_typed,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.poset_tini_sound,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.loopLeakProg_tini_not_tsni,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.branchLoopLeakProg_tini_not_tsni,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.DomainMachine.rushby_unwinding,
   @PNP.VolpanoSmith97TSNINoninterferenceCore.tsni_induces_unwinding_equiv,
   ⟨@PNP.MSZ06RobustDeclassificationTheorem.robustDeclassification.{0, 0}⟩,
   @PNP.MSZ06RobustDeclassificationTheorem.robust_of_typed,
   @PNP.MSZ06RobustDeclassificationTheorem.expr_laundering_not_robust,
   @PNP.MSZ06RobustDeclassificationTheorem.cf_laundering_not_robust,
   @PNP.MSZ06RobustDeclassificationTheorem.secret_hole_not_robust,
   @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_of_noninterference,
   @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_separates_noninterference,
   @PNP.MSZ06RobustDeclassificationTheorem.DelimitedRelease.delimitedRelease_of_typed,
   @PNP.MSZ06RobustDeclassificationTheorem.AttackerKnowledge.gradual_release_prefix_knowledge,
   @PNP.MSZ06RobustDeclassificationTheorem.AttackerKnowledge.gradual_release_nonrelease_invariant,
   @PNP.MSZ06RobustDeclassificationTheorem.LocationTraceCompatibility.locationTraceCompatible_of_highStutter,
   @PNP.MSZ06RobustDeclassificationTheorem.ObservationalDeterminism.obsDeterministic_of_weakIndist,
   @PNP.MSZ06RobustDeclassificationTheorem.OutputNoninterference.outputNoninterfering_of_robust_closed⟩

/-! ## Section 2: Bridges to Computability, Program Logics, Secret Sharing & Peano-Free Barriers -/

/-- **Program-Logic & Span-Program Bridge (`Rice '53`, `Cook '78`, `Owicki–Gries '76`, `Dijkstra '75`, `ABNP '22`):**
Links HRU undecidability (`K_not_computable`), sequential Hoare completeness & Peano oracle
incompleteness, parallel Owicki–Gries interference-freedom & await atomicity, Dijkstra weakest
preconditions & demonic choice, and unconditional secret-sharing/span-program separations
into one Peano-free semantic verification bridge. -/
theorem semantics_computability_and_secret_sharing_bridge :
    (¬ ComputablePred PNP.Rice53.K ∧
      (type_of% @PNP.Rice53.rice53_rices_theorem_sets) ∧
      (type_of% @PNP.Rice53.rice53_rices_theorem_fns)) ∧
    (type_of% @PNP.HoareCompletenessCook78Atlas.cook78_hoare_completeness_grand_atlas_synthesis) ∧
    (type_of% @PNP.ParallelHoareOwickiGries76Atlas.parallelHoare_owickiGries76_grand_atlas) ∧
    (type_of% @PNP.Dijkstra75.Atlas.dijkstra75_guarded_commands_grand_atlas_synthesis) ∧
    (type_of% @PNP.ABNP22SecretSharingMonotoneRealBridge.kw93_beimelWeinreb_abnp22_unconditional_atlas) :=
  ⟨⟨PNP.Rice53.K_not_computable,
    @PNP.Rice53.rice53_rices_theorem_sets,
    @PNP.Rice53.rice53_rices_theorem_fns⟩,
   @PNP.HoareCompletenessCook78Atlas.cook78_hoare_completeness_grand_atlas_synthesis,
   @PNP.ParallelHoareOwickiGries76Atlas.parallelHoare_owickiGries76_grand_atlas,
   @PNP.Dijkstra75.Atlas.dijkstra75_guarded_commands_grand_atlas_synthesis,
   @PNP.ABNP22SecretSharingMonotoneRealBridge.kw93_beimelWeinreb_abnp22_unconditional_atlas⟩

/-- **Peano-Free Four-Barrier Atlas (`Relativization`, `Natural Proofs`, `Algebrization`, `V⁰/VTC⁰/VNC¹`):**
Pairs the three Wave 51 access-control/information-flow cores and semantic verification bridges
with all four unconditionally proved (Peano-free) complexity-barrier formulations across the
repository (`three_barriers_p_vs_np_synthesis`, `switchedHardTable_collapses_iff`,
`v0_vtc0_vnc1_unconditional_witnessing_contrast`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`unconditional_constructive_separations_choice_free`, and `seven_way_not_inP_satWord_equivalence`). -/
theorem access_ifc_peano_free_barriers_atlas :
    (type_of% @access_control_hru_takegrant_models_atlas) ∧
    (type_of% @information_flow_tsni_and_robust_declassification_atlas) ∧
    (type_of% @semantics_computability_and_secret_sharing_bridge) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨@access_control_hru_takegrant_models_atlas,
   @information_flow_tsni_and_robust_declassification_atlas,
   @semantics_computability_and_secret_sharing_bridge,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-! ## Section 3: Isolated `Consistent Peano` Grand Barrier Capstone -/

/-- **Isolated `[FFL.Entailment.Consistent Peano]` Access-Control, IFC & Four-Barrier Capstone:**
Unites the complete Peano-free access-control, noninterference, robust-declassification, program-logic,
and four-barrier synthesis with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
and `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` under the isolated
consistency hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem access_control_ifc_and_four_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @access_ifc_peano_free_barriers_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample) :=
  ⟨@access_ifc_peano_free_barriers_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.AccessControlAndInformationFlowAtlas
