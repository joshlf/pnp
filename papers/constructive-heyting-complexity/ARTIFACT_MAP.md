# Artifact Correspondence Map

Every mathematical claim in `main.tex` maps 1-to-1 to a checked Lean 4 declaration in `PNP/*.lean` (`0` `sorry`s, `0` custom axioms; audited at `pnp@de14923` / `pnp-public@8b08469`). Standard axiom profiles below denote: `choice-free` = `[propext, Quot.sound]`, `classical` = `[propext, Classical.choice, Quot.sound]`.

| Paper Reference | Lean Module (`PNP/*.lean`) | Lean Declaration | Audited Axiom Profile |
| :--- | :--- | :--- | :--- |
| Definition 3.1 (`TextbookHA` vs `Heyting`) | `TextbookHAEquivalence` | `TextbookHA`, `textbookHA_iff_openHeyting`, `textbookHA_iff_heyting` | `classical` |
| Theorem 3.2 (Friedman $A$-Translation & Markov) | `Pi2AdviceVsSigma2Uniform`, `TextbookHAEquivalence` | `friedman_pi2_markov_rule`, `friedman_pi2_conservativity`, `textbookHA_pi2_conservativity`, `textbookHA_primrec_markov_and_conservativity` | `classical` |
| Theorem 3.3 (Kleene/Aczel Slash ED/DP) | `TextbookHAEquivalence`, `HeytingKleeneSlash` | `textbookHA_consistent`, `textbookHA_disjunction_property`, `textbookHA_numerical_existence`, `heyting_disjunction_property`, `heyting_numerical_existence` | `classical` |
| Theorem 3.4 (Computable LK2 Checker & `HA` Translator) | `ReifiedPartrec`, `ComputablePeanoProof`, `PrimitiveProofPredicate`, `NumericHeytingTranslation` | `checkProofBlueprint_eval_iff_proof`, `pa_checkProofBlueprint_iff_proof`, `pa_checkProofSigma_iff_proof`, `i08Convert_spec` | `classical` |
| Theorem 4.1 (`WordExpr`–`BinaryMachine` Equivalence) | `HeytingFPBinaryBridgeCore`, `HeytingFPBinaryBridge` | `IsCoreWordExpr`, `CorePolyTimeFn`, `BMPolyTimeFn`, `corePolyTimeFn_iff_bmPolyTimeFn` | `classical` |
| Definition 4.2 (`BMSearchIdeal` Heyting Algebra) | `HeytingFPBinaryBridge` | `BMSearchIdeal`, `BMSearchIdeal.searchMeet_le_iff_le_searchImpl`, `BMSearchIdeal.instHeytingAlgebra` | `classical` |
| Theorem 4.3 (Search-Lattice `IPC` Soundness & Failures) | `HeytingFPBinaryBridge`, `HeytingRefutationLattice` | `bm_ipc_sound_on_search_lattice`, `bm_lem_fails_on_search_lattice`, `bm_peirce_fails_on_search_lattice`, `ipc_sound_on_lj_and_heyting` | `classical` |
| Theorem 4.4 (Window Dichotomy & GST Embedding) | `HeytingFPBinaryBridge`, `HeytingRefutationLattice` | `bm_constructive_search_or_refute_window_dichotomy`, `bm_heyting_search_lattice_synthesis`, `satRefute_embeds_gst_refuter` | `classical` |
| Theorem 5.1 (Cook–Reckhow, Optimality, & Unprovable `UNSAT`) | `OptimalProofSystems`, `DAGResolutionWidthSize` | `inNP_coSatWord_iff_exists_polyBounded_verifier`, `inNP_unSatWord_iff_polyBounded_proofSystem`, `optimal_proofSystem_witnesses_coNP_Q4`, `certified_enumerator_optimal_for_certified`, `consistency_switched_verifier_unprovable_soundness`, `cookReckhow_dagRes_lower_bound` | `classical` |
| Theorem 5.2 (Bounded `KPT` vs Kreisel `NCI`) | `CoNPQuestionsAndKPT`, `KreiselNCI` | `kpt_bounded_student_teacher_extraction` (`choice-free`), `kpt_unbounded_defeats_any_fixed_round_bound`, `kpt_finite_bound_essential`, `obstructionOracleController_range_true_but_pa_uncertifiable` | `choice-free` / `classical` |
| Theorem 5.3 (Same-Oracle `O05`–`O09` Independence) | `OracleCounterexample`, `OraclePhysicalTransducer` | `hasOracleTableauTransducer`, `inPA_satBool_iff`, `o07_simultaneous_q1_q4_failure`, `o07_class_collapse_counterexample`, `o08_extensional_equality_separation`, `no_uniform_class_collapsing_solver_unconditional` | `classical` |
| Theorem 5.4 (Physical Two-Tape Bit-Length `PPP^O` Separation) | `PhysicalTMPrimitives`–`PhysicalTMArithmetizedTFNP` | `vCodeTMPPP`, `patchTMWordCode`, `tm_bitLength_tfnp_q4_unconditional`, `tm_bitLength_tfnp_q1_iff_clock_extraction`, `tm_bitLength_ppp_switched_separation` | `classical` |

## Excluded Legacy Modules & Scoped Caveats

- **Excluded legacy modules:** `TFNPUniversalQ4.lean` (unit-cost numeric-magnitude `OracleRAM`) and `HeytingRefutationLattice.switched_tfnp_heyting_bridge` are excluded from the physical-machine narrative; Section 3 of `Pi2AdviceVsSigma2Uniform.lean` (`switchedAdvicePi`) is excluded as a synthetic advice predicate.
- **Scoped encodings:** `IsCoreWordExpr` excludes `.callBounded`/`.simBinary`/`.simZeroRAM`, `bmEncodeImplCand` encodes clock coefficient `c` in unary `1^c`, `OraclePhysicalTransducer` and `PhysicalTM*` use a custom 2-tape `OracleTapeMachine` (not Mathlib `OracleTM2`), and standard-model switched-oracle bounds assume `Entailment.Consistent Peano`.
