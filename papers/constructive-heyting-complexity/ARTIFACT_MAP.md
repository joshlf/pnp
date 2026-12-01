# Artifact Correspondence Map

> *Authored by an AI agent acting on joshlf's behalf.*

Every mathematical claim in `main.tex` maps 1-to-1 to a kernel-checked Lean 4 declaration in `PNP/*.lean` (`37` modules, `91,858` LoC, `18,044` declarations, `10,596` exported, `3,715` zero-axiom `#[]`, `11,344` choice-free [`62.87%`], `17,906` computable [`99.24%`], `138` `noncomputable`, `0` `sorry`s, `0` custom axioms; audited in Lean `v4.34.0` at commit `6dbc75d` of `https://github.com/joshlf/pnp`). Standard axiom profiles below denote: `propext` = `[propext]`, `choice-free` = `[propext, Quot.sound]`, `classical` = `[propext, Classical.choice, Quot.sound]`.

## Claim-to-Declaration Correspondence

| Paper Reference | Lean Module (`PNP/*.lean`) | Lean Declaration | Audited Axiom Profile |
| :--- | :--- | :--- | :--- |
| Definition 3.1 (`TextbookHA` vs `Heyting`) | `TextbookHAEquivalence` | `TextbookHA`, `textbookHA_iff_openHeyting`, `textbookHA_iff_heyting` | `classical` |
| Theorem 3.2 (Friedman $A$-Translation & Markov) | `Pi2AdviceVsSigma2Uniform`, `TextbookHAEquivalence` | `friedman_pi2_markov_rule`, `friedman_pi2_conservativity`, `textbookHA_pi2_conservativity`, `textbookHA_primrec_markov_and_conservativity` | `classical` |
| Theorem 3.3 (Kleene/Aczel Slash ED/DP) | `TextbookHAEquivalence`, `HeytingKleeneSlash` | `textbookHA_consistent`, `textbookHA_disjunction_property`, `textbookHA_numerical_existence`, `heyting_disjunction_property`, `heyting_numerical_existence` | `classical` |
| Theorem 3.4 (Computable LK2 Checker & `HA` Translator) | `ReifiedPartrec`, `ComputablePeanoProof`, `PrimitiveProofPredicate`, `NumericHeytingTranslation` | `checkProofBlueprint_eval_iff_proof`, `pa_checkProofBlueprint_iff_proof`, `pa_checkProofSigma_iff_proof`, `i08Convert_spec` | `classical` |
| Definition 4.1 (`IS12Gen`, `S12Full`, & Normal Form) | `IntuitionisticS12Core` | `IS12Gen`, `IS12Full`, `IS12Feas`, `IS12FreeCutFree`, `IS12NN`, `S12Full`, `is12_sound`, `is12_consistent`, `is12_embeds_in_s12`, `is12_free_cut_free_iff_normal_form`, `s12_full_proves_lem`, `is12_proves_double_negated_lem` | `propext` / `choice-free` |
| Theorem 4.2 (`IS¹₂` `PV₁`-Realizability & `FP` Witnessing) | `IS12PolyTimeWitnessing` | `Rz`, `is12_feasible_realizability`, `is12_feasible_existence_property`, `is12_sigma1b_witnessing_in_fp`, `is12_feasible_disjunction_property`, `is12_normal_form_existence_property`, `concrete_pind_realizer_computes_identity` | `classical` |
| Theorem 4.3 (Gödel–Gentzen & Friedman Conservativity) | `FriedmanS12ConservationOverIS12` | `s12_double_negation_to_is12`, `s12_open_conservative`, `s12_to_is12_double_negation_conservative`, `friedman_basic_conservativity`, `IS12NA`, `atr_sound_pind`, `friedman_pind_conservativity` | `classical` |
| Theorem 4.4 (`LEM` Dichotomy, `LEM(SAT) → SAT ∈ P`, & Grand Atlas) | `IS12PolyTimeWitnessing`, `IntuitionisticBoundedArithAtlas` | `is12_lem_on_np_implies_in_p`, `s12_is12_forall_sigma1b_spectrum`, `is12_vs_s12_lem_dichotomy`, `is12_feas_strictly_weaker_on_lem`, `is12_proves_sat_lem_implies_sat_in_p`, `intuitionistic_bounded_arithmetic_grand_atlas` | `classical` |
| Theorem 5.1 (`WordExpr`–`BinaryMachine` Equivalence) | `HeytingFPBinaryBridgeCore`, `HeytingFPBinaryBridge` | `IsCoreWordExpr`, `CorePolyTimeFn`, `BMPolyTimeFn`, `corePolyTimeFn_iff_bmPolyTimeFn` | `classical` |
| Definition 5.2 (`BMSearchIdeal` Heyting Algebra) | `HeytingFPBinaryBridge` | `BMSearchIdeal`, `BMSearchIdeal.searchMeet_le_iff_le_searchImpl`, `BMSearchIdeal.instHeytingAlgebra` | `classical` |
| Theorem 5.3 (Search-Lattice `IPC` Soundness & Failures) | `HeytingFPBinaryBridge`, `HeytingRefutationLattice` | `bm_ipc_sound_on_search_lattice`, `bm_lem_fails_on_search_lattice`, `bm_peirce_fails_on_search_lattice`, `ipc_sound_on_lj_and_heyting` | `classical` |
| Theorem 5.4 (Window Dichotomy & GST Embedding) | `HeytingFPBinaryBridge`, `HeytingRefutationLattice` | `bm_constructive_search_or_refute_window_dichotomy`, `bm_heyting_search_lattice_synthesis`, `satRefute_embeds_gst_refuter` | `classical` |
| Theorem 6.1 (Cook–Reckhow, Optimality, & Unprovable `UNSAT`) | `OptimalProofSystems`, `DAGResolutionWidthSize` | `inNP_coSatWord_iff_exists_polyBounded_verifier`, `inNP_unSatWord_iff_polyBounded_proofSystem`, `optimal_proofSystem_witnesses_coNP_Q4`, `certified_enumerator_optimal_for_certified`, `consistency_switched_verifier_unprovable_soundness`, `cookReckhow_dagRes_lower_bound` | `classical` |
| Theorem 6.2 (Bounded `KPT` vs Kreisel `NCI`) | `CoNPQuestionsAndKPT`, `KreiselNCI` | `kpt_bounded_student_teacher_extraction` (`choice-free`), `kpt_unbounded_defeats_any_fixed_round_bound`, `kpt_finite_bound_essential`, `obstructionOracleController_range_true_but_pa_uncertifiable` | `choice-free` / `classical` |
| Theorem 6.3 (Same-Oracle `O05`–`O09` Independence) | `OracleCounterexample`, `OraclePhysicalTransducer` | `hasOracleTableauTransducer`, `inPA_satBool_iff`, `o07_simultaneous_q1_q4_failure`, `o07_class_collapse_counterexample`, `o08_extensional_equality_separation`, `no_uniform_class_collapsing_solver_unconditional` | `classical` |
| Theorem 6.4 (Physical Two-Tape Bit-Length `PPP^O` Separation) | `PhysicalTMPrimitives`–`PhysicalTMArithmetizedTFNP` | `vCodeTMPPP`, `patchTMWordCode`, `tm_bitLength_tfnp_q4_unconditional`, `tm_bitLength_tfnp_q1_iff_clock_extraction`, `tm_bitLength_ppp_switched_separation` | `classical` |

## New `IS¹₂` Cluster Per-Module Kernel Audit (`6dbc75d`, Lean `v4.34.0`)

| Module (`PNP/*.lean`) | LoC | Decls | Exported | `#[]` Zero | Choice-Free | Choice | Comp. | NC | `maxHeartbeats` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `IntuitionisticS12Core` | 1,249 | 258 | 244 | 109 | 255 | 3 | 258 | 0 | default |
| `IS12PolyTimeWitnessing` | 1,126 | 149 | 99 | 36 | 139 | 10 | 149 | 0 | default |
| `FriedmanS12ConservationOverIS12` | 1,458 | 265 | 239 | 92 | 244 | 21 | 265 | 0 | default |
| `IntuitionisticBoundedArithAtlas` | 236 | 8 | 8 | 0 | 1 | 7 | 8 | 0 | default |
| **Subtotal (`IS¹₂`, 4 modules)** | **4,069** | **680** | **590** | **237** | **639 (93.97%)** | **41** | **680 (100.0%)** | **0** | **0/4** |

## Excluded Legacy Modules & Scoped Caveats

- **Excluded legacy modules:** `TFNPUniversalQ4.lean` (unit-cost numeric-magnitude `OracleRAM`) and `HeytingRefutationLattice.switched_tfnp_heyting_bridge` are excluded from the physical-machine narrative; Section 3 of `Pi2AdviceVsSigma2Uniform.lean` (`switchedAdvicePi`) is excluded as a synthetic advice predicate.
- **Scoped `IS¹₂` boundaries:** `IS12Feas` restricts `→`-introduction to sharply bounded antecedents and `∀y ≤ t`-elimination to content-free or sharply bounded bodies while keeping cuts and `Σ₁ᵇ`-`PIND` unrestricted (higher-type implication realizers live in companion module `CookUrquhartIPVOmegaRealizability`). Syntactic free-cut elimination from `IS12Full` to `IS12FreeCutFree` is not mechanized. Induction-free Friedman conservativity (`friedman_basic_conservativity`) lands in induction-free `IS12Gen false false .none`, whereas full `Σ₁ᵇ`-`PIND` conservativity lands in `IS12NN` under `¬¬` (`s12_to_is12_double_negation_conservative`) and in `IS12NA` under Friedman's `A`-translation (`friedman_pind_conservativity`); internalizing witnessing reflection inside `IS12Full` is not mechanized. Module comments in the `IS¹₂` files cite a stale *APAL* 30(1) reference; the paper normalizes this to Buss's verified 1986 *Structure in Complexity Theory* LNCS 223 proceedings (`doi:10.1007/3-540-16486-3_91`).
- **Scoped encodings & heartbeats:** `IsCoreWordExpr` excludes `.callBounded`/`.simBinary`/`.simZeroRAM`, `bmEncodeImplCand` encodes clock coefficient `c` in unary `1^c`, `OraclePhysicalTransducer` and `PhysicalTM*` use a custom 2-tape `OracleTapeMachine` (not Mathlib `OracleTM2`), and standard-model switched-oracle bounds assume `Entailment.Consistent Peano`. Across all 37 modules, `11/37` set `maxHeartbeats` (`BoundedTranslation` `2M`, `PrimitiveProofPredicate` `2M`, `DAGResolutionWidthSize` `1.6M`, and all 8 `PhysicalTM*` modules `800K`–`2.4M`); `26/37` (including `4/4` `IS¹₂` modules) compile under Lean's default `200,000` heartbeat budget.
