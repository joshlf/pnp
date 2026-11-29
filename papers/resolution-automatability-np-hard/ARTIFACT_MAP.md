# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps one-to-one to verified Lean 4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (`5731127`, `leanprover/lean4:v4.34.0`), audited with zero `sorry`s and zero custom axioms (`PNP.Audit.checkModules`, `BAD_COUNT=0`).

## Audited Module Inventory (15 Modules, 40,824 LoC)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Uses Choice | Computable | Noncomputable |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ProofAutomatabilityCore.lean` | 2,727 | 433 | 206 | 67 | 326 | 107 | 433 | 0 |
| `EFAutomatabilityBarrier.lean` | 1,556 | 219 | 64 | 7 | 146 | 73 | 219 | 0 |
| `DAGResolutionWordCore.lean` | 2,614 | 277 | 100 | 87 | 178 | 99 | 275 | 2 |
| `DAGResolutionVerifier.lean` | 2,448 | 271 | 32 | 77 | 200 | 71 | 269 | 2 |
| `RRefReflectionCore.lean` | 2,287 | 489 | 279 | 142 | 454 | 35 | 489 | 0 |
| `RRefWidthLowerBound.lean` | 1,882 | 354 | 17 | 42 | 268 | 86 | 349 | 5 |
| `RRefExponentialLowerBound.lean` | 2,535 | 243 | 33 | 39 | 155 | 88 | 237 | 6 |
| `BinarySATToCanonicalCNF.lean` | 3,308 | 391 | 171 | 73 | 255 | 136 | 391 | 0 |
| `ResolutionAutomatabilityHardness.lean` | 3,466 | 476 | 41 | 100 | 342 | 134 | 476 | 0 |
| `CuttingPlanesWordArith.lean` | 3,010 | 471 | 188 | 96 | 350 | 121 | 471 | 0 |
| `CuttingPlanesVerifierCore.lean` | 3,055 | 417 | 208 | 154 | 261 | 156 | 415 | 2 |
| `SimplexDAGLiftingCore.lean` | 3,484 | 617 | 279 | 164 | 413 | 204 | 609 | 8 |
| `RRefWidth2Proof.lean` | 2,050 | 262 | 46 | 35 | 220 | 42 | 262 | 0 |
| `GKMPDagLiftingAndRRefLB.lean` | 2,902 | 423 | 81 | 37 | 240 | 183 | 415 | 8 |
| `CuttingPlanesAutomatabilityHardness.lean` | 3,500 | 443 | 143 | 60 | 335 | 108 | 443 | 0 |
| **Total (15 Modules)** | **40,824** | **5,786** | **1,888** | **1,180** | **4,143** | **1,643** | **5,753** | **33** |

## Claim-to-Theorem Correspondence

| Paper Item | Lean Module (`PNP/`) | Exact Declaration(s) | Lines | Axiom Footprint |
| :--- | :--- | :--- | :--- | :--- |
| Automatable, WeaklyAutomatable, CanonPair | `ProofAutomatabilityCore.lean` | `Automatable`, `BoundedAutomatable`, `WeaklyAutomatable`, `PolyDistinguishesCanonPair` | L794--822 | `[propext, Classical.choice, Quot.sound]` |
| Pudlák (2003) canonical-pair equivalence | `ProofAutomatabilityCore.lean` | `weaklyAutomatable_implies_poly_distinguisher_sat_ref`, `poly_distinguisher_sat_ref_implies_weaklyAutomatable`, `weaklyAutomatable_iff_poly_distinguisher_sat_ref` | L876--1800 | `[propext, Classical.choice, Quot.sound]` |
| Krajíček–Pudlák (1998) feasible interpolation | `ProofAutomatabilityCore.lean` | `twinPairWordWires`, `weaklyAutomatable_splitTwin_interpolant`, `SimulatesTwinRestricted`, `weaklyAutomatable_implies_feasible_interpolation` | L2157--2425 | `[propext, Classical.choice, Quot.sound]` |
| `SimulatesEF` & `p`-optimality disjoint-NP bridge | `ProofAutomatabilityCore.lean` | `SimulatesEF`, `p_optimal_and_automatable_makes_all_systems_weaklyAutomatable`, `p_optimal_and_automatable_separates_disjoint_np_pair`, `p_optimal_and_automatable_core_bridge` | L2498--2724 | `[propext, Classical.choice, Quot.sound]` |
| `EF` non-(weak-)automatability & unified `p`-opt bridge | `EFAutomatabilityBarrier.lean` | `ef_weaklyAutomatable_implies_concrete_canon_pair_separable`, `ef_not_weaklyAutomatable_of_hard_disjoint_np_pair`, `ef_not_weaklyAutomatable_of_crypto_commitment`, `ef_weaklyAutomatable_iff_poly_distinguisher_canon_pair`, `p_optimal_and_automatable_bridge` | L1239--1555 | `[propext, Classical.choice, Quot.sound]` |
| Computable clean `DAGRes` step checker | `DAGResolutionWordCore.lean` | `checkRawCNFW`, `encodeCanonicalFormulaW`, `checkDAGStepsRawClean`, `core_checkDAGStepsRawClean`, `checkDAGStepsRawClean_sound`, `checkDAGStepsRawClean_complete` | L1046--2345 | `#[]` (`encodeCanonicalFormulaW`), `[propext]` (`checkDAGStepsRawClean`), Choice (proofs) |
| Canonical-CNF-tagged `dagResVerifier` (`CorePolyTimeFn`) | `DAGResolutionVerifier.lean` | `isCanonicalCNFWord`, `checkDAGProofWord`, `core_checkDAGProofWord`, `dagResSystem`, `dagResVerifier`, `dagResVerifier_accepts_cnf_sound`, `dagResVerifier_complete_cnf` | L140--2446 | `#[]` (`isCanonicalCNFWord`), `[propext]` (`checkDAGProofWord`), Choice (`core_*`/proofs/`dagResVerifier`) |
| Atserias–Müller `REF`/`RREF` & Sat UB (Lemma 11) | `RRefReflectionCore.lean` | `refVarCount`, `rrefVarCount`, `refClauseIndexWidth`, `rrefClauseIndexWidth`, `refCNF`, `rrefCNF`, `rref_sat_upper_bound` | L49--56, L347--470, L2157--2285 | `#[]` (`refVarCount`/`rrefVarCount`), `[propext, Quot.sound]` (`refCNF`/`rrefCNF`), Choice (`rref_sat_upper_bound`) |
| Index-width lower bound for `REF(F, s)` (Lemma 4) | `RRefWidthLowerBound.lean` | `fullTreeSize`, `treeHeapQ`, `RefCond`, `ref_unsat_index_width_lower_bound` | L27--380, L1733--1880 | `[propext, Classical.choice, Quot.sound]` |
| Exponential size lower bound for `RREF(F, s)` (Lemma 10) | `RRefExponentialLowerBound.lean` | `restrictRenameProof`, `rref_unsat_size_lower_bound`, `rref_sat_poly_dagResVerifier` | L485, L2397--2532 | `[propext, Classical.choice, Quot.sound]` |
| Binary SAT to canonical CNF `CorePolyTimeFn` compiler | `BinarySATToCanonicalCNF.lean` | `binWordToCNFW`, `core_binWordToCNFW`, `binWordToCNFW_spec` | L2443--2680 | `#[]` (`binWordToCNFW`), Choice (`core_binWordToCNFW`, `binWordToCNFW_spec`) |
| Polynomial `RREF` encoder & `Automatable dagResVerifier -> P = NP` | `ResolutionAutomatabilityHardness.lean` | `rrefCNFW`, `core_rrefCNFW`, `rref_sat_poly_bound`, `amReductionW`, `core_amReductionW`, `amReductionW_spec`, `amReductionW_universal_bounds` (private), `automating_resolution_implies_satWordBin_inP`, `automating_resolution_is_np_hard`, `proof_automatability_barriers_synthesis` | L1518--3466 | `[propext]` (`rrefCNFW`/`amReductionW`), Choice (`core_*`/theorems) |
| Word-level CP arithmetic & bounded `DAGRes -> CP` simulation | `CuttingPlanesWordArith.lean` | `encodeNatB`, `encodeIntB`, `StepFits`, `LineFits`, `boundedCPProof_of_dagResProof` | L174, L1352, L1894--1918, L2869--2950 | `[propext, Classical.choice, Quot.sound]` |
| Trace-verified `cpVerifier`, simulation, & `TriangleDAG`/`SimplexDAG` extraction | `CuttingPlanesVerifierCore.lean` | `checkCPStepsRawClean`, `checkCPProofWord`, `core_checkCPProofWord`, `cpSystem`, `cpVerifier`, `cpVerifier_accepts_cnf_sound`, `cpVerifier_complete_cnf`, `cpVerifier_of_dagResProof`, `TriangleDAG`, `SimplexDAG`, `cp_extracts_triangleDAG`, `cp_extracts_simplexDAG` | L1687--2515, L2617--3055 | `[propext, Classical.choice, Quot.sound]` (`cpSystem`/`cpVerifier` `noncomputable`) |
| Multi-party `MultiSimplexDAG` extraction, `BobCleanup`, & `simplex_lemma` | `SimplexDAGLiftingCore.lean` | `liftVarCount`, `blockLiftCNF`, `MultiSimplexDAG`, `cp_extracts_multiSimplexDAG`, `multiConstraint_cube_or_err`, `bobCleanup_exists`, `rhoStructured_exists_good_x`, `simplex_lemma` | L115, L261, L619, L920, L1305--1690, L3424--3484 | `[propext]` (`liftVarCount`), `[propext, Classical.choice, Quot.sound]` (lifting & lemmas) |
| Width-`<= 2` satisfiable `RREF(F, s)` `DAGResProof` construction | `RRefWidth2Proof.lean` | `rref_sat_width2_bound` | L1953--2050 | `[propext, Classical.choice, Quot.sound]` |
| Block-width lifting, `gkmpLiftedRRefCNF` bounds, & unconditional CP separation | `GKMPDagLiftingAndRRefLB.lean` | `cp_blockWidth_lifting`, `dagRes_blockLift_of_width_le`, `rref_unsat_index_width_lower_bound`, `rrefBlockLen`, `rrefGroupedCNF`, `gkmpLiftedRRefCNF`, `gkmpLiftedRRef_sat_dagRes_bound`, `gkmpLiftedRRef_sat_cp_poly_bound`, `gkmpLiftedRRef_sat_cpVerifier_bound`, `gkmpLiftedRRef_unsat_cp_exp_lb`, `gkmpLiftedRRef_unsat_cpVerifier_exp_lb`, `cp_explicit_exp_poly_separation` | L1044, L1743, L1902, L1957, L2075--2385, L2875--2902 | `#[]` (`rrefBlockLen`), Choice (lifting, bounds, `cp_explicit_exp_poly_separation`) |
| GKMP `NP`-hardness of automating Cutting Planes & unified atlas | `CuttingPlanesAutomatabilityHardness.lean` | `gkmpReductionW`, `core_gkmpReductionW`, `gkmpReductionW_spec`, `gkmpReductionW_universal_bounds`, `automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard`, `cp_and_resolution_automatability_atlas` | L2701--3500 | `[propext]` (`gkmpReductionW`), Choice (`core_*`/theorems) |
