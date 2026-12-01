# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps one-to-one to verified Lean 4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (`67517f5`, `leanprover/lean4:v4.34.0`), audited directly against the Lean 4.34.0 kernel environment (`env.constants.toList`, `Lean.collectAxioms`, `Lean.isNoncomputable`) with zero `sorryAx` and zero custom axioms.

## Audited Module Inventory (37 Modules, 93,529 LoC)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Uses Choice | Computable | Noncomputable |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ProofAutomatabilityCore.lean` | 2,727 | 433 | 206 | 67 | 326 | 107 | 433 | 0 |
| `EFAutomatabilityBarrier.lean` | 1,556 | 219 | 64 | 7 | 146 | 73 | 219 | 0 |
| `DAGResolutionWordCore.lean` | 2,614 | 277 | 100 | 87 | 178 | 99 | 275 | 2 |
| `DAGResolutionVerifier.lean` | 2,448 | 271 | 32 | 77 | 200 | 71 | 269 | 2 |
| `RRefReflectionCore.lean` | 2,287 | 489 | 279 | 142 | 454 | 35 | 489 | 0 |
| `RRefWidthLowerBound.lean` | 1,882 | 354 | 17 | 42 | 268 | 86 | 349 | 5 |
| `RRefExponentialLowerBound.lean` | 2,535 | 244 | 34 | 40 | 156 | 88 | 238 | 6 |
| `BinarySATToCanonicalCNF.lean` | 3,308 | 391 | 171 | 73 | 255 | 136 | 391 | 0 |
| `ResolutionAutomatabilityHardness.lean` | 3,466 | 475 | 40 | 100 | 341 | 134 | 475 | 0 |
| *Subtotal (Barriers & Resolution)* | *22,823* | *3,153* | *943* | *635* | *2,324* | *829* | *3,138* | *15* |
| `CuttingPlanesWordArith.lean` | 3,010 | 471 | 188 | 96 | 350 | 121 | 471 | 0 |
| `CuttingPlanesVerifierCore.lean` | 3,055 | 417 | 208 | 154 | 261 | 156 | 415 | 2 |
| `SimplexDAGLiftingCore.lean` | 3,484 | 616 | 278 | 163 | 412 | 204 | 608 | 8 |
| `RRefWidth2Proof.lean` | 2,050 | 262 | 46 | 35 | 220 | 42 | 262 | 0 |
| `GKMPDagLiftingAndRRefLB.lean` | 2,902 | 423 | 81 | 37 | 240 | 183 | 415 | 8 |
| `CuttingPlanesAutomatabilityHardness.lean` | 3,500 | 443 | 143 | 60 | 335 | 108 | 443 | 0 |
| *Subtotal (GKMP Cutting Planes)* | *18,001* | *2,632* | *944* | *545* | *1,818* | *814* | *2,614* | *18* |
| `ResKCoreAndHierarchy.lean` | 2,625 | 508 | 301 | 141 | 486 | 22 | 508 | 0 |
| `ResKSwitchingCore.lean` | 3,272 | 492 | 201 | 202 | 457 | 35 | 492 | 0 |
| `ResKSwitchingAndSeparations.lean` | 3,475 | 490 | 149 | 69 | 441 | 49 | 490 | 0 |
| `ResKVerifierCore.lean` | 2,789 | 307 | 113 | 80 | 218 | 89 | 304 | 3 |
| `ResKGarlikFormulaAndUB.lean` | 3,150 | 399 | 222 | 100 | 364 | 35 | 399 | 0 |
| `ResKGarlikPluckingCore.lean` | 1,816 | 286 | 205 | 49 | 127 | 159 | 286 | 0 |
| `ResKGarlikRRefLB.lean` | 2,836 | 200 | 39 | 39 | 145 | 55 | 200 | 0 |
| `ResKAutomatabilityHardness.lean` | 3,493 | 494 | 146 | 148 | 396 | 98 | 494 | 0 |
| *Subtotal (Garlík `Res(k)`)* | *23,456* | *3,176* | *1,376* | *828* | *2,634* | *542* | *3,173* | *3* |
| `AlgebraicProofCore.lean` | 3,461 | 434 | 338 | 67 | 112 | 322 | 402 | 32 |
| `AlgebraicProofSimulations.lean` | 3,315 | 429 | 100 | 23 | 100 | 329 | 404 | 25 |
| `AlgebraicBlockLifting.lean` | 3,134 | 285 | 182 | 11 | 109 | 176 | 276 | 9 |
| `AlgebraicF2PolyWordCore.lean` | 2,469 | 266 | 146 | 46 | 128 | 138 | 262 | 4 |
| `AlgebraicProofVerifiers.lean` | 1,502 | 131 | 55 | 5 | 25 | 106 | 128 | 3 |
| `AlgebraicPCRVerifier.lean` | 2,315 | 192 | 40 | 8 | 27 | 165 | 185 | 7 |
| `TreeRefFormulaAndSatUB.lean` | 2,348 | 256 | 149 | 15 | 162 | 94 | 249 | 7 |
| `TreeRefAndBlockDegreeLB.lean` | 3,498 | 403 | 143 | 9 | 163 | 240 | 390 | 13 |
| `AlgebraicAutomatabilityHardness.lean` | 2,837 | 320 | 106 | 91 | 207 | 113 | 320 | 0 |
| *Subtotal (Algebraic `NS` & `PCR`)* | *24,879* | *2,716* | *1,259* | *275* | *1,033* | *1,683* | *2,616* | *100* |
| `TreeResBeamePitassiAutomator.lean` | 1,337 | 174 | 69 | 21 | 165 | 9 | 174 | 0 |
| `BSWWidthBoundedResAutomator.lean` | 1,523 | 334 | 100 | 68 | 197 | 137 | 334 | 0 |
| `AlekhnovichRazborovReductionCore.lean` | 583 | 76 | 76 | 2 | 13 | 63 | 72 | 4 |
| `AlekhnovichRazborovWPHardness.lean` | 723 | 167 | 150 | 80 | 130 | 37 | 166 | 1 |
| `ProofAutomatabilityAlgorithmsAtlas.lean` | 204 | 7 | 7 | 0 | 0 | 7 | 7 | 0 |
| *Subtotal (Algorithms & Parameterized Hardness)* | *4,370* | *758* | *402* | *171* | *505* | *253* | *753* | *5* |
| **Total (All 37 Modules)** | **93,529** | **12,435** | **4,924** | **2,454** | **8,314** | **4,121** | **12,294** | **141** |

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
| Polynomial `RREF` encoder & `Automatable dagResVerifier -> P = NP` | `ResolutionAutomatabilityHardness.lean` | `rrefCNFW`, `core_rrefCNFW`, `rref_sat_poly_bound`, `amReductionW`, `core_amReductionW`, `amReductionW_spec`, `automating_resolution_implies_satWordBin_inP`, `automating_resolution_is_np_hard`, `proof_automatability_barriers_synthesis` | L1518--3466 | `[propext]` (`rrefCNFW`/`amReductionW`), Choice (`core_*`/theorems) |
| Word-level CP arithmetic & bounded `DAGRes -> CP` simulation | `CuttingPlanesWordArith.lean` | `encodeNatB`, `encodeIntB`, `StepFits`, `LineFits`, `boundedCPProof_of_dagResProof` | L174, L1352, L1894--1918, L2869--2950 | `[propext, Classical.choice, Quot.sound]` |
| Trace-verified `cpVerifier`, simulation, & `TriangleDAG`/`SimplexDAG` extraction | `CuttingPlanesVerifierCore.lean` | `checkCPStepsRawClean`, `checkCPProofWord`, `core_checkCPProofWord`, `cpSystem`, `cpVerifier`, `cpVerifier_accepts_cnf_sound`, `cpVerifier_complete_cnf`, `cpVerifier_of_dagResProof`, `TriangleDAG`, `SimplexDAG`, `cp_extracts_triangleDAG`, `cp_extracts_simplexDAG` | L1687--2515, L2617--3055 | `[propext, Classical.choice, Quot.sound]` (`cpSystem`/`cpVerifier` `noncomputable`) |
| Multi-party `MultiSimplexDAG` extraction, `BobCleanup`, & `simplex_lemma` | `SimplexDAGLiftingCore.lean` | `liftVarCount`, `blockLiftCNF`, `MultiSimplexDAG`, `cp_extracts_multiSimplexDAG`, `multiConstraint_cube_or_err`, `bobCleanup_exists`, `rhoStructured_exists_good_x`, `simplex_lemma` | L115, L261, L619, L920, L1305--1690, L3424--3484 | `[propext]` (`liftVarCount`), `[propext, Classical.choice, Quot.sound]` (lifting & lemmas) |
| Width-`<= 2` satisfiable `RREF(F, s)` `DAGResProof` construction | `RRefWidth2Proof.lean` | `rref_sat_width2_bound` | L1953--2050 | `[propext, Classical.choice, Quot.sound]` |
| Block-width lifting, `gkmpLiftedRRefCNF` bounds, & unconditional CP separation | `GKMPDagLiftingAndRRefLB.lean` | `cp_blockWidth_lifting`, `dagRes_blockLift_of_width_le`, `rref_unsat_index_width_lower_bound`, `rrefBlockLen`, `rrefGroupedCNF`, `gkmpLiftedRRefCNF`, `gkmpLiftedRRef_sat_cpVerifier_bound`, `gkmpLiftedRRef_unsat_cpVerifier_exp_lb`, `cp_explicit_exp_poly_separation` | L1044, L1743, L1902, L1957, L2075--2385, L2875--2902 | `#[]` (`rrefBlockLen`), Choice (lifting, bounds, `cp_explicit_exp_poly_separation`) |
| GKMP `NP`-hardness of automating Cutting Planes & atlas | `CuttingPlanesAutomatabilityHardness.lean` | `gkmpReductionW`, `core_gkmpReductionW`, `gkmpReductionW_spec`, `gkmpReductionW_universal_bounds`, `automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard`, `cp_and_resolution_automatability_atlas` | L2701--3500 | `[propext]` (`gkmpReductionW`), Choice (`core_*`/theorems) |
| `Res(k)` calculus, soundness, `DAGRes ≡_p Res(1)`, & up-simulations | `ResKCoreAndHierarchy.lean` | `ResKProof`, `ResKProof.lineCount`, `ResKProof.symbolSize`, `resK_sound`, `resKSystem`, `resK_p_simulates_le`, `resK_p_simulates_in_succ`, `res1_p_equiv_dagRes`, `resK_p_simulates_in_ac0Frege`, `resK_p_simulates_in_tc0Frege`, `resK_p_simulates_in_frege` | L455--512, L639--647, L1380, L2606--2621 | `[propext]` (`ResKProof`), `[propext, Quot.sound]` (`resK_sound`, `resK_p_simulates_in_succ`), Choice (`res1_p_equiv_dagRes`, Frege) |
| Segerlind–Buss–Impagliazzo `(k + 1)`-block `k`-DNF switching lemma | `ResKSwitchingCore.lean` | `resK_switching_lemma`, `resK_switching_family_exists_good_outcome` | L3214--3223 | `[propext, Classical.choice, Quot.sound]` |
| Strict `Res(k)` hierarchy & bounded-depth/unrestricted Frege separations | `ResKSwitchingAndSeparations.lean` | `resK_strictly_p_dominated_by_succ`, `resK_strictly_p_dominated_by_ac0Frege`, `resK_strictly_p_dominated_by_tc0Frege`, `resK_strictly_p_dominated_by_frege` | L3442--3468 | `[propext, Classical.choice, Quot.sound]` |
| Canonical-CNF-tagged `resKVerifier k` (`CorePolyTimeFn`) | `ResKVerifierCore.lean` | `checkResKProofWord`, `core_checkResKProofWord`, `resKSystemCook`, `resKVerifier`, `resKVerifier_accepts_cnf_sound`, `resKVerifier_complete_cnf` | L2249--2265, L2391--2451, L2725 | `[propext]` (`checkResKProofWord`), Choice (`core_*`/proofs/`resKVerifier`) |
| Multi-copy `(k + 1)`-XOR `garlikRRefKCNF` & SAT upper bound | `ResKGarlikFormulaAndUB.lean` | `multiCopyRefCNF`, `garlikRRefKCNF`, `garlikRRefK_sat_poly_bound` | L472--483, L2945 | `[propext, Quot.sound]` (`garlikRRefKCNF`), Choice (`garlikRRefK_sat_poly_bound`) |
| Computable Erdős–Rado sunflower lemma & `k`-DNF plucking engine | `ResKGarlikPluckingCore.lean` | `erdos_rado_sunflower`, `pluckDNF` | L976, L1594 | `[propext, Classical.choice, Quot.sound]` |
| Garlík exponential `Res(k)` lower bound (`2^w < π.symbolSize`) | `ResKGarlikRRefLB.lean` | `garlikRRefK_unsat_exp_lb` | L2559 | `[propext, Classical.choice, Quot.sound]` |
| Garlík `Res(k)` `NP`-hardness, feasible disjunction, & hierarchy atlas | `ResKAutomatabilityHardness.lean` | `garlikRRefKCNFW`, `garlikReductionW`, `core_garlikReductionW`, `garlikReductionW_universal_bounds`, `boundedAutomatable_resK_is_np_hard`, `automating_resK_is_np_hard`, `dagRes_has_feasible_disjunction`, `res1_has_feasible_disjunction`, `WeakFeasibleDisjunctionWitness`, `resK_no_weak_feasible_disjunction_unless_p_eq_np`, `resK_weaklyAutomatable_canonPair_and_interpolation`, `resK_hierarchy_and_automatability_atlas` | L1714--2008, L2341--2358, L2945--3117, L3383--3493 | `[propext]` (`garlikRRefKCNFW`, `garlikReductionW`), Choice (`core_*`/theorems) |
| Abstract `NS`, `PC`, & twin-variable `PCR` calculi over rings | `AlgebraicProofCore.lean` | `AlgNSRefutation`, `PCProof`, `PCRProof`, `PCRProof.bdeg`, `pc_p_simulates_algNS` | L593, L766, L1009--1014, L2782 | `[propext, Classical.choice, Quot.sound]` |
| Algebraic `p`-simulations (`PCR` simulates `PC` & `AlgNS`) | `AlgebraicProofSimulations.lean` | `pcr_p_simulates_pc`, `pcr_p_simulates_algNS`, `symbolSize_mvToSparsePoly_le` | L1401, L1428, L2019 | `[propext, Classical.choice, Quot.sound]` |
| Random-restriction algebraic block lifting (`NS` & `PCR`) | `AlgebraicBlockLifting.lean` | `blockLiftCNF`, `blockLiftCNF_sat_iff`, `ns_blockLift_poly_ub`, `pcr_blockLift_exp_size_lb`, `algNS_blockLift_exp_size_lb` | L238, L425, L1288, L2615, L3124 | `[propext, Classical.choice, Quot.sound]` |
| Computable sparse `𝔽₂` polynomial word arithmetic | `AlgebraicF2PolyWordCore.lean` | `pcrClauseMonoW`, `pcrClauseMonoW_spec`, `twinBoolPolyW_spec` | L2301--2429 | `[propext, Classical.choice, Quot.sound]` |
| Bounded-width canonical `𝔽₂` `NS` verifier `nsF2Verifier` | `AlgebraicProofVerifiers.lean` | `checkNSProofWord`, `core_checkNSProofWord`, `nsF2System`, `nsF2Verifier`, `nsF2Verifier_complete_cnf`, `nsF2Verifier_accepts_cnf_sound` | L351--359, L1146--1221 | `[propext, Classical.choice, Quot.sound]` (`nsF2System`/`nsF2Verifier` `noncomputable`) |
| Unrestricted canonical `𝔽₂` `PCR` verifier `pcrF2Verifier` | `AlgebraicPCRVerifier.lean` | `checkPCRProofWord`, `core_checkPCRProofWord`, `pcrF2System`, `pcrF2Verifier`, `pcrF2Verifier_accepts_cnf_sound`, `pcrF2Verifier_complete_cnf` | L763--771, L2232--2299 | `[propext, Classical.choice, Quot.sound]` (`pcrF2System`/`pcrF2Verifier` `noncomputable`) |
| `treeRefCNF` construction, unsatisfiability, & SAT poly upper bounds | `TreeRefFormulaAndSatUB.lean` | `treeRefLiftedVars`, `treeRefCNF`, `treeRefCNF_clause_width_le_six`, `treeRefCNF_unsat`, `treeRef_sat_ns_poly_bound`, `treeRef_sat_pcr_poly_bound`, `treeRef_sat_nsF2_witness`, `treeRef_sat_pcrF2_witness` | L93, L465, L538, L736, L2189--2300 | `[propext, Classical.choice, Quot.sound]` |
| Arbitrary-field `NS`/`PCR` degree & exponential monomial-size LBs | `TreeRefAndBlockDegreeLB.lean` | `treeRef_unsat_pcr_bdeg_lb`, `treeRef_unsat_ns_degree_lb`, `treeRef_unsat_pcr_exp_size_lb`, `treeRef_unsat_ns_exp_size_lb`, `treeRef_unsat_pcrF2_exp_lb`, `treeRef_unsat_nsF2_exp_lb` | L3000, L3436--3484 | `[propext, Classical.choice, Quot.sound]` |
| Algebraic `NP`-hardness (`NS`/`PCR` over `𝔽₂`), `[Field K]` gap, & unified atlas | `AlgebraicAutomatabilityHardness.lean` | `treeRefCNFW`, `algAutomateReductionW`, `core_algAutomateReductionW`, `algAutomateReductionW_universal_bounds`, `automating_ns_is_np_hard`, `automating_pcr_is_np_hard`, `algebraic_automatability_field_gap`, `proof_automatability_unified_atlas` | L2095--2263, L2685--2837 | `[propext]` (`treeRefCNFW`, `algAutomateReductionW`), Choice (`core_*`/theorems) |
| Beame–Pitassi (*FOCS* 1996) quasi-polynomial `TreeRes` automator | `TreeResBeamePitassiAutomator.lean` | `unitContraSearch`, `beamePitassiSearch`, `beamePitassiSearch_sound`, `beamePitassiSearch_complete_of_treeRes`, `beamePitassiSearch_steps_quasipoly`, `beamePitassiAutomate`, `beamePitassiAutomateSteps`, `beamePitassi_quasipoly_automates_treeRes` | L414, L511, L686, L881, L1085, L1098, L1111, L1274 | `[propext]` (`beamePitassiSearch`/`Automate`), `[propext, Quot.sound]` (`sound`, `steps_quasipoly`), Choice (`complete`, `quasipoly_automates`) |
| Ben-Sasson–Wigderson (*J. ACM* 2001 §6) width-bounded `DAGRes` automator | `BSWWidthBoundedResAutomator.lean` | `litKey`, `widthBoundedResSearch`, `widthBoundedResSearch_sound`, `widthBoundedResSearch_complete_of_width`, `bswWidthAutomate`, `bswWidthAutomateSteps`, `bsw_subexp_automates_dagRes` | L65, L900, L1109, L1122, L1285, L1298, L1427 | `[propext, Classical.choice, Quot.sound]` (100% computable; `197/334` CF overall) |
| Polynomial-size blown-up PHP `bphpCNF k m` super-polynomial `TreeRes` LB | `AlekhnovichRazborovReductionCore.lean` | `bphpCNF`, `bphpCNF_length_le`, `bphpCNF_unsat`, `bphpDelayer`, `bphpCNF_treeRes_size_ge`, `bphpCNF_treeRes_size_ge_half`, `bphp_poly_size_superpoly_treeRes` | L110, L172, L189, L533, L552, L564, L575 | `[propext, Classical.choice, Quot.sound]` (`4` `nc`: `freeFalse`, `unmatched`, `bMass`, `bphpDelayer`) |
| Parameterized `W[P]` gap transfer, `selectorCNF` LB, & amplification | `AlekhnovichRazborovWPHardness.lean` | `ParamLang`, `InFPT`, `InXP`, `inFPT_of_inP`, `inXP_of_inFPT`, `hasWeightLeSat_iff_weight_eq`, `encWMC_inj`, `wmcsatParamLang`, `GapWMCYes`, `GapWMCNo`, `PolyGapReducible`, `automatable_polyGapReducible_promiseInP`, `automating_treeRes_poly_implies_wp_in_fpt`, `automating_poly_solves_gapWMC`, `automating_dagRes_poly_implies_wp_in_fpt`, `selectorCNF_treeRes_size_ge`, `ar_amplification_poly_size_superpoly`, `alekhnovich_razborov_wp_transfer_synthesis` | L87--114, L157, L270, L284, L324--330, L359, L380, L446--465, L662, L680, L699 | `[propext, Quot.sound]` (`encWMC_inj`), Choice (transfer & bounds; `1` `nc`: `wmcsatParamLang`) |
| Unified algorithms-vs-hardness synthesis atlas | `ProofAutomatabilityAlgorithmsAtlas.lean` | `treeRes_quasipoly_automation`, `dagRes_subexp_automation`, `beamePitassi_budget_lower_bound_selector`, `automatability_np_hardness_wall`, `semialgebraic_and_cryptographic_barriers`, `proof_automatability_algorithms_vs_hardness_atlas` | L76, L88, L110, L121, L137, L161 | `[propext, Classical.choice, Quot.sound]` (`0` `nc`) |
