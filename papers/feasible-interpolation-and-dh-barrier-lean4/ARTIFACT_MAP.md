# Artifact Map for `feasible-interpolation-and-dh-barrier-lean4`

This index maps every claim, theorem, and definition in `main.tex` to its exact verified Lean 4 declaration in `https://github.com/joshlf/pnp` (Lean `v4.34.0`, commit `d2036fb`, public mirror `https://github.com/joshlf/pnp-public` commit `1b1da04` with zero diffs across all 42 modules). All declarations compile with `autoImplicit = false`, `warningAsError = true`, `0` `sorry`, and `0` custom axioms as verified by `Lean.collectAxioms` and `!Lean.isNoncomputable`. Modules marked `(Companion: P7)` or `(Companion: P8)` are credited to `papers/resolution-automatability-np-hard/` and `papers/tree-vs-dag-proof-complexity/`, respectively, and integrated here for cross-system comparison and `CuttingPlanes*` / `OBDD*` synthesis.

## 1. Module Inventory Summary (42 Modules, `116,602` LoC, `21,307` Declarations)

| Module (`PNP/*.lean`) | Lines | Decls | Exported | `#[]` | Choice-Free | Uses Choice | Comp. | Noncomp. | Role |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `BoundedDepthFregeAndInterpolation` | 4,011 | 1,198 | 959 | 628 | 1,198 | 0 | 1,198 | 0 | Part 1 (New) |
| `PudlakRealMonotoneCore` | 2,494 | 408 | 194 | 113 | 358 | 50 | 408 | 0 | Part 1 (New) |
| `PudlakCuttingPlanesLowerBound` | 1,449 | 162 | 140 | 1 | 88 | 74 | 162 | 0 | Part 1 (New) |
| **Part 1 Subtotal (3 modules)** | **7,954** | **1,768** | **1,293** | **742** | **1,644** | **124** | **1,768** | **0** | **Positive Interp & CP Core** |
| `CuttingPlanesWordArith` | 3,010 | 471 | 188 | 96 | 350 | 121 | 471 | 0 | Part 2 (Companion: P7) |
| `CuttingPlanesVerifierCore` | 3,055 | 417 | 208 | 154 | 261 | 156 | 415 | 2 | Part 2 (Companion: P7) |
| `CuttingPlanesAutomatabilityHardness` | 3,500 | 443 | 143 | 60 | 335 | 108 | 443 | 0 | Part 2 (Companion: P7) |
| **Part 2 Subtotal (3 modules)** | **9,565** | **1,331** | **539** | **310** | **946** | **385** | **1,329** | **2** | **CP Automatability** |
| `OBDDProofSystemCore` | 3,491 | 803 | 574 | 310 | 780 | 23 | 803 | 0 | Part 3 (Companion: P8) |
| `OBDDFeasibleInterpolation` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 | Part 3 (Companion: P8) |
| `OBDDUnaryCCRefutation` | 3,275 | 732 | 227 | 51 | 436 | 296 | 732 | 0 | Part 3 (Companion: P8) |
| `OBDDReorderingSeparations` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 | Part 3 (Companion: P8) |
| **Part 3 Subtotal (4 modules)** | **13,482** | **2,538** | **977** | **533** | **1,798** | **740** | **2,537** | **1** | **OBDD Interp & Reordering** |
| `StabbingPlanesCore` | 3,223 | 988 | 563 | 330 | 933 | 55 | 988 | 0 | Part 4 (New) |
| `StabbingPlanesTseitinAndPHP` | 3,265 | 653 | 266 | 43 | 326 | 327 | 653 | 0 | Part 4 (New) |
| `StabbingPlanesLowerBounds` | 3,273 | 442 | 300 | 110 | 320 | 122 | 442 | 0 | Part 4 (New) |
| **Part 4 Subtotal (3 modules)** | **9,761** | **2,083** | **1,129** | **483** | **1,579** | **504** | **2,083** | **0** | **Stabbing Planes** |
| `BonetPitassiRazModExpCore` | 3,499 | 859 | 677 | 261 | 859 | 0 | 859 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTModExp` | 3,437 | 655 | 594 | 61 | 655 | 0 | 655 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpProof` | 3,496 | 635 | 548 | 45 | 635 | 0 | 635 | 0 | Part 5 (New) |
| `BonetPitassiRazNumberTheoryCRT` | 3,494 | 761 | 614 | 94 | 761 | 0 | 761 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpCRT` | 3,444 | 565 | 340 | 24 | 565 | 0 | 565 | 0 | Part 5 (New) |
| `BonetPitassiRazSmallPrimes` | 2,954 | 762 | 536 | 209 | 762 | 0 | 762 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTPow` | 3,392 | 627 | 370 | 44 | 627 | 0 | 627 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTRecon` | 2,611 | 574 | 183 | 54 | 574 | 0 | 574 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpLaws` | 3,235 | 639 | 518 | 112 | 639 | 0 | 639 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpAdd` | 3,498 | 261 | 182 | 48 | 261 | 0 | 261 | 0 | Part 5 (New) |
| `BonetPitassiRazRepSqProof` | 3,500 | 337 | 177 | 35 | 337 | 0 | 337 | 0 | Part 5 (New) |
| `BonetPitassiRazFregeBarrier` | 3,500 | 657 | 159 | 117 | 584 | 73 | 656 | 1 | Part 5 (New) |
| **Part 5 Subtotal (12 modules)** | **40,060** | **7,332** | **4,898** | **1,104** | **7,259** | **73** | **7,331** | **1** | **NC¹/Tree/DAG Frege DH Barrier** |
| `MonotoneUnsatCertificateCore` | 1,575 | 201 | 90 | 33 | 189 | 12 | 200 | 1 | Part 6 (New) |
| `BitPigeonholeCPLowerBound` | 2,942 | 336 | 191 | 19 | 179 | 157 | 326 | 10 | Part 6 (New) |
| `PKFregeToFregeCompiler` | 2,796 | 892 | 8 | 92 | 471 | 421 | 892 | 0 | Part 6 (New) |
| `UnaryVsBinaryPigeonholeDichotomy` | 2,190 | 511 | 63 | 20 | 268 | 243 | 510 | 1 | Part 6 (New) |
| `SemanticVsSyntacticCuttingPlanes` | 3,332 | 743 | 437 | 223 | 545 | 198 | 743 | 0 | Part 6 (New) |
| `SemanticVsSyntacticCPSeparation` | 3,496 | 660 | 163 | 93 | 526 | 134 | 656 | 4 | Part 6 (New) |
| `FHL16SeparationAndKSemCP` | 2,613 | 660 | 148 | 84 | 575 | 85 | 658 | 2 | Part 6 (New) |
| **Part 6 Subtotal (7 modules)** | **18,944** | **4,003** | **1,100** | **564** | **2,753** | **1,250** | **3,985** | **18** | **Non-Split BPHP & SemCP** |
| `PolyTimeTransducerBridge` | 2,426 | 303 | 52 | 56 | 251 | 52 | 303 | 0 | Part 7 (New) |
| `DisjointNPPairsCore` | 1,577 | 278 | 92 | 57 | 186 | 92 | 278 | 0 | Part 7 (New) |
| `CanonicalPairsAndOptimalSystems` | 1,339 | 217 | 84 | 82 | 137 | 80 | 217 | 0 | Part 7 (New) |
| `CanonicalPairsInterpolationBridge` | 1,655 | 319 | 130 | 95 | 272 | 47 | 319 | 0 | Part 7 (New) |
| `PudlakFiniteConsistencyBounds` | 132 | 13 | 12 | 1 | 8 | 5 | 13 | 0 | Part 7 (New) |
| `DisjNPAndFiniteConsistencyAtlas` | 208 | 3 | 3 | 0 | 0 | 3 | 3 | 0 | Part 7 (New) |
| **Part 7 Subtotal (6 modules)** | **7,337** | **1,133** | **373** | **291** | **854** | **279** | **1,133** | **0** | **DisjNP, Canonical Pairs & FinCon** |
| `CuttingPlanesRealInterpolationCore` | 2,457 | 329 | 162 | 31 | 224 | 105 | 329 | 0 | Part 8 (New) |
| `BrokenMosquitoScreenRealLB` | 3,244 | 305 | 117 | 5 | 136 | 169 | 298 | 7 | Part 8 (New) |
| `HrubesPudlakRandomCNFCPLB` | 3,486 | 427 | 338 | 29 | 167 | 260 | 407 | 20 | Part 8 (New) |
| `CuttingPlanesRealInterpolationAtlas` | 312 | 58 | 58 | 1 | 12 | 46 | 58 | 0 | Part 8 (New) |
| **Part 8 Subtotal (4 modules)** | **9,499** | **1,119** | **675** | **66** | **539** | **580** | **1,092** | **27** | **Clause-Selector UnsatCert, BMS & Random SAT** |
| **Grand Total (42 modules)** | **116,602** | **21,307** | **10,984** | **4,093** | **17,372** | **3,935** | **21,258** | **49** | **35 New (`93,555`L) + 7 Companion (`23,047`L)** |

The 49 `noncomputable` declarations across all 42 modules are: 4 in Parts 2–3/5 (`cpSystem` at `CuttingPlanesVerifierCore.lean:2298`, `cpVerifier` at `CuttingPlanesVerifierCore.lean:2333`, private `pullbackOrderFromEmb` at `OBDDReorderingSeparations.lean:834`, and private `dhWitnessFin` at `BonetPitassiRazFregeBarrier.lean:672`), 18 in Part 6 (`projWireMapHP9` at `MonotoneUnsatCertificateCore.lean:465`; `graphComp`, `graphComps`, `graphRank`, `graphClosure`, `GraphApprox.evalMono`, `GraphApprox.evalComp`, `combineGraphApprox`, `truncateRank`, and private `approxPotential`, `pluckOneStep` in `BitPigeonholeCPLowerBound.lean`; private `bphpInjectivityDeriv` at `UnaryVsBinaryPigeonholeDichotomy.lean:1225`; private `collectLookup` plus `fhl16_lemma10_F_to_S`, `fhl16_lemma10_F_to_S_sem`, and `fhl16_lemma10_S_to_F` in `SemanticVsSyntacticCPSeparation.lean`; and private `fhl16SplitEquivS`, `splitFHL16T` in `FHL16SeparationAndKSemCP.lean`), 0 in Part 7, and 27 in Part 8: 7 private helpers in `BrokenMosquitoScreenRealLB.lean` (`bmsGraphComp` L997, `bmsGraphComps` L1002, `bmsInjAssigns` L1104, `bmsMonoBlockAssigns` L1113, `bmsWireApprox` L1728, `bmsApproxPotential` L2246, `bmsPluckOneStep` L2249) and 20 classical `Fintype`/finite-set helpers in `HrubesPudlakRandomCNFCPLB.lean` (`instFintypeLit` L75, `satKCNFs` L239, `plantedKCNFs` L421, `kClauseVars0` L737, `kClauseVars1` L742, `isBalancedKClause` L759, `isBad0KClause` L764, `isBad1KClause` L769, `hpGoodIndices` L774, `hpGoodCNF` L778, `clauseVarsSet` L790, `hpCollidingClauses` L1118, `hpBadA` L1278, `hpBad0Assigns` L1741, `hpBad1Assigns` L1753, `hpBadB0` L1765, `hpBadB1` L1775, `hpBadC0` L2226, `hpBadC1` L2236, `hpAllBadKCNFs` L2720). Line counts use Python `splitlines()` (`BonetPitassiRazFregeBarrier.lean` has 3,500 lines, 3,499 `\n` characters).

---

## 2. Declaration Correspondence Table

### Part 1 (Positive Interpolation & Cutting Planes Core, `7,954` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Split CNF representation | `SplitCNF` | `BoundedDepthFregeAndInterpolation` | L127 | Yes | `#[]` |
| Constructive DAG-Res interpolation ($\le 3\pi + 1$) | `dagRes_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L1546 | Yes | `[propext, Quot.sound]` |
| Monotone DAG-Res interpolation ($\le 2\pi + 1$) | `dagRes_monotone_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L1600 | Yes | `[propext, Quot.sound]` |
| Cutting Planes proof structure & soundness | `CPProof`, `cuttingPlanes_sound` | `BoundedDepthFregeAndInterpolation` | L1906, L2028 | Yes | `[propext, Quot.sound]` |
| Explicit $O(n^3)$ `PHP` CP refutation | `php_cuttingPlanes_poly_refutation` | `BoundedDepthFregeAndInterpolation` | L2614 | Yes | `[propext, Quot.sound]` |
| CP vs TreeRes separation on `PHP` | `cuttingPlanes_exponentially_separates_from_treeRes_on_php` | `BoundedDepthFregeAndInterpolation` | L2718 | Yes | `[propext, Quot.sound]` |
| Proof systems & feasible interpolation spec | `fregeSystem`, `AdmitsFeasibleInterpolation`, `dagRes_admits_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L2941, L2948, L2962 | Yes | `[propext, Quot.sound]` |
| Circuit-pair Tseitin split compiler | `circuitPairToSplitCNF` | `BoundedDepthFregeAndInterpolation` | L3425 | Yes | `[propext, Quot.sound]` |
| Lower-bound transfer via FI | `feasible_interpolation_transfers_circuit_lower_bound` | `BoundedDepthFregeAndInterpolation` | L3830 | Yes | `[propext, Quot.sound]` |
| Commitment pairs & FI blocking | `CryptoCommitmentPair`, `prf_or_hard_disjoint_pair_blocks_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L3880, L3921 | Yes | `[propext, Quot.sound]` |
| Interpolation, CP, & Frege/KPT synthesis | `h10_chokepoint3_interpolation_cp_and_frege_barrier` | `BoundedDepthFregeAndInterpolation` | L3950 | Yes | `[propext, Quot.sound]` |
| Rational Boolean cast & monotone real circuit | `boolToRat`, `MonotoneRealCircuit` | `PudlakRealMonotoneCore` | L77, L196 | Yes | `#[]` |
| Pudlák monotone real interpolation for CP | `cp_extracts_monotone_real_interpolant` | `PudlakRealMonotoneCore` | L1450 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Polynomial `CP` simulation of `DAGRes` | `cp_p_simulates_dagRes` | `PudlakRealMonotoneCore` | L2407 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Approximator & plucking chain core | `evalMax`, `RealApprox`, `RealPluckChain` | `PudlakCuttingPlanesLowerBound` | L76, L181, L227 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Monotone real `Clique–Coloring` lower bound | `monotone_real_circuit_clique_coloring_exp_lb` | `PudlakCuttingPlanesLowerBound` | L1053 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cutting Planes $2^{\Omega(n^{1/8})}$ `Clique–Coloring` LB | `cutting_planes_clique_coloring_exp_lower_bound` | `PudlakCuttingPlanesLowerBound` | L1337 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cutting Planes superpolynomial `Clique–Coloring` LB | `cutting_planes_clique_coloring_superpoly_lower_bound` | `PudlakCuttingPlanesLowerBound` | L1362 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Pudlák Cutting Planes unified synthesis | `pudlak_cutting_planes_synthesis` | `PudlakCuttingPlanesLowerBound` | L1418 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 2 (Cutting Planes Automatability, `9,565` LoC, Companion `P7`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Canonical binary arithmetic (`CorePolyTimeFn`) | `encodeNatB`, `encodeIntB`, `isCanonIntB`, `addIntB`, `mulIntB` | `CuttingPlanesWordArith` | L174, L1352, L1366, L1484, L1494 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Multiplication-only division check & soundness | `checkDivStepW_sound`, `checkCPProofWord_sound` | `CuttingPlanesVerifierCore` | L1387, L2222 | Yes | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| Clocked Cook–Reckhow CP verifier | `cpSystem`, `cpVerifier` | `CuttingPlanesVerifierCore` | L2298, L2333 | No | `[propext, Classical.choice, Quot.sound]` |
| CNF-tagged soundness & DAG extraction | `cpVerifier_accepts_cnf_sound`, `cpVerifier_of_dagResProof`, `cp_extracts_triangleDAG`, `cp_extracts_simplexDAG` | `CuttingPlanesVerifierCore` | L2349, L2492, L2836, L2996 | Yes | `[propext, Classical.choice, Quot.sound]` |
| GKMP word reduction & $\mathsf{NP}$-hardness of automating CP | `gkmpReductionW`, `automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard` | `CuttingPlanesAutomatabilityHardness` | L2701, L3353, L3461 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unified CP & Resolution automatability atlas | `cp_and_resolution_automatability_atlas` | `CuttingPlanesAutomatabilityHardness` | L3471 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 3 (OBDD Feasible Interpolation & Reordering Barriers, `13,482` LoC, Companion `P8`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| OBDD systems, soundness, & swap chains | `adjSwapChain`, `obddReorder_sound`, `obddProj_sound`, `obddConj_sound` | `OBDDProofSystemCore` | L1927, L2357–L2376 | Yes | `[propext, Quot.sound]` |
| `DAGRes` simulation & `gridTseitinCNF` exp separation | `obddProj_p_simulates_dagRes`, `parityConstraintOBDD_spec`, `obddProj_exponentially_separates_from_dagRes` | `OBDDProofSystemCore` | L2518, L2788, L3464 | Yes | `[propext, Quot.sound]` |
| `(10, 4)` OBDD feasible interpolation under `XBeforeY` | `obddProj_feasible_interpolation`, `obddProj_admits_feasible_interpolation` | `OBDDFeasibleInterpolation` | L3081, L3134 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Monotone OBDD feasible interpolation & `Clique–Coloring` | `obddProj_monotone_feasible_interpolation`, `obddProj_clique_coloring_exp_lower_bound` | `OBDDFeasibleInterpolation` | L3157, L3192 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cyclic matching & fixed-order unary `Clique–Coloring` | `shiftMatch_exp_lower_bound_vs_linear_reorder`, `unaryCC_obddProj_exp_lower_bound`, `unaryCC_vertexOrder_obddConj_poly_refutation` | `OBDDUnaryCCRefutation` | L478, L1001, L3270 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BIKS `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` separation | `biksReorderSepCNF`, `obddProj_biksReorderSep_exp_lower_bound`, `obddReorder_exponentially_separates_from_fixedOrder` | `OBDDReorderingSeparations` | L460, L889, L3389 | Yes | `[propext, Classical.choice, Quot.sound]` |
| OBDD proof-complexity grand synthesis | `obdd_proof_complexity_grand_synthesis` | `OBDDReorderingSeparations` | L3413 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 4 (Stabbing Planes Geometric Horizon, `9,761` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Farkas leaf certs, SP metrics, & choice-free soundness | `FarkasCert`, `spSize`, `spProofSize`, `spLeaves`, `spDepth`, `spUnarySize`, `sp_sound` | `StabbingPlanesCore` | L299, L440–L468, L493 | Yes | `[propext, Quot.sound]` |
| SP proof systems & `DAG-CP` / `DAGRes` simulations | `spSystem`, `unarySPSystem`, `sp_p_simulates_dagCP`, `sp_p_simulates_dagRes` | `StabbingPlanesCore` | L502, L508, L709, L718 | Yes | `[propext, Quot.sound]` |
| Linear equivalence `SP ≡_p Tree-R(CP)` | `treeRCPSystem`, `sp_equiv_treeRCP` | `StabbingPlanesCore` | L956, L1515 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Constant-depth `TC⁰`-Frege `p`-simulates `Unary-SP` | `tc0Frege_p_simulates_unarySP`, `frege_p_simulates_unarySP` | `StabbingPlanesCore` | L3213, L3220 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Balanced binary-search `PHP_n` ($O(n^3)$ size, $O(\log n)$ depth) | `FarkasDeriv`, `spBinarySearch`, `sp_refutes_php_poly` | `StabbingPlanesTseitinAndPHP` | L73, L698, L1435 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Quasipolynomial & cutwidth-polynomial `Tseitin` refutations | `sp_refutes_tseitin_quasipoly`, `sp_refutes_tseitin_cutwidth_poly` | `StabbingPlanesTseitinAndPHP` | L2074, L2714 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Strict separations `TreeRes, DAGRes ⊊_p SP` & `DAGRes ≰_p Unary-SP` | `dagRes_cannot_p_simulate_unarySP`, `dagRes_strictly_p_dominated_by_sp`, `treeRes_cannot_p_simulate_sp` | `StabbingPlanesTseitinAndPHP` | L3161, L3220, L3237 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BFIKPPR Lemma 17 real-communication extraction | `sp_extracts_realProtocol`, `sp_extracts_clause_search_realProtocol` | `StabbingPlanesLowerBounds` | L353, L682 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-separated monotone real circuit extraction & `Clique–Coloring` | `IsSplitSeparatedTree`, `sp_split_extracts_monotone_real_circuit`, `sp_split_clique_coloring_lb` | `StabbingPlanesLowerBounds` | L835, L1561, L2416 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Half-integral midpoint cube bounds (`allCubeCNF`, `unsatParityCNF`) | `sp_allCube_exp_size_and_depth_lb`, `sp_unsatParity_exp_size_and_depth_lb` | `StabbingPlanesLowerBounds` | L2709, L2717 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Superlinear `CG`-rank ($\Omega(n^2)$) vs `SP`-depth ($O(n)$) gap | `sp_vs_cg_rank_separation` | `StabbingPlanesLowerBounds` | L3114 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 11-conjunct Stabbing Planes grand atlas | `stabbing_planes_grand_atlas` | `StabbingPlanesLowerBounds` | L3236 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 5 (`NC¹`-Frege / `TreeFrege` / `DAGFrege` Diffie–Hellman Barrier, `40,060` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Additive DAG MP, Kalmár completeness, 3-to-2 CSA forest | `dagMP`, `fderives_kalmar`, `csa32W`, `CSAForest` | `BonetPitassiRazModExpCore` | L42, L665, L1970, L2062 | Yes | `[propext, Quot.sound]` |
| 4-to-2 CSA, `sumVecsW`, left multiplication distributivity | `frege_csa42W_eq`, `frege_mulVecW_distribL`, `frege_vec_decomp` | `BonetPitassiRazCRTModExp` | L316, L2768, L3275 | Yes | `[propext, Quot.sound]` |
| Complete $\mathbb{Z}/2^W\mathbb{Z}$ ring, order, & `ZeroAbove` | `frege_mulVecW_comm`, `frege_mulVecW_assoc`, `frege_subVecW_add`, `frege_zeroAbove_mulVecW` | `BonetPitassiRazModExpProof` | L837, L1660, L2355, L3153 | Yes | `[propext, Quot.sound]` |
| Euclidean uniqueness, `selectVec`, & `FModEq` | `frege_euclid_unique`, `frege_selectVec_hit`, `divConst`, `FModEq`, `fmodeq_unique_lt` | `BonetPitassiRazNumberTheoryCRT` | L762, L1762, L3038, L3379, L3455 | Yes | `[propext, Quot.sound]` |
| Exact branchless `NC¹` constant division & congruence calculus | `frege_divConst_spec`, `fmodeq_add`, `fmodeq_mul`, `fmodeq_reset`, `frege_div_of_fmodeq_zero` | `BonetPitassiRazModExpCRT` | L2042, L2387, L2683, L3102, L3312 | Yes | `[propext, Quot.sound]` |
| Small primes, primitive roots, discrete logs, & cancellation | `smallPrimes_spec`, `primRoot_spec`, `dlog_spec`, `dlog_mul`, `frege_coprime_cancel_mod` | `BonetPitassiRazSmallPrimes` | L1289, L2319, L2384, L2462, L2865 | Yes | `[propext, Quot.sound]` |
| Iterated small-prime product via discrete log | `prodModPrime`, `frege_prodModPrime_lt`, `frege_prodModPrime_nil` | `BonetPitassiRazCRTPow` | L1680, L2807, L3137 | Yes | `[propext, Quot.sound]` |
| Lagrange CRT reconstruction in single derivation | `crtReconstruct`, `frege_crtReconstruct_spec` | `BonetPitassiRazCRTRecon` | L1804, L2594 | Yes | `[propext, Quot.sound]` |
| CRT uniqueness & modular product `modProdConst` | `frege_crt_unique`, `frege_intProdConst_spec`, `frege_modProdConst_spec` | `BonetPitassiRazModExpLaws` | L1352, L2177, L3003 | Yes | `[propext, Quot.sound]` |
| Modular exponentiation laws `0, 1, ≡, +` | `frege_modExpConst_lt`, `_congr`, `_zero`, `_one`, `_add` | `BonetPitassiRazModExpAdd` | L795, L808, L1179, L1537, L3461 | Yes | `[propext, Quot.sound]` |
| Uniform poly bounds & power-of-power commutativity | `IsPolyBound`, `frege_proves_modPow_comm` | `BonetPitassiRazRepSqProof` | L42, L3444 | Yes | `[propext, Quot.sound]` |
| Raw DH formula unsatisfiability in DAG Frege | `dhPrivSize`, `frege_proves_dh_formula_unsat` | `BonetPitassiRazFregeBarrier` | L70, L362 | Yes | `[propext, Quot.sound]` |
| DH split CNF & exact/unsat characterization | `dhSplitCNF`, `dh_split_characterization`, `dh_split_unsat` | `BonetPitassiRazFregeBarrier` | L1546, L1677, L1698 | Yes | `[propext, Classical.choice, Quot.sound]`* |
| Poly-size `dhSplitCNF` refutations (`DAGFrege`, `TreeFrege`, `NC¹`-Frege) | `frege_proves_dh_split_poly_size`, `treeFrege_proves_dh_split_poly_size`, `nc1_frege_proves_dh_split_poly_size` | `BonetPitassiRazFregeBarrier` | L3105, L3239, L3275 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Worst-case DH bit hardness & generic FI break | `DiffieHellmanBitComputableInPPoly`, `DiffieHellmanBitHardness`, `dh_poly_refutation_and_interpolation_breaks_dh` | `BonetPitassiRazFregeBarrier` | L3351, L3357, L3382 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Theorems 2a, 2b, 2c (`DAGFrege`, `TreeFrege`, `NC¹`-Frege barriers) | `bonet_pitassi_raz_frege_non_interpolation_barrier`, `_treeFrege_`, `_nc1_frege_` | `BonetPitassiRazFregeBarrier` | L3419, L3431, L3444 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 5-conjunct Feasible Interpolation Horizon Synthesis | `feasible_interpolation_horizon_grand_synthesis` | `BonetPitassiRazFregeBarrier` | L3467 | Yes | `[propext, Classical.choice, Quot.sound]` |

*\*Note: `dhSplitCNF` itself uses `[propext, Quot.sound]`; `dh_split_characterization` and `dh_split_unsat` enter `[propext, Classical.choice, Quot.sound]`.*

### Part 6 (Non-Split `BPHP` Dichotomy & Semantic vs. Syntactic Cutting Planes, `18,944` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| `(Γ₀, Γ₁)` & unconditional `X₀, X₁` certificates | `IsRealGammaCertificate`, `IsRealUnsatCertificate`, `isRealGammaCertificate_iff_vecs` | `MonotoneUnsatCertificateCore` | L229, L239, L273 | Yes | `[propext, Classical.choice, Quot.sound]` |
| HP17 Lemma 9 projection to sub-CNF | `unsatCertificate_projection_to_gammaCertificate` | `MonotoneUnsatCertificateCore` | L480 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Bridge-split `CP` lifting & certificate extraction | `cp_nonSplit_to_bridge_split`, `cp_extracts_monotone_real_unsat_certificate` | `MonotoneUnsatCertificateCore` | L1429, L1487 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Binary-gate monotone real circuit normalization | `AllBinaryMRC`, `normalizeToBinaryMRC_spec` | `MonotoneUnsatCertificateCore` | L1513, L1555 | Yes | `[propext, Quot.sound]` |
| Weak Bit Pigeonhole formula & unsatisfiability | `bphpCNF`, `bphpCNF_width_le`, `bphp_unsat` | `BitPigeonholeCPLowerBound` | L231, L261, L521 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Graph-chromatic certificate projection | `bphp_unsatCertificate_to_graph_chromatic` | `BitPigeonholeCPLowerBound` | L677 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Spanning-forest rank, closure, & chromatic `2^r` LB | `graphRank`, `graphClosure`, `graph_chromatic_mrc_lower_bound` | `BitPigeonholeCPLowerBound` | L818, L822, L2674 | No / Yes | `[propext, Classical.choice, Quot.sound]` |
| Weak `BPHP` doubly-exponential `MRC` & `CP` LBs | `bphp_monotone_real_certificate_exp_lb`, `bphp_cp_exponential_lower_bound`, `bphp_cp_exponential_lower_bound_with_cnf_upper` | `BitPigeonholeCPLowerBound` | L2824, L2851, L2917 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Gentzen `PK`-Frege to Hilbert `Frege` / `EF` / `ER` compilers | `pkFregeToFrege`, `frege_p_simulates_pkFrege`, `ef_p_simulates_pkFrege`, `er_p_simulates_pkFrege` | `PKFregeToFregeCompiler` | L2620, L2643, L2711, L2793 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unary vs. binary `PHP` dichotomy in Cutting Planes | `cp_unary_poly_vs_binary_exp_php_dichotomy` | `UnaryVsBinaryPigeonholeDichotomy` | L86 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Polynomial `PK`/`Frege`/`EF`/`ER` refutations of `bphpCNF` | `bphp_pkFrege_poly_refutation`, `bphp_frege_poly_refutation`, `bphp_ef_poly_refutation`, `bphp_er_poly_refutation` | `UnaryVsBinaryPigeonholeDichotomy` | L1712, L1932, L1941, L1950 | Yes | `[propext, Classical.choice, Quot.sound]` |
| $O(\log N)$-width `CP* ⊊_p {PK, Frege, EF, ER}` & non-sim. | `cp_cannot_p_simulate_pkFrege`, `unaryCP_strictly_p_dominated_by_frege`, `bphp_log_width_cp_vs_frege_ef_separation` | `UnaryVsBinaryPigeonholeDichotomy` | L2025, L2125, L2152 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `SemCP` soundness & syntactic `CP` simulation | `semanticCPSystem`, `semCP_sound`, `semCP_p_simulates_cp` | `SemanticVsSyntacticCuttingPlanes` | L374, L360, L552 | Yes | `[propext, Quot.sound]` |
| General 2-premise `SemCP` real interp. & `Clique–Coloring` LB | `semCP_extracts_monotone_real_interpolant`, `semCP_clique_coloring_exp_lb`, `semCP_clique_coloring_superpoly_lb` | `SemanticVsSyntacticCuttingPlanes` | L2162, L2191, L2214 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Prop. 7 linear-equation aggregation & `O(m)` `SemCP` proof | `aggLinEq`, `aggLinEq_coeff_and_rhs_bound`, `unsat_linEqs_semCP_linear` | `SemanticVsSyntacticCuttingPlanes` | L2833, L3024, L3265 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Prop. 8 batch/single slack elimination | `prop8_batch_slack_elim`, `prop8_single_slack_elim` | `SemanticVsSyntacticCPSeparation` | L1053, L1150 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Claim 11 interval DP & Lemma 10 `F(A) ↔ S(A)` translations | `fhl16_claim11_sum_le_one`, `fhl16_claim11_pairs_of_sum`, `fhl16_lemma10_F_to_S`, `fhl16_lemma10_F_to_S_sem`, `fhl16_lemma10_S_to_F` | `SemanticVsSyntacticCPSeparation` | L2087, L2277, L3088, L3136, L3477 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| Lemma 9 (`S(A)` `SemCP` UB & `T(A)` exp. LB) | `fhl16_lemma9_S_unsat`, `fhl16_lemma9_S_semCP`, `fhl16_lemma9_S_to_T`, `fhl16_lemma9_T_cliqueColoring_lb` | `FHL16SeparationAndKSemCP` | L403, L479, L693, L1783 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Theorem 12 & strict separation `CP ⊊_p SemCP` | `fhl16_theorem12_separation`, `cp_strictly_p_dominated_by_semCP` | `FHL16SeparationAndKSemCP` | L2078, L2156 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Corollary 13 single-equation `SemCP` vs. `CP` separation | `fhl16_single_equation_cp_exp_lb` | `FHL16SeparationAndKSemCP` | L2297 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `k`-ary `SemCP` hierarchy & FHL16 Open Problems 14–16 | `KSemCPProof`, `kSemCP_sound`, `kSemCP_p_simulates_semCP`, `kSemCP_mono`, `FHL16OpenProblem14`–`16` | `FHL16SeparationAndKSemCP` | L2415, L2475, L2536, L2574, L2592–L2611 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 7 (Disjoint `NP` Pairs, Canonical Pairs, GSZ/GSSZ, & Finite Consistency, `7,337` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Three-way transducer equivalence & Cook–Levin reduction | `bmPolyTimeFn_iff_polyTimeBlockMap`, `corePolyTimeFn_iff_polyTimeBlockMap`, `inBM_NP_cookLevin_reduction` | `PolyTimeTransducerBridge` | L2204, L2209, L2223 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `(DisjNP, ≤_m^pp)` preorder, `join` LUB, & `P/poly` pullback | `DisjNPPair`, `DisjNPReduces`, `inPPoly_comp_corePolyTimeFn`, `disjNP_join_le_iff` | `DisjointNPPairsCore` | L1255, L1270, L915, L1545 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Downward closure of separability & `P=NP` / `NP=coNP` collapses | `isSeparableInP_of_reduces`, `isSeparableInPPoly_of_reduces`, `p_eq_np_implies_all_disjNP_separable`, `np_eq_conp_implies_all_disjNP_np_conp_separable` | `DisjointNPPairsCore` | L1342, L1349, L1396, L1417 | Yes | `[propext, Classical.choice, Quot.sound]` / `[propext]` |
| Razborov canonical pair & simulation functoriality | `canonicalPair`, `optimalSimulates_implies_canonicalPair_reduces`, `pSimulates_implies_canonicalPair_reduces` | `CanonicalPairsAndOptimalSystems` | L247, L267, L285 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Invertible SAT padding & GSZ (*TCS* 2007) universal representation | `padFormulaWord`, `unpadX`, `gssz_canonicalPair_exists`, `gssz_every_disjNP_equiv_canonicalPair` | `CanonicalPairsAndOptimalSystems` | L580, L659, L1303, L1310 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Full `DisjNP`-completeness & weak-autom. collapse for optimal systems | `optimal_proofSystem_implies_complete_for_all_disjNP`, `optimal_weaklyAutomatizable_implies_all_disjNP_separable`, `optimal_ppolySeparator_implies_all_disjNP_ppoly_separable` | `CanonicalPairsAndOptimalSystems` | L1319, L1327, L1334 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Exact `InPPoly ↔ InterpCircuit` & `FI ↔ CanonicalPair` equivalence | `inPPoly_iff_exists_interpCircuit_family`, `feasible_interpolation_iff_canonicalPair_separable`, `dagRes_canonicalPair_polySeparable`, `cuttingPlanes_monotone_separable` | `CanonicalPairsInterpolationBridge` | L759, L987, L1042, L1050 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-restriction lifting & BPR canonical-pair / optimal barrier | `SimulatesSplitRestriction`, `hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation`, `PolyRefutesDHSplit`, `bonet_pitassi_raz_canonicalPair_barrier` | `CanonicalPairsInterpolationBridge` | L1472, L1483, L1508, L1595 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Choice-free Pudlák finite-consistency bounds & speedups | `conSent_not_polyBounded`, `pudlak_finite_incompleteness_lb`, `finite_second_incompleteness`, `reflProof_no_poly_simulation_of_con`, `reflPlusCon_proves_con_short` | `PudlakFiniteConsistencyBounds` | L46, L53, L60, L78, L88 | Yes | `[propext, Quot.sound]` |
| Cook–Reckhow poly-bounded collapse to `NP ∩ coNP`-separability | `polyBounded_proofSystem_implies_np_closed_under_complement`, `polyBounded_implies_all_disjNP_npconp_separable`, `polyBounded_implies_canonicalPair_npconp_separable` | `PudlakFiniteConsistencyBounds` | L105, L113, L120 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 29-conjunct 7-group master atlas & contrapositives | `cook_reckhow_disjnp_finite_consistency_atlas`, `p_eq_np_disjNP_summary`, `hard_disjNP_pair_consequences` | `DisjNPAndFiniteConsistencyAtlas` | L68, L191, L201 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 8 (Clause-Selector `UnsatCert`, Broken Mosquito Screen, & Random $\Theta(\log n)$-CNF `CP` Bounds, `9,499` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Complement-dual real circuits & quantile threshold cuts | `dualMRC`, `dualMRC_spec`, `mrc_gate_threshold_cut`, `mrc_threshold_monotone_bool` | `CuttingPlanesRealInterpolationCore` | L129, L204, L236, L288 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Symmetric `SplitCNF` polarity duality & unified real FI | `SplitCNF.zNegOnlyInB`, `flipDualSplitCNF`, `cp_flipDualSplit`, `cp_to_monotone_real_interpolant` | `CuttingPlanesRealInterpolationCore` | L299, L398, L943, L980 | Yes | `#[]` / `[propext, Quot.sound]` / `+choice` |
| Global clause-selector `UnsatCert` predicates & `CP` extraction | `selectClauses`, `isUnsatSelector_monotone`, `isSatSelector_antitone`, `IsClauseSelectorUnsatCert`, `cp_to_clause_selector_unsatCert` | `CuttingPlanesRealInterpolationCore` | L1077, L1114, L1129, L1139, L1642 | Yes | `#[]` / `[propext, Quot.sound]` / `+choice` |
| Partitioned `(X₀, X₁)` `UnsatCert` & promise projection (`AllBinaryMRC`) | `cp_to_monotone_real_unsatCert`, `hp_unsatCert_subcnf_projection` | `CuttingPlanesRealInterpolationCore` | L1722, L1741 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Generic `[DecidableEq ι]` weighted Erdős–Rado sunflower approximation | `GenRealApprox`, `ValidGenRealApprox`, `GenRealPluckChain`, `exists_genRealPluckChain`, `gen_mrc_approx_circuit` | `CuttingPlanesRealInterpolationCore` | L1764, L1776, L1862, L1979, L2236 | Yes | `[propext, Quot.sound]` / `+choice` |
| Broken Mosquito Screen (`BMS_m`) graphs & disjointness (`m ≥ 3`) | `bmsVertices`, `bmsGoodGraph`, `bmsBadGraph`, `SeparatesBMS`, `bms_disjoint` | `BrokenMosquitoScreenRealLB` | L70, L219, L224, L229, L324 | Yes | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| `BMS_m` split encoding, permutation counting, & $2^{\Omega(m^{1/6})}$ LBs | `bmsSplitCNF`, `card_bmsPerms_containing_le`, `monotone_real_circuit_bms_exp_lb`, `cp_bms_exp_lb` | `BrokenMosquitoScreenRealLB` | L461, L1566, L2898, L3014 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Tightened $2^{\Omega((n/\log^2 n)^{1/6})}$ `Clique–Coloring` `MRC` & `CP` LBs | `monotone_real_circuit_clique_coloring_tight_exp_lb`, `cp_clique_coloring_tight_exp_lb` | `BrokenMosquitoScreenRealLB` | L3088, L3223 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Finite uniform `KCNF` & high-probability unsatisfiability | `KClause`, `KCNF`, `satKCNFs`, `random_kcnf_whp_unsat` | `HrubesPudlakRandomCNFCPLB` | L63, L66, L239, L275 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| Random-vs-planted `MRC` indistinguishability & quasipoly LB | `kcnfUniversalTable`, `plantedKCNFs`, `hp_random_vs_planted_monotone_real_lb`, `hp_random_vs_planted_quasipoly_size_lb` | `HrubesPudlakRandomCNFCPLB` | L405, L421, L614, L657 | Yes / No | `[propext]` / `+choice, Quot.sound` |
| Random $\Theta(\log n)$-CNF typical events & $2^{\Omega(n^{1/8})}$ `CP` LB | `hpParamL`–`hpParamP`, `hpGoodCNF`, `HrubesPudlakGoodKCNF`, `card_not_hrubesPudlakGoodKCNF_le`, `hp_gamma_mrc_exp_lb`, `hp_unsatCert_of_goodKCNF`, `hrubes_pudlak_random_kcnf_cp_exp_lb` | `HrubesPudlakRandomCNFCPLB` | L695–L713, L778, L2715, L2826, L2923, L3343, L3432 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| 4-package real-interpolation, `BMS`, & random-SAT grand atlas | `cp_real_interpolation_package`, `monotone_real_and_cp_explicit_lb_package`, `hrubes_pudlak_random_cnf_lb_package`, `cp_space_lifting_and_stabbing_planes_bridge_package`, `cutting_planes_real_interpolation_and_random_sat_atlas` | `CuttingPlanesRealInterpolationAtlas` | L257, L265, L273, L284, L305 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Cross-Referenced Support Modules (Imported by Parts 5–8 / Synthesis)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Frege `CNFProofSystem` wrappers (`DAGFrege`, `TreeFrege`, `NC¹`-Frege) | `dagFregeCNFSystem`, `treeFregeCNFSystem`, `logDepthFregeCNFSystem` | `FregeTreeAndLogDepthEquiv` | L3236, L3242, L3248 | Yes | `[propext, Quot.sound]` |
| Concrete `<EF, WRP>` canonical pair conjunct #5 | `wrp_ef_tfnp_concrete_canon_pair_theorem` | `EFTFNPCanonicalPair` | L2953 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Finitistic proof system & finite consistency base | `FinitisticProofSystem`, `pudlak_con_n_length_lower_bound` | `PudlakFinitisticConsistencyBounds` | imported | Yes | `[propext, Quot.sound]` |
| Krajíček–Pudlák reflection criterion (`EFIsPOptimal ↔ EFProvesAllSoundRfn`) | `ef_p_optimal_iff_ef_proves_all_sound_rfn` | `EFReflectionPrinciple` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| Constant-line-space ($\le 4$) `phpCNF` `CP` vs $\Omega(n^2)$ `Res` total space | `cp_const_line_space_vs_res_quadratic_total_space` | `BonacinaTotalSpaceLowerBounds` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| `TriangleDAG ↔ MonotoneRealCircuit` & `GGKS` lifting grand atlas | `communication_lifting_grand_atlas` | `CommunicationLiftingGrandAtlas` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
