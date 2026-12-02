# Tree-like vs. DAG-like, Sub-Resolution, Space, Autarky, Parameterized, Optimal-Tradeoff & Interactive Proof Complexity Atlas in Lean 4 Artifact Map

This document maps every section, theorem, and table in `main.tex` to its exact verified declaration in the public Lean 4 development (`https://github.com/joshlf/pnp`, commit `c3cea3b`, Lean `v4.34.0`). Every module compiles with zero `sorry` placeholders and zero custom axioms, and all metrics below were verified directly via Lean 4.34.0 kernel reflection (`Lean.collectAxioms` and `!Lean.isNoncomputable`).

## 1. Audited Module Inventory (52 Modules, 107,461 LoC)

| Pillar / Module | LoC | Total Decls | Exported | `#[]` | Choice-Free | `Classical.choice` | Computable | Noncomp | HB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **TreeCP & Res($\oplus$) (5 mods)** | **13,877** | **2,971** | **1,756** | **694** | **2,267** | **704** | **2,971** | **0** | **1/5** |
| `PNP/TreeCPCommunicationCore.lean` | 3,230 | 1,014 | 605 | 320 | 923 | 91 | 1,014 | 0 | 1.6M |
| `PNP/TreeCPDensityCore.lean` | 3,339 | 801 | 519 | 159 | 543 | 258 | 801 | 0 | def. |
| `PNP/TreeCPVsDAGCP.lean` | 2,136 | 315 | 95 | 33 | 231 | 84 | 315 | 0 | def. |
| `PNP/ResXorLinearAlgebraCore.lean` | 3,321 | 529 | 432 | 166 | 428 | 101 | 529 | 0 | def. |
| `PNP/TreeResXorAndAtlas.lean` | 1,851 | 312 | 105 | 16 | 142 | 170 | 312 | 0 | def. |
| **Regular Resolution (3 mods)** | **5,066** | **1,058** | **496** | **177** | **1,035** | **23** | **1,058** | **0** | **0/3** |
| `PNP/RegularResAndROBP.lean` | 1,746 | 387 | 260 | 100 | 387 | 0 | 387 | 0 | def. |
| `PNP/OrderingPrincipleSeparation.lean` | 1,311 | 389 | 142 | 39 | 381 | 8 | 389 | 0 | def. |
| `PNP/RegularVsDAGResolution.lean` | 2,009 | 282 | 94 | 38 | 267 | 15 | 282 | 0 | def. |
| **PoolRes & CDCL+Restarts (6 mods)** | **12,910** | **2,192** | **973** | **546** | **1,647** | **545** | **2,192** | **0** | **0/6** |
| `PNP/PoolResolutionCore.lean` | 1,359 | 265 | 184 | 79 | 252 | 13 | 265 | 0 | def. |
| `PNP/PoolResStageElim.lean` | 2,892 | 466 | 145 | 60 | 247 | 219 | 466 | 0 | def. |
| `PNP/PoolResLemmaExtract.lean` | 2,086 | 254 | 135 | 27 | 152 | 102 | 254 | 0 | def. |
| `PNP/PoolResBeatsRegularRes.lean` | 2,160 | 305 | 29 | 15 | 180 | 125 | 305 | 0 | def. |
| `PNP/CDCLAssertingLearningCore.lean` | 1,796 | 522 | 315 | 209 | 491 | 31 | 522 | 0 | def. |
| `PNP/CDCLRestartsEquivDAGRes.lean` | 2,617 | 380 | 165 | 156 | 325 | 55 | 380 | 0 | def. |
| **Asym. Delayer, $\mathrm{LNP}_n$ & Riis Gap (4 mods)** | **5,928** | **1,394** | **600** | **519** | **1,292** | **102** | **1,389** | **5** | **1/4** |
| `PNP/AsymmetricProverDelayerCore.lean` | 1,033 | 236 | 146 | 120 | 231 | 5 | 236 | 0 | def. |
| `PNP/LeastNumberPrincipleSeparations.lean` | 1,242 | 368 | 95 | 21 | 362 | 6 | 368 | 0 | def. |
| `PNP/RiisCombinatorialGapTheorem.lean` | 3,351 | 772 | 341 | 374 | 689 | 83 | 767 | 5 | 1.6M |
| `PNP/FirstOrderTreeVsDAGResolutionAtlas.lean` | 302 | 18 | 18 | 4 | 10 | 8 | 18 | 0 | def. |
| **Frege Balancing & $\mathsf{NC}^1$ (3 mods)** | **8,211** | **3,005** | **1,785** | **1,210** | **2,634** | **371** | **3,005** | **0** | **0/3** |
| `PNP/FregeTreeAndDepthCore.lean` | 2,862 | 1,061 | 902 | 666 | 1,061 | 0 | 1,061 | 0 | def. |
| `PNP/SpiraFormulaBalancing.lean` | 1,960 | 727 | 462 | 245 | 682 | 45 | 727 | 0 | def. |
| `PNP/FregeTreeAndLogDepthEquiv.lean` | 3,389 | 1,217 | 421 | 299 | 891 | 326 | 1,217 | 0 | def. |
| **Prover--Liar Logical Games (3 mods)** | **7,823** | **3,066** | **1,859** | **1,379** | **3,037** | **29** | **3,066** | **0** | **2/3** |
| `PNP/BussPudlakLiarGameCore.lean` | 2,222 | 970 | 873 | 653 | 970 | 0 | 970 | 0 | def. |
| `PNP/BussPudlakGameToFrege.lean` | 3,162 | 1,355 | 716 | 515 | 1,346 | 9 | 1,355 | 0 | 1.6M |
| `PNP/BussPudlakFregeGameEquiv.lean` | 2,439 | 741 | 270 | 211 | 721 | 20 | 741 | 0 | 1.6M |
| **OBDD Proof Systems (4 mods)** | **13,482** | **2,544** | **983** | **536** | **1,804** | **740** | **2,543** | **1** | **4/4** |
| `PNP/OBDDProofSystemCore.lean` | 3,491 | 807 | 578 | 313 | 784 | 23 | 807 | 0 | 1.6M |
| `PNP/OBDDFeasibleInterpolation.lean` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 | 1.6M |
| `PNP/OBDDUnaryCCRefutation.lean` | 3,275 | 734 | 229 | 51 | 438 | 296 | 734 | 0 | 1.6M |
| `PNP/OBDDReorderingSeparations.lean` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 | 1.6M |
| **Parameterized Proof Complexity (4 mods)** | **9,160** | **1,789** | **1,602** | **405** | **1,350** | **439** | **1,785** | **4** | **1/4** |
| `PNP/ParameterizedProofSystemsCore.lean` | 2,616 | 676 | 498 | 261 | 545 | 131 | 672 | 4 | def. |
| `PNP/DantchevMartinRhodesWeightedGameLB.lean` | 3,403 | 557 | 557 | 96 | 377 | 180 | 557 | 0 | def. |
| `PNP/BeyersdorffGalesiLauriaCliqueDPLLLB.lean` | 2,721 | 537 | 528 | 48 | 423 | 114 | 537 | 0 | 800k |
| `PNP/ParameterizedProofComplexityAtlas.lean` | 420 | 19 | 19 | 0 | 5 | 14 | 19 | 0 | def. |
| **Width & Degree Trade-Off Optimality (4 mods)** | **8,025** | **1,215** | **465** | **216** | **652** | **563** | **1,201** | **14** | **4/4** |
| `PNP/GraphOrderingPrincipleCore.lean` | 3,482 | 646 | 172 | 160 | 404 | 242 | 645 | 1 | 1.6M |
| `PNP/BonetGalesiWidthOptimalityLB.lean` | 1,389 | 239 | 111 | 21 | 94 | 145 | 239 | 0 | 1.2M |
| `PNP/GalesiLauriaPCDegreeOptimalityLB.lean` | 2,962 | 320 | 172 | 35 | 152 | 168 | 307 | 13 | 1.6M |
| `PNP/WidthAndDegreeOptimalityAtlas.lean` | 192 | 10 | 10 | 0 | 2 | 8 | 10 | 0 | 800k |
| **Interactive Liar Games & MA/AM (4 mods)** | **7,053** | **1,450** | **918** | **457** | **1,219** | **231** | **1,450** | **0** | **0/4** |
| `PNP/PropositionalLiarGamesCore.lean` | 2,462 | 1,061 | 672 | 411 | 1,026 | 35 | 1,061 | 0 | def. |
| `PNP/LiarGameLowerBoundsAndSpeedups.lean` | 682 | 73 | 36 | 5 | 57 | 16 | 73 | 0 | def. |
| `PNP/MerlinArthurProofSystemsAndCollapse.lean` | 3,483 | 304 | 198 | 41 | 133 | 171 | 304 | 0 | def. |
| `PNP/InteractiveAndProbabilisticProofAtlas.lean` | 426 | 12 | 12 | 0 | 3 | 9 | 12 | 0 | def. |
| **Subtotal (40 baseline modules)** | **91,535** | **20,684** | **11,437** | **6,139** | **16,937** | **3,747** | **20,660** | **24** | **13/40** |
| **Tree-Res($k$) & Dynamical Space (4 mods)** | **2,385** | **679** | **630** | **255** | **619** | **60** | **679** | **0** | **4/4** |
| `PNP/TreeResKAndSpaceCore.lean` | 1,386 | 525 | 486 | 214 | 488 | 37 | 525 | 0 | 1.6M |
| `PNP/DynamicalSatisfiabilityResKSpace.lean` | 634 | 121 | 111 | 41 | 111 | 10 | 121 | 0 | 1.6M |
| `PNP/TreeResKStrictSizeHierarchy.lean` | 247 | 30 | 30 | 0 | 20 | 10 | 30 | 0 | 1.6M |
| `PNP/TreeResKAndDynamicalSpaceAtlas.lean` | 118 | 3 | 3 | 0 | 0 | 3 | 3 | 0 | 1.6M |
| **Autarky & Deficiency Resolution (4 mods)** | **4,073** | **531** | **387** | **146** | **355** | **176** | **531** | **0** | **3/4** |
| `PNP/AutarkyAndLeanKernelCore.lean` | 2,747 | 360 | 255 | 116 | 241 | 119 | 360 | 0 | 1.6M |
| `PNP/DeficiencyMUAndTreeResUB.lean` | 936 | 141 | 103 | 30 | 101 | 40 | 141 | 0 | 1.6M |
| `PNP/DeficiencyLowerBoundsAndAutarkyDuality.lean` | 254 | 26 | 25 | 0 | 13 | 13 | 26 | 0 | 1.6M |
| `PNP/AutarkyAndDeficiencyResolutionAtlas.lean` | 136 | 4 | 4 | 0 | 0 | 4 | 4 | 0 | def. |
| **Fine-Grained Sub-Resolution (4 mods)** | **9,468** | **2,184** | **735** | **418** | **1,691** | **493** | **2,183** | **1** | **0/4** |
| `PNP/SubResolutionHierarchyCore.lean` | 3,487 | 827 | 424 | 277 | 752 | 75 | 827 | 0 | def. |
| `PNP/OrderedResVsTreeResIncomparability.lean` | 2,253 | 629 | 107 | 14 | 493 | 136 | 629 | 0 | def. |
| `PNP/LinearAndInputResSeparations.lean` | 3,468 | 713 | 191 | 127 | 444 | 269 | 712 | 1 | def. |
| `PNP/SubResolutionGrandAtlas.lean` | 260 | 15 | 13 | 0 | 2 | 13 | 15 | 0 | def. |
| **Subtotal (12 new v5 modules)** | **15,926** | **3,394** | **1,752** | **819** | **2,665** | **729** | **3,393** | **1** | **7/12** |
| **Grand Total (52 Modules)** | **107,461** | **24,078** | **13,189** | **6,958** | **19,602** | **4,476** | **24,053** | **25** | **20/52** |

- **Choice-free rate:** 19,602 / 24,078 compiled declarations (81.41%; 78.52% across the 12 new v5 modules, including 91.16% across the four `Tree-Res(k)` space modules).
- **Computability rate:** 24,053 / 24,078 declarations (99.90%), with 25 `noncomputable` items total (24 baseline + 1 private v5 helper):
  - *Baseline (24):* `pullbackOrderFromEmb` (`PNP/OBDDReorderingSeparations.lean:834`, `#[]`), `riisInfiniteModelDelayer` (`PNP/RiisCombinatorialGapTheorem.lean:630`) plus 4 private compactness helpers (`riisPrefSeq:1265`, `riisInfVal:1302`, `nextCanon:1813`, `nthCanon:1844`), 4 parameterized language sets (`weightedSatParamLang:1366`, `coWSatParamLang:1378`, `weightedUnsatParamLang:1382`, `wmcUnsatParamLang:1466` in `PNP/ParameterizedProofSystemsCore.lean`), private `mgtNegProd` (`PNP/GraphOrderingPrincipleCore.lean:2098`), and 13 multilinear/Sherali--Adams Mathlib bridges in `PNP/GalesiLauriaPCDegreeOptimalityLB.lean`.
  - *New v5 modules (1 private, 0 public):* `private noncomputable def linSepDelayer` (`PNP/LinearAndInputResSeparations.lean:2580`, `[propext, Classical.choice, Quot.sound]`). All 4 `Tree-Res(k)` modules (679/679) and all 4 Autarky/Deficiency modules (531/531) are 100.0% computable.

## 2. Paper-to-Lean Declaration Correspondence

| Paper Reference | Lean Symbol | Module & Line | Computable | Lean Axioms |
|---|---|---|---|---|
| Atlas Summary (Sec. 1, Fig. 1) | `master_tree_vs_dag_phase_transition_atlas` | `PNP/TreeResXorAndAtlas.lean:1807` | `true` | `[propext, Classical.choice, Quot.sound]` |
| 6-Tier SAT-Solver Lattice (Sec. 1, Sec. 2.3) | `sat_solver_resolution_lattice_synthesis` | `PNP/CDCLRestartsEquivDAGRes.lean:2566` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Tree-Resolution Hierarchy (Sec. 2.1) | `RegularResProof`, `SearchROBP` | `PNP/RegularResAndROBP.lean` | `true` | `[propext]` |
| TreeRes $\le_p$ RegularRes (Sec. 2.1) | `treeRes_to_regularRes` | `PNP/RegularResAndROBP.lean:1715` | `true` | `[propext, Quot.sound]` |
| RegularRes = SearchROBP (Sec. 2.1) | `regularRes_duality_and_embeddings` | `PNP/RegularResAndROBP.lean:1731` | `true` | `[propext, Quot.sound]` |
| TreeRes $\subsetneq_p$ RegularRes (Sec. 2.1) | `gtCNF_treeRes_exp_lower_bound`, `treeRes_strictly_p_dominated_by_regularRes` | `PNP/OrderingPrincipleSeparation.lean:1204,1249` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Guarded $GT'_k$ & RegularRes LB (Sec. 2.1) | `ajpuGtCNF` | `PNP/RegularVsDAGResolution.lean` | `true` | `[propext, Quot.sound]` |
| RegularRes $\subsetneq_p$ DAGRes (Sec. 2.1) | `ajpuGtCNF_regularRes_exp_lower_bound`, `regularRes_strictly_p_dominated_by_dagRes` | `PNP/RegularVsDAGResolution.lean:1836,1870` | `true` | `[propext, Classical.choice, Quot.sound]` |
| 3-Tier Resolution Atlas (Sec. 2.1) | `complete_resolution_refinement_hierarchy` | `PNP/RegularVsDAGResolution.lean:1959` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Pool Resolution Calculus & Soundness (Sec. 2.2) | `PoolResNode`, `poolDFSCheck`, `PoolResProof`, `poolRes_sound`, `poolRes_sound_unSatWord`, `poolResSystem` | `PNP/PoolResolutionCore.lean:63,102,615,637,649,654` | `true` | `#[]` (`Node`), `[propext, Quot.sound]` |
| PoolRes Simulations (`Tree/Reg ≤ Pool ≤ DAG`) (Sec. 2.2) | `poolRes_to_dagRes`, `dagRes_p_simulates_poolRes`, `regularRes_to_poolRes`, `poolRes_p_simulates_regularRes`, `treeRes_to_poolRes` | `PNP/PoolResolutionCore.lean:803,808,1141,1147,1156` | `true` | `[propext, Quot.sound]` (`to_dag`), Choice (`regular/tree`) |
| Stage Elimination & Lemma Extraction (Sec. 2.2) | `OrdPoolInv`, `findCollision`, `buildPPi`; `deriveCycLemma`, `processWList` | `PNP/PoolResStageElim.lean`, `PNP/PoolResLemmaExtract.lean` | `true` | `[propext, Classical.choice, Quot.sound]` |
| RegularRes $\subsetneq_p$ PoolRes on $GT'_k$ (Sec. 2.2) | `ajpuGtCNF_poolRes_poly_refutation`, `poolRes_exp_separates_regularRes`, `regularRes_strictly_p_dominated_by_poolRes` | `PNP/PoolResBeatsRegularRes.lean:1878,2092,2143` | `true` | `[propext, Classical.choice, Quot.sound]` |
| CDCL+Restarts Calculus & Soundness (Sec. 2.3) | `CDCLStep`, `CDCLState`, `CDCLRefutation`, `cdcl_sound`, `cdcl_sound_unSatWord`, `cdclSystem` | `PNP/CDCLAssertingLearningCore.lean:1239,1254,1336,1397,1409,1414` | `true` | `#[]` (`Step`/`State`), `[propext]` (`Refutation`), `[propext, Quot.sound]` (`sound`) |
| CDCL+Restarts $\le_p$ DAGRes (Sec. 2.3) | `cdclRefutation_to_dagRes`, `dagRes_p_simulates_cdcl` | `PNP/CDCLAssertingLearningCore.lean:1744,1778` | `true` | `[propext, Classical.choice, Quot.sound]` |
| UP Quiescence, Absorption, & Potential (Sec. 2.3) | `IsUPQuiescentAssign`, `UPAbsorbed`, `upCloseAssign`, `sumUpScore` | `PNP/CDCLRestartsEquivDAGRes.lean:60,169,466,654` | `true` | `#[]` |
| DAGRes $\le_p$ CDCL+Restarts & Equivalence (Sec. 2.3) | `dagResToCDCLRefutation`, `dagRes_to_cdclRefutation`, `cdcl_p_simulates_dagRes`, `cdcl_equiv_dagRes` | `PNP/CDCLRestartsEquivDAGRes.lean:2282,2302,2320,2365` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Asymmetric Delayers & Comb vs. PHP (Sec. 2.4) | `NatMassDelayer`, `PosFrac`, `FracAsymDelayer`, `natMassDelayer_treeRes_lower_bound`, `symDelayer_comb_log_ceiling`, `asymDelayer_php_factorial_lb`, `asymDelayer_php_superexp_and_exp_lb` | `PNP/AsymmetricProverDelayerCore.lean:66,143,159,169,417,960,1012` | `true` | `#[]` (`Types`), `[propext, Quot.sound]` (`natMass`, `comb`), `[propext, Classical.choice, Quot.sound]` (`php`) |
| $\mathrm{LNP}_n$ Regular/DAG vs. TreeRes (Sec. 2.4) | `lnpCNF`, `lnpSearchROBP`, `lnpCNF_poly_regularRes_refutation`, `lnpCNF_poly_dagRes_refutation`, `lnpCNF_unsat`, `lnpCNF_exp_treeRes_lower_bound`, `treeRes_strictly_p_dominated_by_regularRes_on_lnp` | `PNP/LeastNumberPrincipleSeparations.lean:97,724,780,788,795,1131,1147` | `true` | `[propext, Quot.sound]` (`poly`/`unsat`), `[propext, Classical.choice, Quot.sound]` (`exp`/`sep`) |
| Riis Relational Gap & Compactness (Sec. 2.4) | `RelAEPrinciple`, `relAECNF`, `InfiniteModelOf`, `riisInfiniteModelDelayer`, `infinite_model_implies_exp_treeRes`, `HerbrandInstUnsat`, `sk_compactness`, `herbrand_depth_implies_poly_treeRes`, `herbrand_depth_implies_const_treeRes`, `riis_combinatorial_gap_dichotomy`, `lnpRelPrinciple`, `lnp_infinite_model`, `lnpRelPrinciple_exp_treeRes_from_riis` | `PNP/RiisCombinatorialGapTheorem.lean:94,303,335,630,804,1003,1985,3231,3240,3256,3283,3301,3342` | `true` (`false` for `riisInfiniteModelDelayer`) | `#[]` (`RelAEPrinciple`, `lnpRelPrinciple`), `[propext, Quot.sound]` (`lnp_infinite_model`), `[propext, Classical.choice, Quot.sound]` (`dichotomy`/`sk`) |
| First-Order Gap & Delayer Atlas (Sec. 1, Sec. 2.4) | `natMassToFracAsymDelayer`, `asymmetric_vs_symmetric_delayer_summary`, `constContradictionRelPrinciple`, `constContradictionRelPrinciple_const_treeRes`, `lnp_and_gt_tree_vs_regular_collapse`, `first_order_resolution_gap_and_delayer_atlas` | `PNP/FirstOrderTreeVsDAGResolutionAtlas.lean:70,138,160,189,203,237` | `true` | `#[]` (`constContradictionRelPrinciple`), `[propext, Classical.choice, Quot.sound]` (`atlas`) |
| TreeCP Calculus & Discrepancy Bridge (Sec. 3.1) | `TreeCPProof`, `treeCPSystem`, `dagCP_p_simulates_treeCP`, `php_treeCP_poly_refutation`, `thresholdDT_to_realProtocol`, `treeCP_centroid_split`, `realProtocol_ip2_discrepancy_bridge` | `PNP/TreeCPCommunicationCore.lean:1453,2356,2855,2927,3011` | `true` | `#[]` (`TreeCPProof`, `thresholdDT`), `[propext, Quot.sound]`, Choice (`php`/`ip2`) |
| TreeCP Lower Bound & Sep (Sec. 3.1) | `pebIndCNF`, `pebIndCNF_dagRes_poly`, `pebIndCNF_treeCP_exp_lower_bound`, `treeCP_strictly_p_dominated_by_dagCP`, `treeCP_incomparable_dagRes` | `PNP/TreeCPDensityCore.lean:1138,1681`, `PNP/TreeCPVsDAGCP.lean:1704,1762` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Parity Resolution & Rado Core (Sec. 3.2) | `DAGResXorProof`, `TreeResXorProof`, `IsRREF`, `prover_delayer_treeResXor_lb`, `rado_one_pivot_per_block`, `pebMaj3CNF`, `treeResXor_strictly_p_dominated_by_dagResXor` | `PNP/ResXorLinearAlgebraCore.lean:1340,3133`, `PNP/TreeResXorAndAtlas.lean:737,1090` | `true` | `#[]` (`IsRREF`), `[propext, Quot.sound]`, Choice |
| Frege Balancing & $\mathsf{NC}^1$ (Sec. 4.1) | `dagToTreeFrege`, `treeFrege_p_equiv_dagFrege`, `frege_proves_spiraBalance_iff`, `logDepthFregeCNFSystem`, `frege_tree_dag_logdepth_grand_synthesis` | `PNP/FregeTreeAndDepthCore.lean:2794,2853`, `PNP/SpiraFormulaBalancing.lean:1834`, `PNP/FregeTreeAndLogDepthEquiv.lean:3248,3345` | `true` | `[propext, Quot.sound]`, Choice (`grand_synthesis`) |
| Prover--Liar Games (Sec. 4.2) | `RemainingBudgetLiarStrategy.implies_exp_prover_tree_leaves`, `buss_pudlak_treeFrege_iff_liar_rounds`, `ac0Frege_poly_iff_constDepth_log_liar`, `php_liar_game_depth_separation` | `PNP/BussPudlakLiarGameCore.lean:2214`, `PNP/BussPudlakFregeGameEquiv.lean:1664,1823,2426` | `true` | `[propext, Quot.sound]`, Choice (`ac0`/`php`) |
| OBDD Proof Calculi & Separations (Sec. 5) | `WellOrderedOBDD`, `OBDDConjProof`, `OBDDProjProof`, `OBDDReorderProof`, `obddProj_p_simulates_dagRes`, `obddProj_clique_coloring_exp_lower_bound`, `pullbackOrderFromEmb`, `obddReorder_exponentially_separates_from_fixedOrder` | `PNP/OBDDProofSystemCore.lean:2044,2518`, `PNP/OBDDFeasibleInterpolation.lean:3192`, `PNP/OBDDReorderingSeparations.lean:834,3389` | `true` (`false` for `pullbackOrderFromEmb`) | `#[]` (`pullback`), `[propext, Quot.sound]`, Choice |
| Parameterized Proof Complexity (Sec. 6) | `listWeight`, `FPTProofSystem`, `inParaNP_iff_exists_fptProofSystem`, `weightedTreeRes_dpll_equivalence`, `fptCP_strictlyDominates_fptTreeRes`, `fptDAGRes_strictlyDominates_fptTreeRes`, `parameterized_proof_complexity_grand_atlas` (+ 4 `noncomputable` `ParamLang` sets) | `PNP/ParameterizedProofSystemsCore.lean:78,853,1107,1366..1466,1670`, `PNP/DantchevMartinRhodesWeightedGameLB.lean:1897`, `PNP/BeyersdorffGalesiLauriaCliqueDPLLLB.lean:2698`, `PNP/ParameterizedProofComplexityAtlas.lean:365` | `true` (`false` for 4 `ParamLang` sets) | `#[]`, `[propext, Quot.sound]`, Choice |
| Width & Degree Optimality via `MGT(G)` (Sec. 7) | `SimpleGraphSpec`, `mgtCNF`, `explicitMGTGraph`, `mgtCNF_pcr_poly_refutation`, `bsw_size_width_tradeoff_optimal`, `mgtCNF_explicit_pc_deg_lb`, `ips_pcr_size_degree_tradeoff_optimal`, `gtCNF_sa_rank_lb`, `width_and_degree_tradeoff_optimality_grand_atlas` (+ 14 `noncomputable` helpers) | `PNP/GraphOrderingPrincipleCore.lean:57,94,1896,2098,3412`, `PNP/BonetGalesiWidthOptimalityLB.lean:1251`, `PNP/GalesiLauriaPCDegreeOptimalityLB.lean:254..2551,1713,1846,2954`, `PNP/WidthAndDegreeOptimalityAtlas.lean:158` | `true` (`false` for 14 helpers) | `#[]`, `[propext, Quot.sound]`, Choice |
| Skeptic--Liar & Merlin--Arthur (Sec. 8) | `QueryClass`, `PropositionalGame`, `DAGLiarStrategy`, `dagLiarStrategy_equiv_dagRes`, `php_omega_n_vs_log_n_round_separation`, `MAProofSystem`, `AMProofSystem`, `exists_pBounded_maProofSystem_iff_coNP_in_AM`, `pBounded_maProofSystem_implies_ph_collapse_sigma2`, `interactive_and_probabilistic_proof_grand_atlas` | `PNP/PropositionalLiarGamesCore.lean:67,140,1303,1681`, `PNP/LiarGameLowerBoundsAndSpeedups.lean:375`, `PNP/MerlinArthurProofSystemsAndCollapse.lean:677,816,2525,3475`, `PNP/InteractiveAndProbabilisticProofAtlas.lean:342` | `true` | `#[]`, `[propext]`, `[propext, Quot.sound]`, Choice |
| `Tree-Res(k)` Calculus & Strahler Space (Sec. 9) | `TreeResKRule`, `TreeResKLabel`, `TreeResKProof`, `treeResK_sound`, `treeResKSystem`, `treeResK_p_simulates_in_succ`, `treeResK1_p_equiv_treeRes`, `DAGResKSpaceProof`, `dagResKSpace_sound`, `treeResK_space_le_strahler`, `treeResK_space_le_log_leaves`, `treeResK_space_eq_strahler`, `two_pow_le_leaves_of_space_lb` | `PNP/TreeResKAndSpaceCore.lean:63,70,157,163,211,394,851,947,982,1162,1169,1194,1179` | `true` | `#[]` (`Rule`/`Label`), `[propext]` (`Proof`), `[propext, Quot.sound]` (`sound`/`succ`), Choice (`equiv`/`strahler`) |
| `k`-DNF Prover--Delayer Engine (Sec. 9) | `KDNFMassDelayer`, `KDNFDelayer`, `kdnfDelayer_leaves_ge`, `kdnfMassDelayer_leaves_ge` | `PNP/TreeResKAndSpaceCore.lean:1246,1338,1374,1382` | `true` | `#[]` (`Delayer`), `[propext, Quot.sound]` (`leaves_ge`) |
| Dynamical Satisfiability & `GT_n` Space (Sec. 9) | `DynSatFamily`, `dynSat_implies_dagResK_space_lb`, `gtCNF_dynSat`, `gtCNF_resK_space_lb`, `gtCNF_treeResK_leaves_lb` | `PNP/DynamicalSatisfiabilityResKSpace.lean:165,236,603,611,623` | `true` | `#[]` (`DynSatFamily`), `[propext, Quot.sound]` (`dynSat_implies`), Choice (`gtCNF`) |
| `Tree-Res(k)` Separations & Grand Atlas (Sec. 9) | `dagRes_not_p_simulated_by_treeResK`, `treeResK_strictly_p_dominated_by_dagResK`, `treeResK_not_p_simulates_resK_succ`, `treeResK_strictly_p_dominated_by_ac0Frege`, `treeResK_php_superpoly_lower_bound`, `treeResK_size_lattice`, `treeResK_space_facts`, `esteban_galesi_messner_treeresk_space_grand_atlas` | `PNP/TreeResKStrictSizeHierarchy.lean:159,196,203,217,242`, `PNP/TreeResKAndDynamicalSpaceAtlas.lean:54,75,94` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Autarky Monoid, Lean Kernel & Usability (Sec. 10) | `IsAutarky`, `Autarky`, `autarky_preserves_sat`, `IsLean`, `leanKernel`, `sat_iff_leanKernel_empty`, `kullmann_leanKernel_iff_resUsable` | `PNP/AutarkyAndLeanKernelCore.lean:345,565,463,655,802,908,1994` | `true` | `#[]` (`IsAutarky`/`Autarky`/`IsLean`), `[propext]` (`leanKernel`), Choice |
| Deficiency, Tarsi / Aharoni--Linial & Hall (Sec. 10) | `IsMU`, `deficiency`, `maxDeficiency`, `maxDeficiency_zero_implies_sat`, `tarsi_aharoni_linial_mu_deficiency_pos`, `maxDeficiency_eq_deficiency_of_isMU` | `PNP/AutarkyAndLeanKernelCore.lean:2219,2412,2417,2536,2714,2727` | `true` | `#[]` (`IsMU`), `[propext, Classical.choice, Quot.sound]` |
| Splitting Counterexample, DP-Elim & `MU` UB (Sec. 10) | `IsSingular`, `mu_treeRes_size_le_deficiency`, `mu_core_restrict_deficiency_le`, `nonsingular_split_no_strict_deficiency_drop`, `dpEliminate`, `dpEliminate_length_singular`, `dpEliminate_treeRes_lift` | `PNP/DeficiencyMUAndTreeResUB.lean:75,445,467,610,644,830,930` | `true` | `[propext]` (`IsSingular`/`dpEliminate`), `[propext, Quot.sound]` (`dpEliminate_*`), Choice |
| Lean-Kernel Duality & `2^{Ω(δ*)}` Atlas (Sec. 10) | `treeRes_size_iff_leanKernel`, `dagRes_size_iff_leanKernel`, `dagRes_width_iff_leanKernel`, `random_kcnf_deficiency_exp_lb`, `deficiency_regime_summary`, `leanKernel_weightBoundedUnsat`, `kullmann_autarky_deficiency_resolution_grand_atlas` | `PNP/DeficiencyLowerBoundsAndAutarkyDuality.lean:109,121,132,175,235`, `PNP/AutarkyAndDeficiencyResolutionAtlas.lean:66,80` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Unit, Input & Ordered Resolution Core (Sec. 11) | `UnitResProof`, `InputResProof`, `OrderedResProof`, `OrderedSearchROBP`, `chang_unitRes_iff_inputRes`, `chang_unitRes_p_equiv_inputRes`, `inputRes_to_treeRes`, `orderedRes_to_regularRes`, `orderedRes_searchROBP_equiv` | `PNP/SubResolutionHierarchyCore.lean:317,455,2073,2267,1864,1870,636,2082,2813` | `true` | `[propext]` (`Proof`/`ROBP`), `[propext, Quot.sound]` (`to_regular`), Choice |
| `TreeRes ⋈_p OrderedRes` Diamond (Sec. 11) | `lnpVarOrder`, `orderedSepCNF`, `orderedSepCNF_all_order_orderedRes_lb`, `treeRes_orderedRes_incomparable`, `orderedRes_strictly_p_dominated_by_regularRes` | `PNP/OrderedResVsTreeResIncomparability.lean:451,1297,1903,2219,2236` | `true` | `[propext, Quot.sound]` (`lnpVarOrder`/`orderedSepCNF`), Choice |
| Linear Resolution, Horn/2-SAT & `linSepCNF` (Sec. 11) | `LinearResProof`, `linearRes_sound`, `dagRes_p_simulates_linearRes`, `treeRes_to_linearRes`, `linSepCNF`, `linSepCNF_poly_linearRes_refutation`, `linSepCNF_exp_treeRes_lower_bound`, `treeRes_strictly_p_dominated_by_linearRes`, `horn_unsat_iff_unitRes`, `horn_unsat_iff_inputRes`, `fourClause2CNF`, `fourClause2CNF_no_unitRes`, `linSepDelayer` (private) | `PNP/LinearAndInputResSeparations.lean:111,178,468,1153,1339,1882,3051,3110,3343,3354,3362,3416,2580` | `true` (`false` for private `linSepDelayer`) | `[propext]` (`Proof`/`fourClause2CNF`), `[propext, Quot.sound]` (`sound`/`no_unitRes`), Choice |
| Sub-Resolution Grand Atlas (Sec. 1, Sec. 11) | `sub_resolution_proof_complexity_hierarchy_atlas`, `sub_resolution_to_full_resolution_atlases_bridge` | `PNP/SubResolutionGrandAtlas.lean:150,228` | `true` | `[propext, Classical.choice, Quot.sound]` |

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification.
