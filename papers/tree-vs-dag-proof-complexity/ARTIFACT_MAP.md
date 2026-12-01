# Tree-like vs. DAG-like, Parameterized, Optimal-Tradeoff & Interactive Proof Complexity Atlas in Lean 4 Artifact Map

This document maps every section, theorem, and table in `main.tex` to its exact verified declaration in the public Lean 4 development (`https://github.com/joshlf/pnp`, commit `fef472b`). Every module compiles with zero `sorry` placeholders and zero custom axioms, and all metrics below were verified directly via Lean 4.34.0 kernel reflection (`Lean.collectAxioms` and `!Lean.isNoncomputable`).

## 1. Audited Module Inventory (40 Modules, 91,535 LoC)

| Pillar / Module | LoC | Total Decls | Exported | `#[]` | Choice-Free | `Classical.choice` | Computable | Noncomp |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **TreeCP & Res($\oplus$) (5 mods)** | **13,877** | **2,971** | **1,756** | **695** | **2,267** | **704** | **2,971** | **0** |
| `PNP/TreeCPCommunicationCore.lean` | 3,230 | 1,014 | 605 | 321 | 923 | 91 | 1,014 | 0 |
| `PNP/TreeCPDensityCore.lean` | 3,339 | 801 | 519 | 159 | 543 | 258 | 801 | 0 |
| `PNP/TreeCPVsDAGCP.lean` | 2,136 | 315 | 95 | 33 | 231 | 84 | 315 | 0 |
| `PNP/ResXorLinearAlgebraCore.lean` | 3,321 | 529 | 432 | 166 | 428 | 101 | 529 | 0 |
| `PNP/TreeResXorAndAtlas.lean` | 1,851 | 312 | 105 | 16 | 142 | 170 | 312 | 0 |
| **Regular Resolution (3 mods)** | **5,066** | **1,058** | **496** | **177** | **1,035** | **23** | **1,058** | **0** |
| `PNP/RegularResAndROBP.lean` | 1,746 | 387 | 260 | 100 | 387 | 0 | 387 | 0 |
| `PNP/OrderingPrincipleSeparation.lean` | 1,311 | 389 | 142 | 39 | 381 | 8 | 389 | 0 |
| `PNP/RegularVsDAGResolution.lean` | 2,009 | 282 | 94 | 38 | 267 | 15 | 282 | 0 |
| **PoolRes & CDCL+Restarts (6 mods)** | **12,910** | **2,190** | **971** | **544** | **1,645** | **545** | **2,190** | **0** |
| `PNP/PoolResolutionCore.lean` | 1,359 | 264 | 183 | 78 | 251 | 13 | 264 | 0 |
| `PNP/PoolResStageElim.lean` | 2,892 | 466 | 145 | 60 | 247 | 219 | 466 | 0 |
| `PNP/PoolResLemmaExtract.lean` | 2,086 | 254 | 135 | 27 | 152 | 102 | 254 | 0 |
| `PNP/PoolResBeatsRegularRes.lean` | 2,160 | 305 | 29 | 15 | 180 | 125 | 305 | 0 |
| `PNP/CDCLAssertingLearningCore.lean` | 1,796 | 521 | 314 | 208 | 490 | 31 | 521 | 0 |
| `PNP/CDCLRestartsEquivDAGRes.lean` | 2,617 | 380 | 165 | 156 | 325 | 55 | 380 | 0 |
| **Asym. Delayer, $\mathrm{LNP}_n$ & Riis Gap (4 mods)** | **5,928** | **1,393** | **599** | **518** | **1,291** | **102** | **1,388** | **5** |
| `PNP/AsymmetricProverDelayerCore.lean` | 1,033 | 235 | 145 | 119 | 230 | 5 | 235 | 0 |
| `PNP/LeastNumberPrincipleSeparations.lean` | 1,242 | 368 | 95 | 21 | 362 | 6 | 368 | 0 |
| `PNP/RiisCombinatorialGapTheorem.lean` | 3,351 | 772 | 341 | 374 | 689 | 83 | 767 | 5 |
| `PNP/FirstOrderTreeVsDAGResolutionAtlas.lean` | 302 | 18 | 18 | 4 | 10 | 8 | 18 | 0 |
| **Frege Balancing & $\mathsf{NC}^1$ (3 mods)** | **8,211** | **3,005** | **1,785** | **1,210** | **2,634** | **371** | **3,005** | **0** |
| `PNP/FregeTreeAndDepthCore.lean` | 2,862 | 1,061 | 902 | 666 | 1,061 | 0 | 1,061 | 0 |
| `PNP/SpiraFormulaBalancing.lean` | 1,960 | 727 | 462 | 245 | 682 | 45 | 727 | 0 |
| `PNP/FregeTreeAndLogDepthEquiv.lean` | 3,389 | 1,217 | 421 | 299 | 891 | 326 | 1,217 | 0 |
| **Prover--Liar Logical Games (3 mods)** | **7,823** | **3,065** | **1,858** | **1,378** | **3,036** | **29** | **3,065** | **0** |
| `PNP/BussPudlakLiarGameCore.lean` | 2,222 | 970 | 873 | 653 | 970 | 0 | 970 | 0 |
| `PNP/BussPudlakGameToFrege.lean` | 3,162 | 1,354 | 715 | 514 | 1,345 | 9 | 1,354 | 0 |
| `PNP/BussPudlakFregeGameEquiv.lean` | 2,439 | 741 | 270 | 211 | 721 | 20 | 741 | 0 |
| **OBDD Proof Systems (4 mods)** | **13,482** | **2,539** | **978** | **533** | **1,799** | **740** | **2,538** | **1** |
| `PNP/OBDDProofSystemCore.lean` | 3,491 | 803 | 574 | 310 | 780 | 23 | 803 | 0 |
| `PNP/OBDDFeasibleInterpolation.lean` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 |
| `PNP/OBDDUnaryCCRefutation.lean` | 3,275 | 733 | 228 | 51 | 437 | 296 | 733 | 0 |
| `PNP/OBDDReorderingSeparations.lean` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 |
| **Parameterized Proof Complexity (4 mods)** | **9,160** | **1,789** | **1,602** | **405** | **1,350** | **439** | **1,785** | **4** |
| `PNP/ParameterizedProofSystemsCore.lean` | 2,616 | 676 | 498 | 261 | 545 | 131 | 672 | 4 |
| `PNP/DantchevMartinRhodesWeightedGameLB.lean` | 3,403 | 557 | 557 | 96 | 377 | 180 | 557 | 0 |
| `PNP/BeyersdorffGalesiLauriaCliqueDPLLLB.lean` | 2,721 | 537 | 528 | 48 | 423 | 114 | 537 | 0 |
| `PNP/ParameterizedProofComplexityAtlas.lean` | 420 | 19 | 19 | 0 | 5 | 14 | 19 | 0 |
| **Width & Degree Trade-Off Optimality (4 mods)** | **8,025** | **1,214** | **464** | **216** | **652** | **562** | **1,200** | **14** |
| `PNP/GraphOrderingPrincipleCore.lean` | 3,482 | 645 | 171 | 160 | 404 | 241 | 644 | 1 |
| `PNP/BonetGalesiWidthOptimalityLB.lean` | 1,389 | 239 | 111 | 21 | 94 | 145 | 239 | 0 |
| `PNP/GalesiLauriaPCDegreeOptimalityLB.lean` | 2,962 | 320 | 172 | 35 | 152 | 168 | 307 | 13 |
| `PNP/WidthAndDegreeOptimalityAtlas.lean` | 192 | 10 | 10 | 0 | 2 | 8 | 10 | 0 |
| **Interactive Liar Games & MA/AM (4 mods)** | **7,053** | **1,448** | **916** | **456** | **1,217** | **231** | **1,448** | **0** |
| `PNP/PropositionalLiarGamesCore.lean` | 2,462 | 1,060 | 671 | 410 | 1,025 | 35 | 1,060 | 0 |
| `PNP/LiarGameLowerBoundsAndSpeedups.lean` | 682 | 72 | 35 | 5 | 56 | 16 | 72 | 0 |
| `PNP/MerlinArthurProofSystemsAndCollapse.lean` | 3,483 | 304 | 198 | 41 | 133 | 171 | 304 | 0 |
| `PNP/InteractiveAndProbabilisticProofAtlas.lean` | 426 | 12 | 12 | 0 | 3 | 9 | 12 | 0 |
| **Subtotal (28 baseline modules)** | **67,297** | **16,221** | **8,443** | **5,055** | **13,707** | **2,514** | **16,215** | **6** |
| **Subtotal (12 new modules)** | **24,238** | **4,451** | **2,982** | **1,077** | **3,219** | **1,232** | **4,433** | **18** |
| **Grand Total (40 Modules)** | **91,535** | **20,672** | **11,425** | **6,132** | **16,926** | **3,746** | **20,648** | **24** |

- **Choice-free rate:** 16,926 / 20,672 declarations (81.9%). All 6 Pool Resolution and `CDCL+Restarts` modules (2,190 / 2,190), `AsymmetricProverDelayerCore` + `LeastNumberPrincipleSeparations` (603 / 603), and all 4 Interactive Skeptic--Liar & Merlin--Arthur modules (`PropositionalLiarGamesCore`, `LiarGameLowerBoundsAndSpeedups`, `MerlinArthurProofSystemsAndCollapse`, `InteractiveAndProbabilisticProofAtlas`, 1,448 / 1,448) are 100.0% computable.
- **Computability rate:** 20,648 / 20,672 declarations (99.88%), with 24 `noncomputable` items total:
  - *Baseline (6):* `pullbackOrderFromEmb` (`PNP/OBDDReorderingSeparations.lean:834`, `#[]`), `riisInfiniteModelDelayer` (`PNP/RiisCombinatorialGapTheorem.lean:630`), and four private compactness helpers (`riisPrefSeq:1265`, `riisInfVal:1302`, `nextCanon:1813`, `nthCanon:1844` in `PNP/RiisCombinatorialGapTheorem.lean`, `[propext, Classical.choice, Quot.sound]`).
  - *Parameterized Proof Complexity (4):* `weightedSatParamLang:1366`, `coWSatParamLang:1378`, `weightedUnsatParamLang:1382`, and `wmcUnsatParamLang:1466` in `PNP/ParameterizedProofSystemsCore.lean` (`[propext, Classical.choice, Quot.sound]`, using `Classical.propDecidable` to define set-membership languages on encoded weighted instances).
  - *Graph Ordering Optimality (14):* private `mgtNegProd` (`PNP/GraphOrderingPrincipleCore.lean:2098`), plus 13 multilinear/Sherali--Adams Mathlib bridge definitions in `PNP/GalesiLauriaPCDegreeOptimalityLB.lean`: `mlPoly:254`, `mlEval:308`, `mlMulVar:373`, `mgtVertsOfFinset:548`, `mgtClosure:593`, `mlNF:851`, `mlNFLin:893`, `substOut:1158`, `glROpML:1365`, `glROp:1379`, private `avgOverPerms:2214`, `gtPermMono:2329`, and `gtPermPseudoExpectation:2551` (all `[propext, Classical.choice, Quot.sound]`).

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
| TreeCP Calculus (Sec. 3.1) | `TreeCPProof` | `PNP/TreeCPCommunicationCore.lean` | `true` | `#[]` |
| TreeCP Soundness & Sim (Sec. 3.1) | `treeCPSystem`, `dagCP_p_simulates_treeCP` | `PNP/TreeCPCommunicationCore.lean` | `true` | `[propext, Quot.sound]` |
| PHP in TreeCP vs. DAGRes (Sec. 3.1) | `php_treeCP_poly_refutation`, `dagRes_cannot_p_simulate_treeCP` | `PNP/TreeCPCommunicationCore.lean:1453,2356` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Real Threshold Split (Sec. 3.1) | `thresholdDT_to_realProtocol` | `PNP/TreeCPCommunicationCore.lean:2855` | `true` | `#[]` |
| Lossless Median Split (Sec. 3.1) | `treeCP_centroid_split`, `realProtocol_rectangle_split` | `PNP/TreeCPCommunicationCore.lean:2927` | `true` | `[propext, Quot.sound]` |
| Lindsey Discrepancy Bridge (Sec. 3.1) | `realProtocol_ip2_discrepancy_bridge` | `PNP/TreeCPCommunicationCore.lean:3011` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Lifted Pebbling Upper Bounds (Sec. 3.1) | `pebPyrCNF_no_short_dt`, `pebIndCNF`, `pebIndCNF_dagRes_poly`, `pebIndCNF_cp_poly` | `PNP/TreeCPDensityCore.lean:1039,1138,1681,1741` | `true` | `[propext, Classical.choice, Quot.sound]` |
| TreeCP Lower Bound & Sep (Sec. 3.1) | `pebIndCNF_realProtocol_depth_lb`, `pebIndCNF_treeCP_exp_lower_bound`, `treeCP_strictly_p_dominated_by_dagCP`, `treeCP_incomparable_dagRes` | `PNP/TreeCPVsDAGCP.lean:1704,1762` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Parity Resolution Systems (Sec. 3.2) | `DAGResXorProof`, `TreeResXorProof` | `PNP/ResXorLinearAlgebraCore.lean` | `true` | `[propext, Quot.sound]` |
| RREF Kernel Spec (Sec. 3.2) | `IsRREF` | `PNP/ResXorLinearAlgebraCore.lean` | `true` | `#[]` |
| Rado Matroid & Linear Core (Sec. 3.2) | `prover_delayer_treeResXor_lb`, `rado_one_pivot_per_block`, `affine_one_pivot_rref`, `f2Dim_eq_homRREF_length` | `PNP/ResXorLinearAlgebraCore.lean:1340,3133` | `true` | `[propext, Classical.choice, Quot.sound]` |
| TreeRes($\oplus$) $\subsetneq_p$ DAG-Res($\oplus$) (Sec. 3.2) | `pebMaj3CNF`, `pebMaj3CNF_dagRes_poly`, `pebMaj3CNF_dagResXor_poly`, `pebMaj3CNF_treeResXor_exp_lower_bound`, `treeResXor_strictly_p_dominated_by_dagResXor` | `PNP/TreeResXorAndAtlas.lean:737,789,1090` | `true` | `[propext, Classical.choice, Quot.sound]` |
| TreeFrege $\equiv_p$ DAGFrege (Sec. 4.1) | `dagToTreeFrege`, `treeFrege_p_simulates_dagFrege`, `dagToTreeFrege_depth_le`, `treeFrege_p_equiv_dagFrege` | `PNP/FregeTreeAndDepthCore.lean:2794,2801,2829,2853` | `true` | `[propext, Quot.sound]` |
| Spira Balance in Frege (Sec. 4.1) | `frege_proves_spiraBalance_iff` | `PNP/SpiraFormulaBalancing.lean:1834` | `true` | `[propext, Quot.sound]` |
| Spira Size & NC$^1$-Frege (Sec. 4.1) | `frege_proves_spiraBalance_iff_size` | `PNP/SpiraFormulaBalancing.lean:1873` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Grand Frege Collapse (Sec. 4.1) | `logDepthFregeCNFSystem`, `php_frege_compiles_to_nc1_frege`, `frege_tree_dag_logdepth_grand_synthesis` | `PNP/FregeTreeAndLogDepthEquiv.lean:3248,3317,3345` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Weighted Liar Strategy LB (Sec. 4.2) | `RemainingBudgetLiarStrategy.implies_exp_prover_tree_leaves` | `PNP/BussPudlakLiarGameCore.lean:2214` | `true` | `[propext, Quot.sound]` |
| Tree-Frege $\leftrightarrow$ Liar Rounds (Sec. 4.2) | `buss_pudlak_treeFrege_iff_liar_rounds` | `PNP/BussPudlakFregeGameEquiv.lean:1664` | `true` | `[propext, Quot.sound]` |
| CNF Frege & AC$^0$ Game Equiv (Sec. 4.2) | `buss_pudlak_cnf_frege_iff_liar_rounds`, `ac0Frege_poly_iff_constDepth_log_liar`, `php_unrestricted_liar_log_rounds`, `php_depthZero_proverTree_exp_leaves`, `php_depthZero_liar_survives`, `ac0_liar_game_php_lower_bound`, `php_liar_game_depth_separation` | `PNP/BussPudlakFregeGameEquiv.lean:1746,1823,1903,2209,2237,2310,2426` | `true` | `[propext, Classical.choice, Quot.sound]` |
| OBDD Proof Calculi (Sec. 5) | `WellOrderedOBDD`, `OBDDConjProof`, `OBDDProjProof`, `OBDDReorderProof` | `PNP/OBDDProofSystemCore.lean:2044,2087` | `true` | `[propext, Quot.sound]` |
| DAGRes $\le_p$ OBDD($\land,\exists$) & Tseitin (Sec. 5) | `obddProj_p_simulates_dagRes`, `tseitin_obddConj_poly_refutation`, `obddProj_exponentially_separates_from_dagRes` | `PNP/OBDDProofSystemCore.lean:2518,3029,3464` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Feasible Interpolation & Clique (Sec. 5) | `obddProj_feasible_interpolation`, `obddProj_admits_feasible_interpolation`, `obddProj_monotone_feasible_interpolation`, `obddProj_clique_coloring_exp_lower_bound` | `PNP/OBDDFeasibleInterpolation.lean:3081,3134,3157,3192` | `true` | `[propext, Classical.choice, Quot.sound]` |
| ShiftMatch & Unary CC (Sec. 5) | `shiftMatch_exp_lower_bound_vs_linear_reorder`, `unaryCC_obddProj_exp_lower_bound`, `unaryCC_vertexOrder_obddConj_poly_refutation` | `PNP/OBDDUnaryCCRefutation.lean:478,1001,3270` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Reordering Separation (Sec. 5) | `pullbackOrderFromEmb` | `PNP/OBDDReorderingSeparations.lean:834` | `false` (`noncomputable`) | `#[]` |
| BIKS Arbitrary-Order Sep (Sec. 5) | `obddProj_biksReorderSep_exp_lower_bound`, `obddReorder_biksReorderSep_poly_refutation`, `obddReorder_exponentially_separates_from_fixedOrder` | `PNP/OBDDReorderingSeparations.lean:889,3337,3389` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Parameterized Core Types (Sec. 6) | `listWeight`, `ParamCNFFamily`, `FPTCNFProofSystem`, `FPTPSimulates`, `StrictlyFPTDominates` | `PNP/ParameterizedProofSystemsCore.lean:78,2362,2392,2403,2409` | `true` | `#[]` (`listWeight`, `ParamCNFFamily`, `FPTCNFProofSystem`), `[propext]` (`FPTPSimulates`, `StrictlyFPTDominates`) |
| Weighted Tree/DPLL Equiv (Sec. 6) | `weightedTreeRes_dpll_equivalence` | `PNP/ParameterizedProofSystemsCore.lean:1670` | `true` | `[propext, Quot.sound]` |
| Parameterized `co-W` Languages (Sec. 6) | `weightedSatParamLang`, `coWSatParamLang`, `weightedUnsatParamLang`, `wmcUnsatParamLang` | `PNP/ParameterizedProofSystemsCore.lean:1366,1378,1382,1466` | `false` (`noncomputable`) | `[propext, Classical.choice, Quot.sound]` |
| Parameterized Cook--Reckhow (Sec. 6) | `FPTProofSystem`, `inParaNP_iff_exists_fptProofSystem`, `exists_fptProofSystem_for_weightedUnsat_iff`, `exists_fptProofSystem_for_wmcUnsat_iff` | `PNP/ParameterizedProofSystemsCore.lean:853,1107,1471,1485` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Weighted Game & `blockTotalCNF`/`paramPHP` (Sec. 6) | `blockTotalCNF`, `blockTotalFam_inFPTCP`, `fptCP_strictlyDominates_fptTreeRes`, `paramPHP`, `paramPHP_treeRes_lower_bound` | `PNP/DantchevMartinRhodesWeightedGameLB.lean:1084,1862,1897,2040,2960` | `true` | `[propext]` (`blockTotalCNF`), `[propext, Classical.choice, Quot.sound]` |
| Tur\'an $k$-Clique & `FPTDAGRes` Sep (Sec. 6) | `turanGraph`, `turanClique_weightedTreeRes_lower_bound`, `turanClique_weightedDPLL_lower_bound`, `fptDAGRes_strictlyDominates_fptTreeRes` | `PNP/BeyersdorffGalesiLauriaCliqueDPLLLB.lean:97,1199,1234,2698` | `true` | `[propext]` (`turanGraph`), `[propext, Classical.choice, Quot.sound]` |
| Parameterized Grand Atlas (Sec. 1, Sec. 6) | `param_cook_reckhow_synthesis`, `not_fptOptimal_fptTreeRes`, `parameterized_proof_system_hierarchy`, `dmr_bgl_quantitative_bounds`, `parameterized_automatability_wall`, `parameterized_proof_complexity_grand_atlas` | `PNP/ParameterizedProofComplexityAtlas.lean:108,151,160,185,312,365` | `true` | `[propext, Classical.choice, Quot.sound]` |
| `MGT(G)` Core & St{\aa}lmarck UBs (Sec. 7) | `SimpleGraphSpec`, `mgtCNF`, `explicitMGTGraph`, `mgtCNF_regularRes_poly_refutation`, `mgtCNF_dagRes_poly_refutation`, `mgtCNF_pcr_poly_refutation`, `mgtNegProd` | `PNP/GraphOrderingPrincipleCore.lean:57,94,1896,466,524,3412,2098` | `true` (`false` for `mgtNegProd`) | `#[]` (`SimpleGraphSpec`), `[propext, Quot.sound]` (`mgtCNF`, `Regular`/`DAGRes`), `[propext, Classical.choice, Quot.sound]` |
| Bonet--Galesi Width & BSW Opt (Sec. 7) | `mgtCNF_explicit_dagRes_width_lb`, `bsw_size_width_tradeoff_optimal`, `treeRes_strictly_p_dominated_on_mgt` | `PNP/BonetGalesiWidthOptimalityLB.lean:1201,1251,1297` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Galesi--Lauria `PC`/`PCR`/`SA` & IPS Opt (Sec. 7) | `mlPoly`, `mlEval`, `mlMulVar`, `mgtClosure`, `mlNF`, `glROp`, `gtPermPseudoExpectation` (+ 6 helpers); `mgtCNF_explicit_pc_deg_lb`, `mgtCNF_explicit_pcr_deg_lb`, `ips_pcr_size_degree_tradeoff_optimal`, `gtCNF_sa_rank_lb` | `PNP/GalesiLauriaPCDegreeOptimalityLB.lean:254..2551,1713,1830,1846,2954` | `false` (`13` helpers), `true` (theorems) | `[propext, Classical.choice, Quot.sound]` |
| Width & Degree Optimality Atlas (Sec. 1, Sec. 7) | `gt_and_mgt_upper_bounds_summary`, `width_and_degree_tradeoff_optimality_atlas`, `width_degree_tree_regular_separation_atlas`, `width_and_degree_tradeoff_optimality_grand_atlas` | `PNP/WidthAndDegreeOptimalityAtlas.lean:62,96,126,158` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Skeptic--Liar Core & Determinacy (Sec. 8) | `QueryClass`, `PropositionalGame`, `DAGLiarStrategy`, `propositionalGame_determined_literals`, `propositionalGame_determined_boundedDepth`, `skeptic_wins_in_r_rounds_iff_treeRes_depth_le_r`, `cnfQueryTree_leaf_equiv_treeRes`, `skeptic_wins_boundedDepth_iff_treeAC0Frege` | `PNP/PropositionalLiarGamesCore.lean:67,140,1303,381,444,642,659,2343` | `true` | `#[]` (`QueryClass`, `PropositionalGame`), `[propext]` (`DAGLiarStrategy`), `[propext, Quot.sound]` |
| `DAGLiar` Equiv & Binary Search (Sec. 8) | `dagLiarStrategy_equiv_dagRes`, `binary_search_proof_to_log_round_game` | `PNP/PropositionalLiarGamesCore.lean:1681,2387` | `true` | `[propext, Classical.choice, Quot.sound]` |
| `PHP` & `DAGLiar` Separations (Sec. 8) | `php_omega_n_vs_log_n_round_separation`, `lnp_dagLiar_poly_vs_tree_exp`, `pebXor_dagLiar_linear_vs_clauseSpace`, `dag_liar_game_beats_tree_liar_game` | `PNP/LiarGameLowerBoundsAndSpeedups.lean:375,488,620,653` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Merlin--Arthur Proofs & BHZ Collapse (Sec. 8) | `MAProofSystem`, `AMProofSystem`, `cookReckhow_to_maProofSystem`, `maProofSystem_to_amProofSystem`, `maProof_soundness_amplification`, `amProof_soundness_amplification`, `amProofSystem_to_apc2_parallel_amp`, `exists_pBounded_maProofSystem_iff_coNP_in_MA`, `exists_pBounded_maProofSystem_iff_coNP_in_AM`, `pBounded_maProofSystem_implies_ph_collapse_sigma2` | `PNP/MerlinArthurProofSystemsAndCollapse.lean:677,816,739,865,1287,1892,1929,2485,2525,3475` | `true` | `[propext, Classical.choice, Quot.sound]` |
| Interactive & Probabilistic Atlas (Sec. 1, Sec. 8) | `propositional_liar_game_duality_atlas`, `liar_game_separations_and_speedups_atlas`, `merlin_arthur_proof_systems_and_collapse_atlas`, `interactive_and_probabilistic_proof_grand_atlas` | `PNP/InteractiveAndProbabilisticProofAtlas.lean:93,152,288,342` | `true` | `[propext, Classical.choice, Quot.sound]` |
