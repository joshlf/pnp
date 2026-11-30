# Tree-like vs. DAG-like Proof Complexity Atlas in Lean 4 Artifact Map

This document maps every section, theorem, and table in `main.tex` to its exact verified declaration in the public Lean 4 development (`https://github.com/joshlf/pnp`, commit `9d78ee4`). Every module compiles with zero `sorry` placeholders and zero custom axioms, and all metrics below were verified directly via Lean 4.34.0 kernel reflection (`Lean.collectAxioms` and `!Lean.isNoncomputable`).

## 1. Audited Module Inventory (24 Modules, 61,507 LoC)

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
| **PoolRes & CDCL+Restarts (6 mods)** | **12,910** | **2,192** | **973** | **546** | **1,647** | **545** | **2,192** | **0** |
| `PNP/PoolResolutionCore.lean` | 1,359 | 265 | 184 | 79 | 252 | 13 | 265 | 0 |
| `PNP/PoolResStageElim.lean` | 2,892 | 466 | 145 | 60 | 247 | 219 | 466 | 0 |
| `PNP/PoolResLemmaExtract.lean` | 2,086 | 254 | 135 | 27 | 152 | 102 | 254 | 0 |
| `PNP/PoolResBeatsRegularRes.lean` | 2,160 | 305 | 29 | 15 | 180 | 125 | 305 | 0 |
| `PNP/CDCLAssertingLearningCore.lean` | 1,796 | 522 | 315 | 209 | 491 | 31 | 522 | 0 |
| `PNP/CDCLRestartsEquivDAGRes.lean` | 2,617 | 380 | 165 | 156 | 325 | 55 | 380 | 0 |
| **Frege Balancing & $\mathsf{NC}^1$ (3 mods)** | **8,211** | **3,005** | **1,785** | **1,210** | **2,634** | **371** | **3,005** | **0** |
| `PNP/FregeTreeAndDepthCore.lean` | 2,862 | 1,061 | 902 | 666 | 1,061 | 0 | 1,061 | 0 |
| `PNP/SpiraFormulaBalancing.lean` | 1,960 | 727 | 462 | 245 | 682 | 45 | 727 | 0 |
| `PNP/FregeTreeAndLogDepthEquiv.lean` | 3,389 | 1,217 | 421 | 299 | 891 | 326 | 1,217 | 0 |
| **Prover--Liar Logical Games (3 mods)** | **7,961** | **3,237** | **2,091** | **1,363** | **3,208** | **29** | **3,237** | **0** |
| `PNP/BussPudlakLiarGameCore.lean` | 2,222 | 970 | 873 | 653 | 970 | 0 | 970 | 0 |
| `PNP/BussPudlakGameToFrege.lean` | 3,300 | 1,527 | 949 | 500 | 1,518 | 9 | 1,527 | 0 |
| `PNP/BussPudlakFregeGameEquiv.lean` | 2,439 | 740 | 269 | 210 | 720 | 20 | 740 | 0 |
| **OBDD Proof Systems (4 mods)** | **13,482** | **2,540** | **979** | **533** | **1,800** | **740** | **2,539** | **1** |
| `PNP/OBDDProofSystemCore.lean` | 3,491 | 803 | 574 | 310 | 780 | 23 | 803 | 0 |
| `PNP/OBDDFeasibleInterpolation.lean` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 |
| `PNP/OBDDUnaryCCRefutation.lean` | 3,275 | 734 | 229 | 51 | 438 | 296 | 734 | 0 |
| `PNP/OBDDReorderingSeparations.lean` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 |
| **Grand Total (24 Modules)** | **61,507** | **15,003** | **8,080** | **4,524** | **12,591** | **2,412** | **15,002** | **1** |

- **Choice-free rate:** 12,591 / 15,003 declarations (83.9%). All 6 new Pool Resolution and `CDCL+Restarts` modules are 100.0% computable (2,192 / 2,192 declarations) with 75.1% choice-free (1,647 / 2,192), including choice-free soundness (`poolRes_sound`, `cdcl_sound`) and `PoolRes ≤_p DAGRes`.
- **Computability rate:** 15,002 / 15,003 declarations (99.99%), with one `private noncomputable def` (`pullbackOrderFromEmb`, `PNP/OBDDReorderingSeparations.lean:834`).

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
