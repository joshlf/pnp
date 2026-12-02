# Artifact Map — Propositional Proof Space in Lean 4

> **Repository snapshot:** `joshlf/pnp@9eae8ea` (Lean `v4.34.0`, zero `sorryAx`, zero custom axioms).
> **Authorship disclosure:** This artifact map and the accompanying manuscript were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## 1. Per-Module Live Lean 4.34.0 Kernel Audit

Every constant count below was measured directly from `env.header.moduleData`, transitive axiom-closure traversal (cross-checked against official `Lean.collectAxioms` across all 25 headline theorems), and `Lean.isNoncomputable` against compiled prebuilt `.olean` artifacts at `joshlf/pnp@9eae8ea` (`maxHeartbeats` overrides appear in `16/25` modules: `4` baseline modules plus all `12` new modules at `1,200,000`–`1,600,000`; direct `Mathlib` imports appear in `3/25` modules: `ResolutionBlackboardSpaceCore`, `BonacinaGalesiMatchingFamiliesCore`, and `BonacinaGalesiRandomKCNFSpaceLB`).

| # | Module (`PNP/*.lean`) | LoC | Total | Exported | `#[]` | Choice-Free (%) | Computable | `nc` | `.olean` Bytes |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ResolutionBlackboardSpaceCore.lean` | 2,480 | 605 | 198 | 105 | 360 (59.5%) | 605 | 0 | 7,800,848 |
| 2 | `PebblingDAGAndBWCore.lean` | 1,719 | 583 | 262 | 32 | 218 (37.4%) | 582 | 1 | 6,851,672 |
| 3 | `PebblingSubstitutionTimeSpace.lean` | 2,883 | 1,031 | 145 | 22 | 465 (45.1%) | 1,031 | 0 | 16,234,704 |
| 4 | `BonacinaTotalSpaceLowerBounds.lean` | 1,016 | 136 | 99 | 3 | 48 (35.3%) | 136 | 0 | 2,208,040 |
| 5 | `ResolutionSpaceTimeGrandAtlas.lean` | 266 | 13 | 13 | 0 | 2 (15.4%) | 13 | 0 | 369,712 |
| | *Subtotal — Stack 1: Resolution Space & Pebbling (5)* | *8,364* | *2,368* | *717* | *162* | *1,093 (46.2%)* | *2,367* | *1* | *33,464,976* |
| 6 | `BlackboardFregeSpaceCore.lean` | 3,474 | 1,389 | 898 | 495 | 1,177 (84.7%) | 1,389 | 0 | 10,843,752 |
| 7 | `EstebanToranStrahlerTreeSpace.lean` | 2,312 | 714 | 425 | 362 | 654 (91.6%) | 714 | 0 | 6,213,512 |
| 8 | `ConstantFormulaSpaceFregeAndAC0.lean` | 3,494 | 808 | 242 | 195 | 697 (86.3%) | 808 | 0 | 11,328,720 |
| 9 | `TotalSymbolSpaceLowerBoundsAndAtlas.lean` | 1,348 | 150 | 41 | 34 | 124 (82.7%) | 150 | 0 | 2,678,720 |
| | *Subtotal — Stack 2: Frege / EF / AC⁰ Space (4)* | *10,628* | *3,061* | *1,606* | *1,086* | *2,652 (86.6%)* | *3,061* | *0* | *31,064,704* |
| 10 | `AlgebraicPebblingSpaceCore.lean` | 3,482 | 1,284 | 233 | 94 | 362 (28.2%) | 1,246 | 38 | 16,960,208 |
| 11 | `NullstellensatzSpaceDegreeTradeoff.lean` | 2,897 | 529 | 184 | 46 | 95 (18.0%) | 522 | 7 | 7,787,352 |
| 12 | `PCRSizeSpaceTradeoffAllFields.lean` | 1,333 | 238 | 53 | 13 | 82 (34.5%) | 235 | 3 | 3,393,888 |
| 13 | `AlgebraicProofSpaceTradeoffAtlas.lean` | 363 | 8 | 8 | 0 | 4 (50.0%) | 8 | 0 | 156,056 |
| | *Subtotal — Stack 3: Algebraic NS / PCR Pebbling Space (4)* | *8,075* | *2,059* | *478* | *153* | *543 (26.4%)* | *2,011* | *48* | *28,297,504* |
| 14 | `BonacinaGalesiMatchingFamiliesCore.lean` | 2,243 | 393 | 357 | 10 | 29 (7.4%) | 393 | 0 | 6,397,736 |
| 15 | `BonacinaGalesiPHPAndGraphSpaceLB.lean` | 859 | 91 | 84 | 6 | 49 (53.8%) | 90 | 1 | 1,197,656 |
| 16 | `BonacinaGalesiRandomKCNFSpaceLB.lean` | 1,816 | 237 | 139 | 22 | 82 (34.6%) | 231 | 6 | 11,325,888 |
| 17 | `AlgebraicMonomialSpaceFrameworkAtlas.lean` | 351 | 9 | 9 | 0 | 5 (55.6%) | 9 | 0 | 310,648 |
| | *Subtotal — Stack 4: Bonacina–Galesi Monomial Space (4)* | *5,269* | *730* | *589* | *38* | *165 (22.6%)* | *723* | *7* | *19,231,928* |
| 18 | `RealCommunicationAndDAGProtocolCore.lean` | 1,848 | 529 | 343 | 294 | 486 (91.9%) | 529 | 0 | 4,065,856 |
| 19 | `DRNVRealCommRoundLifting.lean` | 2,264 | 476 | 177 | 159 | 363 (76.3%) | 476 | 0 | 6,736,016 |
| 20 | `CuttingPlanesTimeSpaceTradeoffs.lean` | 984 | 111 | 77 | 2 | 64 (57.7%) | 111 | 0 | 2,455,104 |
| 21 | `RealCommunicationLiftingSpaceAtlas.lean` | 451 | 22 | 22 | 0 | 4 (18.2%) | 22 | 0 | 251,576 |
| | *Subtotal — Stack 5: dRNV Real-Comm Lifting & CP Trade-Offs (4)* | *5,547* | *1,138* | *619* | *455* | *917 (80.6%)* | *1,138* | *0* | *13,508,552* |
| 22 | `TreeResKAndSpaceCore.lean` | 1,386 | 525 | 486 | 214 | 488 (93.0%) | 525 | 0 | 4,166,672 |
| 23 | `DynamicalSatisfiabilityResKSpace.lean` | 634 | 121 | 111 | 41 | 111 (91.7%) | 121 | 0 | 1,248,528 |
| 24 | `TreeResKStrictSizeHierarchy.lean` | 247 | 30 | 30 | 0 | 20 (66.7%) | 30 | 0 | 644,952 |
| 25 | `TreeResKAndDynamicalSpaceAtlas.lean` | 118 | 3 | 3 | 0 | 0 (0.0%) | 3 | 0 | 33,920 |
| | *Subtotal — Stack 6: EGM Tree-Res(k) & Dynamical Space (4)* | *2,385* | *679* | *630* | *255* | *619 (91.2%)* | *679* | *0* | *6,094,072* |
| | **Grand Total (25 modules)** | **40,268** | **10,035** | **4,639** | **2,149** | **5,989 (59.7%)** | **9,979** | **56** | **131,661,736** |

## 2. Complete `noncomputable` Declaration Inventory (56 / 10,035)

| Module | Lean Identifier(s) | Line(s) | Scope & Reason |
|---|---|---:|---|
| `PNP/PebblingDAGAndBWCore.lean` | `PNP.bwPebCost` | L540 | Exported; infimum `sInf { s : Nat \| ∃ tr : BWPebTrace G, tr.peak ≤ s }` over valid black–white pebbling traces. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `NSSpaceStep.Valid`, `nsSpaceValid`, `nsTraceTermSpace`, `nsTraceMonomialSpace`, `nsTraceMaxDegree`, `nsTermSpace`, `nsMonomialSpace`, `nsSpaceMaxDegree`, `nsSpace_to_pcrSpace`, `treeRes_to_nsSpace`, `resSpace_to_pcrSpace`, `pcrSimExactResolve` (12 exported) | L432, L466, L504, L509, L514, L552, L557, L562, L1195, L1675, L1699, L1978 | Exported; polynomial ring equality checks (`MvPolynomial.X`, `sparsePolyToMvPoly`) and `PCR`/`NS` metric/simulation constructors over arbitrary `[Field F]`. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `pcrBuildMonomialProd`, `pcrSimNSAxMul`, `pcrSimNSBoolMul`, `pcrSimNSTwinMul`, `nsToPcrAux`, `nsNormalizeClause`, `treeResToNSAux`, `pcrMulPolyByVars`, `pcrMulClauseVars`, `pcrStepAxiom`, `pcrEraseKeepRun`, `pcrEraseTail1`, `pcrEraseMid2`, `pcrExactResProp`, `pcrDeriveHalfU`, `xorPairP`, `xorPairN`, `pcrEraseKeep`, `pcrDeriveOneTarget`, `pcrDeriveVertPair`, `pcrFinishAtSink`, `pcrAxiomVertPair`, `pcrVertPairCfg`, `pcrBuildVertSlots`, `csBuildChainLoop`, `csBuildSpine` (26 private) | L620–L3369 | Private simulation and pebbling-witness builders over Mathlib `MvPolynomial` / `Classical.propDecidable`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `monoVerts` (1 exported) | L148 | Exported; `Finsupp.support`-backed DAG vertex image `(monoBaseVars e).image xorVertOf`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `initCleanTrace`, `cleanSumS`, `cleanNonForgetCount`, `cleanMeasure`, `cleanStepChain`, `cleanTrace_to_bwPebChain` (6 private) | L1567–L2768 | Private `Classical` finite-set trace normalization helpers converting `XORRefutation` to `BWPebTrace`. |
| `PNP/PCRSizeSpaceTradeoffAllFields.lean` | `xorShadow_nsStep_step`, `buildNSXORShadow`, `xorRefStepVerts` (3 private) | L141, L288, L855 | Private `Classical` XOR-shadow extraction helpers for `NSSpaceProof F` and epoch vertex sets. |
| `PNP/BonacinaGalesiPHPAndGraphSpaceLB.lean` | `graphOntoPHPCoordSpace` (1 exported) | L478 | Exported; `Classical.choose`-backed default hole-neighbor witness for `BGCoordSpace` on bipartite graphs. |
| `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` | `goodRandomKCNFsPCRSpace`, `pcr_f2_const_line_space_expanderTseitin3CNF` (2 exported) | L280, L1009 | Exported; classical `Finset.filter` over random `k`-CNFs and `MvPolynomial`-backed `ZMod 2` constant-line Tseitin refutation builder. |
| `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` | `mvToSparseRK`, `f2ExpandLitStep`, `f2AccumClause3`, `f2AccumTriple3` (4 private) | L467, L540, L646, L845 | Private `ZMod 2` polynomial-to-`SparsePoly` accumulation helpers for the `≤ 5` line-space expander Tseitin proof. |

All remaining `9,979 / 10,035` declarations (`99.44%`)—including `100.0%` across Stack 2 (`3,061/3,061`), Stack 5 (`1,138/1,138`), Stack 6 (`679/679`), `BonacinaGalesiMatchingFamiliesCore` (`393/393`), and all six atlas modules—are computable.

## 3. Paper-to-Lean 4 Theorem & Definition Map

Axiom key: `CF` = `[propext, Quot.sound]` (choice-free); `CL` = `[propext, Classical.choice, Quot.sound]`.

| Paper Reference | Lean 4 Declaration | Module & Line | Axioms |
|---|---|---|---:|
| Sec. 2 / Def. 2.1 | `ResConfigStep`, `ResConfigProof` | `ResolutionBlackboardSpaceCore.lean:212,396` | — |
| Sec. 2 / Thm. 2.2 | `resConfig_sound`, `resConfig_sound_unSatWord` | `ResolutionBlackboardSpaceCore.lean:527,548` | `CF` |
| Sec. 2 / Thm. 2.3 | `resConfig_toResSpace_preserves`, `resSpace_to_resConfig_preserves` | `ResolutionBlackboardSpaceCore.lean:641,1541` | `CL` |
| Sec. 2 / Thm. 2.3 | `resConfig_to_dagRes_spec`, `dagRes_to_resConfig_spec` | `ResolutionBlackboardSpaceCore.lean:1867,1945` | `CL` |
| Sec. 2 / Thm. 2.4 | `treeRes_pebbling_space`, `every_unsat_cnf_refutable_in_linear_clause_space` | `ResolutionBlackboardSpaceCore.lean:2440,2471` | `CL` |
| Sec. 2 / Def. 2.5 | `FregeBlackboardDeriv`, `EFBlackboardDeriv`, `AC0FregeBlackboardDeriv` | `BlackboardFregeSpaceCore.lean:546,1377,2832` | — |
| Sec. 2 / Thm. 2.6 | `fregeBlackboard_sound`, `efBlackboard_sound` | `BlackboardFregeSpaceCore.lean:635,1523` | `CF` |
| Sec. 2 / Thm. 2.6 | `ac0FregeBlackboard_sound`, `ac0BoundedProofToAC0BB`, `fregeBlackboard_equiv_dagFrege`, `efBlackboard_equiv_pefDeriv` | `BlackboardFregeSpaceCore.lean:3201,3438,1091,2644` | `CL` |
| Sec. 3 / Def. 3.1–3.2 | `PebDAG`, `treePebDAG`, `pyrPebDAG`, `pebXorCNF`, `cnfWidth_pebXorCNF_le_6`, `pebXorCNF_unsat` | `PebblingDAGAndBWCore.lean:32,349,428,127,154,289` | `CF`/`CL` |
| Sec. 3 / Thm. 3.3 | `BWPebStep`, `BWPebTrace`, `bwPebCost`, `bwPeb_tree_lower_bound` | `PebblingDAGAndBWCore.lean:508,520,540,1677` | `CL` |
| Sec. 3 / Prop. 3.4–3.6 | `pebXorCNF_linear_length_const_width`, `satXOR_hall_local`, `resConfig_to_xorRefutation`, `pebXorCNF_tree_clauseSpace_lb`, `clauseSpace_strictly_exceeds_width_with_witness` | `PebblingSubstitutionTimeSpace.lean:814,1075,1265,2822`, `ResolutionSpaceTimeGrandAtlas.lean:73` | `CL` |
| Sec. 3 / Thm. 3.7 | `csTradeoffDAG`, `csTradeoff_const_space`, `pebbling_resolution_time_space_tradeoff`, `pebbling_resSpace_time_space_tradeoff` | `PebblingSubstitutionTimeSpace.lean:1441,2298,2364`, `ResolutionSpaceTimeGrandAtlas.lean:99` | `CL` |
| Sec. 4 / Lem. 4.1–4.4 | `IsPMatching`, `matchFalsifies_shrink`, `inMatchW_width_jump`, `php_resSpace_totalSpace_sharp_lb`, `php_totalSpace_sharp_lb`, `cp_const_line_space_vs_res_quadratic_total_space`, `cross_system_php_space_dichotomy`, `resolution_space_time_width_grand_atlas` | `BonacinaTotalSpaceLowerBounds.lean:44,310,374,719,983,1002`, `ResolutionSpaceTimeGrandAtlas.lean:140,183` | `CL` |
| Sec. 5 / Prop. 5.1–Cor. 5.3 | `BinDerivTree`, `strahlerRank`, `two_pow_strahlerRank_sub_one_le_leaves`, `strahlerRank_le_log2_leaves`, `TreeBBDeriv`, `treeLike_formula_space_eq_strahler`, `treeFrege_space_le_log_size`, `treeRes_space_le_log_size`, `completeBinaryTree_requires_log_treeSpace` | `EstebanToranStrahlerTreeSpace.lean:66,119,143,204,412,1622,1888,2130,2242` | `CF`/`CL` |
| Sec. 5 / Thm. 5.4–5.6 | `packBlackboardConj`, `frege_constant_formula_space_simulation`, `ef_constant_formula_space_simulation`, `ac0Frege_depth_bump_constant_formula_space` | `ConstantFormulaSpaceFregeAndAC0.lean:79,854,2185,3406` | `CL` |
| Sec. 6 / Thm. 6.1–6.4 | `ClauseEssential`, `MinimallyUnsat`, `minimallyUnsat_must_download_all_clauses`, `phpCNF_minimally_unsat`, `linear_totalSpace_of_high_clause_width_or_sensitivity`, `frege_conjunction_packing_quadratic_total_space`, `propositional_proof_space_grand_atlas` | `TotalSymbolSpaceLowerBoundsAndAtlas.lean:313,318,571,818,962,1103,1211` | `CL` |
| Sec. 7 / Def. 7.1–Thm. 7.5 | `NSSpaceProof`, `nsSpace_to_pcrSpace`, `treeRes_to_nsSpace`, `resSpace_to_pcrSpace`, `pcr_csTradeoff_const_space_const_degree`, `xor_shadow_compress`, `pcr_monomialSpace_separates_from_degree_all_fields`, `pebXorCNF_bypasses_gkt_width_barrier`, `pcr_ns_explicit_superlinear_tradeoff`, `algebraic_proof_space_tradeoff_grand_atlas` | `AlgebraicPebblingSpaceCore.lean:546,1195,1675,1699,3452`, `NullstellensatzSpaceDegreeTradeoff.lean:454,2882`, `PCRSizeSpaceTradeoffAllFields.lean:1280,1317`, `AlgebraicProofSpaceTradeoffAtlas.lean:233` | `CL` |
| Sec. 8 / Def. 8.1–Thm. 8.2 | `BGCoordSpace`, `BGBlock`, `BGConfig`, `bg_locality_lemma`, `IsKFamily`, `bg_kfamily_pcr_monomial_space_lb`, `BGOnlineMatching`, `IsRatBipartiteExpander`, `bg_rat_expander_has_online_matching`, `bg_rat_expander_pcr_monomial_space_lb` | `BonacinaGalesiMatchingFamiliesCore.lean:143,218,281,436,725,894,942,959,1128,2228` | `CL` |
| Sec. 8 / Thm. 8.3 | `phpCoordSpace`, `ontoPHPCoordSpace`, `bg_pcr_php_monomial_space_lb`, `bg_pcr_ontoPHP_monomial_space_lb`, `bg_pcr_graphPHP_rat_expander_monomial_space_lb`, `bg_hole_kfamily_fphp_obstruction`, `php_space_degree_cp_contrast` | `BonacinaGalesiPHPAndGraphSpaceLB.lean:118,199,174,268,446,708,808` | `CL` |
| Sec. 8 / Thm. 8.4 | `bg_pcr_kcnf_frac_boundary_expander_monomial_space_lb`, `bg_pcr_random_kcnf_whp_linear_monomial_space_lb`, `pcrLineSpace`, `pcr_f2_const_line_space_expanderTseitin3CNF`, `wideNegClauseCNF`, `pcr_const_monomial_space_vs_res_total_space`, `res_vs_pcr_space_separation_theorem`, `algebraic_monomial_space_framework_grand_atlas` | `BonacinaGalesiRandomKCNFSpaceLB.lean:176,297,418,1009,1266,1304,1753`, `AlgebraicMonomialSpaceFrameworkAtlas.lean:265` | `CL` |
| Sec. 9 / Def. 9.1–Thm. 9.2 | `RealCommProto`, `RoundRealProto`, `DAGRealProto`, `cpSpace_to_realComm_game`, `cpSpace_to_dagRealProto`, `detComm_le_realComm`, `realComm_strictly_stronger_than_detComm` | `RealCommunicationAndDAGProtocolCore.lean:93,307,485,1140,1292,1601,1838` | `CL` |
| Sec. 9 / Thm. 9.3 | `realComparison_chain_decomp`, `realCommProto_rectPartition_bound`, `realSplitHalfRat_spec`, `realComm_query_to_comm_lifting`, `drnv_realComm_lifting_lb`, `pebIndCNF_roundRealProto_lb`, `monotoneRealCircuit_to_realComm_kw`, `drnv_monotone_real_depth_lb`, `drnv_monotone_real_formula_size_lb` | `DRNVRealCommRoundLifting.lean:140,280,401,994,1068,1408,1680,2177,2222` | `CL` |
| Sec. 9 / Thm. 9.4 | `pebDAGIndCNF`, `pebDAGIndCNF_cpSpace_dt_lb`, `cp_pebInd_poly_size_ub`, `cp_pebInd_const_space_ub`, `drnv_cp_size_space_tradeoff`, `drnv_cp_superpoly_tradeoff`, `cp_vs_res_and_pcr_space_tradeoff_contrast`, `real_communication_lifting_space_grand_atlas` | `CuttingPlanesTimeSpaceTradeoffs.lean:112,372,543,558,647,779,910`, `RealCommunicationLiftingSpaceAtlas.lean:434` | `CL` |
| Sec. 10 / Thm. 10.1 | `TreeResKProof`, `treeResK_sound`, `treeResK1_p_equiv_treeRes`, `DAGResKSpaceProof`, `treeResK_space_le_strahler`, `treeResK_space_le_log_leaves`, `treeResK_space_eq_strahler`, `KDNFDelayer`, `kdnfDelayer_leaves_ge` | `TreeResKAndSpaceCore.lean:157,163,851,947,1162,1169,1194,1338,1374` | `CF`/`CL` |
| Sec. 10 / Thm. 10.2–10.3 | `DynSatFamily`, `dynSat_implies_dagResK_space_lb`, `DynSatFamily.ofRestrictExtend`, `gtCNF_resK_space_lb`, `gtCNF_treeResK_leaves_lb`, `dagRes_not_p_simulated_by_treeResK`, `treeResK_strictly_p_dominated_by_dagResK`, `treeResK_strictly_p_dominated_by_ac0Frege`, `esteban_galesi_messner_treeresk_space_grand_atlas` | `DynamicalSatisfiabilityResKSpace.lean:165,236,277,611,623`, `TreeResKStrictSizeHierarchy.lean:159,196,217`, `TreeResKAndDynamicalSpaceAtlas.lean:94` | `CF`/`CL` |
