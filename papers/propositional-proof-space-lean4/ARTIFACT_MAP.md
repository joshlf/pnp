# Artifact Map — Propositional Proof Space in Lean 4

> **Repository snapshot:** `joshlf/pnp@55ba32b` (archive `c274cea`, Lean `v4.34.0`, zero `sorryAx`, zero custom axioms).
> **Authorship disclosure:** This artifact map and the accompanying manuscript were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## 1. Per-Module Live Lean 4.34.0 Kernel Audit

Every constant count below was measured directly from `env.constants.toList`, `Lean.collectAxioms`, and `Lean.isNoncomputable` against compiled prebuilt `.olean` artifacts at `joshlf/pnp@55ba32b` (`maxHeartbeats` overrides appear in `4/13` modules: `ResolutionBlackboardSpaceCore:68`, `BlackboardFregeSpaceCore:63`, `AlgebraicPebblingSpaceCore:42`, and `NullstellensatzSpaceDegreeTradeoff:32`). Single-module `--sync-elab` elaboration counts `2,028` constants across Stack 3 vs.\ `2,059` prebuilt `.olean` module constants.

| # | Module (`PNP/*.lean`) | LoC | Total | Exported | `#[]` | Choice-Free (%) | Computable | `nc` | `.olean` Bytes |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ResolutionBlackboardSpaceCore.lean` | 2,480 | 605 | 198 | 105 | 360 (59.5%) | 605 | 0 | 7,800,848 |
| 2 | `PebblingDAGAndBWCore.lean` | 1,719 | 583 | 262 | 32 | 218 (37.4%) | 582 | 1 | 6,851,672 |
| 3 | `PebblingSubstitutionTimeSpace.lean` | 2,883 | 1,031 | 145 | 22 | 465 (45.1%) | 1,031 | 0 | 16,234,704 |
| 4 | `BonacinaTotalSpaceLowerBounds.lean` | 1,016 | 136 | 99 | 3 | 48 (35.3%) | 136 | 0 | 2,208,040 |
| 5 | `ResolutionSpaceTimeGrandAtlas.lean` | 266 | 13 | 13 | 0 | 2 (15.4%) | 13 | 0 | 369,712 |
| | *Subtotal — Resolution Space & Pebbling (5)* | *8,364* | *2,368* | *717* | *162* | *1,093 (46.2%)* | *2,367* | *1* | *33,464,976* |
| 6 | `BlackboardFregeSpaceCore.lean` | 3,474 | 1,389 | 898 | 495 | 1,177 (84.7%) | 1,389 | 0 | 10,843,752 |
| 7 | `EstebanToranStrahlerTreeSpace.lean` | 2,312 | 710 | 421 | 362 | 650 (91.5%) | 710 | 0 | 6,213,512 |
| 8 | `ConstantFormulaSpaceFregeAndAC0.lean` | 3,494 | 808 | 242 | 195 | 697 (86.3%) | 808 | 0 | 11,328,720 |
| 9 | `TotalSymbolSpaceLowerBoundsAndAtlas.lean` | 1,348 | 150 | 41 | 34 | 124 (82.7%) | 150 | 0 | 2,678,720 |
| | *Subtotal — Frege / EF / AC⁰ Space (4)* | *10,628* | *3,057* | *1,602* | *1,086* | *2,648 (86.6%)* | *3,057* | *0* | *31,064,704* |
| 10 | `AlgebraicPebblingSpaceCore.lean` | 3,482 | 1,284 | 233 | 94 | 362 (28.2%) | 1,246 | 38 | 16,960,208 |
| 11 | `NullstellensatzSpaceDegreeTradeoff.lean` | 2,897 | 529 | 184 | 46 | 95 (18.0%) | 522 | 7 | 7,787,352 |
| 12 | `PCRSizeSpaceTradeoffAllFields.lean` | 1,333 | 238 | 53 | 13 | 82 (34.5%) | 235 | 3 | 3,393,888 |
| 13 | `AlgebraicProofSpaceTradeoffAtlas.lean` | 363 | 8 | 8 | 0 | 4 (50.0%) | 8 | 0 | 156,056 |
| | *Subtotal — Algebraic NS / PCR Space (4)* | *8,075* | *2,059* | *478* | *153* | *543 (26.4%)* | *2,011* | *48* | *28,297,504* |
| | **Grand Total (13 modules)** | **27,067** | **7,484** | **2,797** | **1,401** | **4,284 (57.2%)** | **7,435** | **49** | **92,827,184** |

## 2. Complete `noncomputable` Declaration Inventory (49 / 7,484)

| Module | Lean Identifier(s) | Line(s) | Scope & Reason |
|---|---|---:|---|
| `PNP/PebblingDAGAndBWCore.lean` | `PNP.bwPebCost` | L540 | Exported; infimum `sInf { s : Nat \| ∃ tr : BWPebTrace G, tr.peak ≤ s }` over valid black–white pebbling traces. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `NSSpaceStep.Valid`, `nsSpaceValid`, `nsTraceTermSpace`, `nsTraceMonomialSpace`, `nsTraceMaxDegree`, `nsTermSpace`, `nsMonomialSpace`, `nsSpaceMaxDegree`, `nsSpace_to_pcrSpace`, `treeRes_to_nsSpace`, `resSpace_to_pcrSpace`, `pcrSimExactResolve` (12 exported) | L432, L466, L504, L509, L514, L552, L557, L562, L1195, L1675, L1699, L1978 | Exported; polynomial ring equality checks (`MvPolynomial.X`, `sparsePolyToMvPoly`) and `PCR`/`NS` metric/simulation constructors over arbitrary `[Field F]`. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `pcrBuildMonomialProd`, `pcrSimNSAxMul`, `pcrSimNSBoolMul`, `pcrSimNSTwinMul`, `nsToPcrAux`, `nsNormalizeClause`, `treeResToNSAux`, `pcrMulPolyByVars`, `pcrMulClauseVars`, `pcrStepAxiom`, `pcrEraseKeepRun`, `pcrEraseTail1`, `pcrEraseMid2`, `pcrExactResProp`, `pcrDeriveHalfU`, `xorPairP`, `xorPairN`, `pcrEraseKeep`, `pcrDeriveOneTarget`, `pcrDeriveVertPair`, `pcrFinishAtSink`, `pcrAxiomVertPair`, `pcrVertPairCfg`, `pcrBuildVertSlots`, `csBuildChainLoop`, `csBuildSpine` (26 private) | L620, L737, L795, L858, L953, L1224, L1421, L1722, L1872, L2401, L2426, L2497, L2519, L2565, L2582, L2716, L2720, L2766, L2791, L2927, L2960, L3064, L3089, L3146, L3290, L3369 | Private simulation and pebbling-witness builders over Mathlib `MvPolynomial` / `Classical.propDecidable`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `monoVerts` (1 exported) | L148 | Exported; `Finsupp.support`-backed DAG vertex image `(monoBaseVars e).image xorVertOf`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `initCleanTrace`, `cleanSumS`, `cleanNonForgetCount`, `cleanMeasure`, `cleanStepChain`, `cleanTrace_to_bwPebChain` (6 private) | L1567, L1680, L1683, L1688, L2408, L2768 | Private `Classical` finite-set trace normalization helpers converting `XORRefutation` to `BWPebTrace`. |
| `PNP/PCRSizeSpaceTradeoffAllFields.lean` | `xorShadow_nsStep_step`, `buildNSXORShadow`, `xorRefStepVerts` (3 private) | L141, L288, L855 | Private `Classical` XOR-shadow extraction helpers for `NSSpaceProof F` and epoch vertex sets. |

All remaining `7,435 / 7,484` declarations (`99.35%`)—including `3,057 / 3,057` (`100.0%`) across the four Frege/`EF`/`AC⁰`-Frege modules and `8 / 8` (`100.0%`) in `AlgebraicProofSpaceTradeoffAtlas.lean`—are computable.

## 3. Paper-to-Lean 4 Theorem & Definition Map

Axiom key: `CF` = `[propext, Quot.sound]` (choice-free); `CL` = `[propext, Classical.choice, Quot.sound]`.

| Paper Reference | Lean 4 Declaration | Module & Line | Axioms |
|---|---|---|---:|
| Sec. 2 / Def. 2.1 | `ResConfigStep`, `ResConfigProof` | `ResolutionBlackboardSpaceCore.lean:212,396` | — |
| Sec. 2 / Thm. 2.2 | `resConfig_sound`, `resConfig_sound_unSatWord` | `ResolutionBlackboardSpaceCore.lean:527,548` | `CF` |
| Sec. 2 / Thm. 2.3 | `resConfig_toResSpace_preserves`, `resSpace_to_resConfig_preserves` | `ResolutionBlackboardSpaceCore.lean:641,1541` | `CL` |
| Sec. 2 / Thm. 2.3 | `resConfig_to_dagRes_spec`, `dagRes_to_resConfig_spec` | `ResolutionBlackboardSpaceCore.lean:1867,1945` | `CL` |
| Sec. 2 / Thm. 2.4 | `treeRes_pebbling_space` | `ResolutionBlackboardSpaceCore.lean:2440` | `CL` |
| Sec. 2 / Thm. 2.4 | `every_unsat_cnf_refutable_in_linear_clause_space` | `ResolutionBlackboardSpaceCore.lean:2471` | `CL` |
| Sec. 2 / Def. 2.5 | `FregeBlackboardDeriv`, `EFBlackboardDeriv`, `AC0FregeBlackboardDeriv` | `BlackboardFregeSpaceCore.lean:546,1377,2832` | — |
| Sec. 2 / Thm. 2.6 | `fregeBlackboard_sound`, `efBlackboard_sound` | `BlackboardFregeSpaceCore.lean:635,1523` | `CF` |
| Sec. 2 / Thm. 2.6 | `ac0FregeBlackboard_sound`, `ac0BoundedProofToAC0BB` | `BlackboardFregeSpaceCore.lean:3201,3438` | `CL` |
| Sec. 2 / Thm. 2.6 | `fregeBlackboard_equiv_dagFrege`, `efBlackboard_equiv_pefDeriv` | `BlackboardFregeSpaceCore.lean:1091,2644` | `CL` |
| Sec. 3 / Def. 3.1 | `PebDAG`, `treePebDAG`, `pyrPebDAG`, `pebXorCNF` | `PebblingDAGAndBWCore.lean:32,349,428,127` | — |
| Sec. 3 / Prop. 3.2 | `cnfWidth_pebXorCNF_le_6`, `pebXorCNF_unsat` | `PebblingDAGAndBWCore.lean:154,289` | `CF` / `CL` |
| Sec. 3 / Thm. 3.3 | `BWPebStep`, `BWPebTrace`, `bwPebCost`, `bwPeb_tree_lower_bound` | `PebblingDAGAndBWCore.lean:508,520,540,1677` | `CL` |
| Sec. 3 / Prop. 3.4 | `pebXorCNF_linear_length_const_width` | `PebblingSubstitutionTimeSpace.lean:814` | `CL` |
| Sec. 3 / Lem. 3.5 | `satXOR_hall_local`, `resConfig_to_xorRefutation` | `PebblingSubstitutionTimeSpace.lean:1075,1265` | `CL` |
| Sec. 3 / Thm. 3.6 | `pebXorCNF_tree_clauseSpace_lb`, `clauseSpace_strictly_exceeds_width` | `PebblingSubstitutionTimeSpace.lean:2822,2869` | `CL` |
| Sec. 3 / Thm. 3.6 | `clauseSpace_strictly_exceeds_width_with_witness` | `ResolutionSpaceTimeGrandAtlas.lean:73` | `CL` |
| Sec. 3 / Thm. 3.7 | `csTradeoffDAG`, `csTradeoff_const_space`, `pebbling_resolution_time_space_tradeoff` | `PebblingSubstitutionTimeSpace.lean:1441,2298,2364` | `CL` |
| Sec. 3 / Thm. 3.7 | `pebbling_resSpace_time_space_tradeoff` | `ResolutionSpaceTimeGrandAtlas.lean:99` | `CL` |
| Sec. 4 / Lem. 4.1 | `IsPMatching`, `matchFalsifies_shrink`, `inMatchW_width_jump` | `BonacinaTotalSpaceLowerBounds.lean:44,310,374` | `CL` |
| Sec. 4 / Thm. 4.2 | `php_resSpace_totalSpace_sharp_lb`, `php_totalSpace_sharp_lb` | `BonacinaTotalSpaceLowerBounds.lean:719,983` | `CL` |
| Sec. 4 / Thm. 4.3 | `cp_const_line_space_vs_res_quadratic_total_space` | `BonacinaTotalSpaceLowerBounds.lean:1002` | `CL` |
| Sec. 4 / Thm. 4.4 | `cross_system_php_space_dichotomy`, `resolution_space_time_width_grand_atlas` | `ResolutionSpaceTimeGrandAtlas.lean:140,183` | `CL` |
| Sec. 5 / Prop. 5.1 | `BinDerivTree`, `strahlerRank`, `two_pow_strahlerRank_sub_one_le_leaves`, `strahlerRank_le_log2_leaves` | `EstebanToranStrahlerTreeSpace.lean:66,119,143,204` | `CF` |
| Sec. 5 / Thm. 5.2 | `TreeBBDeriv`, `treeProof_scheduled_in_strahler_space`, `strahler_lower_bound_treeBlackboard`, `treeLike_formula_space_eq_strahler` | `EstebanToranStrahlerTreeSpace.lean:412,591,1544,1622` | `CL` |
| Sec. 5 / Cor. 5.3 | `treeFrege_space_le_log_size`, `treeRes_space_le_log_size`, `completeBinaryTree_requires_log_treeSpace`, `completeFregeProof_strahler_and_leaves` | `EstebanToranStrahlerTreeSpace.lean:1888,2130,2242,2271` | `CL` |
| Sec. 5 / Thm. 5.4 | `packBlackboardConj`, `frege_constant_formula_space_simulation`, `frege_constant_formula_space_completeness` | `ConstantFormulaSpaceFregeAndAC0.lean:79,854,973` | `CL` |
| Sec. 5 / Thm. 5.5 | `ef_constant_formula_space_simulation`, `ef_constant_formula_space_completeness` | `ConstantFormulaSpaceFregeAndAC0.lean:2185,2339` | `CL` |
| Sec. 5 / Thm. 5.6 | `ac0Frege_depth_bump_constant_formula_space` | `ConstantFormulaSpaceFregeAndAC0.lean:3406` | `CL` |
| Sec. 6 / Thm. 6.1 | `ClauseEssential`, `MinimallyUnsat`, `minimallyUnsat_must_download_all_clauses`, `phpCNF_minimally_unsat` | `TotalSymbolSpaceLowerBoundsAndAtlas.lean:313,318,571,818` | `CL` |
| Sec. 6 / Thm. 6.2 | `linear_totalSpace_of_high_clause_width_or_sensitivity` | `TotalSymbolSpaceLowerBoundsAndAtlas.lean:962` | `CL` |
| Sec. 6 / Thm. 6.4 | `frege_conjunction_packing_quadratic_total_space`, `propositional_proof_space_grand_atlas` | `TotalSymbolSpaceLowerBoundsAndAtlas.lean:1103,1211` | `CL` |
| Sec. 7 / Def. 7.1 | `NSSpaceStep`, `NSSpaceStep.Valid`, `NSSpaceProof`, `nsTermSpace`, `nsMonomialSpace`, `nsSpaceMaxDegree` | `AlgebraicPebblingSpaceCore.lean:413,432,546,552,557,562` | `[]` / `CL` |
| Sec. 7 / Thm. 7.2 | `nsSpaceProof_sound`, `nsTermSpace_le_nsMonomialSpace`, `nsSpace_to_pcrSpace`, `treeRes_to_nsSpace`, `resSpace_to_pcrSpace` | `AlgebraicPebblingSpaceCore.lean:1218,586,1195,1675,1699` | `CL` |
| Sec. 7 / Thm. 7.2 | `pcrSimExactResolve`, `pcr_pebXorCNF_linear_size_const_degree`, `pcr_csTradeoff_const_space_const_degree` | `AlgebraicPebblingSpaceCore.lean:1978,3197,3452` | `CL` |
| Sec. 7 / Thm. 7.2 | `blackboard_ns_pcr_simulation_foundations` | `AlgebraicProofSpaceTradeoffAtlas.lean:77` | `CL` |
| Sec. 7 / Lem. 7.3 | `pebVertScope`, `XORBlock`, `XORShadowState`, `xorBlocks_satisfiable`, `xor_shadow_compress` | `NullstellensatzSpaceDegreeTradeoff.lean:54,238,388,283,454` | `CF` / `CL` |
| Sec. 7 / Lem. 7.3 | `AlgXORTrace`, `algXORTrace_to_xorRefutation`, `pcrSpace_to_algXORTrace`, `pcrSpace_to_xorRefutation`, `nsSpace_to_xorRefutation` | `NullstellensatzSpaceDegreeTradeoff.lean:1094,1124,1212,1477,1488` | `CL` |
| Sec. 7 / Lem. 7.3 | `xorRefutation_to_bwPebTrace`, `pcrSpace_to_bwPebTrace`, `nsSpace_to_bwPebTrace` | `NullstellensatzSpaceDegreeTradeoff.lean:2807,2833,2843` | `CL` |
| Sec. 7 / Thm. 7.4 | `pcr_monomialSpace_lb_treePebDAG`, `ns_monomialSpace_lb_treePebDAG`, `pcr_monomialSpace_separates_from_degree_all_fields` | `NullstellensatzSpaceDegreeTradeoff.lean:2854,2867,2882` | `CL` |
| Sec. 7 / Thm. 7.4 | `pebXorCNF_bypasses_gkt_width_barrier`, `xor_pebbling_projection_degree_space_pillar` | `PCRSizeSpaceTradeoffAllFields.lean:1317`, `AlgebraicProofSpaceTradeoffAtlas.lean:126` | `CL` |
| Sec. 7 / Thm. 7.5 | `nsSpace_to_algXORTrace`, `nsSpace_to_xorRefutation_len`, `xorRefutation_csTradeoff_length_lb` | `PCRSizeSpaceTradeoffAllFields.lean:335,396,1005` | `CL` |
| Sec. 7 / Thm. 7.5 | `pcr_csTradeoff_length_space_lb_all_fields`, `pcr_csTradeoff_quotient_length_lb_all_fields` | `PCRSizeSpaceTradeoffAllFields.lean:1147,1168` | `CL` |
| Sec. 7 / Thm. 7.5 | `ns_csTradeoff_length_space_lb_all_fields`, `ns_csTradeoff_quotient_length_lb_all_fields` | `PCRSizeSpaceTradeoffAllFields.lean:1185,1206` | `CL` |
| Sec. 7 / Thm. 7.5 | `pcr_size_space_tradeoff_all_fields`, `ns_and_pcr_size_space_tradeoff_all_fields`, `pcr_ns_explicit_superlinear_tradeoff` | `PCRSizeSpaceTradeoffAllFields.lean:1229,1254,1280` | `CL` |
| Sec. 7 / Lst. 7 | `unconditional_pcr_ns_size_space_tradeoff_pillar`, `algebraic_proof_space_tradeoff_grand_atlas` | `AlgebraicProofSpaceTradeoffAtlas.lean:161,233` | `CL` |
