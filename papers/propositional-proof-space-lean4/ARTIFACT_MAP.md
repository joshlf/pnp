# Artifact Map — Propositional Proof Space in Lean 4

> **Repository snapshot:** `joshlf/pnp@e95b7ca5e517653dd3131ad86f5b34ab4420dc50` (Lean `v4.34.0`, zero `sorryAx`, zero custom axioms).
> **Authorship disclosure:** This artifact map and the accompanying manuscript were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## 1. Per-Module Live Lean 4.34.0 Kernel Audit

Every constant count below was measured directly from `env.header.moduleData`, official `Lean.collectAxioms` invoked on every constant across all 65 modules, and `Lean.isNoncomputable` against compiled prebuilt `.olean` artifacts byte-identical to `joshlf/pnp@e95b7ca5e517653dd3131ad86f5b34ab4420dc50` (`maxHeartbeats` overrides appear in `44/65` modules: `31/45` across Stacks 1–11 plus `13/20` across Stacks 12–15 at `800,000`–`1,600,000` and `0/4` in Stack 16; direct `import Mathlib` appears in `9/65` modules: `ResolutionBlackboardSpaceCore`, `BonacinaGalesiMatchingFamiliesCore`, `BonacinaGalesiRandomKCNFSpaceLB`, `BSIWNearOptimalDAGToTreeSim`, `SuperconcentratorGraphCore`, `BSNSubstitutionPebblingCore`, `BSNUniversalSpaceProjectionCore`, `BSGMatchingGameSpaceCore`, and `BSGRandomKCNFSpaceAndWPHP`).

| # | Module (`PNP/*.lean`) | LoC | Total | Exported | `#[]` | Choice-Free (%) | Computable | `nc` | `.olean` Bytes |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ResolutionBlackboardSpaceCore.lean` | 2,480 | 605 | 198 | 105 | 360 (59.5%) | 605 | 0 | 7,800,848 |
| 2 | `PebblingDAGAndBWCore.lean` | 1,719 | 583 | 262 | 32 | 218 (37.4%) | 582 | 1 | 6,851,672 |
| 3 | `PebblingSubstitutionTimeSpace.lean` | 2,883 | 1,031 | 145 | 22 | 465 (45.1%) | 1,031 | 0 | 16,234,704 |
| 4 | `BonacinaTotalSpaceLowerBounds.lean` | 1,016 | 136 | 99 | 3 | 48 (35.3%) | 136 | 0 | 2,208,040 |
| 5 | `ResolutionSpaceTimeGrandAtlas.lean` | 266 | 13 | 13 | 0 | 2 (15.4%) | 13 | 0 | 369,712 |
| | *Subtotal — Stack 1 Resolution Space & Pebbling (5)* | *8,364* | *2,368* | *717* | *162* | *1,093 (46.2%)* | *2,367* | *1* | *33,464,976* |
| 6 | `BlackboardFregeSpaceCore.lean` | 3,474 | 1,389 | 898 | 495 | 1,177 (84.7%) | 1,389 | 0 | 10,843,752 |
| 7 | `EstebanToranStrahlerTreeSpace.lean` | 2,312 | 714 | 425 | 362 | 654 (91.6%) | 714 | 0 | 6,213,512 |
| 8 | `ConstantFormulaSpaceFregeAndAC0.lean` | 3,494 | 808 | 242 | 195 | 697 (86.3%) | 808 | 0 | 11,328,720 |
| 9 | `TotalSymbolSpaceLowerBoundsAndAtlas.lean` | 1,348 | 150 | 41 | 34 | 124 (82.7%) | 150 | 0 | 2,678,720 |
| | *Subtotal — Stack 2 Frege / EF / AC⁰ Space (4)* | *10,628* | *3,061* | *1,606* | *1,086* | *2,652 (86.6%)* | *3,061* | *0* | *31,064,704* |
| 10 | `AlgebraicPebblingSpaceCore.lean` | 3,482 | 1,284 | 233 | 94 | 362 (28.2%) | 1,246 | 38 | 16,960,208 |
| 11 | `NullstellensatzSpaceDegreeTradeoff.lean` | 2,897 | 529 | 184 | 46 | 95 (18.0%) | 522 | 7 | 7,787,352 |
| 12 | `PCRSizeSpaceTradeoffAllFields.lean` | 1,333 | 238 | 53 | 13 | 82 (34.5%) | 235 | 3 | 3,393,888 |
| 13 | `AlgebraicProofSpaceTradeoffAtlas.lean` | 363 | 8 | 8 | 0 | 4 (50.0%) | 8 | 0 | 156,056 |
| | *Subtotal — Stack 3 Algebraic NS / PCR Pebbling Space (4)* | *8,075* | *2,059* | *478* | *153* | *543 (26.4%)* | *2,011* | *48* | *28,297,504* |
| 14 | `BonacinaGalesiMatchingFamiliesCore.lean` | 2,243 | 393 | 357 | 10 | 29 (7.4%) | 393 | 0 | 6,397,736 |
| 15 | `BonacinaGalesiPHPAndGraphSpaceLB.lean` | 859 | 91 | 84 | 6 | 49 (53.8%) | 90 | 1 | 1,197,656 |
| 16 | `BonacinaGalesiRandomKCNFSpaceLB.lean` | 1,816 | 237 | 139 | 22 | 82 (34.6%) | 231 | 6 | 11,325,888 |
| 17 | `AlgebraicMonomialSpaceFrameworkAtlas.lean` | 351 | 9 | 9 | 0 | 5 (55.6%) | 9 | 0 | 310,648 |
| | *Subtotal — Stack 4 Bonacina–Galesi Monomial Space (4)* | *5,269* | *730* | *589* | *38* | *165 (22.6%)* | *723* | *7* | *19,231,928* |
| 18 | `RealCommunicationAndDAGProtocolCore.lean` | 1,848 | 529 | 343 | 294 | 486 (91.9%) | 529 | 0 | 4,065,856 |
| 19 | `DRNVRealCommRoundLifting.lean` | 2,264 | 476 | 177 | 159 | 363 (76.3%) | 476 | 0 | 6,736,016 |
| 20 | `CuttingPlanesTimeSpaceTradeoffs.lean` | 984 | 111 | 77 | 2 | 64 (57.7%) | 111 | 0 | 2,455,104 |
| 21 | `RealCommunicationLiftingSpaceAtlas.lean` | 451 | 22 | 22 | 0 | 4 (18.2%) | 22 | 0 | 251,576 |
| | *Subtotal — Stack 5 dRNV Real-Comm Lifting & CP Trade-Offs (4)* | *5,547* | *1,138* | *619* | *455* | *917 (80.6%)* | *1,138* | *0* | *13,508,552* |
| 22 | `TreeResKAndSpaceCore.lean` | 1,386 | 525 | 486 | 214 | 488 (93.0%) | 525 | 0 | 4,166,672 |
| 23 | `DynamicalSatisfiabilityResKSpace.lean` | 634 | 121 | 111 | 41 | 111 (91.7%) | 121 | 0 | 1,248,528 |
| 24 | `TreeResKStrictSizeHierarchy.lean` | 247 | 30 | 30 | 0 | 20 (66.7%) | 30 | 0 | 644,952 |
| 25 | `TreeResKAndDynamicalSpaceAtlas.lean` | 118 | 3 | 3 | 0 | 0 (0.0%) | 3 | 0 | 33,920 |
| | *Subtotal — Stack 6 EGM Tree-Res(k) & Dynamical Space (4)* | *2,385* | *679* | *630* | *255* | *619 (91.2%)* | *679* | *0* | *6,094,072* |
| 26 | `ABSRWUnifiedProofSpaceCore.lean` | 3,297 | 552 | 352 | 159 | 341 (61.8%) | 540 | 12 | 7,883,128 |
| 27 | `ABSRWResolutionClauseSpaceLowerBounds.lean` | 1,616 | 202 | 125 | 37 | 106 (52.5%) | 196 | 6 | 4,306,944 |
| 28 | `ABSRWPCMonomialSpaceAndFregeSpace.lean` | 1,515 | 489 | 359 | 48 | 229 (46.8%) | 483 | 6 | 5,734,856 |
| 29 | `UnifiedPropositionalSpaceABSRWAtlas.lean` | 330 | 21 | 21 | 0 | 1 (4.8%) | 21 | 0 | 384,960 |
| | *Subtotal — Stack 7 ABSRW Unified Propositional Space (4)* | *6,758* | *1,264* | *857* | *244* | *677 (53.6%)* | *1,240* | *24* | *18,309,888* |
| 30 | `BenSassonTreeVsDAGSpaceCore.lean` | 1,078 | 228 | 138 | 14 | 124 (54.4%) | 228 | 0 | 2,836,976 |
| 31 | `BenSassonTreeSpaceLowerBounds.lean` | 2,224 | 391 | 116 | 48 | 287 (73.4%) | 391 | 0 | 9,476,720 |
| 32 | `BenSassonDAGSizeSpaceTradeoffs.lean` | 1,936 | 440 | 139 | 2 | 259 (58.9%) | 440 | 0 | 8,200,040 |
| 33 | `ResolutionSizeSpaceTradeoffsBenSassonAtlas.lean` | 258 | 22 | 22 | 0 | 3 (13.6%) | 22 | 0 | 196,840 |
| | *Subtotal — Stack 8 Ben-Sasson Tree vs. DAG & Size–Space (4)* | *5,496* | *1,081* | *415* | *64* | *673 (62.3%)* | *1,081* | *0* | *20,710,576* |
| 34 | `NarrowSpaciousPebblingCore.lean` | 2,380 | 421 | 186 | 69 | 228 (54.2%) | 419 | 2 | 5,034,848 |
| 35 | `NordstromClauseSpaceProjectionEngine.lean` | 1,723 | 291 | 110 | 23 | 113 (38.8%) | 290 | 1 | 3,353,232 |
| 36 | `NordstromSpaceVsWidthSeparation.lean` | 1,587 | 299 | 56 | 9 | 46 (15.4%) | 298 | 1 | 4,802,472 |
| 37 | `NarrowVsSpaciousResolutionAtlas.lean` | 244 | 3 | 3 | 0 | 0 (0.0%) | 3 | 0 | 144,000 |
| | *Subtotal — Stack 9 Nordström Narrow Proofs May Be Spacious (4)* | *5,934* | *1,014* | *355* | *101* | *387 (38.2%)* | *1,010* | *4* | *13,334,552* |
| 38 | `GalesiThapenPebbleGameCore.lean` | 941 | 289 | 225 | 127 | 281 (97.2%) | 289 | 0 | 1,860,080 |
| 39 | `GalesiThapenGameUpperBoundsAndSearch.lean` | 2,552 | 771 | 245 | 154 | 602 (78.1%) | 771 | 0 | 11,609,544 |
| 40 | `GalesiThapenDelayerLowerBounds.lean` | 649 | 73 | 73 | 26 | 44 (60.3%) | 73 | 0 | 1,363,896 |
| 41 | `ResolutionPebbleGameEquivAtlas.lean` | 295 | 8 | 8 | 1 | 4 (50.0%) | 8 | 0 | 478,616 |
| | *Subtotal — Stack 10 Galesi–Thapen Pebble-Game Equivalence (4)* | *4,437* | *1,141* | *551* | *308* | *931 (81.6%)* | *1,141* | *0* | *15,312,136* |
| 42 | `BSIWGraphPebblingHardDAGCore.lean` | 492 | 136 | 133 | 54 | 105 (77.2%) | 136 | 0 | 1,055,920 |
| 43 | `BSIWNearOptimalDAGToTreeSim.lean` | 845 | 182 | 155 | 61 | 119 (65.4%) | 182 | 0 | 1,658,024 |
| 44 | `BSIWExpTreeVsLinearDAGSeparation.lean` | 825 | 157 | 154 | 41 | 121 (77.1%) | 157 | 0 | 1,898,400 |
| 45 | `TreeVsDAGNearOptimalResolutionAtlas.lean` | 171 | 6 | 6 | 1 | 1 (16.7%) | 6 | 0 | 126,144 |
| | *Subtotal — Stack 11 BSIW Near-Optimal Tree vs. DAG (4)* | *2,333* | *481* | *448* | *157* | *346 (71.9%)* | *481* | *0* | *4,738,488* |
| 46 | `SuperconcentratorGraphCore.lean` | 2,062 | 490 | 435 | 70 | 160 (32.7%) | 488 | 2 | 5,256,856 |
| 47 | `PTCPebblingExpansionSubgraphCore.lean` | 1,570 | 381 | 355 | 27 | 135 (35.4%) | 374 | 7 | 5,718,600 |
| 48 | `PTCOmegaNOverLogNPebblingLB.lean` | 1,245 | 352 | 170 | 67 | 188 (53.4%) | 346 | 6 | 6,267,032 |
| 49 | `SuperconcentratorPebblingAtlas.lean` | 192 | 6 | 6 | 0 | 0 (0.0%) | 6 | 0 | 88,832 |
| | *Subtotal — Stack 12 PTC77 Superconcentrators & Black Pebbling (4)* | *5,069* | *1,229* | *966* | *164* | *483 (39.3%)* | *1,214* | *15* | *17,331,320* |
| 50 | `NordstromHastadLConfigPebblingCore.lean` | 3,499 | 1,290 | 787 | 182 | 604 (46.8%) | 1,289 | 1 | 13,620,880 |
| 51 | `NordstromHastadOR2SpaceProjection.lean` | 1,280 | 119 | 41 | 23 | 64 (53.8%) | 119 | 0 | 2,600,904 |
| 52 | `NordstromHastadNearOptimalSpaceSeparation.lean` | 612 | 127 | 97 | 6 | 30 (23.6%) | 127 | 0 | 1,384,960 |
| 53 | `OptimalResolutionSpaceSeparationAtlas.lean` | 238 | 17 | 17 | 0 | 0 (0.0%) | 17 | 0 | 175,624 |
| | *Subtotal — Stack 13 NH13 L-Configuration & OR₂ Space (4)* | *5,629* | *1,553* | *942* | *211* | *698 (44.9%)* | *1,552* | *1* | *17,782,368* |
| 54 | `BSNSubstitutionPebblingCore.lean` | 2,085 | 281 | 171 | 70 | 231 (82.2%) | 281 | 0 | 4,360,192 |
| 55 | `BSNUniversalSpaceProjectionCore.lean` | 1,795 | 216 | 82 | 36 | 144 (66.7%) | 216 | 0 | 3,847,312 |
| 56 | `BSNOptimalNOverLogNSeparation.lean` | 1,768 | 316 | 300 | 4 | 25 (7.9%) | 316 | 0 | 5,269,120 |
| 57 | `OptimalSpaceLengthBSNAtlas.lean` | 302 | 26 | 26 | 0 | 3 (11.5%) | 26 | 0 | 218,248 |
| | *Subtotal — Stack 14 BSN08/11 Optimal Ω(N / log N) Separation (4)* | *5,950* | *839* | *579* | *110* | *403 (48.0%)* | *839* | *0* | *13,694,872* |
| 58 | `BSGMatchingGameSpaceCore.lean` | 548 | 95 | 89 | 0 | 5 (5.3%) | 92 | 3 | 816,656 |
| 59 | `BSGExpanderClauseSpaceLB.lean` | 664 | 76 | 30 | 5 | 40 (52.6%) | 75 | 1 | 1,464,704 |
| 60 | `BSGRandomKCNFSpaceAndWPHP.lean` | 1,954 | 225 | 168 | 28 | 103 (45.8%) | 220 | 5 | 4,272,144 |
| 61 | `RandomFormulaSpaceBSGAtlas.lean` | 221 | 18 | 18 | 0 | 1 (5.6%) | 18 | 0 | 192,624 |
| | *Subtotal — Stack 15 BSG03 Random k-CNF & WPHP Space (4)* | *3,387* | *414* | *305* | *33* | *149 (36.0%)* | *405* | *9* | *6,746,128* |
| 62 | `BBIKWaySubspaceAndTotalSpaceCore.lean` | 800 | 155 | 143 | 25 | 74 (47.7%) | 155 | 0 | 1,578,056 |
| 63 | `BBISuperlinearSpaceLowerBound.lean` | 279 | 43 | 37 | 1 | 14 (32.6%) | 43 | 0 | 672,784 |
| 64 | `BBIClauseVsTotalSpaceHierarchy.lean` | 233 | 14 | 14 | 0 | 1 (7.1%) | 14 | 0 | 270,744 |
| 65 | `ResolutionTimeSpaceTradeoffAtlas.lean` | 119 | 16 | 16 | 0 | 0 (0.0%) | 16 | 0 | 244,080 |
| | *Subtotal — Stack 16 BBI16 Subspace & Total-Space Trade-Offs (4)* | *1,431* | *228* | *210* | *26* | *89 (39.0%)* | *228* | *0* | *2,765,664* |
| | **Grand Total (65 modules)** | **86,692** | **19,279** | **10,267** | **3,567** | **10,825 (56.1%)** | **19,170** | **109** | **262,387,728** |

## 2. Complete `noncomputable` Declaration Inventory (109 / 19,279)

| Module | Lean Identifier(s) | Line(s) | Scope & Reason |
|---|---|---:|---|
| `PNP/PebblingDAGAndBWCore.lean` | `PNP.bwPebCost` (1 exported) | L540 | Exported; infimum `sInf { s : Nat \| ∃ tr : BWPebTrace G, tr.peak ≤ s }` over valid black–white pebbling traces. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `NSSpaceStep.Valid`, `nsSpaceValid`, `nsTraceTermSpace`, `nsTraceMonomialSpace`, `nsTraceMaxDegree`, `nsTermSpace`, `nsMonomialSpace`, `nsSpaceMaxDegree`, `nsSpace_to_pcrSpace`, `treeRes_to_nsSpace`, `resSpace_to_pcrSpace`, `pcrSimExactResolve` (12 exported) | L432–L1978 | Exported; polynomial ring equality checks (`MvPolynomial.X`, `sparsePolyToMvPoly`) and `PCR`/`NS` metric/simulation constructors over arbitrary `[Field F]`. |
| `PNP/AlgebraicPebblingSpaceCore.lean` | `pcrBuildMonomialProd`, `pcrSimNSAxMul`, `pcrSimNSBoolMul`, `pcrSimNSTwinMul`, `nsToPcrAux`, `nsNormalizeClause`, `treeResToNSAux`, `pcrMulPolyByVars`, `pcrMulClauseVars`, `pcrStepAxiom`, `pcrEraseKeepRun`, `pcrEraseTail1`, `pcrEraseMid2`, `pcrExactResProp`, `pcrDeriveHalfU`, `xorPairP`, `xorPairN`, `pcrEraseKeep`, `pcrDeriveOneTarget`, `pcrDeriveVertPair`, `pcrFinishAtSink`, `pcrAxiomVertPair`, `pcrVertPairCfg`, `pcrBuildVertSlots`, `csBuildChainLoop`, `csBuildSpine` (26 private) | L620–L3369 | Private simulation and pebbling-witness builders over Mathlib `MvPolynomial` / `Classical.propDecidable`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `monoVerts` (1 exported) | L148 | Exported; `Finsupp.support`-backed DAG vertex image `(monoBaseVars e).image xorVertOf`. |
| `PNP/NullstellensatzSpaceDegreeTradeoff.lean` | `initCleanTrace`, `cleanSumS`, `cleanNonForgetCount`, `cleanMeasure`, `cleanStepChain`, `cleanTrace_to_bwPebChain` (6 private) | L1567–L2768 | Private `Classical` finite-set trace normalization helpers converting `XORRefutation` to `BWPebTrace`. |
| `PNP/PCRSizeSpaceTradeoffAllFields.lean` | `xorShadow_nsStep_step`, `buildNSXORShadow`, `xorRefStepVerts` (3 private) | L141, L288, L855 | Private `Classical` XOR-shadow extraction helpers for `NSSpaceProof F` and epoch vertex sets. |
| `PNP/BonacinaGalesiPHPAndGraphSpaceLB.lean` | `graphOntoPHPCoordSpace` (1 exported) | L478 | Exported; `Classical.choose`-backed default hole-neighbor witness for `BGCoordSpace` on bipartite graphs. |
| `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` | `goodRandomKCNFsPCRSpace`, `pcr_f2_const_line_space_expanderTseitin3CNF` (2 exported) | L280, L1009 | Exported; classical `Finset.filter` over random `k`-CNFs and `MvPolynomial`-backed `ZMod 2` constant-line Tseitin refutation builder. |
| `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` | `mvToSparseRK`, `f2ExpandLitStep`, `f2AccumClause3`, `f2AccumTriple3` (4 private) | L467, L540, L646, L845 | Private `ZMod 2` polynomial-to-`SparsePoly` accumulation helpers for the `≤ 5` line-space expander Tseitin proof. |
| `PNP/ABSRWUnifiedProofSpaceCore.lean` | `pcLitPoly`, `pcClausePoly`, `PCSpaceStep.next`, `pcSpaceRun`, `pcSpaceTrace`, `cfgPCMonomialSpace`, `cfgPCTermSpace`, `pcMonomialSpace`, `pcTermSpace`, `pcLineSpace`, `liftPCToPCRMv`, `mvPolyToSparse` (12 exported) | L2042–L2440 | Exported; `MvPolynomial`-based `PC_F` blackboard transition, support-based monomial/term space metrics, and `PC_F -> PCR_F` sparse-polynomial lifting over arbitrary `[Field F]`. |
| `PNP/ABSRWResolutionClauseSpaceLowerBounds.lean` | `phpMatchingPA`, `phpMatchingAdversary`, `onlineMatchingPA`, `onlineMatchingAdversary` (4 exported); `phpLinearSpaceDeriv`, `edgeLit` (2 private) | L311–L1467 | Exported and private `Classical`-backed partial-assignment matching adversaries and linear-space `PHP_n` derivation helpers. |
| `PNP/ABSRWPCMonomialSpaceAndFregeSpace.lean` | `PCPolySpaceStep.next`, `pcPolySpaceRun`, `pcPolySpaceTrace`, `pcPolyMonomialSpace`, `phpTotPoly`, `phpPolySystem` (6 exported) | L335–L447 | Exported; direct algebraic polynomial-system `PCPolySpaceProof F` transition, trace, and `PHP_n` polynomial encoding over arbitrary `[Field F]`. |
| `PNP/NarrowSpaciousPebblingCore.lean` | `removeAllBlack`, `ancSet` (2 private) | L1204, L1388 | Private `Classical` finite-set ancestor/pebble-cleanup helpers in the `SubcfgDeriv -> BWPebTrace` compiler. |
| `PNP/NordstromClauseSpaceProjectionEngine.lean` | `hornRulesOfSet` (1 private) | L1094 | Private `Classical.decPred`-filtered Horn-clause extraction over a blackboard configuration. |
| `PNP/NordstromSpaceVsWidthSeparation.lean` | `pyrPot` (1 exported) | L693 | Exported; `Classical`-filtered Klawe pyramid black–white potential function counting covered paths. |
| `PNP/SuperconcentratorGraphCore.lean` | `canonicalBipConcentrator`, `valiantSC` (2 exported) | L464, L1690 | Exported; `Classical.choice` extraction of a degree-`≤ 12` `BipConcentrator` from `exists_bipConcentrator` and the recursive linear-size superconcentrator `valiantSC`. |
| `PNP/PTCPebblingExpansionSubgraphCore.lean` | `ptcStepPreds`, `ptcStep`, `ptcSubBot`, `ptcSubG1`, `ptcSubG2`, `ptcSubTop`, `ptcGraph` (7 exported) | L95–L650 | Exported; recursive Paul–Tarjan–Celoni superconcentrator stack `ptcGraph` and its four block `SubDAG` embeddings built atop `valiantSC`. |
| `PNP/PTCOmegaNOverLogNPebblingLB.lean` | `ptcPebDAG`, `ptcHardBlackPebblingFamily`, `ptcHardVertexGameFamily` (3 exported); `pebSegOfCutHeight`, `pebSegOfCutHeight._unary`, `pebSegBlockTopo` (3 private, including compiler-generated well-founded recursion auxiliary `_unary`) | L123–L1221 | Exported PTC `PebDAG` family and BSIW interface inhabitants atop `ptcGraph`, plus private cut-height and block-topological pebbling segment builders. |
| `PNP/NordstromHastadLConfigPebblingCore.lean` | `pyrPot` (1 exported) | L2821 | Exported; self-contained `Classical`-filtered Klawe pyramid black–white potential function. |
| `PNP/BSGMatchingGameSpaceCore.lean` | `clauseBoundary`, `clauseVarMatchingPA` (2 exported); `matchingWitnessLit` (1 private) | L80, L264, L284 | Exported and private `Classical`-filtered unique-neighbor boundary sets and matching-induced partial assignments. |
| `PNP/BSGExpanderClauseSpaceLB.lean` | `ctPrefixTree` (1 private) | L492 | Private classical prefix-tree refutation witness for `ctCNF n`. |
| `PNP/BSGRandomKCNFSpaceAndWPHP.lean` | `bsgGoodParamKCNFs`, `bsgGoodLinearKCNFs`, `wphpMatchingPA`, `fwphpMatchingAdversary` (4 exported); `bsgBadSliceKCNFs` (1 private) | L360–L1371 | Exported and private classical `Finset.filter` random-CNF events and arbitrary-`m` `WPHP^m_n` matching adversaries. |

All remaining `19,170 / 19,279` declarations (`99.43%`)—including `100.0%` across Stack 2 (`3,061/3,061`), Stack 5 (`1,138/1,138`), Stack 6 (`679/679`), Stack 8 (`1,081/1,081`), Stack 10 (`1,141/1,141`), Stack 11 (`481/481`), Stack 14 (`839/839`), Stack 16 (`228/228`), `BonacinaGalesiMatchingFamiliesCore` (`393/393`), `NordstromHastadOR2SpaceProjection` (`119/119`), `NordstromHastadNearOptimalSpaceSeparation` (`127/127`), and all sixteen grand atlases—are computable.

## 3. Paper-to-Lean 4 Theorem and Definition Map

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
| Sec. 11 / Def. 11.1–Thm. 11.2 | `ABSRWResProof`, `resConfig_to_absrwRes`, `PCSpaceProof`, `pcSpace_sound`, `pcSpace_to_pcrSpace_of_clean`, `absrw_unified_blackboard_pillar` | `ABSRWUnifiedProofSpaceCore.lean:233,1268,2321,2359,3196`, `UnifiedPropositionalSpaceABSRWAtlas.lean:112` | `CL` |
| Sec. 11 / Thm. 11.3 | `ctCNF`, `absrw_php_clauseSpace_lb`, `absrw_ctCNF_exact_clauseSpace`, `absrw_explicit_expander_graphPHP_clauseSpace_lb`, `absrw_explicit_expander_tseitin_clauseSpace_lb`, `absrw_resolution_clause_space_lb_pillar` | `ABSRWResolutionClauseSpaceLowerBounds.lean:1144,618,1387,1572,1599`, `UnifiedPropositionalSpaceABSRWAtlas.lean:144` | `CL` |
| Sec. 11 / Thm. 11.4 | `pc_vs_pcr_ctCNF_exp_separation`, `pc_vs_pcr_phpCNF_separation`, `PCPolySpaceProof`, `pc_poly_php_monomial_space_lb`, `frege_vs_res_and_pc_pcr_php_separation`, `unified_propositional_space_absrw_atlas` | `ABSRWPCMonomialSpaceAndFregeSpace.lean:222,308,377,560,1436`, `UnifiedPropositionalSpaceABSRWAtlas.lean:315` | `CL` |
| Sec. 12 / Thm. 12.1–12.2 | `BlackPebReachDAG`, `pyrPebDAG_blackPeb_lb`, `pebORCNF`, `lineXorCNF`, `treeRes_pebORCNF_to_blackPeb`, `pebORCNF_pyr_treeRes_space_and_size_lb`, `treeRes_vs_dagRes_clauseSpace_separation`, `treeRes_space_size_universal` | `BenSassonTreeVsDAGSpaceCore.lean:237,522,835,984`, `BenSassonTreeSpaceLowerBounds.lean:698,1233,2138,2175` | `CL` |
| Sec. 12 / Thm. 12.3 | `iterSpineDAG`, `iterSpine_linear_length_ub`, `iterSpine_small_space_ub`, `iterSpine_xor_exp_length_lb`, `ben_sasson_dagRes_exponential_size_space_tradeoff`, `ben_sasson_size_space_tradeoffs_grand_atlas` | `BenSassonDAGSizeSpaceTradeoffs.lean:204,306,1037,1478,1809`, `ResolutionSizeSpaceTradeoffsBenSassonAtlas.lean:248` | `CL` |
| Sec. 13 / Thm. 13.1–13.3 | `pebOR2CNF`, `SubcfgDeriv`, `subcfgDeriv_to_bwPebTrace`, `HornSupportRefutation`, `pebXorCNF_clauseSpace_to_bwPebble`, `OR2SupportWitness`, `pebOR2CNF_clauseSpace_to_bwPebble_of_support`, `pyrPot`, `bwPeb_pyramid_lower_bound`, `pebXorCNF_pyramid_space_vs_width_and_length`, `atserias_dalmau_not_reversible`, `pebCNF_const_clauseSpace`, `narrow_vs_spacious_resolution_grand_atlas` | `NarrowSpaciousPebblingCore.lean:127,953,2317`, `NordstromClauseSpaceProjectionEngine.lean:949,1470,1602,1629`, `NordstromSpaceVsWidthSeparation.lean:693,1281,1314,1387,1546`, `NarrowVsSpaciousResolutionAtlas.lean:168` | `CL` |
| Sec. 14 / Thm. 14.1–14.3 | `GTPebbleGame`, `GTDelayerStrategy`, `gt_pebble_game_determinacy`, `gt_pebble_game_iff_narrow_res`, `gtSolvePebbleGame`, `gtSolvePebbleGame_size_bound`, `gtSolvePebbleGameSteps_bound`, `extLopCNF`, `extLop_width4_dagRes_refutation`, `gtCNF_dagRes_poly_refutation` (`CF`), `pebCNF_two_pebble_and_linear_dagRes`, `GTExtensionFamily`, `gt_delayer_width_lb`, `gtExtensionFamily_of_sheraliAdams`, `gtCNF_gt_delayer_lb`, `mgt_gt_delayer_lb`, `gt_six_way_pebble_width_and_solver_equiv`, `resolution_pebble_game_equiv_grand_atlas` | `GalesiThapenPebbleGameCore.lean:186,200,850,876`, `GalesiThapenGameUpperBoundsAndSearch.lean:1009,1088,1167,1583,2122,2192,2327`, `GalesiThapenDelayerLowerBounds.lean:98,176,260,489,521`, `ResolutionPebbleGameEquivAtlas.lean:92,201` | `CF`/`CL` |
| Sec. 15 / Thm. 15.1–15.2 | `valiant_depth_reduction_fanin2`, `HardBlackPebblingFamily`, `hardFamily_price_sandwich`, `dagRes_to_treeRes_cut`, `bsiw_dagRes_to_treeRes_valiant`, `bsiw_dagRes_to_treeRes_real_bound`, `HardVertexGameFamily`, `bsiw_conditional_separation`, `binary_tree_vertex_game`, `binary_tree_treeRes_lower_bound`, `tree_vs_dag_near_optimal_resolution_grand_atlas` | `BSIWGraphPebblingHardDAGCore.lean:307,453,470`, `BSIWNearOptimalDAGToTreeSim.lean:737,762,815`, `BSIWExpTreeVsLinearDAGSeparation.lean:454,470,803,816`, `TreeVsDAGNearOptimalResolutionAtlas.lean:148` | `CL` |
| Sec. 16 / Thm. 16.1–16.3 | `BipConcentrator`, `exists_bipConcentrator`, `valiantSC`, `valiantSC_size_le`, `valiantSC_isSuperconcentrator`, `superconcentrator_pebbling_bottleneck`, `ptcGraph`, `ptcGraph_size_le`, `ptc_interval_lemma`, `ptcPebDAG`, `ptc_black_pebbling_omega_n_over_log_n`, `ptcHardBlackPebblingFamily`, `pebDAG_valiant_black_pebbling_ub`, `ptcPebDAG_theta_n_over_log_n`, `blackPebblable_of_not_surv`, `ptcHardVertexGameFamily`, `bsiw_ptc_near_optimal_separation`, `superconcentrator_pebbling_grand_atlas` | `SuperconcentratorGraphCore.lean:304,359,1690,1700,1718,2017`, `PTCPebblingExpansionSubgraphCore.lean:650,661,1305`, `PTCOmegaNOverLogNPebblingLB.lean:123,163,187,503,1065,1183,1221,1234`, `SuperconcentratorPebblingAtlas.lean:168` | `CL` |
| Sec. 17 / Thm. 17.1–17.3 | `LPebble`, `LConfigDeriv`, `BlobPebble`, `BlobDeriv`, `blobDeriv_to_lConfigDeriv`, `lConfigDeriv_to_bwPebTrace`, `lConfig_cost_ge_bwPeb`, `blobDeriv_cost_ge_bwPeb`, `ImplBlob`, `resConfig_pebOR2_blob_step_sound`, `or2_hall_white_locality`, `or2_black_hitting_set_bound`, `or2_disjoint_subgraph_blob_capacity`, `pebXorCNF_resConfig_to_lConfigDeriv`, `pebOR2CNF_to_lConfigDeriv_of_support`, `unconditional_pyramid_space_vs_length_via_lConfig`, `HardBWPebFamily`, `near_optimal_space_vs_length_separation_of_hardBWPebFamily`, `optimal_resolution_space_separation_grand_atlas` | `NordstromHastadLConfigPebblingCore.lean:62,229,459,548,833,1633,2556,2564`, `NordstromHastadOR2SpaceProjection.lean:93,172,356,575,623,1125,1149`, `NordstromHastadNearOptimalSpaceSeparation.lean:107,484,532`, `OptimalResolutionSpaceSeparationAtlas.lean:229` | `CL` |
| Sec. 18 / Thm. 18.1–18.3 | `IsNonForcing`, `IsNonAuthoritarian`, `pebSubstCNF`, `cnfWidth_pebSubstCNF_le` (`CF`), `pebSubstCNF_unsat`, `pebSubstCNF_linear_length_const_width`, `satSubst_hall_local`, `bsn_nonAuth_clauseSpace_ge_bwPeb`, `authoritarian_collapses_space`, `superconcentrator_bw_pebbling_bottleneck`, `ptc_bw_interval_lemma`, `ptc_bw_pebbling_omega_n_over_log_n`, `ptcPebDAG_bw_pebbling_tight`, `bsn_optimal_space_vs_length_width_separation`, `bsn_nonAuth_iterSpine_exp_tradeoff`, `bsn_nonAuth_csTradeoff_time_space`, `pyramid_vs_superconcentrator_separation_contrast`, `optimal_space_length_bsn08_grand_atlas` | `BSNSubstitutionPebblingCore.lean:227,233,655,697,857,1954`, `BSNUniversalSpaceProjectionCore.lean:105,541,1781`, `BSNOptimalNOverLogNSeparation.lean:449,893,1358,1395,1418,1652,1697`, `OptimalSpaceLengthBSNAtlas.lean:162,248` | `CF`/`CL` |
| Sec. 19 / Thm. 19.1–19.3 | `IsBSGExpander`, `ClauseVarKMatching`, `bsg_hall_k_matching_of_hall`, `bsg_rational_expander_has_online_matching`, `bsg_matching_game_trace_invariant`, `bsg_expander_clause_space_lb`, `bsg_boundary_expander_clause_space_lb`, `bsg_vs_atserias_dalmau_wide_clause_contrast`, `random_kcnf_sat_first_moment_lt_quarter`, `bsg_random_kcnf_parametric_clause_space_lb`, `bsg_random_kcnf_superlinear_density_lb`, `bsg_random_kcnf_ge4_linear_space_lb`, `bsg_random_3cnf_linear_space_lb`, `bsg_wphp_arbitrary_m_clause_space_lb`, `bsg_wphp_arbitrary_m_clause_space_ub`, `bsg_wphp_space_vs_buss_pitassi_size_contrast`, `random_formula_space_bsg_grand_atlas` | `BSGMatchingGameSpaceCore.lean:104,180,188,363,412`, `BSGExpanderClauseSpaceLB.lean:101,442,618`, `BSGRandomKCNFSpaceAndWPHP.lean:201,707,808,1158,1220,1618,1893,1919`, `RandomFormulaSpaceBSGAtlas.lean:214` | `CL` |
| Sec. 20 / Thm. 20.1–20.3 | `bbi_slice_decomp`, `bbi_restriction_kills_wide_clauses`, `NarrowSliceChain`, `bbi_narrow_slice_chain`, `bbi_length_lb_of_no_chain`, `bbiFormula`, `bbi_res_length_space_tradeoff`, `bbi_res_length_totalSpace_tradeoff`, `bbi_tradeoff_in_numVars`, `bbi_slice_progress_ub`, `expander_exp_length_at_every_space`, `sublinear_space_superlinear_length_tradeoff`, `bbi_superlinear_total_space_narrow_chain`, `bbi_superlinear_total_space_length_lb_of_no_narrow_chain`, `res_time_space_regime_map`, `resolution_time_space_tradeoff_grand_atlas` | `BBIKWaySubspaceAndTotalSpaceCore.lean:293,582,636,669,688`, `BBISuperlinearSpaceLowerBound.lean:69,153,174,214,244`, `BBIClauseVsTotalSpaceHierarchy.lean:89,110,147,173,208`, `ResolutionTimeSpaceTradeoffAtlas.lean:110` | `CL` |
