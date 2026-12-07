# Artifact Map for `optimization-online-and-learning-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

This document maps every technical result, theorem, definition, sharp counterexample, `WantedExt` discharge, and cross-module bridge in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (pinned public mirror commit `07d7b3258eebc9fb5b30b347c6f77aa999670843`; all 64 source files verified with zero source drift against `c04f11f5` and `d465b37` and zero `.olean` byte-size drift against the live compiled workspace).

All 64 modules (16 four-module clusters across 4 thematic tracks) were kernel-audited in Lean 4.34.0 `CoreM` via native `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` artifacts (`303,162,312` bytes / `289.12` MiB), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), **zero `native_decide` calls**, and **zero `maxHeartbeats` overrides**. Totals count `14,356` owned declarations deduplicated by `env.getModuleIdxFor?` (`14,360` raw `moduleData.constNames`, deduplicating four shared equation/simp lemmas in `AssadiRoundEliminationAndBMWSIMCore` owned by `DughmiVondrakSubmodularTruthfulLB`: `socialWelfare.eq_1`, `Alloc.mk.congr_simp`, `twoBidderAlloc.eq_1`, and `disjFn.eq_1`).

---

## 1. Cluster and Track Summary (Native `CoreM` Metrics)

| Track / Cluster (`PNP/`) | Primary Literature Coverage | Files | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `SteinerForest` | AKR '95 / GW '95 / PVD '01 / CDV '11 / GORZ '12 / BGRS '13 / CC '08 / GJ '77 | 4 | 6,950 | 5,691 | 1,335 | 1,060 | 232 | 638 | 697 | 1,335 | 0 | 3/4 | 18.01 |
| `MetricUFL` | STA '97 / GK '99 / JV '01 / Sviridenko '02 / JMMSV '03 / CS '03 / MYZ '06 / BA '10 / Li '13 | 4 | 4,090 | 2,989 | 432 | 419 | 25 | 137 | 295 | 419 | 13 (`13/0`) | 3/4 | 10.95 |
| `Multicut` | DJPSY '94 / GVY '96 & '97 / CKR '00 / KKSTY '04 / MNRS '08 / SV '14 / BNS '18 / BCKM '20 | 4 | 5,757 | 4,411 | 953 | 909 | 267 | 627 | 326 | 952 | 1 (`1/0`) | 3/4 | 19.44 |
| `ATSP` | EJ '73 / Wolsey '80 / SW '90 / CGK '06 / KLS '15 / AGMOS '17 / STV '20 / TV '22 / KKOG '24 | 4 | 9,076 | 7,674 | 1,522 | 1,099 | 139 | 734 | 788 | 1,520 | 2 (`2/0`) | 3/4 | 32.35 |
| `Submodular` | Feige '98 / Vondrak '08 / CVZ '10 & '14 / LSV '10 / FNS '11 / BFNS '14 | 4 | 8,330 | 7,169 | 937 | 661 | 11 | 132 | 805 | 928 | 9 (`5/4`) | 3/4 | 21.03 |
| *Track 1 Subtotal* | *5 clusters* | *20* | *34,203* | *27,934* | *5,179* | *4,148* | *674* | *2,268* | *2,911* | *5,154* | *25 (`21/4`)* | *15/20* | *101.77* |
| `DynMatching` | YG '80 / OR '10 / BGS '15 / BS '15 & '16 / Solomon '16 / BHN '16 & '17 / Wajc '20 / BKSW '23 | 4 | 6,206 | 5,115 | 842 | 693 | 77 | 210 | 632 | 834 | 8 (`6/2`) | 2/4 | 18.76 |
| `PaletteColor` | BHT '92 / KT '94 / BCHN '18 / AA '20 / CLP '20 / ACS '22 / BGKLS '22 / HKNT '22 / HP '22 / AY '26 | 4 | 4,072 | 3,042 | 884 | 848 | 230 | 549 | 335 | 884 | 0 | 1/4 | 12.33 |
| `SublinearMST` | CRT '05 / CEF '05 / CS '09 / BKM '14 | 4 | 4,011 | 2,977 | 679 | 667 | 165 | 288 | 391 | 679 | 0 | 3/4 | 8.38 |
| `DynExpanderMSF` | KRV '09 / WN '17 / NS '17 / NSW '17 / SW '19 / CGLNPS '20 | 4 | 6,793 | 5,488 | 779 | 696 | 55 | 150 | 629 | 759 | 20 (`18/2`) | 3/4 | 13.33 |
| *Track 2 Subtotal* | *4 clusters* | *16* | *21,082* | *16,622* | *3,184* | *2,904* | *527* | *1,197* | *1,987* | *3,156* | *28 (`24/4`)* | *9/16* | *52.80* |
| `CakeCutting` | EP '84 / BT '95 / RW '98 / EP '06/'11 / Stromquist '08 / DQS '12 / Procaccia '13/'16 / AM '16 / BN '19/'22 / GHS '20 / HR '23/'25 | 4 | 11,106 | 9,825 | 2,384 | 1,632 | 258 | 948 | 1,436 | 2,384 | 0 | 1/4 | 54.62 |
| `CombAuctions` | MNSW '98 / DNS '10 / Dobzinski '11/'16/'19 / DV '12/'13/'15 / Roughgarden '14 / GLMWZ '16 / Assadi '17/'20 / BMW '18 | 4 | 3,297 | 2,526 | 626 | 543 | 119 | 391 | 235 | 614 | 12 (`12/0`) | 3/4 | 6.05 |
| `DiscreteConvex` | KC '82 / DW '92 / Murota '96/'98/'03 / MS '99 / FM '00 / FY '03 / SS '04 / JK '10 | 4 | 7,876 | 6,846 | 967 | 517 | 82 | 283 | 684 | 962 | 5 (`4/1`) | 3/4 | 21.93 |
| *Track 3 Subtotal* | *3 clusters* | *12* | *22,279* | *19,197* | *3,977* | *2,692* | *459* | *1,622* | *2,355* | *3,960* | *17 (`16/1`)* | *7/12* | *82.60* |
| `TabularRL` | KS '02 / JOA '10 / AOM '17 / JAZBJ '18 / ZZJ '20 / MDSV '21 / DMKV '21 | 4 | 4,726 | 3,353 | 534 | 491 | 38 | 125 | 409 | 534 | 0 | 3/4 | 12.04 |
| `ContextBandits` | LZ '07 / BLLRS '11 / DELL '14 / AHKLLS '14 / FR '20 / FGMZ '20 / FK '21 / KHA '21 / SLX '22 / FGH '23 | 4 | 4,427 | 3,378 | 271 | 271 | 3 | 92 | 179 | 233 | 38 (`38/0`) | 3/4 | 12.51 |
| `SeqBanditsPM` | MT '04 / CBLS '06 / RT '10 / ABPS '13 / ABL '14 / BFPRS '14 / KCG '16 / GK '16 / CL '16 / CHK '17 / Russo '20 | 4 | 6,409 | 5,039 | 707 | 680 | 185 | 382 | 325 | 666 | 41 (`41/0`) | 3/4 | 18.09 |
| `CompositeEProc` | VW '21 / RRLK '22 / RLKR '23 / RGVS '23 / GdHK '24 / LGH '24 / LRR '25 | 4 | 5,600 | 4,528 | 504 | 468 | 43 | 164 | 340 | 476 | 28 (`28/0`) | 3/4 | 9.30 |
| *Track 4 Subtotal* | *4 clusters* | *16* | *21,162* | *16,298* | *2,016* | *1,910* | *269* | *763* | *1,253* | *1,909* | *107 (`107/0`)* | *12/16* | *51.94* |
| **Grand Total** | **16 clusters (4 tracks)** | **64** | **98,726** | **80,051** | **14,356** | **11,654** | **1,929** | **5,850** | **8,506** | **14,179** | **177 (`168/9`)** | **43/64** | **289.12** |

POSIX `wc -l` total is `98,726` (`98,727` physical lines because `AssadiRoundEliminationAndBMWSIMCore.lean` lacks a trailing newline: `1,049` `wc -l` / `1,050` physical lines). Choice-free fraction: `5,850 / 14,356 = 40.75%`. Zero-axiom `#[]` fraction: `1,929 / 14,356 = 13.44%`. Uses-choice fraction: `8,506 / 14,356 = 59.25%`. Computable fraction: `14,179 / 14,356 = 98.77%`. Zero-Mathlib modules: `21 / 64 = 32.81%`.

---

## 2. Per-Module Native `CoreM` Audit Table (All 64 Modules)

| Module (`PNP/<Module>.lean`) | Cluster | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `GoemansWilliamsonConstrainedForestCore` | `SteinerForest` | 1,382 | 1,071 | 312 | 306 | 47 | 118 | 194 | 312 | 0 | yes (13) | 3,153,232 |
| `HypergraphicSteinerLPRelaxationCore` | `SteinerForest` | 1,799 | 1,440 | 353 | 309 | 23 | 31 | 322 | 353 | 0 | yes (14) | 4,678,176 |
| `ByrkaIterativeSteinerRoundingCore` | `SteinerForest` | 3,252 | 2,883 | 654 | 429 | 162 | 487 | 167 | 654 | 0 | yes (2) | 10,573,656 |
| `SteinerForestAndHypergraphicLPAtlas` | `SteinerForest` | 517 | 297 | 16 | 16 | 0 | 2 | 14 | 16 | 0 | no (0) | 481,768 |
| `JainVazirani01UFLPrimalDualLMPCore` | `MetricUFL` | 1,041 | 712 | 183 | 180 | 6 | 30 | 153 | 183 | 0 | yes (13) | 2,172,296 |
| `JMMSV03Byrka10UFLBifactorDualFitCore` | `MetricUFL` | 1,019 | 739 | 70 | 70 | 0 | 19 | 51 | 62 | 8 / 0 | yes (16) | 3,286,976 |
| `Li13GuhaKhuller99UFLThresholdCore` | `MetricUFL` | 1,613 | 1,324 | 157 | 147 | 19 | 88 | 69 | 152 | 5 / 0 | yes (16) | 5,645,056 |
| `MetricUFLBifactorAndThresholdTheorem` | `MetricUFL` | 417 | 214 | 22 | 22 | 0 | 0 | 22 | 22 | 0 | no (0) | 376,744 |
| `GargVaziraniYannakakisMulticutCore` | `Multicut` | 1,497 | 1,088 | 361 | 354 | 118 | 232 | 129 | 361 | 0 | yes (11) | 3,470,856 |
| `MultiwayCutSimplexPartitionCore` | `Multicut` | 2,624 | 2,134 | 494 | 457 | 149 | 357 | 137 | 494 | 0 | yes (15) | 9,951,112 |
| `ExponentialClockMultiwayCutCore` | `Multicut` | 1,153 | 894 | 82 | 82 | 0 | 37 | 45 | 81 | 1 / 0 | yes (12) | 6,521,824 |
| `MulticutExpanderGapAndDichotomyAtlas` | `Multicut` | 483 | 295 | 16 | 16 | 0 | 1 | 15 | 16 | 0 | no (0) | 439,824 |
| `HeldKarpSubtourGapAndTJoinCore` | `ATSP` | 3,300 | 2,871 | 600 | 437 | 52 | 302 | 298 | 600 | 0 | yes (18) | 14,187,656 |
| `MaxEntropyThinTreeAtspCore` | `ATSP` | 1,663 | 1,326 | 291 | 238 | 58 | 193 | 98 | 289 | 2 / 0 | yes (20) | 6,701,504 |
| `LaminarWitnessConstantAtspCore` | `ATSP` | 1,158 | 882 | 82 | 80 | 3 | 13 | 69 | 82 | 0 | yes (18) | 2,166,720 |
| `SubThreeHalvesAtspAndSubtourLPAtlas` | `ATSP` | 2,955 | 2,595 | 549 | 344 | 26 | 226 | 323 | 549 | 0 | no (0) | 10,860,392 |
| `MeasuredContinuousGreedyMatroidCore` | `Submodular` | 1,729 | 1,459 | 183 | 141 | 4 | 30 | 153 | 183 | 0 | yes (19) | 3,502,024 |
| `ContentionResolutionSubmodularCore` | `Submodular` | 3,491 | 3,098 | 409 | 327 | 5 | 58 | 351 | 408 | 1 / 0 | yes (25) | 7,020,216 |
| `RandomizedSwapRoundingChernoffCore` | `Submodular` | 1,938 | 1,681 | 239 | 97 | 1 | 36 | 203 | 234 | 1 / 4 | yes (20) | 8,988,320 |
| `FeigeMaxKCoverAndBarrierBridgeAtlas` | `Submodular` | 1,172 | 931 | 106 | 96 | 1 | 8 | 98 | 103 | 3 / 0 | no (0) | 2,539,912 |
| `Solomon16LevelHierarchyMaximalMatchingCore` | `DynMatching` | 715 | 463 | 150 | 150 | 35 | 50 | 100 | 150 | 0 | yes (6) | 5,058,216 |
| `BHN1617DetHierarchicalFractionalMatchingCore` | `DynMatching` | 944 | 722 | 122 | 103 | 17 | 40 | 82 | 118 | 4 / 0 | no (0) | 1,701,888 |
| `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `DynMatching` | 3,481 | 3,072 | 351 | 254 | 6 | 51 | 300 | 349 | 0 / 2 | yes (1) | 9,516,040 |
| `DynamicMatchingVertexCoverAndEDCSAtlas` | `DynMatching` | 1,066 | 858 | 219 | 186 | 19 | 69 | 150 | 217 | 2 / 0 | no (0) | 3,396,688 |
| `PaletteSparsificationConflictAndACDCore` | `PaletteColor` | 953 | 693 | 151 | 151 | 7 | 18 | 133 | 151 | 0 | yes (19) | 2,265,784 |
| `DynamicDeltaPlusOneColoringConstantCore` | `PaletteColor` | 582 | 372 | 179 | 175 | 118 | 133 | 46 | 179 | 0 | no (0) | 1,115,872 |
| `SublinearColoringDetVsRandSeparationCore` | `PaletteColor` | 927 | 719 | 142 | 142 | 13 | 65 | 77 | 142 | 0 | no (0) | 1,858,744 |
| `PaletteSparsificationDynamicColoringAtlas` | `PaletteColor` | 1,610 | 1,258 | 412 | 380 | 92 | 333 | 79 | 412 | 0 | no (0) | 7,689,632 |
| `CRT05SublinearMSTComponentCore` | `SublinearMST` | 1,641 | 1,257 | 274 | 268 | 66 | 101 | 173 | 274 | 0 | yes (13) | 2,412,856 |
| `CRT05SublinearMSTQueryLBCore` | `SublinearMST` | 1,016 | 798 | 192 | 192 | 33 | 100 | 92 | 192 | 0 | yes (14) | 3,451,576 |
| `CzumajSohlerMetricMSTRingCore` | `SublinearMST` | 1,024 | 767 | 204 | 198 | 66 | 87 | 117 | 204 | 0 | yes (12) | 2,545,728 |
| `SublinearMSTAndMetricEstimationTheorem` | `SublinearMST` | 330 | 155 | 9 | 9 | 0 | 0 | 9 | 9 | 0 | no (0) | 377,096 |
| `KRV09CutMatchingExpanderDecompCore` | `DynExpanderMSF` | 2,254 | 1,812 | 314 | 289 | 27 | 72 | 242 | 308 | 5 / 1 | yes (19) | 4,905,888 |
| `SW19ExpanderPruningUnitFlowCore` | `DynExpanderMSF` | 1,801 | 1,515 | 217 | 191 | 11 | 55 | 162 | 215 | 1 / 1 | yes (2) | 4,933,728 |
| `CGLNPS20DetExpanderDynamicMSFTheorem` | `DynExpanderMSF` | 1,804 | 1,426 | 213 | 188 | 16 | 21 | 192 | 202 | 11 / 0 | yes (1) | 2,752,592 |
| `DynamicExpanderPruningAndMSFAtlas` | `DynExpanderMSF` | 934 | 735 | 35 | 28 | 1 | 2 | 33 | 34 | 1 / 0 | no (0) | 1,384,416 |
| `CakeCuttingQueryLBsCore` | `CakeCutting` | 3,493 | 2,990 | 581 | 551 | 159 | 244 | 337 | 581 | 0 | yes (15) | 7,603,712 |
| `StromquistImpossibilityAndBoundedEF` | `CakeCutting` | 3,480 | 3,303 | 1,144 | 463 | 18 | 370 | 774 | 1,144 | 0 | no (0) | 36,718,600 |
| `CakeCuttingCommAndMonotonePPAD` | `CakeCutting` | 3,414 | 3,024 | 636 | 595 | 81 | 334 | 302 | 636 | 0 | no (0) | 12,699,992 |
| `CakeCuttingQueryComplexityAtlas` | `CakeCutting` | 719 | 508 | 23 | 23 | 0 | 0 | 23 | 23 | 0 | no (0) | 250,704 |
| `DobzinskiTaxationCommunicationEquivCore` | `CombAuctions` | 755 | 524 | 212 | 192 | 54 | 129 | 83 | 209 | 3 / 0 | yes (11) | 1,307,200 |
| `DughmiVondrakSubmodularTruthfulLB` | `CombAuctions` | 1,154 | 922 | 245 | 217 | 41 | 171 | 74 | 240 | 5 / 0 | yes (13) | 2,695,080 |
| `AssadiRoundEliminationAndBMWSIMCore` | `CombAuctions` | 1,049 | 877 | 162 | 127 | 24 | 91 | 71 | 158 | 4 / 0 | yes (14) | 2,153,648 |
| `CombinatorialAuctionBarriersAndPoAAtlas` | `CombAuctions` | 339 | 203 | 7 | 7 | 0 | 0 | 7 | 7 | 0 | no (0) | 187,592 |
| `DressWenzel92ValuatedMatroidCore` | `DiscreteConvex` | 1,825 | 1,522 | 202 | 164 | 6 | 28 | 174 | 198 | 4 / 0 | yes (16) | 5,352,728 |
| `FujishigeYangGrossSubstitutesCore` | `DiscreteConvex` | 2,232 | 2,005 | 221 | 128 | 6 | 54 | 167 | 220 | 0 / 1 | yes (10) | 6,604,104 |
| `Murota98DiscreteConvexFenchelCore` | `DiscreteConvex` | 3,491 | 3,137 | 538 | 219 | 70 | 200 | 338 | 538 | 0 | yes (13) | 10,818,168 |
| `DiscreteConvexityAndTropicalMatroidAtlas` | `DiscreteConvex` | 328 | 182 | 6 | 6 | 0 | 1 | 5 | 6 | 0 | no (0) | 224,528 |
| `OptimisticQLearningRegretRecursionCore` | `TabularRL` | 1,083 | 731 | 126 | 120 | 12 | 29 | 97 | 126 | 0 | yes (15) | 2,268,512 |
| `UCBVIBernsteinTotalVarianceCore` | `TabularRL` | 1,515 | 1,112 | 165 | 161 | 16 | 48 | 117 | 165 | 0 | yes (15) | 4,787,184 |
| `UCRL2CommunicatingDiameterRegretCore` | `TabularRL` | 1,418 | 1,088 | 203 | 170 | 10 | 25 | 178 | 203 | 0 | yes (15) | 3,888,488 |
| `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `TabularRL` | 710 | 422 | 40 | 40 | 0 | 23 | 17 | 40 | 0 | no (0) | 1,675,912 |
| `EpochGreedyAndMonsterOPCoordCore` | `ContextBandits` | 1,278 | 969 | 94 | 94 | 3 | 34 | 60 | 78 | 16 / 0 | yes (3) | 3,608,776 |
| `InverseGapWeightingSquareCBCore` | `ContextBandits` | 1,423 | 1,171 | 87 | 87 | 0 | 41 | 46 | 74 | 13 / 0 | yes (4) | 5,576,504 |
| `FalconOfflineRegressionEpochCore` | `ContextBandits` | 957 | 738 | 63 | 63 | 0 | 10 | 53 | 56 | 7 / 0 | yes (2) | 2,287,832 |
| `ContextualBanditDECAndMisspecAtlas` | `ContextBandits` | 769 | 500 | 27 | 27 | 0 | 7 | 20 | 25 | 2 / 0 | no (0) | 1,643,608 |
| `BestArmCharacteristicTimeOptCore` | `SeqBanditsPM` | 1,560 | 1,243 | 169 | 163 | 40 | 93 | 76 | 154 | 15 / 0 | yes (3) | 4,709,048 |
| `CombinatorialAndLinearBanditLowerCore` | `SeqBanditsPM` | 2,526 | 2,143 | 260 | 251 | 28 | 127 | 133 | 242 | 18 / 0 | yes (5) | 7,618,944 |
| `PartialMonitoringFourTierMinimaxCore` | `SeqBanditsPM` | 1,942 | 1,503 | 271 | 259 | 117 | 162 | 109 | 263 | 8 / 0 | yes (2) | 6,285,040 |
| `SequentialFeedbackInformationBarriersAtlas` | `SeqBanditsPM` | 381 | 150 | 7 | 7 | 0 | 0 | 7 | 7 | 0 | no (0) | 354,432 |
| `ForkConvexCompositeEProcessCore` | `CompositeEProc` | 2,047 | 1,677 | 306 | 279 | 38 | 111 | 195 | 290 | 16 / 0 | yes (16) | 3,090,488 |
| `NumeraireRIPrSubProbDualityCore` | `CompositeEProc` | 1,517 | 1,240 | 105 | 101 | 5 | 22 | 83 | 97 | 8 / 0 | yes (4) | 3,481,736 |
| `VovkWangEMergingAdmissibilityCore` | `CompositeEProc` | 1,374 | 1,159 | 73 | 70 | 0 | 30 | 43 | 69 | 4 / 0 | yes (10) | 2,308,680 |
| `CompositeEProcessDualityTheorem` | `CompositeEProc` | 662 | 452 | 20 | 18 | 0 | 1 | 19 | 20 | 0 | no (0) | 876,064 |

---

## 3. Complete Inventory of All 177 `noncomputable` Declarations (168 Exported, 9 Private)

Thirty-five of the 64 modules (including all 4 modules in each of `SteinerForest`, `PaletteColor`, `SublinearMST`, `CakeCutting`, and `TabularRL`) are `100%` computable. Across the remaining 29 modules, exactly `177` declarations (`168` exported, `9` private) are marked `noncomputable` by `Lean.isNoncomputable`, primarily due to real-valued (`ℝ`) analysis (`Real.exp`, `Real.log`, `Real.sqrt`, `sSup`) or classical choice/fintype extraction.

| # | Cluster | Module | Declaration | Visibility | Line |
|---:|---|---|---|---|---|
| 1 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `expTaylorSum` | exported | L113 |
| 2 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `expNegUpper` | exported | L129 |
| 3 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `expQuarterPolyLower` | exported | L143 |
| 4 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `expNegLower4` | exported | L156 |
| 5 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `byrkaAardalConnCurve` | exported | L642 |
| 6 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `lpTwoBucketAvg` | exported | L647 |
| 7 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `byrkaAardalTwoBucketBound` | exported | L653 |
| 8 | `MetricUFL` | `JMMSV03Byrka10UFLBifactorDualFitCore` | `baMarginFn` | exported | L659 |
| 9 | `MetricUFL` | `Li13GuhaKhuller99UFLThresholdCore` | `gkResidual` | exported | L101 |
| 10 | `MetricUFL` | `Li13GuhaKhuller99UFLThresholdCore` | `gammaGK` | exported | L168 |
| 11 | `MetricUFL` | `Li13GuhaKhuller99UFLThresholdCore` | `li13StepKernel` | exported | L530 |
| 12 | `MetricUFL` | `Li13GuhaKhuller99UFLThresholdCore` | `li13ConnFunctional` | exported | L538 |
| 13 | `MetricUFL` | `Li13GuhaKhuller99UFLThresholdCore` | `li13RealMix` | exported | L987 |
| 14 | `Multicut` | `ExponentialClockMultiwayCutCore` | `sv14Alg1Phi` | exported | L479 |
| 15 | `ATSP` | `MaxEntropyThinTreeAtspCore` | `shannonEnt` | exported | L963 |
| 16 | `ATSP` | `MaxEntropyThinTreeAtspCore` | `lambdaUniformDist` | exported | L979 |
| 17 | `Submodular` | `ContentionResolutionSubmodularCore` | `u13UniformCRS` | exported | L2245 |
| 18 | `Submodular` | `RandomizedSwapRoundingChernoffCore` | `symmExchangeWitness` | private | L549 |
| 19 | `Submodular` | `RandomizedSwapRoundingChernoffCore` | `mergeFirstTwo` | private | L662 |
| 20 | `Submodular` | `RandomizedSwapRoundingChernoffCore` | `swapRoundAux` | private | L1008 |
| 21 | `Submodular` | `RandomizedSwapRoundingChernoffCore` | `swapRoundBases` | exported | L1045 |
| 22 | `Submodular` | `RandomizedSwapRoundingChernoffCore` | `mergeFirstTwo._unary` | private | L662 (compiler `._unary` helper for `mergeFirstTwo`) |
| 23 | `Submodular` | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `covFrac` | exported | L128 |
| 24 | `Submodular` | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `feigeHypercubePartSystem` | exported | L155 |
| 25 | `Submodular` | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `feigeMaxKCover` | exported | L419 |
| 26 | `DynMatching` | `BHN1617DetHierarchicalFractionalMatchingCore` | `pickEndpoint` | exported | L377 |
| 27 | `DynMatching` | `BHN1617DetHierarchicalFractionalMatchingCore` | `bhnDualFitCover` | exported | L390 |
| 28 | `DynMatching` | `BHN1617DetHierarchicalFractionalMatchingCore` | `bhnFreezePhase` | exported | L627 |
| 29 | `DynMatching` | `BHN1617DetHierarchicalFractionalMatchingCore` | `bhnFreezeDown` | exported | L761 |
| 30 | `DynMatching` | `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `edcsRepairOnce` | private | L396 |
| 31 | `DynMatching` | `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `edcsBuildLoop` | private | L433 |
| 32 | `DynMatching` | `DynamicMatchingVertexCoverAndEDCSAtlas` | `minMaximalMatchingLang` | exported | L227 |
| 33 | `DynMatching` | `DynamicMatchingVertexCoverAndEDCSAtlas` | `yannakakis_gavril80_min_maximal_matching_np_complete` | exported | L904 |
| 34 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `matchingAvgStep` | exported | L877 |
| 35 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `runCutMatching` | exported | L901 |
| 36 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `krvPotential` | exported | L919 |
| 37 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `klTerm` | private | L996 |
| 38 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `krvEntropyPotential` | exported | L1129 |
| 39 | `DynExpanderMSF` | `KRV09CutMatchingExpanderDecompCore` | `interCut` | exported | L1843 |
| 40 | `DynExpanderMSF` | `SW19ExpanderPruningUnitFlowCore` | `routedValue` | exported | L101 |
| 41 | `DynExpanderMSF` | `SW19ExpanderPruningUnitFlowCore` | `pathAug` | private | L163 |
| 42 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `reachComp` | exported | L188 |
| 43 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `flowStepNbrs` | exported | L289 |
| 44 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `flowBall` | exported | L294 |
| 45 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `contractedGraph` | exported | L448 |
| 46 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `clusterOf` | exported | L529 |
| 47 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `cglnpsLevelFactor` | exported | L662 |
| 48 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `thresholdGraph` | exported | L1385 |
| 49 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `thresholdSubforest` | exported | L1408 |
| 50 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `step` | exported | L1624 |
| 51 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `stepWork` | exported | L1637 |
| 52 | `DynExpanderMSF` | `CGLNPS20DetExpanderDynamicMSFTheorem` | `run` | exported | L1642 |
| 53 | `DynExpanderMSF` | `DynamicExpanderPruningAndMSFAtlas` | `labelledToFlowGraph` | exported | L108 |
| 54 | `CombAuctions` | `DobzinskiTaxationCommunicationEquivCore` | `canonicalMenu` | exported | L220 |
| 55 | `CombAuctions` | `DobzinskiTaxationCommunicationEquivCore` | `eqVerifyPred` | exported | L660 |
| 56 | `CombAuctions` | `DobzinskiTaxationCommunicationEquivCore` | `welfareGapPromise` | exported | L667 |
| 57 | `CombAuctions` | `DughmiVondrakSubmodularTruthfulLB` | `depth` | exported | L622 |
| 58 | `CombAuctions` | `DughmiVondrakSubmodularTruthfulLB` | `kSubsetsList` | exported | L662 |
| 59 | `CombAuctions` | `DughmiVondrakSubmodularTruthfulLB` | `kSubsetAt` | exported | L884 |
| 60 | `CombAuctions` | `DughmiVondrakSubmodularTruthfulLB` | `disjSubmodValA` | exported | L908 |
| 61 | `CombAuctions` | `DughmiVondrakSubmodularTruthfulLB` | `disjSubmodValB` | exported | L915 |
| 62 | `CombAuctions` | `AssadiRoundEliminationAndBMWSIMCore` | `instFintypeIterX` | exported | L107 |
| 63 | `CombAuctions` | `AssadiRoundEliminationAndBMWSIMCore` | `instFintypeIterY` | exported | L118 |
| 64 | `CombAuctions` | `AssadiRoundEliminationAndBMWSIMCore` | `iterDistX` | exported | L136 |
| 65 | `CombAuctions` | `AssadiRoundEliminationAndBMWSIMCore` | `iterDistY` | exported | L143 |
| 66 | `DiscreteConvex` | `DressWenzel92ValuatedMatroidCore` | `support` | exported | L151 |
| 67 | `DiscreteConvex` | `DressWenzel92ValuatedMatroidCore` | `toFinMatroid` | exported | L168 |
| 68 | `DiscreteConvex` | `DressWenzel92ValuatedMatroidCore` | `argmaxBases` | exported | L636 |
| 69 | `DiscreteConvex` | `DressWenzel92ValuatedMatroidCore` | `argmaxBases_isFinMatroid` | exported | L645 |
| 70 | `DiscreteConvex` | `FujishigeYangGrossSubstitutesCore` | `valMatConj` | private | L1755 |
| 71 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `policyValue` | exported | L106 |
| 72 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `kernelValue` | exported | L111 |
| 73 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `policyRegret` | exported | L116 |
| 74 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `epochGreedyRegretBound` | exported | L166 |
| 75 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `ipsEst` | exported | L272 |
| 76 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `drEst` | exported | L278 |
| 77 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `expectedDREst` | exported | L283 |
| 78 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `expectedIPSEst` | exported | L288 |
| 79 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `ipsCondVariance` | exported | L335 |
| 80 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `drCondVariance` | exported | L343 |
| 81 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `policyMarginalMass` | exported | L417 |
| 82 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `monsterSmoothedMass` | exported | L432 |
| 83 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `monsterExpectedInvMass` | exported | L437 |
| 84 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `completeSubDist` | exported | L456 |
| 85 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `monsterPlayedDist` | exported | L461 |
| 86 | `ContextBandits` | `EpochGreedyAndMonsterOPCoordCore` | `monsterPotential` | exported | L622 |
| 87 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `igwObjective` | exported | L95 |
| 88 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `igwDualMaximizer` | exported | L102 |
| 89 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `squareCBWeight` | exported | L268 |
| 90 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `squareCBWeightSum` | exported | L273 |
| 91 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `squareCBDist` | exported | L350 |
| 92 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `fixedKIGWVal` | exported | L544 |
| 93 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `fixedKIGWDist` | exported | L553 |
| 94 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `witnessYHat10` | exported | L754 |
| 95 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `witnessFStar10` | exported | L758 |
| 96 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `triDisc` | exported | L863 |
| 97 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `bernKL` | exported | L867 |
| 98 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `fastCBVal` | exported | L954 |
| 99 | `ContextBandits` | `InverseGapWeightingSquareCBCore` | `fastCBDist` | exported | L966 |
| 100 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `detKernel` | exported | L97 |
| 101 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `uniformKernel` | exported | L104 |
| 102 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `falconKernel` | exported | L114 |
| 103 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `kernelMSE` | exported | L125 |
| 104 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `kernelAbsErr` | exported | L131 |
| 105 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `kernelRegret` | exported | L138 |
| 106 | `ContextBandits` | `FalconOfflineRegressionEpochCore` | `empiricalSqLoss` | exported | L174 |
| 107 | `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `misspecYHat2` | exported | L306 |
| 108 | `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `misspecFStar2` | exported | L311 |
| 109 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `stopExpectedPulls` | exported | L111 |
| 110 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `stopExpectedTime` | exported | L119 |
| 111 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `stopEventProb` | exported | L172 |
| 112 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `stopRecProb` | exported | L178 |
| 113 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `stopTreeKL` | exported | L247 |
| 114 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `gaussKL` | exported | L536 |
| 115 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `gaussPairRate` | exported | L541 |
| 116 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `invCharTimeAt` | exported | L591 |
| 117 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `charTimeAt` | exported | L598 |
| 118 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `invCharTime` | exported | L604 |
| 119 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `charTime` | exported | L609 |
| 120 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `bernArmDist` | exported | L971 |
| 121 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `witnessMu3` | exported | L1365 |
| 122 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `unifAlloc3` | exported | L1371 |
| 123 | `SeqBanditsPM` | `BestArmCharacteristicTimeOptCore` | `optRatAlloc3` | exported | L1378 |
| 124 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaLeafProb` | exported | L128 |
| 125 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaLeafDist` | exported | L182 |
| 126 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaExpectedScore` | exported | L193 |
| 127 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaExpectedHitCount` | exported | L297 |
| 128 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaTreeKL` | exported | L363 |
| 129 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `adaStepKLSum` | exported | L368 |
| 130 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `bernObsDist` | exported | L694 |
| 131 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `prodBernDist` | exported | L845 |
| 132 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `semiBlockKernel` | exported | L975 |
| 133 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `semiBlockRegret` | exported | L984 |
| 134 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `chkCommonModeInvCov` | exported | L1338 |
| 135 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `chkSemiSingleCoordKL` | exported | L1386 |
| 136 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `chkFullSingleCoordKL` | exported | L1393 |
| 137 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `fullBlockKernel` | exported | L1462 |
| 138 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `fullBlockRegret` | exported | L1481 |
| 139 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `hypercubeParam` | exported | L1943 |
| 140 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `linearBallKernel` | exported | L2167 |
| 141 | `SeqBanditsPM` | `CombinatorialAndLinearBanditLowerCore` | `linearBallRegret` | exported | L2177 |
| 142 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `expectedLoss` | exported | L93 |
| 143 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `mixProbDist` | exported | L111 |
| 144 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `bayesOptLoss` | exported | L165 |
| 145 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `instRegret` | exported | L173 |
| 146 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `signalDist` | exported | L445 |
| 147 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `pmExpectedPulls` | exported | L1033 |
| 148 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `pmExpectedRegret` | exported | L1074 |
| 149 | `SeqBanditsPM` | `PartialMonitoringFourTierMinimaxCore` | `pmTreeKL` | exported | L1087 |
| 150 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `fairCoinLaw` | exported | L281 |
| 151 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `forkSplice` | exported | L379 |
| 152 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `firstHitNat` | exported | L820 |
| 153 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `hittingStoppingTime` | exported | L834 |
| 154 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `condExp` | exported | L918 |
| 155 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `snellEnvAux` | exported | L936 |
| 156 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `snellEnv` | exported | L941 |
| 157 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `snellStopNat` | exported | L1015 |
| 158 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `snellStoppingTime` | exported | L1020 |
| 159 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `compSnellEnvAux` | exported | L1188 |
| 160 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `compSnellEnv` | exported | L1196 |
| 161 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `sepLaw1` | exported | L1653 |
| 162 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `sepLaw2` | exported | L1659 |
| 163 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `sepEProc` | exported | L1671 |
| 164 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `sepTSM` | exported | L1678 |
| 165 | `CompositeEProc` | `ForkConvexCompositeEProcessCore` | `sepForkedLaw` | exported | L1686 |
| 166 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `logGrowth` | exported | L185 |
| 167 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `riprMeasure` | exported | L621 |
| 168 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `subKL` | exported | L626 |
| 169 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `ripr3Null1` | exported | L927 |
| 170 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `ripr3Null2` | exported | L931 |
| 171 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `openAlt` | exported | L1008 |
| 172 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `regrowRegret` | exported | L1238 |
| 173 | `CompositeEProc` | `NumeraireRIPrSubProbDualityCore` | `haarAvg` | exported | L1387 |
| 174 | `CompositeEProc` | `VovkWangEMergingAdmissibilityCore` | `arithMean` | exported | L131 |
| 175 | `CompositeEProc` | `VovkWangEMergingAdmissibilityCore` | `geomMean` | exported | L780 |
| 176 | `CompositeEProc` | `VovkWangEMergingAdmissibilityCore` | `harmMean` | exported | L786 |
| 177 | `CompositeEProc` | `VovkWangEMergingAdmissibilityCore` | `uStat` | exported | L1011 |

---

## 4. Strictly Excluded Atlas & Bridge Wrappers (6 Declarations)

Our native `CoreM` dependency scan flagged exactly **6** exported declarations in the 64-module corpus that reference legacy unclocked `InPolySigma2` / `InPolyMA_Advice1` predicates or the terminal `AlgorithmicLowerBoundHypothesis` wrapper. **All 6 declarations are strictly excluded from every technical claim in `main.tex`** and replaced by their clean unconditional peer theorems:

| Cluster | Module | Excluded Declaration | Line | Flagged Dependency | Clean Replacement Entry Point(s) |
|---|---|---|---|---|---|
| `CakeCutting` | `CakeCuttingQueryComplexityAtlas` | `cake_cutting_tfnp_comm_grand_barrier_capstone` | L646 | `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `unconditional_cake_cutting_tfnp_comm_atlas` (L453), `cake_cutting_query_complexity_atlas_package` (L609) |
| `TabularRL` | `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `episodic_tabular_rl_grand_barrier_capstone` | L682 | `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `episodic_and_communicating_tabular_rl_minimax_atlas` (L616) |
| `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `bridge_fk09_circuit_learning_win_win` | L552 | `InPolySigma2`, `InPolyMA_Advice1` | `bridge_kl_pinsker_and_concentration` (L572), `bridge_complexity_barriers_fence` (L594) |
| `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `contextual_bandit_dec_and_misspec_atlas` | L666 | `InPolySigma2`, `InPolyMA_Advice1` (via `bridge_fk09_circuit_learning_win_win`) | Individual theorems L144, L169, L231, L324, L433, L486, L534, L572, L594, `witness_contextual_bandit_hierarchy_bundle` (L632) |
| `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `contextual_bandit_grand_barrier_capstone` | L743 | `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolyMA_Advice1` (also `[Entailment.Consistent Peano]`) | Individual clean theorems in M1–M3 and M4 (L144–L632 excluding L552) |
| `SeqBanditsPM` | `SequentialFeedbackInformationBarriersAtlas` | `sequential_feedback_grand_barrier_capstone` | L355 | `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `sequential_feedback_information_barriers_atlas` (L304) |

---

## 5. Complete `Peano` Hypothesis Ledger (17 Exported Atlas Theorems; 0 Core/Theorem Modules)

Across all 64 modules, `FFL.FirstOrder.Arithmetic.Peano` appears in **0** of the 48 core/theorem modules, **0** private lemmas, and **0** helper definitions—strictly confined to **17** exported theorems across the 16 synthesis/atlas modules:
- **Class A (1 theorem with internal `[Entailment.Consistent Peano] → ...` conjunct):** `EpisodicTabularRLMinimaxLowerBoundsAtlas.bridge_classical_barriers_and_relativization_fence` (L543) carries no top-level `[Entailment.Consistent Peano]` binder, but embeds `type_of% @PNP.OracleCounterexample.baselineSolverCode_decides_counterexample` whose inner type contains `[Entailment.Consistent Peano] → ...` (disclosed transparently despite its source docstring informally describing Section 5 as Peano-free).
- **Class B (16 terminal capstones carrying top-level `[Entailment.Consistent Peano]`, one per cluster):** Four of these (`CakeCutting` L646, `TabularRL` L682, `ContextBandits` L743, `SeqBanditsPM` L355) are also strictly excluded in Section 4 above; the remaining **12** are isolated strictly as optional consistency-conditional capstones, never required by any algorithmic or lower-bound theorem.

| # | Class | Cluster | Module | Theorem | Line | Status |
|---:|---|---|---|---|---|---|
| 1 | Class B (top-level hypothesis) | `SteinerForest` | `SteinerForestAndHypergraphicLPAtlas` | `steiner_forest_hypergraphic_lp_grand_barrier_peano_capstone` | L491 | Isolated optional capstone |
| 2 | Class B (top-level hypothesis) | `MetricUFL` | `MetricUFLBifactorAndThresholdTheorem` | `metric_ufl_grand_barrier_peano_capstone` | L394 | Isolated optional capstone |
| 3 | Class B (top-level hypothesis) | `Multicut` | `MulticutExpanderGapAndDichotomyAtlas` | `multicut_expander_gap_grand_barrier_peano_capstone` | L454 | Isolated optional capstone |
| 4 | Class B (top-level hypothesis) | `ATSP` | `SubThreeHalvesAtspAndSubtourLPAtlas` | `atsp_subtour_lp_grand_barrier_peano_capstone` | L2935 | Isolated optional capstone |
| 5 | Class B (top-level hypothesis) | `Submodular` | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `feige98_crs_grand_barrier_peano_capstone` | L1147 | Isolated optional capstone |
| 6 | Class B (top-level hypothesis) | `DynMatching` | `DynamicMatchingVertexCoverAndEDCSAtlas` | `dynamic_matching_atlas_peano_capstone` | L1049 | Isolated optional capstone |
| 7 | Class B (top-level hypothesis) | `PaletteColor` | `PaletteSparsificationDynamicColoringAtlas` | `palette_sparsification_dynamic_coloring_grand_barrier_peano_capstone` | L1584 | Isolated optional capstone |
| 8 | Class B (top-level hypothesis) | `SublinearMST` | `SublinearMSTAndMetricEstimationTheorem` | `sublinear_mst_grand_barrier_peano_capstone` | L306 | Isolated optional capstone |
| 9 | Class B (top-level hypothesis) | `DynExpanderMSF` | `DynamicExpanderPruningAndMSFAtlas` | `dynamic_expander_pruning_and_grand_barrier_capstone` | L896 | Isolated optional capstone |
| 10 | Class B (top-level hypothesis) | `CakeCutting` | `CakeCuttingQueryComplexityAtlas` | `cake_cutting_tfnp_comm_grand_barrier_capstone` | L646 | Strictly excluded (Section 4) |
| 11 | Class B (top-level hypothesis) | `CombAuctions` | `CombinatorialAuctionBarriersAndPoAAtlas` | `ca_barriers_poa_peano_grand_capstone` | L312 | Isolated optional capstone |
| 12 | Class B (top-level hypothesis) | `DiscreteConvex` | `DiscreteConvexityAndTropicalMatroidAtlas` | `grand_discrete_convexity_tropical_matroid_peano_synthesis` | L293 | Isolated optional capstone |
| 13 | Class A (internal conjunct) | `TabularRL` | `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `bridge_classical_barriers_and_relativization_fence` | L543 | Internal Peano implication (disclosed) |
| 14 | Class B (top-level hypothesis) | `TabularRL` | `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `episodic_tabular_rl_grand_barrier_capstone` | L682 | Strictly excluded (Section 4) |
| 15 | Class B (top-level hypothesis) | `ContextBandits` | `ContextualBanditDECAndMisspecAtlas` | `contextual_bandit_grand_barrier_capstone` | L743 | Strictly excluded (Section 4) |
| 16 | Class B (top-level hypothesis) | `SeqBanditsPM` | `SequentialFeedbackInformationBarriersAtlas` | `sequential_feedback_grand_barrier_capstone` | L355 | Strictly excluded (Section 4) |
| 17 | Class B (top-level hypothesis) | `CompositeEProc` | `CompositeEProcessDualityTheorem` | `composite_eprocess_grand_barrier_capstone` | L632 | Isolated optional capstone |

---

## 6. Discharged `facebookresearch/atlas-lean` `WantedExt` Specifications (9 Files, 17 Obligations)

Five clusters formally discharge **9** open `WantedExt/Complexity/NPComplete/*Wanted.lean` specification files (**17** open `theorem_wanted` NP-membership and NP-hardness obligations in `facebookresearch/atlas-lean@0be3f06b`). A tenth related specification, `WantedExt/Complexity/NPComplete/MaximumCoverageWanted.lean`, is explicitly documented as **not** discharged by `Submodular`.

| Cluster | External `atlas-lean` `WantedExt` File (`0be3f06b`) | Open Specs | Discharging Module & Declaration |
|---|---|---:|---|
| `SteinerForest` | `WantedExt/Complexity/NPComplete/SteinerTreeWanted.lean` (115 L) | 2 | `ByrkaIterativeSteinerRoundingCore.steinerTree_np_cert_iff` (L1323), `SteinerForestAndHypergraphicLPAtlas.wanted_ext_three_specs_complete_discharge` (L374) |
| `SteinerForest` | `WantedExt/Complexity/NPComplete/UnitSteinerTreeBoundedDegreeWanted.lean` (100 L) | 1 | `ByrkaIterativeSteinerRoundingCore.gj77_3sat_to_unit_steiner_bounded_degree_reduction` (L3159), `wanted_ext_three_specs_complete_discharge` (L374) |
| `Multicut` | `WantedExt/Complexity/NPComplete/MultiwayCutWanted.lean` (102 L) | 2 | `MultiwayCutSimplexPartitionCore.multiwayCut_np_cert_iff` (L883), `djpsy94_simpleMaxCut_to_multiwayCutWanted_iff` (L1248), `MulticutExpanderGapAndDichotomyAtlas.wanted_ext_multiway_and_multicut_complete_discharge` (L183) |
| `Multicut` | `WantedExt/Complexity/NPComplete/MultiCutWanted.lean` (109 L) | 2 | `MultiwayCutSimplexPartitionCore.multiCut_np_cert_iff` (L1564), `threewayCutWanted_iff_multiCutWanted` (L1595), `wanted_ext_multiway_and_multicut_complete_discharge` (L183) |
| `ATSP` | `WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean` (107 L) | 2 | `SubThreeHalvesAtspAndSubtourLPAtlas.sat3_reduces_to_atsp_and_sym_metric_tsp` (L2720) |
| `ATSP` | `WantedExt/Complexity/NPComplete/TspWanted.lean` (58 L) | 2 | `SubThreeHalvesAtspAndSubtourLPAtlas.sat3_reduces_to_atsp_and_sym_metric_tsp` (L2720) |
| `DynMatching` | `WantedExt/Complexity/NPComplete/MinimumMaximalMatchingWanted.lean` (65 L) | 2 | `DynamicMatchingVertexCoverAndEDCSAtlas.yannakakis_gavril80_min_maximal_matching_np_complete` (L904) |
| `PaletteColor` | `WantedExt/Complexity/NPComplete/ListColoringWanted.lean` (95 L) | 2 | `PaletteSparsificationDynamicColoringAtlas.listColoring_mem_NP_verifier` (L717), `col3_polyManyOneRed_listColoring` (L791), `satisfiable3SAT_iff_listColoring_and_precoloringExt` (L1439) |
| `PaletteColor` | `WantedExt/Complexity/NPComplete/PrecoloringExtensionWanted.lean` (103 L) | 2 | `PaletteSparsificationDynamicColoringAtlas.precoloringExtension_mem_NP_verifier` (L756), `col3_polyManyOneRed_precoloringExtension` (L823), `satisfiable3SAT_iff_listColoring_and_precoloringExt` (L1439) |

---

## 7. Live-Verified External Lean 4 Prior Art (25 Repositories, 229 Files) & Source-Header Credit Omissions

All **229** cited external Lean 4 files across **25** public repositories were live-verified via `raw.githubusercontent.com` (`229/229` HTTP 200 OK). Every one of the `219` non-`WantedExt` external proof files checked contains **0 `sorry`** and **0 custom `axiom`** declarations; the remaining `10` `atlas-lean` `WantedExt` files are open specification stubs (`theorem_wanted`). We make **zero precedence claims** on any overlapping theorem and transparently report source-header citation omissions across our 64 frozen modules below (`12` repositories omitted in `64/64` source headers).

| External Lean 4 Repository | Pinned Commit | Live-Verified Files | Cited in `PNP/` Headers | Omitted in `PNP/` Headers |
|---|---|---:|---:|---:|
| [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean) | `0be3f06b` | 68 | 41/64 | 23/64 |
| [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) | `d081ab71` | 51 | 32/64 | 32/64 |
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier) | `1bb10b79` | 47 | 32/64 | 32/64 |
| [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti) | `f98bd9c3` | 10 | 7/64 | 57/64 |
| [`nikhgarg/EconCSLib`](https://github.com/nikhgarg/EconCSLib) | `194edcc9` | 7 | 11/64 | 53/64 |
| [`mahdi-jfri/MetricTSPBelow3Over2`](https://github.com/mahdi-jfri/MetricTSPBelow3Over2) | `46e728bc` | 7 | 0/64 | 64/64 |
| [`mahdi-jfri/MinCostFlowAlmostLinear`](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear) | `f9954ce0` | 5 | 0/64 | 64/64 |
| [`YQL-Skorpion/cubic-EF-cake-cutting-slop`](https://github.com/YQL-Skorpion/cubic-EF-cake-cutting-slop) | `7e35f195` | 5 | 4/64 | 60/64 |
| [`gabrielhrs/markovgames`](https://github.com/gabrielhrs/markovgames) | `019ab5a7` | 4 | 4/64 | 60/64 |
| [`stegra05/TfnpLean`](https://github.com/stegra05/TfnpLean) | `225dd213` | 3 | 0/64 | 64/64 |
| [`Shilun-Allan-Li/tcslib`](https://github.com/Shilun-Allan-Li/tcslib) | `bd4707b5` | 2 | 0/64 | 64/64 |
| [`farhadi94/random-order-matching-ptas`](https://github.com/farhadi94/random-order-matching-ptas) | `31def6fe` | 2 | 0/64 | 64/64 |
| [`mahdi-jfri/VizingDeterministicAlmostLinear`](https://github.com/mahdi-jfri/VizingDeterministicAlmostLinear) | `77cac1b3` | 2 | 0/64 | 64/64 |
| [`mt0-svg/stochastic-bco`](https://github.com/mt0-svg/stochastic-bco) | `335d433e` | 2 | 0/64 | 64/64 |
| [`lividgreen/lean-classical-upstream`](https://github.com/lividgreen/lean-classical-upstream) | `ebd14da9` | 2 | 1/64 | 63/64 |
| [`PierreSenellart/descriptive-complexity`](https://github.com/PierreSenellart/descriptive-complexity) | `115a72f3` | 2 | 3/64 | 61/64 |
| [`zianyan233/epmms-fair-allocation`](https://github.com/zianyan233/epmms-fair-allocation) | `a4e1bcd8` | 2 | 0/64 | 64/64 |
| [`Shreyas4991/Algolean`](https://github.com/Shreyas4991/Algolean) | `f1aca31d` | 1 | 4/64 | 60/64 |
| [`zianyan233/circle-facility-location`](https://github.com/zianyan233/circle-facility-location) | `e12e1427` | 1 | 2/64 | 62/64 |
| [`zianyan233/euclidean-lp-facility-location`](https://github.com/zianyan233/euclidean-lp-facility-location) | `2e7a8feb` | 1 | 2/64 | 62/64 |
| [`zianyan233/truthful-mms-approximation`](https://github.com/zianyan233/truthful-mms-approximation) | `c4544391` | 1 | 0/64 | 64/64 |
| [`jtraverso/nash-williams-trees`](https://github.com/jtraverso/nash-williams-trees) | `101e4884` | 1 | 0/64 | 64/64 |
| [`mathdiscoveries/chow-robbins-coin-game`](https://github.com/mathdiscoveries/chow-robbins-coin-game) | `ac287f0e` | 1 | 0/64 | 64/64 |
| [`Yenalda/perfect-matching-one-bit`](https://github.com/Yenalda/perfect-matching-one-bit) | `10896364` | 1 | 0/64 | 64/64 |
| [`Cranjah/Casual-TSP-Iterations`](https://github.com/Cranjah/Casual-TSP-Iterations) | `cb7d9552` | 1 | 1/64 | 63/64 |

### Additional 42 Live-Verified `0`-`sorry` / `0`-`axiom` External Files Integrated in `v1-R1`

- **`mahdi-jfri/MinCostFlowAlmostLinear@f9954ce0` (5 files; `0/64` cited in `PNP/` headers):**
  - `DynExpanderMSF`: `MinCostFlow/Expander/Decompose.lean` (`1,091` L, subpolynomial expander decomposition), `MinCostFlow/Expander/ExpanderPruningStep.lean` (`621` L, online expander pruning potential), `MinCostFlow/Expander/FallbackPruning.lean` (`1,096` L), `MinCostFlow/ExpanderDecomp/MatchingPlayer.lean` (`191` L, cut-matching player routing).
  - `SublinearMST`: `MinCostFlow/LowStretch/ProgKruskal.lean` (`180` L).
- **`cslib-community/cslib-frontier@1bb10b79` (14 files):**
  - `CombAuctions`: `CslibFrontier/GameTheory/Mechanism/SmoothAuction.lean` (`1,006` L, Roughgarden smooth-auction PoA & CCE), `CslibFrontier/GameTheory/Mechanism/CombinatorialAuction/ItemPriceImpossibility.lean` (`455` L), `BundlePriceAuction.lean` (`1,226` L), `BiddingLanguage.lean` (`1,907` L), `CslibFrontier/GameTheory/Mechanism/VCGLimits.lean` (`557` L), `VickreyVCG.lean` (`367` L).
  - `Submodular`: `CslibFrontier/Algorithms/Lean/Submodular/MatroidGreedy.lean` (`621` L), `ApproxMatroidGreedy.lean` (`978` L), `CslibFrontier/Algorithms/Lean/Query/Submodular/ValueQuery.lean` (`139` L).
  - `SublinearMST`: `CslibFrontier/Algorithms/Lean/Kruskal/SimpleGraph.lean` (`539` L).
  - `ATSP`: `CslibFrontier/Algorithms/Lean/TSP/MSTTour.lean` (`410` L), `PerfectMatching.lean` (`233` L).
  - `MetricUFL`: `CslibFrontier/GameTheory/Cooperative/FacilityLocationLowerBound.lean` (`497` L).
  - `DynExpanderMSF`: `CslibFrontier/Foundations/Combinatorics/Expander/NeighborDeletion.lean` (`146` L).
- **`facebookresearch/atlas-lean@0be3f06b` (10 files):**
  - `CombAuctions`/`Submodular`: `CSLibExt/Algorithms/Lean/Greedy/CombinatorialAuctionSubmodularity.lean` (`38` L).
  - `DiscreteConvex`: `CSLibExt/Algorithms/Lean/Greedy/MatroidIntersection/Augmentation.lean` (`231` L).
  - `ATSP`: `CSLibExt/Algorithms/Lean/Approximation/MetricTSPMatching.lean` (`348` L), `MetricTSPPrim.lean` (`745` L).
  - `TabularRL`: `CSLibExt/Algorithms/Lean/MDP/AverageCost.lean` (`286` L), `FiniteHorizon.lean` (`145` L), `ValueIteration.lean` (`449` L), `PolicyIteration.lean` (`201` L), `QBellman.lean` (`424` L), `BellmanResidualBound.lean` (`115` L).
- **`google-deepmind/formal-papers@d081ab71` (7 files):**
  - `Submodular`: `PaperLib/Computability/Complexity/MaxKCover/NPCompleteness.lean` (`660` L).
  - `PaletteColor`: `PaperLib/Combinatorics/EdgeColoring/KernelListColoring.lean` (`1,273` L), `MultigraphPrecoloring.lean` (`778` L), `PaperLib/Computability/Complexity/TwoListColoring.lean` (`1,280` L).
  - `DiscreteConvex`: `PaperLib/Algebra/Tropical/GrassmannianTwo.lean` (`870` L), `MatroidBergman.lean` (`950` L).
  - `DynExpanderMSF`: `PaperLib/Combinatorics/ExpanderRouting/AllPairsRouting.lean` (`921` L).
- **`TauCetiProject/TauCeti@f98bd9c3` (6 files):**
  - `CompositeEProc`: `TauCeti/Probability/OptimalStopping/SnellEnvelope.lean` (`191` L, Snell envelope optimal stopping).
  - `Submodular`: `TauCeti/Combinatorics/Optimization/SubmodularGreedy.lean` (`161` L, `(1 - 1/e)` greedy).
  - `SeqBanditsPM`: `TauCeti/Probability/Bandit/HalvingSchedule.lean` (`314` L).
  - `TabularRL`: `TauCeti/Probability/MDP/FiniteHorizon.lean` (`275` L), `QFunction.lean` (`312` L), `ValueIteration.lean` (`190` L).

---

## 8. Section-by-Section Claim-to-Declaration Mapping (`main.tex` -> `PNP/*.lean`)


### §3.1 SteinerForest

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Proper cut-requirement families (Steiner Forest/Tree, T-Join, Point-to-Point) | `GoemansWilliamsonConstrainedForestCore` | `steinerForestReq_isProper` | L183 | `propext`, `Classical.choice`, `Quot.sound` |
| Primal-dual weak duality & reverse-delete minimality | `GoemansWilliamsonConstrainedForestCore` | `reverseDelete_isMinimalCutCover` | L610 | `propext`, `Classical.choice`, `Quot.sound` |
| GW Lemma 2.3 inactive degree-1 exclusion & Theorem 2.4 active degree bound | `GoemansWilliamsonConstrainedForestCore` | `gw_active_degree_sum_bound` | L785 | `propext`, `Classical.choice`, `Quot.sound` |
| GW '95 (2 - 2/k) primal-dual constrained forest theorem | `GoemansWilliamsonConstrainedForestCore` | `gw95_primal_dual_approximation_theorem` | L877 | `propext`, `Classical.choice`, `Quot.sound` |
| Reverse-delete necessity witness (raw 26 > 2*10 vs. pruned 10 = OPT) | `GoemansWilliamsonConstrainedForestCore` | `gw_reverse_delete_necessity_witness` | L990 | `propext`, `Classical.choice`, `Quot.sound` |
| Parametric C_k tight 2 - 2/k cut-LP integrality gap (k >= 3) | `GoemansWilliamsonConstrainedForestCore` | `cycle_integrality_gap_parametric` | L1312 | `propext`, `Classical.choice`, `Quot.sound` |
| Steiner LP hierarchy UCR <= BCR <= DCR = SHLP <= OPT | `HypergraphicSteinerLPRelaxationCore` | `steiner_lp_hierarchy_chain` | L713 | `propext`, `Classical.choice`, `Quot.sound` |
| Skutella-7 exact separation UCR=4 < BCR=DCR=SHLP=9/2 < OPT=5 | `HypergraphicSteinerLPRelaxationCore` | `skutella7_complete_hierarchy_separation` | L1614 | `propext`, `Classical.choice`, `Quot.sound` |
| GORZ '12 deterministic matroid rounding (< 1.39) | `HypergraphicSteinerLPRelaxationCore` | `gorz12_deterministic_matroid_rounding` | L1761 | `propext`, `Classical.choice`, `Quot.sound` |
| BGRS '13 (ln 4 + eps) iterative rounding & harmonic witness identity | `ByrkaIterativeSteinerRoundingCore` | `bgrs13_iterative_rounding_ln4_plus_eps` | L536 | `propext`, `Classical.choice`, `Quot.sound` |
| Chlebik-Chlebikova '08 96/95 APX-hardness L-reduction & sandwich | `ByrkaIterativeSteinerRoundingCore` | `steiner_approx_hardness_landscape_sandwich` | L1228 | `propext`, `Classical.choice`, `Quot.sound` |
| GJ '77 unit-weight bounded-degree (k >= 4) Steiner NP-completeness | `ByrkaIterativeSteinerRoundingCore` | `gj77_3sat_to_unit_steiner_bounded_degree_reduction` | L3159 | `propext`, `Classical.choice`, `Quot.sound` |
| Two-terminal (`card(T) = 2`) TU exact optimality vs. C_3 non-TU 4/3 gap & Skutella-7 CG cut | `SteinerForestAndHypergraphicLPAtlas` | `two_terminal_moat_run_exact_opt` | L118 | `propext`, `Classical.choice`, `Quot.sound` |
| Discharge of 3 atlas-lean SteinerTree WantedExt specs | `SteinerForestAndHypergraphicLPAtlas` | `wanted_ext_three_specs_complete_discharge` | L374 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional SteinerForest synthesis atlas | `SteinerForestAndHypergraphicLPAtlas` | `steiner_forest_and_hypergraphic_lp_atlas` | L438 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.2 MetricUFL

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Balinski UFL weak duality & Lagrangian k-median perturbation invariance | `JainVazirani01UFLPrimalDualLMPCore` | `jv_lmp_lagrangian_perturbation_invariance` | L373 | `propext`, `Classical.choice`, `Quot.sound` |
| Jain-Vazirani '01 (1, 3)-LMP primal-dual 3-approximation | `JainVazirani01UFLPrimalDualLMPCore` | `jain_vazirani_01_ufl_lmp_three_approx` | L774 | `propext`, `Classical.choice`, `Quot.sound` |
| Non-metric 3-hop violation counterexample (104 > 12) vs. metric witness | `JainVazirani01UFLPrimalDualLMPCore` | `jv01_metric_witness_vs_nonMetric_104_gt_12_counterexample` | L941 | `propext`, `Classical.choice`, `Quot.sound` |
| STA '97 filtering, Chudak-Shmoys (1 + 2/e), Sviridenko concave pipage | `JMMSV03Byrka10UFLBifactorDualFitCore` | `chudak_shmoys_03_one_add_two_inv_e_bound` | L340 | `propext`, `Classical.choice`, `Quot.sound` |
| JMMSV '03 arbitrary-k factor-revealing star bound & MYZ '06 1.52 scaling | `JMMSV03Byrka10UFLBifactorDualFitCore` | `myz06_cost_scaling_152_theorem` | L620 | `propext`, `Classical.choice`, `Quot.sound` |
| Byrka-Aardal '10 (gamma, 1 + 2 e^{-gamma}) validity (gamma >= 1.67736) vs. failure (<= 1.67735) | `JMMSV03Byrka10UFLBifactorDualFitCore` | `byrka_aardal_10_bifactor_ge_threshold` | L782 | `propext`, `Classical.choice`, `Quot.sound` |
| 1.50-barrier rounding-precision trap (1.7764 < 1.4998 vs. 1.78 > 1.5004) | `JMMSV03Byrka10UFLBifactorDualFitCore` | `byrka10_jms_sub_150_vs_rounded_178_trap` | L875 | `propext`, `Classical.choice`, `Quot.sound` |
| Guha-Khuller '99 unique fixed point gamma_GK in (1.463055513, 1.463055514) vs. 1 + 2/e | `Li13GuhaKhuller99UFLThresholdCore` | `gammaGK_ten_digit_enclosure` | L181 | `propext`, `Classical.choice`, `Quot.sound` |
| Guha-Khuller '99 bifactor curve & sub-gamma_GK peeling to sub-ln N Set Cover | `Li13GuhaKhuller99UFLThresholdCore` | `guha_khuller_99_peeling_telescopes_to_sub_ln_N` | L403 | `propext`, `Classical.choice`, `Quot.sound` |
| Shi Li '13 118-interval kernel-decided 1.488 LP rounding theorem | `Li13GuhaKhuller99UFLThresholdCore` | `li13_1488_approximation_theorem` | L1517 | `propext`, `Classical.choice`, `Quot.sound` |
| Conditional Set-Cover-to-UFL inapproximability & unconditional UFL atlas | `MetricUFLBifactorAndThresholdTheorem` | `metric_ufl_bifactor_and_threshold_unconditional_atlas` | L303 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.3 Multicut

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| GVY '96 pipe-volume region growing 4 ln(k+1) Multicut rounding | `GargVaziraniYannakakisMulticutCore` | `gvy96_iterative_region_growing_four_log_bound` | L428 | `propext`, `Classical.choice`, `Quot.sound` |
| High-girth expander Omega(log k) Multicut LP integrality gap | `GargVaziraniYannakakisMulticutCore` | `gvy96_expander_gap_omega_log_k` | L505 | `propext`, `Classical.choice`, `Quot.sound` |
| Certified Heawood graph exact LP = 7, OPT = 11 (gap 11/7) | `GargVaziraniYannakakisMulticutCore` | `heawood_integrality_gap_eleven_sevenths` | L1079 | `propext`, `Classical.choice`, `Quot.sound` |
| GVY '97 primal-dual 2-approx Tree Multicut & star VC 2 - 2/m gap | `GargVaziraniYannakakisMulticutCore` | `gvy97_two_approx_of_cert` | L1321 | `propext`, `Classical.choice`, `Quot.sound` |
| DJPSY '94 k=2 exact integrality & (2 - 2/k) isolating cut with tight witness | `MultiwayCutSimplexPartitionCore` | `djpsy94_isolating_cut_two_sub_two_div_k` | L239 | `propext`, `Classical.choice`, `Quot.sound` |
| DJPSY '94 8-vertex switch & k=3 Multiway Cut NP-/APX-hardness | `MultiwayCutSimplexPartitionCore` | `djpsy94_maxcut_iff_threeway_cut` | L486 | `propext`, `Classical.choice`, `Quot.sound` |
| CKR '00 (3/2 - 1/k) simplex rounding & exact 16/15 (k=3), 13/12 & 12/11 (k=4) gaps | `MultiwayCutSimplexPartitionCore` | `ckr00_k4_exact_gaps_13_12_and_12_11` | L2480 | `propext`, `Classical.choice`, `Quot.sound` |
| KKSTY '04 exact k=3 12/11 flat-cut dual & G_{3m} matching lower bound | `MultiwayCutSimplexPartitionCore` | `kksty04_k3_flat_cut_dual_twelve_elevenths` | L2550 | `propext`, `Classical.choice`, `Quot.sound` |
| BNS '18 unwarped exponential-clock failure (2 - 1/(k-1)) vs. 4/3 hybrid | `ExponentialClockMultiwayCutCore` | `bns18_pure_unwarped_exp_clock_concrete_failure` | L335 | `propext`, `Classical.choice`, `Quot.sound` |
| SV '14 (3 + sqrt 5)/4 (< 1.30902), (10 + 4 sqrt 3)/13 (< 1.30217), and 1.2965 | `ExponentialClockMultiwayCutCore` | `sv14_thm56_sharpest_upper_bound_1_2965` | L739 | `propext`, `Classical.choice`, `Quot.sound` |
| BCKM '20 1.20016 > 6/5 integrality-gap lower bound & 15-point strict chain | `ExponentialClockMultiwayCutCore` | `bckm20_integrality_gap_lower_bound_1_20016` | L1017 | `propext`, `Classical.choice`, `Quot.sound` |
| Discharge of 4 atlas-lean MultiwayCut/MultiCut WantedExt specs & unconditional atlas | `MulticutExpanderGapAndDichotomyAtlas` | `wanted_ext_multiway_and_multicut_complete_discharge` | L183 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.4 ATSP

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Wolsey '80 / Shmoys-Williamson '90 MST + T-join <= (3/2) Held-Karp LP | `HeldKarpSubtourGapAndTJoinCore` | `wolsey80_mst_plus_tjoin_le_three_halves_hk` | L1118 | `propext`, `Classical.choice`, `Quot.sound` |
| Parametric G_k exact 4/3 Held-Karp LP integrality gap & 510-cut G_2 witness | `HeldKarpSubtourGapAndTJoinCore` | `gk_heldKarp_gap_approaches_four_thirds` | L3105 | `propext`, `Classical.choice`, `Quot.sound` |
| Non-metric G_2 necessity counterexample (ratio 112 >> 3/2) | `HeldKarpSubtourGapAndTJoinCore` | `g2_nonMetric_necessity_counterexample` | L3213 | `propext`, `Classical.choice`, `Quot.sound` |
| Opposite-cycles 6/5 (6v/8v/10v decide) & CGK '06 recursive ATSP gap >= 2 | `MaxEntropyThinTreeAtspCore` | `cgk06_atsp_integrality_gap_ge_two` | L904 | `propext`, `Classical.choice`, `Quot.sound` |
| AGMOS '17 max-entropy lambda-uniform trees, K_4 real stability & neg. assoc. | `MaxEntropyThinTreeAtspCore` | `k4_bases_isRealStable` | L1105 | `propext`, `Classical.choice`, `Quot.sound` |
| Negative-association Chernoff tail & 2 + 2*alpha Hoffman rebalancing | `MaxEntropyThinTreeAtspCore` | `agmos17_two_plus_two_alpha_tour_bound` | L1631 | `propext`, `Classical.choice`, `Quot.sound` |
| Laminar 2n - 2 cardinality, quadratic uncrossing, & STV '20 dual uncrossing | `LaminarWitnessConstantAtspCore` | `properLaminar_card_le_two_mul_sub_two` | L318 | `propext`, `Classical.choice`, `Quot.sound` |
| STV '20 tight-arc laminar cost decomposition & subtour-cover gluing | `LaminarWitnessConstantAtspCore` | `stv20_circulation_cost_eq_laminar_load` | L813 | `propext`, `Classical.choice`, `Quot.sound` |
| STV '20 (506) & Traub-Vygen '22 (22 + eps) constant-factor ATSP hierarchy | `LaminarWitnessConstantAtspCore` | `tv22_twenty_two_plus_eps_atsp_bound` | L1106 | `propext`, `Classical.choice`, `Quot.sound` |
| KKOG '24 parity-slack O-join (3/2 - eps_0) & K_4 16-tree 17/16 witness | `SubThreeHalvesAtspAndSubtourLPAtlas` | `kkog24_k4_max_entropy_parity_slack_witness` | L318 | `propext`, `Classical.choice`, `Quot.sound` |
| Discharge of 4 atlas-lean AsymmetricTsp/Tsp WantedExt specs (3-SAT reduction) | `SubThreeHalvesAtspAndSubtourLPAtlas` | `sat3_reduces_to_atsp_and_sym_metric_tsp` | L2720 | `propext`, `Classical.choice`, `Quot.sound` |
| KLS '15 123/122 Metric TSP & 75/74 ATSP inapprox + unconditional atlas | `SubThreeHalvesAtspAndSubtourLPAtlas` | `sub_three_halves_atsp_and_subtour_lp_unconditional_atlas` | L2858 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.5 Submodular

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| FNS '11 Measured Continuous Greedy 1/e & BFNS '14 subsampling recurrence | `MeasuredContinuousGreedyMatroidCore` | `fns11_measured_greedy_one_div_exp` | L975 | `propext`, `Classical.choice`, `Quot.sound` |
| U_{2,2} base-polytope (OPT=0) & negative-f (-1 < 1/e) counterexamples | `MeasuredContinuousGreedyMatroidCore` | `neg_f_breaks_one_div_exp_witness` | L1310 | `propext`, `Classical.choice`, `Quot.sound` |
| LSV '10 k-matroid monotone 1/(k+eps) vs. non-monotone 1/(k+2+1/k+eps) | `MeasuredContinuousGreedyMatroidCore` | `lsv10_nonmonotone_k_matroid_approx` | L1620 | `propext`, `Classical.choice`, `Quot.sound` |
| Harris-FKG antitone inequality & CVZ '14 monotone (b, c)-CRS rounding | `ContentionResolutionSubmodularCore` | `cvz14_monotone_crs_submod_rounding` | L880 | `propext`, `Classical.choice`, `Quot.sound` |
| Hahn-Banach matroid (b, (1 - e^{-b})/b)-CRS existence & k-matroid composition | `ContentionResolutionSubmodularCore` | `cvz14_matroid_monotone_crs_exists` | L2092 | `propext`, `Classical.choice`, `Quot.sound` |
| Vondrak '08 (1 - 1/e) submodular welfare approximation & U_{1,3} CRS witness | `ContentionResolutionSubmodularCore` | `vondrak08_submodular_welfare_approx` | L3474 | `propext`, `Classical.choice`, `Quot.sound` |
| CVZ '10 swap rounding over matroid bases: E[f(R)] >= F(x) & MGF dominance | `RandomizedSwapRoundingChernoffCore` | `cvz10_swap_rounding_submod_expectation` | L1191 | `propext`, `Classical.choice`, `Quot.sound` |
| Linear & submodular Chernoff bounds for joint matroid + knapsack constraints | `RandomizedSwapRoundingChernoffCore` | `cvz10_joint_matroid_knapsack_chernoff` | L1887 | `propext`, `Classical.choice`, `Quot.sound` |
| Feige '98 (1 - 1/e + eps) Max-k-Cover hardness & unconditional bridge atlas | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `feige98_max_k_cover_np_hard` | L871 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional Submodular-vs-Barriers synthesis atlas | `FeigeMaxKCoverAndBarrierBridgeAtlas` | `submodular_optimization_vs_barriers_atlas` | L1068 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.1 DynMatching

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Level-hierarchy soundness & tight P_4 (1/2) / P_3 (2x) maximal matching witnesses | `Solomon16LevelHierarchyMaximalMatchingCore` | `levelHierarchy_soundness` | L327 | `propext`, `Classical.choice`, `Quot.sound` |
| Solomon '16 O(1) amortized epoch potential vs. BGS '15 cascade | `Solomon16LevelHierarchyMaximalMatchingCore` | `solomon16_constant_amortized_epoch_bound` | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| K_{1, 100} oblivious (199/100 < 2) vs. adaptive (100) recourse separation | `Solomon16LevelHierarchyMaximalMatchingCore` | `k1_100_oblivious_199_over_100_vs_adaptive_100` | L629 | `propext`, `Classical.choice`, `Quot.sound` |
| BHN '16/'17 deterministic (2 + eps) dual-fitting VC/fractional matching & O(log^3 n) schedule | `BHN1617DetHierarchicalFractionalMatchingCore` | `bhn1617_two_plus_eps_specialization` | L539 | `propext`, `Classical.choice`, `Quot.sound` |
| Constructive top-down level-freezing partition existence (gamma = alpha) | `BHN1617DetHierarchicalFractionalMatchingCore` | `bhn_exists_valid_partition` | L848 | `propext`, `Classical.choice`, `Quot.sound` |
| Two-parameter EDCS(beta, (1 - lambda)beta) quadratic potential & O(1/lambda) vs. O(beta) recourse | `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `edcs_two_param_vs_single_gap_recourse_bound` | L497 | `propext`, `Classical.choice`, `Quot.sound` |
| Involution Tutte-Berge minimax theorem & general-graph EDCS >= 2/3 - O(lambda + 1/beta) | `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `edcs_general_graph_matching_ratio_two_thirds` | L3223 | `propext`, `Classical.choice`, `Quot.sound` |
| Wajc '20 adaptive-adversary rounding & BKSW '23 value-only estimation scope | `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore` | `wajc20_bhn_adaptive_rounding_composition` | L3368 | `propext`, `Classical.choice`, `Quot.sound` |
| Yannakakis-Gavril '80 MinimumMaximalMatching NP-completeness (WantedExt discharge) | `DynamicMatchingVertexCoverAndEDCSAtlas` | `yannakakis_gavril80_min_maximal_matching_np_complete` | L904 | `propext`, `Classical.choice`, `Quot.sound` |
| OMv exact-vs-approximate dynamic matching chasm & unconditional atlas | `DynamicMatchingVertexCoverAndEDCSAtlas` | `dynamic_matching_atlas_barrier_synthesis` | L1010 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.2 PaletteColor

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| AY '26 asymmetric/symmetric expected conflict edges <= (1/2) sum s(v)^2 | `PaletteSparsificationConflictAndACDCore` | `ay26_expected_conflict_edges_rat_le` | L430 | `propext`, `Classical.choice`, `Quot.sound` |
| K_6 s=1 Hall-marriage failure guard (5/324 success vs. 319/324 failure) | `PaletteSparsificationConflictAndACDCore` | `k6_s1_hall_failure_guard` | L657 | `propext`, `Classical.choice`, `Quot.sound` |
| Alon-Assadi '20 triangle-free slack & CLP '20 / HKNT '22 ACD residual palette | `PaletteSparsificationConflictAndACDCore` | `hknt22_degPlusOne_residual_palette_ge` | L854 | `propext`, `Classical.choice`, `Quot.sound` |
| BCHN '18 deterministic O(log Delta) (2 Delta - 1)-edge & polylog (1 + eps)Delta-vertex coloring | `DynamicDeltaPlusOneColoringConstantCore` | `bchn18_det_slack_potential_amortized_bound` | L382 | `propext` |
| BGKLS '22 / HP '22 O(1) oblivious expected work vs. adaptive Omega(Delta) break | `DynamicDeltaPlusOneColoringConstantCore` | `hp22_bgkls22_oblivious_sequence_expected_work_le` | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| ACS '22 unconditional Omega(n^2) deterministic single-pass streaming (Delta+1)-coloring LB | `SublinearColoringDetVsRandSeparationCore` | `acs22_det_singlePass_deltaPlusOne_omega_n_sq_space` | L674 | `propext`, `Classical.choice`, `Quot.sound` |
| Randomized Otilde(n) single-pass separation & 2-pass deterministic O(Delta^2) refinement | `SublinearColoringDetVsRandSeparationCore` | `rand_singlePass_palette_sparsification_space_separation` | L829 | `propext`, `Classical.choice`, `Quot.sound` |
| K_{3,3} (chi=2 < ch=3) & C_4/P_4 precoloring obstructions + 4 WantedExt NP-completeness discharges | `PaletteSparsificationDynamicColoringAtlas` | `satisfiable3SAT_iff_listColoring_and_precoloringExt` | L1439 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional PaletteColor synthesis atlas | `PaletteSparsificationDynamicColoringAtlas` | `palette_sparsification_and_dynamic_coloring_atlas` | L1538 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.3 SublinearMST

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Constructive Kruskal MSF optimality & CRT '05 threshold-subgraph identity | `CRT05SublinearMSTComponentCore` | `crt05_msf_threshold_identity` | L1088 | `propext`, `Classical.choice`, `Quot.sound` |
| Three mandatory guards: disconnected +W(c-1) overcount, w=0 collapse, W=1 0-query | `CRT05SublinearMSTComponentCore` | `crt05_disconnected_overcount_slack` | L1124 | `propext`, `Classical.choice`, `Quot.sound` |
| Truncated-BFS bias <= n/(B+1) (tight) & BKM '14 dyadic halving O(d eps^{-2} log(1/eps)) | `CRT05SublinearMSTComponentCore` | `bkm14_dyadic_halving_component_sharpening` | L1488 | `propext`, `Classical.choice`, `Quot.sound` |
| Pure-Q chi-squared CRT '05 matching Omega(d W eps^{-2}) query lower bound | `CRT05SublinearMSTQueryLBCore` | `crt05_omega_d_W_invEpsSq_query_lb` | L824 | `propext`, `Classical.choice`, `Quot.sound` |
| o(m) weight estimation vs. Omega(m) exact MSF chord inspection separation | `CRT05SublinearMSTQueryLBCore` | `exact_msf_chord_inspection_omega_m` | L951 | `propext`, `Classical.choice`, `Quot.sound` |
| CS '09 metric MST ring sampling & Omega(n) black-box refutation vs. CEF '05 O(1) geometric oracle | `CzumajSohlerMetricMSTRingCore` | `refute_sublinear_o_n_blackbox_metric_mst` | L874 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional 4-level sublinear MST ordering & synthesis theorem | `SublinearMSTAndMetricEstimationTheorem` | `sublinear_mst_and_metric_estimation_theorem` | L283 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.4 DynExpanderMSF

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| KRV '09 potential/entropy decay, O(log^2 n) cut-matching dichotomy, & expander decomposition | `KRV09CutMatchingExpanderDecompCore` | `exists_expander_decomposition` | L2138 | `propext`, `Classical.choice`, `Quot.sound` |
| SW '19 online monotone expander pruning (Phi >= phi/6, vol <= 8W/phi) & UnitFlow level-cut | `SW19ExpanderPruningUnitFlowCore` | `sw19_online_expander_pruning` | L1464 | `propext`, `Classical.choice`, `Quot.sound` |
| 6-regular 12-vertex circulant over-budget disconnection & K_6 monotone pruning witnesses | `SW19ExpanderPruningUnitFlowCore` | `sw19_circ12_overbudget_decide_witness` | L1742 | `propext`, `Classical.choice`, `Quot.sound` |
| Expander O(log m) diameter, supernode contraction, & CGLNPS '20 m^{o(1)} subpoly overhead | `CGLNPS20DetExpanderDynamicMSFTheorem` | `cglnps_balanced_depth_subpoly_bound` | L684 | `propext`, `Classical.choice`, `Quot.sound` |
| NSW '17 weight-threshold MSF connectivity, deterministic adaptive immunity, & double buffering | `CGLNPS20DetExpanderDynamicMSFTheorem` | `msf_preserves_threshold_connectivity` | L1418 | `propext`, `Classical.choice`, `Quot.sound` |
| Static INW '94 cubeExpander -> SW '19 online pruning, GUV/BGIKS, & SoS/Res bridges | `DynamicExpanderPruningAndMSFAtlas` | `inw94_cubeExpander_online_pruning_bridge` | L501 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional DynExpanderMSF synthesis atlas | `DynamicExpanderPruningAndMSFAtlas` | `dynamic_expander_pruning_and_msf_atlas` | L802 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.1 CakeCutting

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Edmonds-Pruhs '06/'11 Omega(n log n) proportional RW query lower bound | `CakeCuttingQueryLBsCore` | `edmonds_pruhs_proportional_rw_lb` | L2500 | `propext`, `Classical.choice`, `Quot.sound` |
| Procaccia '09/'13/'16 Omega(n^2) complete envy-free RW query lower bound & free-disposal control | `CakeCuttingQueryLBsCore` | `procaccia_envy_free_rw_lb` | L3349 | `propext`, `Classical.choice`, `Quot.sound` |
| Stromquist '08 contiguous EF impossibility (n >= 3) & quantitative (1/800)(1/256)^d bound | `StromquistImpossibilityAndBoundedEF` | `stromquist_impossibility_ge3` | L2942 | `propext`, `Classical.choice`, `Quot.sound` |
| Selfridge-Conway <= 14-query non-contiguous EF protocol & n=3 contiguous separation | `StromquistImpossibilityAndBoundedEF` | `contiguous_vs_noncontiguous_separation_n3` | L3422 | `propext`, `Classical.choice`, `Quot.sound` |
| Branzei-Nisan '19/'22 n=2 eps-equitable bisection vs. Omega(log(1/eps)) comm LB & anti-aligned EF gap | `CakeCuttingCommAndMonotonePPAD` | `branzei_nisan_n2_equitable_comm_lb` | L778 | `propext`, `Classical.choice`, `Quot.sound` |
| DQS '12 / GHS '20 choice-free 2D-Sperner -> EndOfLine & hungry 3-cake in PPAD | `CakeCuttingCommAndMonotonePPAD` | `hungry3CakeFamily_in_ppad` | L1837 | `propext`, `Classical.choice`, `Quot.sound` |
| Hollender-Rubinstein '23/'25 n=4 monotone polylog (InFP/InFPcc) vs. non-monotone PPAD-completeness | `CakeCuttingCommAndMonotonePPAD` | `nonMonotoneCake4_comm_ppad_complete` | L3371 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional CakeCutting TFNP & communication atlas (replaces excluded capstone) | `CakeCuttingQueryComplexityAtlas` | `unconditional_cake_cutting_tfnp_comm_atlas` | L453 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.2 CombAuctions

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Bidirectional Taxation Principle & Dobzinski '16 tax(A) <-> cc(A) equivalence | `DobzinskiTaxationCommunicationEquivCore` | `dsic_iff_taxationMenu` | L257 | `propext`, `Classical.choice`, `Quot.sound` |
| Roughgarden '14 PoA <-> NP^{cc} welfare approximation & nonnegative-rank / LP EF bridge | `DobzinskiTaxationCommunicationEquivCore` | `roughgarden_poa_nonnegRank_lp_bridge` | L739 | `propext`, `Classical.choice`, `Quot.sound` |
| `min(card(S), 2)` Delta^3 = -1 < 0 separator between submodular and coverage valuations | `DughmiVondrakSubmodularTruthfulLB` | `cappedTwoVal_submodular_not_coverage` | L403 | `propext`, `Classical.choice`, `Quot.sound` |
| Dobzinski '11 / Dughmi-Vondrak '15 planted value-query hiding & exp(Omega(m)) BPP CC LB | `DughmiVondrakSubmodularTruthfulLB` | `submodular_bpp_comm_exp_lb` | L1084 | `propext`, `Classical.choice`, `Quot.sound` |
| Dobzinski-Vondrak '12 NP != RP computational hardness (quarantining NP not subset P/poly) | `DughmiVondrakSubmodularTruthfulLB` | `dv12_no_poly_rp_submod_approx_of_np_ne_rp` | L1137 | `#[]` |
| Unconditional iterated MNSW '98 round-elimination LB (`k <= 4 r^2 b`) | `AssadiRoundEliminationAndBMWSIMCore` | `iterated_blockSelect_round_lb` | L267 | `propext`, `Classical.choice`, `Quot.sound` |
| Assadi '17/'20 `Omega((1/r) m^{1/(2r+1)})` algebraic round-LB trade-off inversion | `AssadiRoundEliminationAndBMWSIMCore` | `assadi_round_lb_for_const_approx` | L318 | `propext`, `Classical.choice`, `Quot.sound` |
| BMW '18 simultaneous 2-player 3/4 XOS communication lower bound (Walsh-Hadamard & designs) | `AssadiRoundEliminationAndBMWSIMCore` | `bmw_sim_xos_walsh_lb` | L1024 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional CombAuctions bridges (Taxation/PoA/GLMWZ, Submod/GPW, Assadi/BMW, Natural Proofs) | `CombinatorialAuctionBarriersAndPoAAtlas` | `ca_taxation_poa_glmwz_bridge` | L126 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.3 DiscreteConvex

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Dress-Wenzel '92 valuated matroid greedy optimality & 3-term tropical Plucker characterization | `DressWenzel92ValuatedMatroidCore` | `uniform_tropPlucker3_implies_symmExchange` | L776 | `propext`, `Classical.choice`, `Quot.sound` |
| Strict Dressian vs. Tropical Grassmannian separations: Fano Dr(3,7) (char != 2) & Vamos Dr(4,8) (any field) | `DressWenzel92ValuatedMatroidCore` | `vamos_not_in_tropGrassmannian_any_field` | L1526 | `propext`, `Classical.choice`, `Quot.sound` |
| Joswig-Kulas '10 potential-polytope polytropes (tropically and ordinarily convex) | `DressWenzel92ValuatedMatroidCore` | `potentialPolytope_isPolytrope` | L1723 | `propext`, `Classical.choice`, `Quot.sound` |
| Fujishige-Yang '03 existential GS <-> M^nat-concavity & U_{1,2} universal-GS counterexample | `FujishigeYangGrossSubstitutesCore` | `fujishige_yang_gs_iff_mNatConcave` | L1662 | `propext`, `Classical.choice`, `Quot.sound` |
| Fujishige-Murota '00 L^nat-convex indirect utility & 2-agent integer Walrasian equilibrium | `FujishigeYangGrossSubstitutesCore` | `two_agent_walrasian_equilibrium_int` | L2104 | `propext`, `Classical.choice`, `Quot.sound` |
| Murota '96/'98/'03 local-implies-global optimality & arbitrary-n integral Fenchel strong duality | `Murota98DiscreteConvexFenchelCore` | `murota_discrete_fenchel_strong_duality_int` | L3019 | `propext`, `Classical.choice`, `Quot.sound` |
| Valuated matroid intersection duality & +-x/2 non-integral + M/L mismatch counterexamples | `Murota98DiscreteConvexFenchelCore` | `fenchel_non_integral_strict_gap` | L3303 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional DiscreteConvexity & Tropical Matroid synthesis atlas | `DiscreteConvexityAndTropicalMatroidAtlas` | `discrete_convexity_tropical_matroid_choice_free_atlas` | L241 | `propext`, `Quot.sound` |

### §6.1 TabularRL

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| JAZBJ '18 model-free Q-learning optimism, (1 + 1/H)^H < 3 telescoping, UCB-H & UCB-B | `OptimisticQLearningRegretRecursionCore` | `jazbj18_ucb_bernstein_squared_regret` | L841 | `propext`, `Classical.choice`, `Quot.sound` |
| ZZJ '20 / MDSV '21 reference-advantage minimax Otilde(sqrt(H^2 S A T)) in O(H S A) space | `OptimisticQLearningRegretRecursionCore` | `zzj20_mdsv21_reference_advantage_minimax_regret` | L927 | `propext`, `Classical.choice`, `Quot.sound` |
| AOM '17 Bellman Law of Total Variance (<= H^2/4 <= H^2) & UCBVI-BF Otilde(sqrt(H S A T)) | `UCBVIBernsteinTotalVarianceCore` | `azar_osband_munos17_law_of_total_variance` | L585 | `propext`, `Classical.choice`, `Quot.sound` |
| Necessary and sufficient burn-in equivalence (`T >= H^3 S^3 A and S A >= H`) | `UCBVIBernsteinTotalVarianceCore` | `aom17_burn_in_iff_subleading_dominated` | L1230 | `propext` |
| Burn-in minimax regret collapse under explicit regret-decomposition hypotheses | `UCBVIBernsteinTotalVarianceCore` | `aom17_burn_in_minimax_collapse` | L1258 | `propext`, `Classical.choice`, `Quot.sound` |
| JOA '10 EVI span(u_n) <= D, doubling episode cap K <= S A log_2(8T/(SA)), & UCRL2 regret | `UCRL2CommunicatingDiameterRegretCore` | `evi_iter_span_le_diameter` | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| JOA '10 two-room communicating MDP matching Omega(sqrt(D S A T)) lower bound | `UCRL2CommunicatingDiameterRegretCore` | `joa10_communicating_minimax_regret_sq_lb` | L1318 | `propext`, `Classical.choice`, `Quot.sound` |
| DMKV '21 non-stationary Omega(sqrt(H^2 S A T)) vs. stationary Omega(sqrt(H S A T)) sqrt(H) gap | `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `dmkv21_stationary_vs_nonstationary_sqrt_H_gap` | L455 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional TabularRL minimax atlas (replaces excluded capstone) | `EpisodicTabularRLMinimaxLowerBoundsAtlas` | `episodic_and_communicating_tabular_rl_minimax_atlas` | L616 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.2 ContextBandits

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| EXP4.P Omega(T card(Pi)) chasm, Epoch-Greedy O(T^{2/3}) upper bound & Omega(T^{2/3}) decoupled barrier | `EpochGreedyAndMonsterOPCoordCore` | `epoch_greedy_decoupled_two_thirds_barrier` | L215 | `propext`, `Classical.choice`, `Quot.sound` |
| DELL '14 Doubly Robust double unbiasedness & exact IPS-minus-DR variance dominance | `EpochGreedyAndMonsterOPCoordCore` | `dell14_ips_sub_dr_variance_eq` | L372 | `propext`, `Classical.choice`, `Quot.sound` |
| AHKLLS '14 Monster (OP) log-barrier coordinate descent & Otilde(sqrt(K T log(card(Pi)/delta))) | `EpochGreedyAndMonsterOPCoordCore` | `agarwal14_monster_regret_and_oracle_calls` | L1167 | `propext`, `Classical.choice`, `Quot.sound` |
| Foster-Rakhlin '20 exact SOS duality & SquareCB mu-IGW Reg_CB <= sqrt(K T Reg_Sq) | `InverseGapWeightingSquareCBCore` | `foster_rakhlin20_squarecb_regret_reduction` | L441 | `propext`, `Classical.choice`, `Quot.sound` |
| Sharp [0,1]^10 separation: Fixed-K IGW 401/2500 > 1/10 vs. SquareCB <= 9/100 | `InverseGapWeightingSquareCBCore` | `witness_fixedK_vs_squarecb_igw_separation` | L773 | `propext`, `Classical.choice`, `Quot.sound` |
| Foster-Krishnamurthy '21 FastCB triDisc <= 2 bernKL & O(sqrt(K L* Reg_KL) + K Reg_KL) | `InverseGapWeightingSquareCBCore` | `foster_krishnamurthy21_fastcb_small_loss_regret` | L1312 | `propext`, `Classical.choice`, `Quot.sound` |
| Simchi-Levi-Xu '22 FALCON C_1 = 6 epoch induction, O(log T) & FALCON+ O(log log T) ERM calls | `FalconOfflineRegressionEpochCore` | `simchi_levi_xu22_falcon_loglogT_schedule` | L918 | `propext`, `Classical.choice`, `Quot.sound` |
| FGH '23 offset/constrained DEC upper (sqrt(K) eps) & matching lower bound | `ContextualBanditDECAndMisspecAtlas` | `fgh23_constrained_dec_lower_bound` | L231 | `propext`, `Classical.choice`, `Quot.sound` |
| KHA '21 / FGMZ '20 unadapted IGW linear regret vs. adapted O(eps sqrt(K) T) & matching LB | `ContextualBanditDECAndMisspecAtlas` | `kha21_fgmz20_regression_misspec_sqrt_K_lb` | L486 | `propext`, `Classical.choice`, `Quot.sound` |
| Clean ContextBandits bridges & witness bundle (3 wrapped InPoly/ALBH decls excluded) | `ContextualBanditDECAndMisspecAtlas` | `witness_contextual_bandit_hierarchy_bundle` | L632 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.3 SeqBanditsPM

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| KCG '16 stopping-time Wald-KL transportation & GK '16 characteristic time T*(mu) lower bound | `BestArmCharacteristicTimeOptCore` | `gk16_fixed_confidence_charTime_lb` | L662 | `propext`, `Classical.choice`, `Quot.sound` |
| Track-and-Stop GLR stopping, Russo '20 Top-Two beta=1/2 2x bound, MT '04 PAC, & CL '16 fixed budget | `BestArmCharacteristicTimeOptCore` | `russo20_top_two_half_bound` | L812 | `propext`, `Classical.choice`, `Quot.sound` |
| Certified 4-decimal primal-dual sandwich: 52.1737 < T*(1.0, 0.6, 0.0) < 52.1738 < 75 | `BestArmCharacteristicTimeOptCore` | `witness_mu3_charTime_primal_dual_sandwich` | L1432 | `propext`, `Classical.choice`, `Quot.sound` |
| ABL '14 combinatorial semi-bandit Theta(sqrt(m d T)) lower bound & OSMD upper bound | `CombinatorialAndLinearBanditLowerCore` | `audibert_bubeck_lugosi14_semi_bandit_lower_bound` | L998 | `propext`, `Classical.choice`, `Quot.sound` |
| CHK '17 Sherman-Morrison m^2 KL collapse, Omega(m^{3/2} sqrt(d T)) full-bandit LB, & m=d guard | `CombinatorialAndLinearBanditLowerCore` | `cohen_hazan_koren17_full_bandit_lower_bound` | L1498 | `propext`, `Classical.choice`, `Quot.sound` |
| Rusmevichientong-Tsitsiklis '10 Euclidean unit-ball linear bandit Omega(d sqrt(T)) LB | `CombinatorialAndLinearBanditLowerCore` | `rusmevichientong_tsitsiklis10_linear_bandit_lb` | L2191 | `propext`, `Classical.choice`, `Quot.sound` |
| CBLS '06 / ABPS '13 / BFPRS '14 4-tier partial-monitoring classification (0 / T^{1/2} / T^{2/3} / T) | `PartialMonitoringFourTierMinimaxCore` | `partial_monitoring_four_tier_summary` | L1919 | `propext`, `Classical.choice`, `Quot.sound` |
| Duplicate-action deduplication fix & 4 concrete game witnesses (Apple Tasting, Revealing, Pennies) | `PartialMonitoringFourTierMinimaxCore` | `witness_four_tier_complete_separation` | L1012 | `propext` |
| Unconditional SeqBanditsPM synthesis atlas (replaces excluded capstone) | `SequentialFeedbackInformationBarriersAtlas` | `sequential_feedback_information_barriers_atlas` | L304 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.4 CompositeEProc

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| RRLK '22 / RLKR '23 fork-convex hull invariance TSM(P) = TSM(P^FC) & composite Ville duality | `ForkConvexCompositeEProcessCore` | `dominated_by_compositeTSM_iff_eprocess_forkConvexHull` | L1530 | `propext`, `Classical.choice`, `Quot.sound` |
| Exact 2.0x unbridgeable e-process (8/3) vs. TSM (4/3) & exchangeability non-fork-convexity | `ForkConvexCompositeEProcessCore` | `exact_two_x_eprocess_tsm_separation` | L1854 | `propext`, `Classical.choice`, `Quot.sound` |
| LRR '25 unconditional numeraire e-variable existence & bipolar sub-probability RIPr strong duality | `NumeraireRIPrSubProbDualityCore` | `strong_minimax_duality_ripr` | L879 | `propext`, `Classical.choice`, `Quot.sound` |
| Strict sub-probability RIPr P*(Omega) = 1/2 < 1 & open-convex no-attainer witnesses | `NumeraireRIPrSubProbDualityCore` | `strict_subprob_ripr_half_witness` | L950 | `propext`, `Classical.choice`, `Quot.sound` |
| GdHK '24 composite REGROW regret & finite-group Haar-averaged equivariant GROW | `NumeraireRIPrSubProbDualityCore` | `numeraire_group_invariant` | L1327 | `propext`, `Classical.choice`, `Quot.sound` |
| Vovk-Wang '21 Hahn-Banach affine e-merging characterization & arithmetic mean M_K uniqueness | `VovkWangEMergingAdmissibilityCore` | `arithMean_unique_zero_preserving_symmetric_admissible` | L762 | `propext`, `Classical.choice`, `Quot.sound` |
| Strict inadmissibility of geometric/harmonic e-mergers, product failure, & admissible U_n ie-merging cone | `VovkWangEMergingAdmissibilityCore` | `ieMerging_strictly_larger_and_incomparable_frontier` | L1330 | `propext`, `Classical.choice`, `Quot.sound` |
| Channel data-processing, AS94 P-measure union, & Lutz '97 mixture bridges + master theorem | `CompositeEProcessDualityTheorem` | `composite_eprocess_duality_master_theorem` | L551 | `propext`, `Classical.choice`, `Quot.sound` |
