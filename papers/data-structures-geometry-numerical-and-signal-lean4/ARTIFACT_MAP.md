# Artifact Map for `data-structures-geometry-numerical-and-signal-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

This document maps every technical claim, theorem, structure, counterexample witness, `WantedExt` discharge, and cross-module link in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (pinned public mirror commit `5ff62550c477cbbd221661f7e078987bbd63704e`; all 58 source files verified with `0` source drift vs. `pnp@f08f8a3` and `53/58` non-synthetic Lake build-trace text-hash agreement).

All 58 modules (15 clusters across 4 thematic tracks) were kernel-audited in Lean 4.34.0 `CoreM` via native `Lean.collectAxioms` and `!Lean.isNoncomputable` over precompiled `.olean` artifacts (`365,956,288` bytes / `349.00` MiB), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), **zero `native_decide` calls**, and **zero `maxHeartbeats` overrides**. Totals count `17,690` owned declarations (`= raw`, `0` cross-module duplicates under `env.getModuleIdxFor?`), `113,705` POSIX `wc -l` lines (`113,707` physical lines, since `Dietz89PersistentArrayAndConfluentCore.lean` [`874`/`875`] and `BucketizedCuckooAndF2RetrievalCore.lean` [`3,485`/`3,486`] lack a trailing newline), and `98,544` logical lines outside comments.

---

## 1. Cluster and Track Summary (Native `CoreM` Metrics)

| Track / Cluster (`PNP/`) | Primary Literature Coverage | Files | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Zero-Mathlib | `.olean` (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `PersistentRetro` | DSST '89 / DS '87 / Dietz '89/'96 / Pippenger '97 / BCDFCZ '02 / FK '03 / DIL '07 / CIL '12 | 4 | 4,155 | 3,075 | 1,439 | 1,273 | 886 | 1,298 | 141 | 1,439 | 0 (0/0) | 1/4 | 9.90 |
| `LCARMQ` | Vuillemin '80 / GBT '84 / HT '84 / SV '88 / BV '93 / BFC '00 / FH '06/'11 | 4 | 7,913 | 6,908 | 1,724 | 1,165 | 451 | 1,166 | 558 | 1,721 | 3 (3/0) | 1/4 | 27.17 |
| `TreapHistory` | Snyder '77 / AO '95 / SA '96 / Micciancio '97 / BRM '98 / NT '01 / HHM '05 / BG '07 / BFS '16 | 4 | 6,700 | 5,739 | 1,096 | 1,051 | 350 | 678 | 418 | 1,083 | 13 (13/0) | 1/4 | 16.13 |
| `CuckooTwoCore` | DM '03 / PR '04 / DW '07 / DP '08 / DGM '10 / KMW '10 / FM '12 / FP '12 / Lelarge '12 / FKP '16 | 4 | 9,171 | 8,086 | 964 | 710 | 79 | 383 | 581 | 935 | 29 (29/0) | 1/4 | 41.96 |
| `TreeCutSearch` | Schaeffer '89 / Karger '00 / OP '06 / BCIK '20/'23 / HRW '20 / MN '20 / GMW '21/'24 | 4 | 7,543 | 6,652 | 1,397 | 804 | 375 | 818 | 579 | 1,369 | 28 (20/8) | 1/4 | 19.93 |
| *Track 1 Subtotal (5 clusters, 20 modules)* | | 20 | 35,482 | 30,460 | 6,620 | 5,003 | 2,141 | 4,343 | 2,277 | 6,547 | 73 (65/8) | 5/20 | 115.09 |
| `CompGeom` | Meisters '75 / Fisk '78 / BO '79 / Yao '81 / GS '85 / KS '86 / Fortune '87 / Chazelle '91 / LR '91 / CE '92 / Balaban '95 / Chan '96 | 4 | 9,224 | 7,962 | 1,812 | 1,089 | 429 | 993 | 819 | 1,787 | 25 (11/14) | 1/4 | 29.46 |
| `OrthogRange` | Bentley '75 / LW '77 / Lueker '78 / Fredman '81 / ST '85 / Willard '85 / CG '86 / Chazelle '86/'88/'89/'90 / Patrascu '07 / AAL '09/'10 / CLP '11 / Larsen '14 | 4 | 8,791 | 7,744 | 2,135 | 1,651 | 807 | 1,472 | 663 | 2,130 | 5 (5/0) | 1/4 | 27.24 |
| `FlowTime` | LLLRK '84 / MPT '94 / KP '00 / CKZ '01 / AAL '02 / PSTW '02 / BL '04 / BLMSP '06 / BD '07 / LR '07 / BC '09 | 4 | 8,786 | 7,712 | 2,243 | 1,779 | 137 | 1,030 | 1,213 | 2,234 | 9 (9/0) | 1/4 | 42.42 |
| *Track 2 Subtotal (3 clusters, 12 modules)* | | 12 | 26,801 | 23,418 | 6,190 | 4,519 | 1,373 | 3,495 | 2,695 | 6,151 | 39 (25/14) | 3/12 | 99.13 |
| `AsyncIter` | CM '69 / Baudet '78 / Bertsekas '83 / EKN '92 / FS '00 | 3 | 4,182 | 3,478 | 355 | 327 | 58 | 118 | 237 | 342 | 13 (13/0) | 1/3 | 9.03 |
| `KrylovStab` | BF '60 / Kreiss '62 / Paige '76/'80 / FM '84 / LT '84 / Greenbaum '89 / Spijker '91 / NRT '92 / Varga '00 / Saad '03 / TE '05 | 4 | 8,147 | 7,422 | 546 | 373 | 21 | 221 | 325 | 528 | 18 (16/2) | 0/4 | 21.76 |
| `AccSum` | Neumaier '74 / KF '82 / Priest '91 / Higham '93 / Shewchuk '97 / ORO '05 / ROO '08/'09 | 3 | 5,970 | 5,029 | 596 | 419 | 49 | 230 | 366 | 596 | 0 (0/0) | 0/3 | 20.96 |
| `PolarNeville` | Schur '11 / Schoenberg '42 / Horn '69 / Kovarik '70 / BB '71 / FH '77 / Higham '86/'08 / KL '91 / GP '92/'94 / BX '08 / NBG '10 | 4 | 5,187 | 4,371 | 374 | 360 | 1 | 135 | 239 | 347 | 27 (27/0) | 0/4 | 14.92 |
| *Track 3 Subtotal (4 clusters, 14 modules)* | | 14 | 23,486 | 20,300 | 1,871 | 1,479 | 129 | 704 | 1,167 | 1,813 | 58 (56/2) | 1/14 | 66.67 |
| `TrellisPSWF` | SP '61 / LP '61/'62 / Viterbi '67 / Forney '73 / BCJR '74 / Wolf '78 / DS '89 | 4 | 5,328 | 4,327 | 518 | 440 | 104 | 241 | 277 | 501 | 17 (17/0) | 0/4 | 11.57 |
| `BIBOFIR` | Wiener '32 / Landau '67 / PM '72 / MPR '73 / RMP '75 / Katznelson '04 / Grafakos '14 / VKG '14 | 4 | 9,982 | 8,932 | 749 | 679 | 56 | 243 | 506 | 718 | 31 (30/1) | 0/4 | 23.32 |
| `WaveletScattering` | Vaidyanathan '87/'90 / Daubechies '88 / DVN '88 / Mallat '89/'12 / Cohen '90 / Lawton '91 | 4 | 12,626 | 11,107 | 1,742 | 1,056 | 212 | 607 | 1,135 | 1,639 | 103 (79/24) | 0/4 | 33.23 |
| *Track 4 Subtotal (3 clusters, 12 modules)* | | 12 | 27,936 | 24,366 | 3,009 | 2,175 | 372 | 1,091 | 1,918 | 2,858 | 151 (126/25) | 0/12 | 68.11 |
| **Grand Total (15 clusters, 58 modules)** | All 4 tracks | **58** | **113,705** | **98,544** | **17,690** | **13,176** | **4,015** | **9,633** | **8,057** | **17,369** | **321 (272/49)** | **9/58** | **349.00** |

---

## 2. Per-Module Native `CoreM` Audit Table (All 58 Modules)

| Module (`PNP/Module.lean`) | Cluster | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `DSST89NodeCopyingAndFatNodeCore` | `PersistentRetro` | 1,668 | 1,307 | 446 | 412 | 248 | 367 | 79 | 446 | 0 (0/0) | 7 | 4,001,040 |
| `Dietz89PersistentArrayAndConfluentCore` | `PersistentRetro` | 874 | 584 | 411 | 359 | 208 | 396 | 15 | 411 | 0 (0/0) | 8 | 2,928,880 |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `PersistentRetro` | 998 | 724 | 527 | 476 | 418 | 492 | 35 | 527 | 0 (0/0) | 6 | 2,744,040 |
| `PersistentAndRetroactiveStructuresAtlas` | `PersistentRetro` | 615 | 460 | 55 | 26 | 12 | 43 | 12 | 55 | 0 (0/0) | 0 | 703,272 |
| `HarelTarjan84SchieberVishkin88LCACore` | `LCARMQ` | 3,396 | 2,988 | 755 | 588 | 193 | 420 | 335 | 752 | 3 (3/0) | 6 | 12,290,488 |
| `BenderFarachColton00PlusMinusRMQCore` | `LCARMQ` | 2,064 | 1,794 | 483 | 372 | 171 | 440 | 43 | 483 | 0 (0/0) | 6 | 6,802,000 |
| `FischerHeun11SuccinctRMQTheorem` | `LCARMQ` | 2,126 | 1,907 | 481 | 200 | 86 | 305 | 176 | 481 | 0 (0/0) | 7 | 9,163,048 |
| `LinearTimeConstantLCARMQAtlas` | `LCARMQ` | 327 | 219 | 5 | 5 | 1 | 1 | 4 | 5 | 0 (0/0) | 0 | 236,984 |
| `SeidelAragon96TreapLawAndDepthCore` | `TreapHistory` | 3,418 | 3,055 | 568 | 547 | 266 | 439 | 129 | 564 | 4 (4/0) | 8 | 8,238,856 |
| `BlellochReidMiller98ParallelTreapCore` | `TreapHistory` | 1,555 | 1,360 | 277 | 268 | 59 | 160 | 117 | 276 | 1 (1/0) | 4 | 4,366,880 |
| `NaorTeague01HistoryIndepAndUniqueRepCore` | `TreapHistory` | 1,402 | 1,152 | 243 | 228 | 25 | 79 | 164 | 235 | 8 (8/0) | 2 | 3,863,048 |
| `RandomizedTreapAndHistoryIndepAtlas` | `TreapHistory` | 325 | 172 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | 0 | 443,760 |
| `PaghRodlerSharpLoadAndStashCore` | `CuckooTwoCore` | 3,499 | 3,137 | 497 | 323 | 43 | 169 | 328 | 488 | 9 (9/0) | 29 | 12,682,600 |
| `KAryCuckooTwoCoreOrientabilityCore` | `CuckooTwoCore` | 1,693 | 1,413 | 175 | 172 | 19 | 67 | 108 | 164 | 11 (11/0) | 20 | 4,945,720 |
| `BucketizedCuckooAndF2RetrievalCore` | `CuckooTwoCore` | 3,485 | 3,227 | 281 | 204 | 17 | 143 | 138 | 272 | 9 (9/0) | 25 | 25,746,568 |
| `CuckooTwoCoreAndRetrievalAtlas` | `CuckooTwoCore` | 494 | 309 | 11 | 11 | 0 | 4 | 7 | 11 | 0 (0/0) | 0 | 624,888 |
| `Karger00GMW24TwoRespectingCutCore` | `TreeCutSearch` | 3,009 | 2,693 | 463 | 280 | 57 | 216 | 247 | 449 | 14 (14/0) | 14 | 9,167,896 |
| `BCIK23OnakParys06TreeSearchCore` | `TreeCutSearch` | 3,497 | 3,205 | 875 | 471 | 318 | 596 | 279 | 866 | 9 (2/7) | 16 | 10,140,784 |
| `TreeContractionTwoRespectingBridgeCore` | `TreeCutSearch` | 705 | 522 | 51 | 45 | 0 | 6 | 45 | 46 | 5 (4/1) | 5 | 971,472 |
| `TreePackingTwoRespectingAndTreeSearchAtlas` | `TreeCutSearch` | 332 | 232 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | 0 | 622,448 |
| `KS86Chan96OutputSensitiveHullCore` | `CompGeom` | 3,489 | 3,044 | 698 | 366 | 143 | 372 | 326 | 690 | 8 (5/3) | 10 | 13,073,528 |
| `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `CompGeom` | 1,705 | 1,494 | 274 | 176 | 24 | 72 | 202 | 263 | 11 (6/5) | 13 | 5,248,584 |
| `Chazelle91PolygonTriangSweepLineTheorem` | `CompGeom` | 3,499 | 3,028 | 826 | 533 | 262 | 544 | 282 | 820 | 6 (0/6) | 17 | 12,010,336 |
| `OutputSensitiveHullAndSweepAtlas` | `CompGeom` | 531 | 396 | 14 | 14 | 0 | 5 | 9 | 14 | 0 (0/0) | 0 | 561,488 |
| `Bentley75LeeWong77KdTreeLBCore` | `OrthogRange` | 3,489 | 3,228 | 766 | 582 | 235 | 448 | 318 | 766 | 0 (0/0) | 9 | 11,454,704 |
| `Willard85Chazelle88RangeCascadingCore` | `OrthogRange` | 1,196 | 973 | 554 | 469 | 298 | 506 | 48 | 554 | 0 (0/0) | 9 | 5,898,600 |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `OrthogRange` | 3,495 | 3,128 | 683 | 468 | 167 | 394 | 289 | 678 | 5 (5/0) | 4 | 10,674,632 |
| `OrthogonalRangeAndKdTreeLBAtlas` | `OrthogRange` | 611 | 415 | 132 | 132 | 107 | 124 | 8 | 132 | 0 (0/0) | 0 | 539,040 |
| `MultiprocessorSRPTFlowTimeCore` | `FlowTime` | 3,496 | 3,189 | 1,257 | 856 | 95 | 587 | 670 | 1,257 | 0 (0/0) | 6 | 25,396,024 |
| `SpeedAugmentationAndNonClairvoyantCore` | `FlowTime` | 3,020 | 2,702 | 596 | 560 | 22 | 214 | 382 | 591 | 5 (5/0) | 7 | 12,530,408 |
| `WeightedFlowTimeCompetitiveBarriersCore` | `FlowTime` | 1,998 | 1,699 | 383 | 356 | 20 | 229 | 154 | 379 | 4 (4/0) | 6 | 6,329,120 |
| `MultiprocessorFlowTimeAndAugmentationAtlas` | `FlowTime` | 272 | 122 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | 0 | 226,776 |
| `BertsekasAsyncBoxConvergenceCore` | `AsyncIter` | 1,434 | 1,189 | 184 | 163 | 47 | 78 | 106 | 181 | 3 (3/0) | 4 | 3,829,144 |
| `ChazanMirankerChaoticSpectralCore` | `AsyncIter` | 1,401 | 1,198 | 80 | 78 | 2 | 31 | 49 | 74 | 6 (6/0) | 4 | 3,008,152 |
| `FrommerSzyldMultisplittingAsyncAtlas` | `AsyncIter` | 1,347 | 1,091 | 91 | 86 | 9 | 9 | 82 | 87 | 4 (4/0) | 0 | 2,633,320 |
| `FaberManteuffelShortRecurrenceBarrierCore` | `KrylovStab` | 1,606 | 1,409 | 139 | 109 | 5 | 36 | 103 | 131 | 8 (8/0) | 8 | 5,630,824 |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `KrylovStab` | 2,090 | 1,917 | 216 | 144 | 10 | 124 | 92 | 209 | 7 (6/1) | 7 | 6,141,352 |
| `KreissSmallPowerAndIrreducibleTheorem` | `KrylovStab` | 2,703 | 2,521 | 139 | 81 | 5 | 47 | 92 | 136 | 3 (2/1) | 39 | 5,786,288 |
| `KrylovStabilityAndResolventAtlas` | `KrylovStab` | 1,748 | 1,575 | 52 | 39 | 1 | 14 | 38 | 52 | 0 (0/0) | 5 | 5,256,504 |
| `ShewchukExpansionArithmeticCore` | `AccSum` | 2,594 | 2,229 | 262 | 166 | 23 | 101 | 161 | 262 | 0 (0/0) | 7 | 8,173,000 |
| `PriestAndSumKVectorTransformCore` | `AccSum` | 1,429 | 1,168 | 178 | 149 | 20 | 66 | 112 | 178 | 0 (0/0) | 2 | 6,360,384 |
| `AccSumFaithfulSummationAtlas` | `AccSum` | 1,947 | 1,632 | 156 | 104 | 6 | 63 | 93 | 156 | 0 (0/0) | 2 | 7,440,400 |
| `KenneyLaubScaledPolarIterationCore` | `PolarNeville` | 1,531 | 1,289 | 134 | 131 | 0 | 37 | 97 | 122 | 12 (12/0) | 9 | 4,914,456 |
| `QDWHZolotarevPolarBoundsCore` | `PolarNeville` | 1,144 | 953 | 69 | 69 | 0 | 22 | 47 | 59 | 10 (10/0) | 3 | 5,683,056 |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `PolarNeville` | 1,149 | 980 | 82 | 81 | 0 | 27 | 55 | 79 | 3 (3/0) | 10 | 2,680,008 |
| `GascaPenaNevilleTotalPositivityTheorem` | `PolarNeville` | 1,363 | 1,149 | 89 | 79 | 1 | 49 | 40 | 87 | 2 (2/0) | 3 | 2,367,776 |
| `ForneyViterbiConvolutionalMLSDCore` | `TrellisPSWF` | 1,332 | 1,017 | 237 | 192 | 74 | 118 | 119 | 232 | 5 (5/0) | 7 | 2,831,248 |
| `BCJRSymbolAPPAndWolfTrellisTheorem` | `TrellisPSWF` | 1,320 | 1,086 | 161 | 132 | 30 | 84 | 77 | 161 | 0 (0/0) | 7 | 3,524,304 |
| `DonohoStarkMissingBandL1RecoveryCore` | `TrellisPSWF` | 1,131 | 929 | 72 | 72 | 0 | 25 | 47 | 66 | 6 (6/0) | 6 | 2,596,440 |
| `SlepianLandauPollakPSWFDimensionCore` | `TrellisPSWF` | 1,545 | 1,295 | 48 | 44 | 0 | 14 | 34 | 42 | 6 (6/0) | 7 | 3,177,920 |
| `VetterliKovacevicBIBOConvolutionCore` | `BIBOFIR` | 1,132 | 938 | 47 | 47 | 1 | 2 | 45 | 45 | 2 (2/0) | 19 | 1,690,992 |
| `FejerRealLineL1FourierCore` | `BIBOFIR` | 2,318 | 2,122 | 118 | 112 | 2 | 41 | 77 | 111 | 7 (7/0) | 28 | 3,860,000 |
| `LandauMultiBandSamplingDensityCore` | `BIBOFIR` | 3,469 | 3,160 | 229 | 205 | 2 | 95 | 134 | 216 | 13 (13/0) | 23 | 9,604,696 |
| `ParksMcClellanEquirippleFIRTheorem` | `BIBOFIR` | 3,063 | 2,712 | 355 | 315 | 51 | 105 | 250 | 346 | 9 (8/1) | 7 | 9,292,552 |
| `MallatScatteringEnergyAndDeformationCore` | `WaveletScattering` | 3,464 | 3,305 | 717 | 150 | 183 | 367 | 350 | 687 | 30 (7/23) | 26 | 14,931,536 |
| `DaubechiesCompactWaveletBezoutCore` | `WaveletScattering` | 3,170 | 2,688 | 419 | 358 | 29 | 140 | 279 | 397 | 22 (22/0) | 25 | 6,701,480 |
| `LawtonTransferOperatorOrthonormalityCore` | `WaveletScattering` | 3,482 | 3,091 | 335 | 309 | 0 | 75 | 260 | 320 | 15 (15/0) | 23 | 8,371,136 |
| `VaidyanathanParaunitaryLatticeTheorem` | `WaveletScattering` | 2,510 | 2,023 | 271 | 239 | 0 | 25 | 246 | 235 | 36 (35/1) | 19 | 4,841,408 |

---

## 3. Complete Inventory of All 321 `noncomputable` Declarations (272 Exported, 49 Private)

*Note: `L0` on compiler-generated mutual-recursion helpers (`smawkSolve._unary`, `smawkReduceAux._unary`) indicates declarations without source `DeclarationRanges` in Lean's `.olean` metadata.*

| No. | Cluster | Module | Declaration | Vis. | Line (`sL`) | Axioms |
|---:|---|---|---|---|---:|---|
| 1 | `LCARMQ` | `HarelTarjan84SchieberVishkin88LCACore` | `Tree.svPreprocess` | exp | L3028 | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `LCARMQ` | `HarelTarjan84SchieberVishkin88LCACore` | `Tree.treeLCA` | exp | L1026 | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `LCARMQ` | `HarelTarjan84SchieberVishkin88LCACore` | `Tree.htPreprocess` | exp | L2815 | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `TreapHistory` | `SeidelAragon96TreapLawAndDepthCore` | `TimeM.expectedTime` | exp | L250 | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `TreapHistory` | `SeidelAragon96TreapLawAndDepthCore` | `rankPerm` | exp | L2872 | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `TreapHistory` | `SeidelAragon96TreapLawAndDepthCore` | `TimeM.uniformPermutation` | exp | L254 | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `TreapHistory` | `SeidelAragon96TreapLawAndDepthCore` | `priorityRank` | exp | L82 | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `TreapHistory` | `BlellochReidMiller98ParallelTreapCore` | `fingerSearchCount` | exp | L1395 | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `SeededDS.execDist` | exp | L84 | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `OnlineRandomizedDS.jointPair` | exp | L217 | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `SeededDS.seedDist` | exp | L79 | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `OnlineRandomizedDS.run` | exp | L200 | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `OnlineRandomizedDS.slotDS` | exp | L233 | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `SeededDS.jointDist` | exp | L89 | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `OnlineRandomizedDS.runFrom` | exp | L210 | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `TreapHistory` | `NaorTeague01HistoryIndepAndUniqueRepCore` | `treapSeededDS` | exp | L438 | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `treeCompsLe` | exp | L3006 | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `minStash` | exp | L112 | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `unifProb` | exp | L844 | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `treeComps` | exp | L784 | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `compEdges` | exp | L362 | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `compSet` | exp | L335 | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `compOf` | exp | L294 | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `compExcess` | exp | L590 | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `CuckooTwoCore` | `PaghRodlerSharpLoadAndStashCore` | `unifExpect` | exp | L848 | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `peelCurveT` | exp | L462 | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `cPeel` | exp | L470 | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `peelIter` | exp | L453 | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `peelMap` | exp | L449 | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `peelSign` | exp | L466 | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `peelLoadCurve` | exp | L458 | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `orientCurve` | exp | L1122 | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `orientCurveT` | exp | L1126 | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `orientSign` | exp | L1131 | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `avgCoreDeg` | exp | L1136 | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `CuckooTwoCore` | `KAryCuckooTwoCoreOrientabilityCore` | `cOrient` | exp | L1140 | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `dp08UnifProb` | exp | L1455 | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `bucketSign` | exp | L284 | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `expTailPoly` | exp | L553 | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `poisTail` | exp | L275 | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `cBucket` | exp | L288 | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `bucketCurve` | exp | L279 | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `binaryEntropy` | exp | L1872 | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `dp08UnifExpect` | exp | L1465 | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `CuckooTwoCore` | `BucketizedCuckooAndF2RetrievalCore` | `bucketSignNorm` | exp | L549 | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `TreePacking.respectsTwoWeight` | exp | L920 | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `cutWeight` | exp | L97 | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `boundary` | exp | L86 | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkSolve._unary` | exp | L0 | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkReduceAux` | exp | L1899 | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `argminInterval` | exp | L2438 | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkReduceAux._unary` | exp | L0 | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkReduce` | exp | L1921 | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `WeightedGraph.cutVal` | exp | L882 | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `WeightedGraph.betweenWeight` | exp | L1614 | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `TreePacking.totalWeight` | exp | L910 | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `WeightedGraph.cutSetVal` | exp | L1608 | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkSolve` | exp | L2602 | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `TreeCutSearch` | `Karger00GMW24TwoRespectingCutCore` | `smawkInterp` | exp | L2583 | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.descCard` | priv | L1843 | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `SearchTreesOnTrees.searchTreesOnTrees` | exp | L2703 | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.connectedComponentEquivOfPartition` | priv | L535 | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.accessTreeToSearchTree` | priv | L1625 | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.searchTreeToAccessTree` | priv | L1982 | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `SearchTreesOnTrees.path_equiv_proof` | exp | L2033 | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.pathLeftChildSub?` | priv | L1824 | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.pathRightChildSub?` | priv | L1828 | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `TreeCutSearch` | `BCIK23OnakParys06TreeSearchCore` | `_private.PNP.BCIK23OnakParys06TreeSearchCore.0.PNP.BCIK23OnakParys06TreeSearchCore.SearchTreesOnTrees.searchTreeToBT` | priv | L1857 | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `TreeCutSearch` | `TreeContractionTwoRespectingBridgeCore` | `_private.PNP.TreeContractionTwoRespectingBridgeCore.0.PNP.TreeContractionTwoRespectingBridgeCore.sym2Endpoints` | priv | L400 | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `TreeCutSearch` | `TreeContractionTwoRespectingBridgeCore` | `doubleWeightPacking` | exp | L152 | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `TreeCutSearch` | `TreeContractionTwoRespectingBridgeCore` | `weightedToFlowGraph` | exp | L234 | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `TreeCutSearch` | `TreeContractionTwoRespectingBridgeCore` | `unitWeightedGraph` | exp | L392 | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `TreeCutSearch` | `TreeContractionTwoRespectingBridgeCore` | `doubleWeightGraph` | exp | L145 | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `answer` | exp | L1270 | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `ksBlockVec` | exp | L3030 | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `ksSlope` | exp | L2664 | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `euclidDistSq` | exp | L3403 | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `_private.PNP.KS86Chan96OutputSensitiveHullCore.0.PNP.KS86Chan96OutputSensitiveHullCore.ordOfReal` | priv | L1607 | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `ksIntercept` | exp | L2667 | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `_private.PNP.KS86Chan96OutputSensitiveHullCore.0.PNP.KS86Chan96OutputSensitiveHullCore.visPred` | priv | L1707 | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `CompGeom` | `KS86Chan96OutputSensitiveHullCore` | `_private.PNP.KS86Chan96OutputSensitiveHullCore.0.PNP.KS86Chan96OutputSensitiveHullCore.stripCell` | priv | L3405 | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `strictTree` | exp | L646 | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `segmentInput` | exp | L180 | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `_private.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.0.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.reductionMap` | priv | L246 | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `evalCascade` | exp | L409 | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `AlgebraicDecisionTree.toBenOrADT` | exp | L120 | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `_private.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.0.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.linCounterPts` | priv | L1426 | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `AlgebraicDecisionTree.run` | exp | L79 | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `_private.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.0.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.parabolaVec` | priv | L1298 | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `asymptoticTree` | exp | L438 | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `_private.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.0.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.linCounterVec` | priv | L1432 | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `CompGeom` | `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `_private.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.0.PNP.Yao81LubiwRacz91GeomDecisionTreeLBCore.substTree` | priv | L221 | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.slabX` | priv | L1889 | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.eventPoint` | priv | L2255 | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.crossFilter` | priv | L3274 | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.sweepEventsList` | priv | L1795 | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.sweepEventsXList` | priv | L1789 | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `CompGeom` | `Chazelle91PolygonTriangSweepLineTheorem` | `_private.PNP.Chazelle91PolygonTriangSweepLineTheorem.0.PNP.Chazelle91PolygonTriangSweepLineTheorem.BentleyOttmann.pickSweepPoint` | priv | L1785 | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `OrthogRange` | `Patrascu07AAL10OrthogRangeLBTheorem` | `toeplitzKernel` | exp | L237 | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `OrthogRange` | `Patrascu07AAL10OrthogRangeLBTheorem` | `aal10QueryLB` | exp | L3110 | `propext`, `Classical.choice`, `Quot.sound` |
| 101 | `OrthogRange` | `Patrascu07AAL10OrthogRangeLBTheorem` | `schurWd` | exp | L558 | `propext`, `Classical.choice`, `Quot.sound` |
| 102 | `OrthogRange` | `Patrascu07AAL10OrthogRangeLBTheorem` | `schurW1` | exp | L341 | `propext`, `Classical.choice`, `Quot.sound` |
| 103 | `OrthogRange` | `Patrascu07AAL10OrthogRangeLBTheorem` | `clp11EmptinessQueryLinearSpace` | exp | L3329 | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `FlowTime` | `SpeedAugmentationAndNonClairvoyantCore` | `runNonClairvoyant` | exp | L844 | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `FlowTime` | `SpeedAugmentationAndNonClairvoyantCore` | `ncSched` | exp | L855 | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `FlowTime` | `SpeedAugmentationAndNonClairvoyantCore` | `fracAlive` | exp | L87 | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `FlowTime` | `SpeedAugmentationAndNonClairvoyantCore` | `fracTotalFlow` | exp | L91 | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `FlowTime` | `SpeedAugmentationAndNonClairvoyantCore` | `pstwAliveO` | exp | L1998 | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `FlowTime` | `WeightedFlowTimeCompetitiveBarriersCore` | `wFracFlow` | exp | L96 | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `FlowTime` | `WeightedFlowTimeCompetitiveBarriersCore` | `wTotalFlow` | exp | L91 | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `FlowTime` | `WeightedFlowTimeCompetitiveBarriersCore` | `wFracWeightAt` | exp | L101 | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `FlowTime` | `WeightedFlowTimeCompetitiveBarriersCore` | `wAliveWeightAt` | exp | L106 | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `AsyncIter` | `BertsekasAsyncBoxConvergenceCore` | `euclidDivRound` | exp | L1019 | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `AsyncIter` | `BertsekasAsyncBoxConvergenceCore` | `euclideanCounterexampleMat` | exp | L961 | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `AsyncIter` | `BertsekasAsyncBoxConvergenceCore` | `weightedMaxNorm` | exp | L832 | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `cm69BoundaryMat` | exp | L1122 | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `realToComplexMat` | exp | L74 | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `absMatC` | exp | L79 | `propext`, `Classical.choice`, `Quot.sound` |
| 119 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `matSpectralRadius` | exp | L83 | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `absMat` | exp | L70 | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `AsyncIter` | `ChazanMirankerChaoticSpectralCore` | `weightedMatNorm` | exp | L88 | `propext`, `Classical.choice`, `Quot.sound` |
| 122 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `multisplittingIterMat` | exp | L115 | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `localSplitOp` | exp | L120 | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `asyncMultisplittingIter` | exp | L171 | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `localIterMat` | exp | L110 | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `cgsResidualPoly` | exp | L1172 | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `gmresIterate` | exp | L887 | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `krylovSubspaceReal` | exp | L868 | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `cgnrStep` | exp | L1020 | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `cgnrInit` | exp | L1013 | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `bicgPivot` | exp | L1177 | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `cgnrIter` | exp | L1034 | `propext`, `Classical.choice`, `Quot.sound` |
| 133 | `KrylovStab` | `FaberManteuffelShortRecurrenceBarrierCore` | `krylovSubspace` | exp | L80 | `propext`, `Classical.choice`, `Quot.sound` |
| 134 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `lanczosT` | exp | L141 | `propext`, `Classical.choice`, `Quot.sound` |
| 135 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `lanczosDiag` | exp | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| 136 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `FinitePrecisionLanczos.Cmat` | exp | L415 | `propext`, `Classical.choice`, `Quot.sound` |
| 137 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `_private.PNP.PaigeGreenbaumFinitePrecisionLanczosCore.0.PNP.PaigeGreenbaumFinitePrecisionLanczosCore.lanczosStepRec` | priv | L98 | `propext`, `Classical.choice`, `Quot.sound` |
| 138 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `lanczosSubdiag` | exp | L131 | `propext`, `Classical.choice`, `Quot.sound` |
| 139 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `lanczosQ` | exp | L136 | `propext`, `Classical.choice`, `Quot.sound` |
| 140 | `KrylovStab` | `PaigeGreenbaumFinitePrecisionLanczosCore` | `lanczosVec` | exp | L121 | `propext`, `Classical.choice`, `Quot.sound` |
| 141 | `KrylovStab` | `KreissSmallPowerAndIrreducibleTheorem` | `_private.PNP.KreissSmallPowerAndIrreducibleTheorem.0.PNP.KreissSmallPowerAndIrreducibleTheorem.conjRecipPoly` | priv | L183 | `propext`, `Classical.choice`, `Quot.sound` |
| 142 | `KrylovStab` | `KreissSmallPowerAndIrreducibleTheorem` | `closedPseudospectrum` | exp | L1157 | `propext`, `Classical.choice`, `Quot.sound` |
| 143 | `KrylovStab` | `KreissSmallPowerAndIrreducibleTheorem` | `kreissConstant` | exp | L1228 | `propext`, `Classical.choice`, `Quot.sound` |
| 144 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `bbCoeff` | exp | L380 | `propext`, `Classical.choice`, `Quot.sound` |
| 145 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `newtonIter` | exp | L812 | `propext`, `Classical.choice`, `Quot.sound` |
| 146 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `highamOptimalScale` | exp | L912 | `propext`, `Classical.choice`, `Quot.sound` |
| 147 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `bbPolyMap` | exp | L436 | `propext`, `Classical.choice`, `Quot.sound` |
| 148 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `klPade` | exp | L1217 | `propext`, `Classical.choice`, `Quot.sound` |
| 149 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `scaledNewton` | exp | L808 | `propext`, `Classical.choice`, `Quot.sound` |
| 150 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `polarU` | exp | L168 | `propext`, `Classical.choice`, `Quot.sound` |
| 151 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `halleyMat` | exp | L1402 | `propext`, `Classical.choice`, `Quot.sound` |
| 152 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `scaledNewtonMat` | exp | L1157 | `propext`, `Classical.choice`, `Quot.sound` |
| 153 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `bbSeries` | exp | L431 | `propext`, `Classical.choice`, `Quot.sound` |
| 154 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `bbMatStep` | exp | L726 | `propext`, `Classical.choice`, `Quot.sound` |
| 155 | `PolarNeville` | `KenneyLaubScaledPolarIterationCore` | `polarH` | exp | L164 | `propext`, `Classical.choice`, `Quot.sound` |
| 156 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `qdwhLowerStep` | exp | L640 | `propext`, `Classical.choice`, `Quot.sound` |
| 157 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `nbgD` | exp | L500 | `propext`, `Classical.choice`, `Quot.sound` |
| 158 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `dwhMap` | exp | L239 | `propext`, `Classical.choice`, `Quot.sound` |
| 159 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `dwhB` | exp | L219 | `propext`, `Classical.choice`, `Quot.sound` |
| 160 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `nbgA` | exp | L505 | `propext`, `Classical.choice`, `Quot.sound` |
| 161 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `dwhC` | exp | L224 | `propext`, `Classical.choice`, `Quot.sound` |
| 162 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `qdwhStateIter` | exp | L1079 | `propext`, `Classical.choice`, `Quot.sound` |
| 163 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `dwhMat` | exp | L877 | `propext`, `Classical.choice`, `Quot.sound` |
| 164 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `qdwhQRMat` | exp | L884 | `propext`, `Classical.choice`, `Quot.sound` |
| 165 | `PolarNeville` | `QDWHZolotarevPolarBoundsCore` | `bxCondMap` | exp | L56 | `propext`, `Classical.choice`, `Quot.sound` |
| 166 | `PolarNeville` | `FitzGeraldHornEntrywisePSDPowerTheorem` | `genBinomCoeff` | exp | L765 | `propext`, `Classical.choice`, `Quot.sound` |
| 167 | `PolarNeville` | `FitzGeraldHornEntrywisePSDPowerTheorem` | `hadamardExp` | exp | L78 | `propext`, `Classical.choice`, `Quot.sound` |
| 168 | `PolarNeville` | `FitzGeraldHornEntrywisePSDPowerTheorem` | `hadamardPow` | exp | L68 | `propext`, `Classical.choice`, `Quot.sound` |
| 169 | `PolarNeville` | `GascaPenaNevilleTotalPositivityTheorem` | `lowerNevilleStep` | exp | L340 | `propext`, `Classical.choice`, `Quot.sound` |
| 170 | `PolarNeville` | `GascaPenaNevilleTotalPositivityTheorem` | `lowerNevilleInv` | exp | L345 | `propext`, `Classical.choice`, `Quot.sound` |
| 171 | `TrellisPSWF` | `ForneyViterbiConvolutionalMLSDCore` | `HMM.negLogBranchCost` | exp | L1228 | `propext`, `Classical.choice`, `Quot.sound` |
| 172 | `TrellisPSWF` | `ForneyViterbiConvolutionalMLSDCore` | `minOptPath` | exp | L201 | `propext`, `Classical.choice`, `Quot.sound` |
| 173 | `TrellisPSWF` | `ForneyViterbiConvolutionalMLSDCore` | `bscBhattacharyya` | exp | L1091 | `propext`, `Classical.choice`, `Quot.sound` |
| 174 | `TrellisPSWF` | `ForneyViterbiConvolutionalMLSDCore` | `Trellis.viterbiDP` | exp | L260 | `propext`, `Classical.choice`, `Quot.sound` |
| 175 | `TrellisPSWF` | `ForneyViterbiConvolutionalMLSDCore` | `Trellis.viterbiFreeDecode` | exp | L415 | `propext`, `Classical.choice`, `Quot.sound` |
| 176 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `realObservedDFT` | exp | L987 | `propext`, `Classical.choice`, `Quot.sound` |
| 177 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `dftChar` | exp | L62 | `propext`, `Classical.choice`, `Quot.sound` |
| 178 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `dft` | exp | L169 | `propext`, `Classical.choice`, `Quot.sound` |
| 179 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `idft` | exp | L173 | `propext`, `Classical.choice`, `Quot.sound` |
| 180 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `cSupport` | exp | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| 181 | `TrellisPSWF` | `DonohoStarkMissingBandL1RecoveryCore` | `cVecL1` | exp | L345 | `propext`, `Classical.choice`, `Quot.sound` |
| 182 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateFourierOp` | exp | L96 | `propext`, `Classical.choice`, `Quot.sound` |
| 183 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateSincKernel` | exp | L101 | `propext`, `Classical.choice`, `Quot.sound` |
| 184 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateFourierKernel` | exp | L92 | `propext`, `Classical.choice`, `Quot.sound` |
| 185 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateSincOp` | exp | L106 | `propext`, `Classical.choice`, `Quot.sound` |
| 186 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateDiffOpR` | exp | L88 | `propext`, `Classical.choice`, `Quot.sound` |
| 187 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `prolateDiffOp` | exp | L83 | `propext`, `Classical.choice`, `Quot.sound` |
| 188 | `BIBOFIR` | `VetterliKovacevicBIBOConvolutionCore` | `discreteConv` | exp | L506 | `propext`, `Classical.choice`, `Quot.sound` |
| 189 | `BIBOFIR` | `VetterliKovacevicBIBOConvolutionCore` | `biboConv` | exp | L85 | `propext`, `Classical.choice`, `Quot.sound` |
| 190 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `translateSpan` | exp | L1153 | `propext`, `Classical.choice`, `Quot.sound` |
| 191 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `toL1` | exp | L1110 | `propext`, `Classical.choice`, `Quot.sound` |
| 192 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `fejerKernel` | exp | L99 | `propext`, `Classical.choice`, `Quot.sound` |
| 193 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `vpKernel` | exp | L1387 | `propext`, `Classical.choice`, `Quot.sound` |
| 194 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `fourierEvalCLM` | exp | L1159 | `propext`, `Classical.choice`, `Quot.sound` |
| 195 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `realFourier` | exp | L513 | `propext`, `Classical.choice`, `Quot.sound` |
| 196 | `BIBOFIR` | `FejerRealLineL1FourierCore` | `fejerMean` | exp | L518 | `propext`, `Classical.choice`, `Quot.sound` |
| 197 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `pwEval` | exp | L546 | `propext`, `Classical.choice`, `Quot.sound` |
| 198 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `countIn` | exp | L283 | `propext`, `Classical.choice`, `Quot.sound` |
| 199 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `nPlus` | exp | L289 | `propext`, `Classical.choice`, `Quot.sound` |
| 200 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `nMinus` | exp | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| 201 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `concOp` | exp | L917 | `propext`, `Classical.choice`, `Quot.sound` |
| 202 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `lowerBeurlingDensity` | exp | L292 | `propext`, `Classical.choice`, `Quot.sound` |
| 203 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `tailDefect` | exp | L819 | `propext`, `Classical.choice`, `Quot.sound` |
| 204 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `expAtom` | exp | L550 | `propext`, `Classical.choice`, `Quot.sound` |
| 205 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `concEnergy` | exp | L816 | `propext`, `Classical.choice`, `Quot.sound` |
| 206 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `PWSpec` | exp | L542 | `propext`, `Classical.choice`, `Quot.sound` |
| 207 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `intervalKernel` | exp | L747 | `propext`, `Classical.choice`, `Quot.sound` |
| 208 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `upperBeurlingDensity` | exp | L295 | `propext`, `Classical.choice`, `Quot.sound` |
| 209 | `BIBOFIR` | `LandauMultiBandSamplingDensityCore` | `kerAtom` | exp | L901 | `propext`, `Classical.choice`, `Quot.sound` |
| 210 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `pmPhaseFactor` | exp | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| 211 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `_private.PNP.ParksMcClellanEquirippleFIRTheorem.0.PNP.ParksMcClellanEquirippleFIRTheorem.greedyAltChain` | priv | L1901 | `propext`, `Classical.choice`, `Quot.sound` |
| 212 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `firBasisPoly` | exp | L164 | `propext`, `Classical.choice`, `Quot.sound` |
| 213 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `firDTFT` | exp | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| 214 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `polyOfCoeffs` | exp | L1619 | `propext`, `Classical.choice`, `Quot.sound` |
| 215 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `weightedSupErr` | exp | L1303 | `propext`, `Classical.choice`, `Quot.sound` |
| 216 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `pmFactor` | exp | L128 | `propext`, `Classical.choice`, `Quot.sound` |
| 217 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `chebRec` | exp | L154 | `propext`, `Classical.choice`, `Quot.sound` |
| 218 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `weightedErr` | exp | L1298 | `propext`, `Classical.choice`, `Quot.sound` |
| 219 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.L2` | priv | L174 | `propext`, `Quot.sound`, `Classical.choice` |
| 220 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.propU` | priv | L1973 | `propext`, `Quot.sound`, `Classical.choice` |
| 221 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.mulCLM` | priv | L586 | `propext`, `Quot.sound`, `Classical.choice` |
| 222 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.multPhaseCLM` | priv | L833 | `propext`, `Quot.sound`, `Classical.choice` |
| 223 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.rStep` | priv | L1494 | `propext`, `Quot.sound`, `Classical.choice` |
| 224 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `lowPass` | exp | L145 | `propext`, `Quot.sound`, `Classical.choice` |
| 225 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.multFourierCLM` | priv | L631 | `propext`, `Quot.sound`, `Classical.choice` |
| 226 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.sPW` | priv | L1195 | `propext`, `Quot.sound`, `Classical.choice` |
| 227 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.cv` | priv | L172 | `propext`, `Quot.sound`, `Classical.choice` |
| 228 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `admissibilityFunction` | exp | L163 | `propext`, `Quot.sound`, `Classical.choice` |
| 229 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.E2` | priv | L173 | `propext`, `Quot.sound`, `Classical.choice` |
| 230 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.conv1` | priv | L1965 | `propext`, `Quot.sound`, `Classical.choice` |
| 231 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.translateLpCLM` | priv | L810 | `propext`, `Quot.sound`, `Classical.choice` |
| 232 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.conjLp` | priv | L523 | `propext`, `Quot.sound`, `Classical.choice` |
| 233 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.modSig` | priv | L1151 | `propext`, `Quot.sound`, `Classical.choice` |
| 234 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.kSq` | priv | L960 | `propext`, `Quot.sound`, `Classical.choice` |
| 235 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.hSc` | priv | L3263 | `propext`, `Quot.sound`, `Classical.choice` |
| 236 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.l2En` | priv | L1966 | `propext`, `Quot.sound`, `Classical.choice` |
| 237 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `angularFourierL2` | exp | L497 | `propext`, `Quot.sound`, `Classical.choice` |
| 238 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.eN` | priv | L176 | `propext`, `Quot.sound`, `Classical.choice` |
| 239 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.iFI` | priv | L2495 | `propext`, `Quot.sound`, `Classical.choice` |
| 240 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `modulusLayer` | exp | L147 | `propext`, `Quot.sound`, `Classical.choice` |
| 241 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.admS` | priv | L1193 | `propext`, `Quot.sound`, `Classical.choice` |
| 242 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.convCLM` | priv | L609 | `propext`, `Quot.sound`, `Classical.choice` |
| 243 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `windowedScattering` | exp | L150 | `propext`, `Quot.sound`, `Classical.choice` |
| 244 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `angularFourier` | exp | L141 | `propext`, `Quot.sound`, `Classical.choice` |
| 245 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `dilate` | exp | L143 | `propext`, `Quot.sound`, `Classical.choice` |
| 246 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.cOp` | priv | L1969 | `propext`, `Quot.sound`, `Classical.choice` |
| 247 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.negLp` | priv | L521 | `propext`, `Quot.sound`, `Classical.choice` |
| 248 | `WaveletScattering` | `MallatScatteringEnergyAndDeformationCore` | `_private.PNP.MallatScatteringEnergyAndDeformationCore.0.PNP.MallatScatteringEnergyAndDeformationCore.wTE` | priv | L1479 | `propext`, `Quot.sound`, `Classical.choice` |
| 249 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `spectralNormSqPeriodizationAng` | exp | L1779 | `propext`, `Quot.sound`, `Classical.choice` |
| 250 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `QSqrt3.toPolyQuot` | exp | L1103 | `propext`, `Quot.sound`, `Classical.choice` |
| 251 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `angSpectrum` | exp | L1630 | `propext`, `Quot.sound`, `Classical.choice` |
| 252 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `QSqrt3.toReal` | exp | L1173 | `propext`, `Quot.sound`, `Classical.choice` |
| 253 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `battleLemarieLowPass` | exp | L3072 | `propext`, `Quot.sound`, `Classical.choice` |
| 254 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `d4LowReal` | exp | L1280 | `propext`, `Quot.sound`, `Classical.choice` |
| 255 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `d4ScalingFilter` | exp | L1328 | `propext`, `Quot.sound`, `Classical.choice` |
| 256 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `spectralPeriodizationAng` | exp | L1773 | `propext`, `Quot.sound`, `Classical.choice` |
| 257 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `d4WaveletFilter` | exp | L1334 | `propext`, `Quot.sound`, `Classical.choice` |
| 258 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `QSqrt3.ofPolyQuot` | exp | L1131 | `propext`, `Quot.sound`, `Classical.choice` |
| 259 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `qmfModulationMatrix` | exp | L2548 | `propext`, `Quot.sound`, `Classical.choice` |
| 260 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `cubicBSplineFourier` | exp | L2862 | `propext`, `Quot.sound`, `Classical.choice` |
| 261 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `daubechiesP` | exp | L112 | `propext`, `Quot.sound`, `Classical.choice` |
| 262 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `translateLp` | exp | L1581 | `propext`, `Quot.sound`, `Classical.choice` |
| 263 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `mirrorHighPass` | exp | L2529 | `propext`, `Quot.sound`, `Classical.choice` |
| 264 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `d4HighReal` | exp | L1284 | `propext`, `Quot.sound`, `Classical.choice` |
| 265 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `daubechiesBezout` | exp | L261 | `propext`, `Quot.sound`, `Classical.choice` |
| 266 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `daubechiesTrigNormSq` | exp | L389 | `propext`, `Quot.sound`, `Classical.choice` |
| 267 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `daubechiesBezoutLeft` | exp | L257 | `propext`, `Quot.sound`, `Classical.choice` |
| 268 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `battleLemarieScalingHat` | exp | L3067 | `propext`, `Quot.sound`, `Classical.choice` |
| 269 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `cubicBSplineGram` | exp | L2927 | `propext`, `Quot.sound`, `Classical.choice` |
| 270 | `WaveletScattering` | `DaubechiesCompactWaveletBezoutCore` | `QSqrt3.equivPolyQuot` | exp | L1145 | `propext`, `Quot.sound`, `Classical.choice` |
| 271 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `cohen3Box` | exp | L3293 | `propext`, `Quot.sound`, `Classical.choice` |
| 272 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `cohen3BoxReal` | exp | L3289 | `propext`, `Quot.sound`, `Classical.choice` |
| 273 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `phiAutocorr` | exp | L1344 | `propext`, `Quot.sound`, `Classical.choice` |
| 274 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `d4Real` | exp | L2884 | `propext`, `Quot.sound`, `Classical.choice` |
| 275 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `trigPolyZ` | exp | L668 | `propext`, `Quot.sound`, `Classical.choice` |
| 276 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `phiHat` | exp | L1571 | `propext`, `Quot.sound`, `Classical.choice` |
| 277 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `cohen3BoxRefinable` | exp | L3383 | `propext`, `Quot.sound`, `Classical.choice` |
| 278 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `scalingSymbol` | exp | L91 | `propext`, `Quot.sound`, `Classical.choice` |
| 279 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `d4Filter` | exp | L2892 | `propext`, `Quot.sound`, `Classical.choice` |
| 280 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `trigPolyEM` | exp | L664 | `propext`, `Quot.sound`, `Classical.choice` |
| 281 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `cohen3Filter` | exp | L3100 | `propext`, `Quot.sound`, `Classical.choice` |
| 282 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `haarPhiRefinable` | exp | L2843 | `propext`, `Quot.sound`, `Classical.choice` |
| 283 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `cohen3BoxIco` | exp | L3298 | `propext`, `Quot.sound`, `Classical.choice` |
| 284 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `haarPhiFun` | exp | L2839 | `propext`, `Quot.sound`, `Classical.choice` |
| 285 | `WaveletScattering` | `LawtonTransferOperatorOrthonormalityCore` | `haarFilter` | exp | L2733 | `propext`, `Quot.sound`, `Classical.choice` |
| 286 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `householderCascade` | exp | L1172 | `propext`, `Classical.choice`, `Quot.sound` |
| 287 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `peelHouseholder` | exp | L1738 | `propext`, `Classical.choice`, `Quot.sound` |
| 288 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4PolyphaseTap1` | exp | L1376 | `propext`, `Classical.choice`, `Quot.sound` |
| 289 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `diagDelayZ` | exp | L1485 | `propext`, `Classical.choice`, `Quot.sound` |
| 290 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `householderParaConj` | exp | L1058 | `propext`, `Classical.choice`, `Quot.sound` |
| 291 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `signalLaurentEnergy` | exp | L2035 | `propext`, `Classical.choice`, `Quot.sound` |
| 292 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `lcoeff` | exp | L314 | `propext`, `Classical.choice`, `Quot.sound` |
| 293 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `evalLaurentHom` | exp | L579 | `propext`, `Classical.choice`, `Quot.sound` |
| 294 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `witnessVec1` | exp | L1261 | `propext`, `Classical.choice`, `Quot.sound` |
| 295 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `planarUnitVec` | exp | L1469 | `propext`, `Classical.choice`, `Quot.sound` |
| 296 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `matToLMat` | exp | L243 | `propext`, `Classical.choice`, `Quot.sound` |
| 297 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `witnessE0` | exp | L1267 | `propext`, `Classical.choice`, `Quot.sound` |
| 298 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `matRank` | exp | L1580 | `propext`, `Classical.choice`, `Quot.sound` |
| 299 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4UnitVec` | exp | L1385 | `propext`, `Classical.choice`, `Quot.sound` |
| 300 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `toLaurentMat` | exp | L271 | `propext`, `Classical.choice`, `Quot.sound` |
| 301 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `causalSynthesis` | exp | L1980 | `propext`, `Classical.choice`, `Quot.sound` |
| 302 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4Polyphase` | exp | L1381 | `propext`, `Classical.choice`, `Quot.sound` |
| 303 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `householderBlock` | exp | L1026 | `propext`, `Classical.choice`, `Quot.sound` |
| 304 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `evalLMat` | exp | L593 | `propext`, `Classical.choice`, `Quot.sound` |
| 305 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4HaarMat` | exp | L1390 | `propext`, `Classical.choice`, `Quot.sound` |
| 306 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `witnessThreeStage` | exp | L1271 | `propext`, `Classical.choice`, `Quot.sound` |
| 307 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `_private.PNP.VaidyanathanParaunitaryLatticeTheorem.0.PNP.VaidyanathanParaunitaryLatticeTheorem.tInvUnit` | priv | L155 | `propext`, `Classical.choice`, `Quot.sound` |
| 308 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4ScalingTap` | exp | L1364 | `propext`, `Classical.choice`, `Quot.sound` |
| 309 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `evalLMatHom` | exp | L597 | `propext`, `Classical.choice`, `Quot.sound` |
| 310 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `cexpUnit` | exp | L664 | `propext`, `Classical.choice`, `Quot.sound` |
| 311 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `d4PolyphaseTap0` | exp | L1371 | `propext`, `Classical.choice`, `Quot.sound` |
| 312 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `realMatrixOfEvalOne` | exp | L2240 | `propext`, `Classical.choice`, `Quot.sound` |
| 313 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `paraConj` | exp | L188 | `propext`, `Classical.choice`, `Quot.sound` |
| 314 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `vecNormSq` | exp | L922 | `propext`, `Classical.choice`, `Quot.sound` |
| 315 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `paraStar` | exp | L160 | `propext`, `Classical.choice`, `Quot.sound` |
| 316 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `dvnMeasure` | exp | L1832 | `propext`, `Classical.choice`, `Quot.sound` |
| 317 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `evalCausal` | exp | L565 | `propext`, `Classical.choice`, `Quot.sound` |
| 318 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `signalL2Energy` | exp | L2041 | `propext`, `Classical.choice`, `Quot.sound` |
| 319 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `zInvMat` | exp | L260 | `propext`, `Classical.choice`, `Quot.sound` |
| 320 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `witnessVec2` | exp | L1264 | `propext`, `Classical.choice`, `Quot.sound` |
| 321 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `givensRot` | exp | L1480 | `propext`, `Classical.choice`, `Quot.sound` |

---

## 4. Strictly Excluded Legacy/Barrier Declarations (24 Direct + 5 Transitive-Only)

Every declaration whose direct 1-hop `getUsedConstants` over type or proof term, or whose full transitive closure across `PNP`/`FFL` imports, references legacy unclocked `InPolySigma2`/`InPolySigma3`, `AlgorithmicLowerBoundHypothesis`, `WilliamsComplexitySystem`, or `TimeSpaceDecider` is strictly excluded from all technical claims in `main.tex`. All pure core modules and every `Clean Replacement` below have `0` direct and `0` transitive hits:

| No. | Cluster | Module | Excluded Declaration | Kind | Line (`sL`) | Scope | Flagged Dependency | Clean Replacement |
|---:|---|---|---|---|---:|---|---|---|
| 1 | `PersistentRetro` | `PersistentAndRetroactiveStructuresAtlas` | `persistent_and_retroactive_structures_grand_atlas` | thm | L589 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano` | `persistent_and_retroactive_unconditional_core` (L474) and core-module theorems |
| 2 | `LCARMQ` | `LinearTimeConstantLCARMQAtlas` | `lca_rmq_succinct_and_peano_free_barriers_atlas` | thm | L208 | direct | proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | Core theorems in `HarelTarjan84SchieberVishkin88LCACore`, `BenderFarachColton00PlusMinusRMQCore`, and `FischerHeun11SuccinctRMQTheorem` |
| 3 | `LCARMQ` | `LinearTimeConstantLCARMQAtlas` | `lca_rmq_succinct_and_four_barriers_peano_capstone` | thm | L296 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano`; trans: `InPolySigma2`, `InPolySigma3` | Core theorems in `HarelTarjan84SchieberVishkin88LCACore`, `BenderFarachColton00PlusMinusRMQCore`, and `FischerHeun11SuccinctRMQTheorem` |
| 4 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `bridge_classical_and_bounded_arith_barriers` | thm | L269 | direct | type: `InPolySigma2`, `InPolySigma3`; proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | Core theorems in `SeidelAragon96TreapLawAndDepthCore`, `BlellochReidMiller98ParallelTreapCore`, and `NaorTeague01HistoryIndepAndUniqueRepCore` |
| 5 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `randomized_treap_and_history_indep_unconditional_atlas` | thm | L291 | direct | type: `InPolySigma2`, `InPolySigma3`; proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | Core theorems in `SeidelAragon96TreapLawAndDepthCore`, `BlellochReidMiller98ParallelTreapCore`, and `NaorTeague01HistoryIndepAndUniqueRepCore` |
| 6 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `randomized_treap_grand_barrier_peano_capstone` | thm | L314 | direct | type: `InPolySigma2`, `InPolySigma3`, `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | Core theorems in `SeidelAragon96TreapLawAndDepthCore`, `BlellochReidMiller98ParallelTreapCore`, and `NaorTeague01HistoryIndepAndUniqueRepCore` |
| 7 | `CuckooTwoCore` | `CuckooTwoCoreAndRetrievalAtlas` | `cuckoo_twocore_and_retrieval_grand_atlas` | thm | L470 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano`; trans: `InPolySigma2`, `InPolySigma3` | Core theorems in `PaghRodlerSharpLoadAndStashCore`, `KAryCuckooTwoCoreOrientabilityCore`, and `BucketizedCuckooAndF2RetrievalCore` |
| 8 | `CuckooTwoCore` | `CuckooTwoCoreAndRetrievalAtlas` | `cuckoo_twocore_and_retrieval_unconditional_core` | thm | L372 | direct | proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | Core theorems in `PaghRodlerSharpLoadAndStashCore`, `KAryCuckooTwoCoreOrientabilityCore`, and `BucketizedCuckooAndF2RetrievalCore` |
| 9 | `TreeCutSearch` | `TreePackingTwoRespectingAndTreeSearchAtlas` | `four_classical_barriers_peano_free_fence` | thm | L260 | direct | type: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | Core theorems in `Karger00GMW24TwoRespectingCutCore`, `BCIK23OnakParys06TreeSearchCore`, and `TreeContractionTwoRespectingBridgeCore` |
| 10 | `TreeCutSearch` | `TreePackingTwoRespectingAndTreeSearchAtlas` | `treePacking_twoRespecting_and_treeSearch_grand_capstone` | thm | L323 | direct | type: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | Core theorems in `Karger00GMW24TwoRespectingCutCore`, `BCIK23OnakParys06TreeSearchCore`, and `TreeContractionTwoRespectingBridgeCore` |
| 11 | `TreeCutSearch` | `TreePackingTwoRespectingAndTreeSearchAtlas` | `treePacking_twoRespecting_treeSearch_peano_free_atlas` | thm | L302 | direct | type: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | Core theorems in `Karger00GMW24TwoRespectingCutCore`, `BCIK23OnakParys06TreeSearchCore`, and `TreeContractionTwoRespectingBridgeCore` |
| 12 | `CompGeom` | `OutputSensitiveHullAndSweepAtlas` | `compgeom_unconditional_four_barriers_peano_free` | thm | L410 | direct | proof: `InPolySigma2`, `InPolySigma3` | `bfprt_ks86_chan96_upper_bound_synthesis` (L85), `polygon_triangulation_voronoi_sweep_synthesis` (L245), and core-module theorems |
| 13 | `CompGeom` | `OutputSensitiveHullAndSweepAtlas` | `compgeom_four_barrier_and_peano_capstone` | thm | L491 | direct | type: `AlgorithmicLowerBoundHypothesis`, `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano` | `bfprt_ks86_chan96_upper_bound_synthesis` (L85), `polygon_triangulation_voronoi_sweep_synthesis` (L245), and core-module theorems |
| 14 | `OrthogRange` | `OrthogonalRangeAndKdTreeLBAtlas` | `orthogonal_range_grand_barrier_peano_capstone` | thm | L589 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano` | `kd_trees_range_trees_and_lb_synthesis` (L407) and core-module theorems |
| 15 | `FlowTime` | `MultiprocessorFlowTimeAndAugmentationAtlas` | `flowtime_and_augmentation_grand_barrier_peano_capstone` | thm | L263 | direct | type: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | Core theorems in `MultiprocessorSRPTFlowTimeCore`, `SpeedAugmentationAndNonClairvoyantCore`, and `WeightedFlowTimeCompetitiveBarriersCore` |
| 16 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `async_iteration_and_four_barriers_peano_capstone` | thm | L1314 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano`; trans: `InPolySigma2`, `InPolySigma3` | `frommerSzyld00_weak_regular_m_matrix_convergence` (L374), `ekn92_totally_async_nonlinear_paracontraction_convergence` (L674), `condon_ssg_totally_asynchronous_value_iteration_converges` (L1000), and core theorems |
| 17 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `async_iteration_and_peano_free_barriers_atlas` | thm | L1211 | direct | proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | `frommerSzyld00_weak_regular_m_matrix_convergence` (L374), `ekn92_totally_async_nonlinear_paracontraction_convergence` (L674), `condon_ssg_totally_asynchronous_value_iteration_converges` (L1000), and core theorems |
| 18 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_peano_free_barriers_bridge` | thm | L1624 | direct | proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | `discharged_wanted_kreiss_two_branch` (L74), `discharged_wanted_irreducible_permutation_equivalence` (L86), `discreteKreiss_two_sided_sandwich` (L128), `pseudospectrum_perturbation_and_normal_equivalence` (L208), and core theorems |
| 19 | `AccSum` | `AccSumFaithfulSummationAtlas` | `accsum_shewchuk_and_peano_free_barriers_atlas` | thm | L1759 | direct | proof: `InPolySigma2`, `InPolySigma3`; trans: `Peano` | `extractVector_exact_spec` (L665), `accSum_faithful_of_four_n_u_le_one` (L1250), `accSum_general_four_n_u_faithful` (L1391), `f1_guard_necessity_separation` (L1496), and core theorems |
| 20 | `AccSum` | `AccSumFaithfulSummationAtlas` | `accsum_shewchuk_and_four_barriers_peano_capstone` | thm | L1916 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano`; trans: `InPolySigma2`, `InPolySigma3` | `extractVector_exact_spec` (L665), `accSum_faithful_of_four_n_u_le_one` (L1250), `accSum_general_four_n_u_faithful` (L1391), `f1_guard_necessity_separation` (L1496), and core theorems |
| 21 | `PolarNeville` | `GascaPenaNevilleTotalPositivityTheorem` | `polar_qdwh_fh_neville_peano_capstone` | thm | L1343 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano` | `hasPositiveMinors_of_neville_lift` (L943), `hasPositiveMinors_iff_initial_minors_pos` (L1028), `neville_tp_ldu_factorization` (L1056), and core theorems |
| 22 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `w51_a6_trellis_pswf_peano_capstone` | thm | L1526 | direct | type: `AlgorithmicLowerBoundHypothesis`, `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `Peano` | `slepianPollak61_L_commutes_F_and_K` (L679), `landauPollak61_angle_uncertainty_curve` (L854), `landauPollak62_eigenvalue_plunge` (L979), `landauPollak62_kolmogorov_n_width_exact` (L1051), and core theorems |
| 23 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_peano_grand_capstone` | thm | L3030 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | `parksMcClellan_extremum_count_bound` (L2512), `parksMcClellan_markov_transition_degree_lb` (L2776), `parksMcClellan_signal_processing_quad_synthesis` (L2858), and core theorems |
| 24 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `vaidyanathan_peano_grand_capstone` | thm | L2485 | direct | type: `Peano`; proof: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | `dvn88_householder_factorization_completeness` (L1855), `vaidyanathan_householder_lattice_iff` (L1963), `toLaurentMat_causalSynthesis` (L1984), and core theorems |
| 25 | `CompGeom` | `OutputSensitiveHullAndSweepAtlas` | `ks86_yao81_lubiwRacz91_benOr83_lb_synthesis` | thm | L167 | transitive-only | trans: `InPolySigma2`, `InPolySigma3` | `bfprt_ks86_chan96_upper_bound_synthesis` (L85), `polygon_triangulation_voronoi_sweep_synthesis` (L245), and core-module theorems |
| 26 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `async_fixed_point_vs_scott76_flp85_condon_bridge` | thm | L1100 | transitive-only | trans: `InPolySigma2`, `InPolySigma3` | `frommerSzyld00_weak_regular_m_matrix_convergence` (L374), `ekn92_totally_async_nonlinear_paracontraction_convergence` (L674), `condon_ssg_totally_asynchronous_value_iteration_converges` (L1000), and core theorems |
| 27 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_stability_and_resolvent_peano_capstone` | thm | L1731 | transitive-only | type: `Peano`; proof: `Peano`; trans: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | `discharged_wanted_kreiss_two_branch` (L74), `discharged_wanted_irreducible_permutation_equivalence` (L86), `discreteKreiss_two_sided_sandwich` (L128), `pseudospectrum_perturbation_and_normal_equivalence` (L208), and core theorems |
| 28 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_algebraic_nc2_wfa_bridge` | thm | L1597 | transitive-only | trans: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | `discharged_wanted_kreiss_two_branch` (L74), `discharged_wanted_irreducible_permutation_equivalence` (L86), `discreteKreiss_two_sided_sandwich` (L128), `pseudospectrum_perturbation_and_normal_equivalence` (L208), and core theorems |
| 29 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_stability_and_resolvent_peano_free_atlas` | thm | L1657 | transitive-only | trans: `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`, `Peano` | `discharged_wanted_kreiss_two_branch` (L74), `discharged_wanted_irreducible_permutation_equivalence` (L86), `discreteKreiss_two_sided_sandwich` (L128), `pseudospectrum_perturbation_and_normal_equivalence` (L208), and core theorems |

---

## 5. Complete `Peano` Hypothesis Ledger (15 Direct; 9 Transitive-Only via §4 Legacy Barriers; 0 Additional Outside §4; 0 in Core Modules)

All 15 direct `Peano` capstones and all 9 transitive-only `Peano` declarations (pulling `Peano` solely through legacy-barrier proof terms already excluded in §4) are tabulated below; `0` additional `Peano`-referencing declarations exist outside §4, and `0` exist in any of the 43 core modules:

| No. | Cluster | Module | Declaration | Kind | Line (`sL`) | Scope | Also in §4? |
|---:|---|---|---|---|---:|---|---|
| 1 | `PersistentRetro` | `PersistentAndRetroactiveStructuresAtlas` | `persistent_and_retroactive_structures_grand_atlas` | thm | L589 | direct | Yes |
| 2 | `LCARMQ` | `LinearTimeConstantLCARMQAtlas` | `lca_rmq_succinct_and_four_barriers_peano_capstone` | thm | L296 | direct | Yes |
| 3 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `randomized_treap_grand_barrier_peano_capstone` | thm | L314 | direct | Yes |
| 4 | `CuckooTwoCore` | `CuckooTwoCoreAndRetrievalAtlas` | `cuckoo_twocore_and_retrieval_grand_atlas` | thm | L470 | direct | Yes |
| 5 | `TreeCutSearch` | `TreePackingTwoRespectingAndTreeSearchAtlas` | `treePacking_twoRespecting_and_treeSearch_grand_capstone` | thm | L323 | direct | Yes |
| 6 | `CompGeom` | `OutputSensitiveHullAndSweepAtlas` | `compgeom_four_barrier_and_peano_capstone` | thm | L491 | direct | Yes |
| 7 | `OrthogRange` | `OrthogonalRangeAndKdTreeLBAtlas` | `orthogonal_range_grand_barrier_peano_capstone` | thm | L589 | direct | Yes |
| 8 | `FlowTime` | `MultiprocessorFlowTimeAndAugmentationAtlas` | `flowtime_and_augmentation_grand_barrier_peano_capstone` | thm | L263 | direct | Yes |
| 9 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `async_iteration_and_four_barriers_peano_capstone` | thm | L1314 | direct | Yes |
| 10 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_stability_and_resolvent_peano_capstone` | thm | L1731 | direct | Yes |
| 11 | `AccSum` | `AccSumFaithfulSummationAtlas` | `accsum_shewchuk_and_four_barriers_peano_capstone` | thm | L1916 | direct | Yes |
| 12 | `PolarNeville` | `GascaPenaNevilleTotalPositivityTheorem` | `polar_qdwh_fh_neville_peano_capstone` | thm | L1343 | direct | Yes |
| 13 | `TrellisPSWF` | `SlepianLandauPollakPSWFDimensionCore` | `w51_a6_trellis_pswf_peano_capstone` | thm | L1526 | direct | Yes |
| 14 | `BIBOFIR` | `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_peano_grand_capstone` | thm | L3030 | direct | Yes |
| 15 | `WaveletScattering` | `VaidyanathanParaunitaryLatticeTheorem` | `vaidyanathan_peano_grand_capstone` | thm | L2485 | direct | Yes |
| 16 | `LCARMQ` | `LinearTimeConstantLCARMQAtlas` | `lca_rmq_succinct_and_peano_free_barriers_atlas` | thm | L208 | transitive-only | Yes |
| 17 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `bridge_classical_and_bounded_arith_barriers` | thm | L269 | transitive-only | Yes |
| 18 | `TreapHistory` | `RandomizedTreapAndHistoryIndepAtlas` | `randomized_treap_and_history_indep_unconditional_atlas` | thm | L291 | transitive-only | Yes |
| 19 | `CuckooTwoCore` | `CuckooTwoCoreAndRetrievalAtlas` | `cuckoo_twocore_and_retrieval_unconditional_core` | thm | L372 | transitive-only | Yes |
| 20 | `AsyncIter` | `FrommerSzyldMultisplittingAsyncAtlas` | `async_iteration_and_peano_free_barriers_atlas` | thm | L1211 | transitive-only | Yes |
| 21 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_peano_free_barriers_bridge` | thm | L1624 | transitive-only | Yes |
| 22 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_algebraic_nc2_wfa_bridge` | thm | L1597 | transitive-only | Yes |
| 23 | `KrylovStab` | `KrylovStabilityAndResolventAtlas` | `krylov_stability_and_resolvent_peano_free_atlas` | thm | L1657 | transitive-only | Yes |
| 24 | `AccSum` | `AccSumFaithfulSummationAtlas` | `accsum_shewchuk_and_peano_free_barriers_atlas` | thm | L1759 | transitive-only | Yes |

---

## 6. Addressed `facebookresearch/atlas-lean@f9d99453c2` `WantedExt` Specifications (19 Open Files, 22/27 Discharged Obligations) & 5 Explicit Non-Discharges

| Cluster | External `WantedExt` File | Lines | Obligations | Mode | Discharging Declaration(s) |
|---|---|---:|---:|---|---|
| `PersistentRetro` | `WantedExt/ComputerScience/PartiallyPersistentLinkedStructuresWanted.lean` | 156 | 1 (`def_wanted partiallyPersistentRepresentation`) | Verbatim name + `PNP`-local mirror | `DSST89NodeCopyingAndFatNodeCore`: `partiallyPersistentRepresentation` (L790) |
| `LCARMQ` | `WantedExt/ComputerScience/LowestCommonAncestorWanted.lean` | 70 | 1 (`lowest_common_ancestor_of_depth_minimum`) | Verbatim name + `PNP`-local mirror | `HarelTarjan84SchieberVishkin88LCACore`: `lowest_common_ancestor_of_depth_minimum` (L1001) |
| `TreapHistory` | `WantedExt/ComputerScience/TreapExpectedDepthWanted.lean` | 88 | 1 (`key_tree_law_and_expected_depth`) | Verbatim name + `PNP`-local mirror (`NullSingletonClass`) | `SeidelAragon96TreapLawAndDepthCore`: `key_tree_law_and_expected_depth` (L3103) |
| `TreeCutSearch` | `WantedExt/ComputerScience/CutsRespectingSpanningTreeWanted.lean` | 81 | 1 (`treeCut_characterization`) | Verbatim name + `PNP`-local mirror | `Karger00GMW24TwoRespectingCutCore`: `treeCut_characterization` (L364) |
| `TreeCutSearch` | `WantedExt/ComputerScience/SearchTreesOnTreesWanted.lean` | 160 | 1 (`def_wanted searchTreesOnTrees`) | Verbatim name + `PNP`-local mirror | `BCIK23OnakParys06TreeSearchCore`: `searchTreesOnTrees` (L2703) |
| `CompGeom` | `WantedExt/ComputerScience/TangentsFromExternalPointWanted.lean` | 112 | 1 (`tangents_logarithmic_orientation_tests`) | Structural renamed (`C = 12`) | `KS86Chan96OutputSensitiveHullCore`: `chan96_tangents_logarithmic_orientation_tests` (L2611) |
| `CompGeom` | `WantedExt/Algorithms/Lean/Geometry/IntegerElementDistinctnessWanted.lean` | 53 | 1 (`exists_le_height_of_decidesIntegerDistinctness`) | Conditional on `RealMorseBezoutInterface` | `Yao81LubiwRacz91GeomDecisionTreeLBCore`: `lubiw_racz91_integer_distinctness_lb_of_interface` (L1134) |
| `CompGeom` | `WantedExt/ComputerScience/PolygonTriangulationWanted.lean` | 95 | 1 (`def_wanted diagonalAndTriangulationDefinitions`) | Verbatim name + `PNP`-local mirror | `Chazelle91PolygonTriangSweepLineTheorem`: `diagonalAndTriangulationDefinitions` (L132) |
| `CompGeom` | `WantedExt/Geometry/BentleyOttmannWanted.lean` | 56 | 1 (`bentleyOttmann_referenceSweep`) | Verbatim name + `PNP`-local mirror | `Chazelle91PolygonTriangSweepLineTheorem`: `bentleyOttmann_referenceSweep` (L3373) |
| `FlowTime` | `WantedExt/Complexity/NPComplete/ParallelProcessorTotalFlowTimeWanted.lean` | 75 | 2 (`mem_NP`, `satDec_polyManyOneRed`) | Structural `PNP`-local `3-SAT` | `MultiprocessorSRPTFlowTimeCore`: `lllrk84_3sat_to_pptf_strong_np_complete` (L3488) |
| `FlowTime` | `WantedExt/Complexity/NPComplete/PreemptiveWeightedCompletionTimeWithReleaseTimesWanted.lean` | 135 | 2 (`mem_NP`, `partitionDec_polyManyOneRed`) | Structural `PNP`-local `3-SAT` | `MultiprocessorSRPTFlowTimeCore`: `lllrk84_3sat_to_pwcr_strong_np_complete` (L3177) |
| `AsyncIter` | `WantedExt/ComputerScience/TotallyAsynchronousIterationModelWanted.lean` | 114 | 1 (`def_wanted totallyAsynchronousIterationModel`) | Verbatim name + `PNP`-local mirror | `BertsekasAsyncBoxConvergenceCore`: `totallyAsynchronousIterationModel` (L147) |
| `KrylovStab` | `WantedExt/Analysis/KreissMatrixTheoremWanted.lean` | 41 | 1 (`matrix_pow_le_of_resolvent_bound`) | Verbatim name + `PNP`-local `resolvent` (finite-dim) | `KreissSmallPowerAndIrreducibleTheorem`: `matrix_pow_le_of_resolvent_bound` (L2013) |
| `KrylovStab` | `WantedExt/Analysis/IrreducibleMatrixWanted.lean` | 39 | 1 (`isSupportIrreducible_iff_no_permuted_zero_lower_block`) | Verbatim name + `PNP`-local mirror | `KreissSmallPowerAndIrreducibleTheorem`: `isSupportIrreducible_iff_no_permuted_zero_lower_block` (L2244) |
| `AccSum` | `WantedExt/ComputerScience/SumRoundoffWanted.lean` | 41 | 1 (`abs_nearest_roundoff_le_min_and_isFloat`) | Verbatim name + `PNP`-local `IsFloat` | `PriestAndSumKVectorTransformCore`: `abs_nearest_roundoff_le_min_and_isFloat` (L78) |
| `PolarNeville` | `WantedExt/LinearAlgebra/TotallyPositiveInitialMinorsWanted.lean` | 163 | 1 of 6 (`hasPositiveMinors_iff_initial_minors_pos`) | Partial verbatim (`5` Toeplitz specs open) | `GascaPenaNevilleTotalPositivityTheorem`: `hasPositiveMinors_iff_initial_minors_pos` (L1028) |
| `BIBOFIR` | `WantedExt/Analysis/IntegrableKernelBoundedSignalConvolutionWanted.lean` | 64 | 1 (`integrable_kernel_bounded_signal_convolution`) | Verbatim name + pure Mathlib types | `VetterliKovacevicBIBOConvolutionCore`: `integrable_kernel_bounded_signal_convolution` (L312) |
| `BIBOFIR` | `WantedExt/Analysis/Fourier/ApproximateIdentityRealWanted.lean` | 48 | 1 (`tendsto_eLpNorm_sub_fejerMean`) | Verbatim name + pure Mathlib types | `FejerRealLineL1FourierCore`: `tendsto_eLpNorm_sub_fejerMean` (L742) |
| `WaveletScattering` | `WantedExt/Analysis/Wavelet/ScatteringWanted.lean` | 91 | 2 (`tsum_lintegral_windowedScattering_eq`, `windowedScattering_lipschitz_deformation`) | Verbatim name + `PNP`-local mirror | `MallatScatteringEnergyAndDeformationCore`: `tsum_lintegral_windowedScattering_eq` (L1887), `windowedScattering_lipschitz_deformation` (L3363) |

**Explicit Non-Discharges (Not Counted Above):**

- `WantedExt/ComputerScience/PlanarKdTreeWanted.lean` (`11` L): already discharged upstream in `atlas-lean@f9d99453c2` via `CSLibExt.Algorithms.Lean.DataStructures.KdTree.PlanarRangeReporting`.
- `WantedExt/ComputerScience/PlanarConvexHullWanted.lean` (`101` L): `planarConvexHull_of_ks86_and_chan96` bounds recurrence costs rather than constructing the extreme-point planar polygon.
- Five hyper-Fibonacci/hyper-Lucas Toeplitz `theorem_wanted` declarations in `WantedExt/LinearAlgebra/TotallyPositiveInitialMinorsWanted.lean` (`generalizedHyperFibonacci_toeplitz_*`, `hyperPFibonacci_toeplitz_hasPositiveMinors`, `hyperPLucas_toeplitz_hasPositiveMinors`).
- `WantedExt/Complexity/NPComplete/{SantaClausWanted,UnrelatedMachinesMakespanTwoWanted,GraphBalancingMakespanTwoWanted}.lean`: re-exported from a separate companion cluster inside `MultiprocessorFlowTimeAndAugmentationAtlas`.

---

## 7. Live-Verified External Lean 4 Prior Art (33 Repositories, 223 Unique HTTP-200 Files) & Source-Header Credit Omissions

Every file below was fetched live (`HTTP 200 OK`) via `raw.githubusercontent.com` at the pinned default-branch commit: `223` unique `.lean` files (`0` `sorry`, `0` custom `axiom` across all `223` files; `168` direct overlaps across `16` repositories, `27` adjacent, `7` false friends, `20` open `WantedExt` stubs, and `1` discharged `WantedExt` redirect). Across our `58` frozen source modules at `joshlf/pnp@5ff62550`, `40/58` contain zero external `https://github.com/...` URLs anywhere in the file (`42/58` contain zero external GitHub URLs in their module headers). Zero precedence claims are made.

| Repository | Pinned Commit | Verified Files | Roles | Header Citations (of 58) | Clusters & Representative Files |
|---|---|---:|---|---:|---|
| `facebookresearch/atlas-lean` | `f9d99453c2` | 76 | 1 discharged-redirect, 55 overlap, 20 wanted-stub | 15/58 | AccSum, AsyncIter, BIBOFIR, CompGeom, CuckooTwoCore, FlowTime, KrylovStab, LCARMQ, OrthogRange, PersistentRetro, PolarNeville, TreapHistory, TreeCutSearch, TrellisPSWF, WaveletScattering: `RetroactiveHistory.lean`, `PartiallyPersistentLinkedStructuresWanted.lean`, `CartesianTree.lean`, `EulerTourTree.lean`, +72 more |
| `cslib-community/complexitylib` | `9e82db3ac2` | 20 | 2 false-friend, 18 overlap | 3/58 | CuckooTwoCore, KrylovStab, OrthogRange, PersistentRetro, PolarNeville, TreapHistory, TreeCutSearch, TrellisPSWF, WaveletScattering: `Basic.lean`, `AVL.lean`, `Balance.lean`, `Get.lean`, +16 more |
| `google-deepmind/formal-papers` | `e40841e338` | 15 | 2 false-friend, 13 overlap | 7/58 | AsyncIter, OrthogRange, PersistentRetro, PolarNeville, TreeCutSearch, TrellisPSWF, WaveletScattering: `SpanningTreePacking.lean`, `TreePacking.lean`, `ApproxMinCut.lean`, `KDTree.lean`, +11 more |
| `LeanPool/lean-pool` | `2683fa215e` | 12 | 1 adjacent, 11 overlap | 0/58 | BIBOFIR, WaveletScattering: `Cascade.lean`, `D4.lean`, `DaubechiesPolynomial.lean`, `FejerRiesz.lean`, +8 more |
| `TauCetiProject/TauCeti` | `f98bd9c3c2` | 10 | 1 adjacent, 1 false-friend, 8 overlap | 0/58 | AccSum, BIBOFIR, CompGeom, PolarNeville, TrellisPSWF: `Format.lean`, `Basic.lean`, `Error.lean`, `NewtonSchulz.lean`, +6 more |
| `google-deepmind/formal-papers-2022` | `d343daaa9e` | 10 | 10 overlap | 0/58 | FlowTime, KrylovStab, LCARMQ, OrthogRange, PolarNeville, TrellisPSWF, WaveletScattering: `RangeMinTree.lean`, `RangeTree2D.lean`, `LittlePreemptive.lean`, `Pseudospectral.lean`, +6 more |
| `google-deepmind/formal-papers-2026` | `74af66e0ef` | 10 | 10 overlap | 0/58 | AccSum, BIBOFIR, KrylovStab, OrthogRange, PolarNeville, TreeCutSearch: `LinkCutTree.lean`, `FractionalCascading.lean`, `KDTree.lean`, `ArnoldiBasics.lean`, +6 more |
| `google-deepmind/formal-papers-2025` | `6ef2753ce1` | 9 | 9 overlap | 0/58 | BIBOFIR, KrylovStab, LCARMQ, OrthogRange, TrellisPSWF: `RMQ.lean`, `RMQMicro.lean`, `RangeTree.lean`, `KrylovSolvers.lean`, +5 more |
| `google-deepmind/formal-papers-2020` | `836e7da9aa` | 8 | 8 overlap | 0/58 | AccSum, BIBOFIR, CompGeom, FlowTime, KrylovStab, PolarNeville: `WSRPT.lean`, `SRPT.lean`, `ConvexHull2D.lean`, `Voronoi.lean`, +4 more |
| `google-deepmind/formal-papers-2023` | `1e0b608323` | 8 | 8 overlap | 0/58 | AccSum, KrylovStab, LCARMQ, OrthogRange, PolarNeville, WaveletScattering: `RMQ.lean`, `RMQCore.lean`, `FractionalCascading.lean`, `KdTree.lean`, +4 more |
| `mahdi-jfri/MinCostFlowAlmostLinear` | `f9954ce0ce` | 6 | 6 overlap | 0/58 | LCARMQ, TreeCutSearch: `Lca.lean`, `AncestorQuery.lean`, `ProgLca.lean`, `ForestCutLink.lean`, +2 more |
| `KyeYongChoo/fyp_scheduling_algorithms` | `eab864c54b` | 5 | 5 overlap | 0/58 | FlowTime: `FCFSConvoy.lean`, `SJFConvoy.lean`, `SRTFConvoy.lean`, `SRTFOptimality.lean`, +1 more |
| `Shilun-Allan-Li/tcslib` | `bd4707b528` | 4 | 2 false-friend, 2 overlap | 0/58 | BIBOFIR, TreeCutSearch: `KargerMinCut.lean`, `KargerMinCutTrace.lean`, `Remez.lean`, `WeightedRemez.lean` |
| `google-deepmind/formal-papers-2021` | `004978f6b3` | 4 | 3 adjacent, 1 overlap | 0/58 | CuckooTwoCore, KrylovStab, TreeCutSearch: `TwoCoreQuotient.lean`, `TwoCoreStaircase.lean`, `TreeMincut.lean`, `TCgKrylov.lean` |
| `openai/math` | `231fff3d84` | 4 | 4 adjacent | 0/58 | BIBOFIR, CompGeom, PolarNeville: `FejerApproximation.lean`, `FejerKernel.lean`, `CompactConvexHullFinite.lean`, `PolarDecomposition.lean` |
| `google-deepmind/formal-papers-2024` | `8c34f76dd2` | 3 | 3 overlap | 0/58 | AccSum, BIBOFIR, KrylovStab: `Pseudospectra.lean`, `FloatingPointModel.lean`, `FejerConvergence.lean` |
| `TheBlankBeyond/mean-busy-date-scheduling` | `de1bfab3f3` | 2 | 2 adjacent | 0/58 | FlowTime: `BenchmarkOptimality.lean`, `TBB.lean` |
| `Tongji708A/verified-secfloat` | `e5c7a158db` | 2 | 2 adjacent | 0/58 | AccSum: `FourTupleFloatRepresentation.lean`, `DynamicRangeVsFixedPoint.lean` |
| `JD-Jones-ASES/graham-lpt-lean` | `c8ed035b40` | 1 | 1 adjacent | 0/58 | FlowTime: `GrahamLPT.lean` |
| `VjekoKovac/lean-binary-fourier` | `d7263e8cda` | 1 | 1 adjacent | 0/58 | BIBOFIR: `BinaryFourier.lean` |
| `andrewcritch/beating-sampling-theorem` | `bd968ef414` | 1 | 1 adjacent | 0/58 | BIBOFIR: `BSP.lean` |
| `burgerge/two-processor-session-scheduling` | `28ee5e0d4d` | 1 | 1 adjacent | 0/58 | FlowTime: `MO124631.lean` |
| `gbid/power-down-scheduling` | `47eaa7460f` | 1 | 1 adjacent | 0/58 | FlowTime: `Augmentation.lean` |
| `joangorting/ainders-l2-makespan-barrier` | `ffcf6a8ed0` | 1 | 1 adjacent | 0/58 | FlowTime: `Stable.lean` |
| `jtraverso/nash-williams-trees` | `101e48847a` | 1 | 1 overlap | 0/58 | TreeCutSearch: `NashWilliams.lean` |
| `lluiseriksson/mimo-fir-channel-mixing-calibration-v2` | `892d5b1c65` | 1 | 1 adjacent | 0/58 | BIBOFIR: `MimoFirCalibration.lean` |
| `mahdi-jfri/WordRam` | `9807ba8397` | 1 | 1 adjacent | 0/58 | OrthogRange: `WordRAM.lean` |
| `msu-alglab/generalized-sorting` | `2c7015a5d8` | 1 | 1 adjacent | 0/58 | CompGeom: `GenSort.lean` |
| `syz51/accretive-matrix-powers-jordan-ncsos` | `570310de47` | 1 | 1 adjacent | 0/58 | KrylovStab: `AccretiveNCSOS.lean` |
| `syz51/matrix-split-dsp-canonical-heun` | `e1fc7d0fac` | 1 | 1 adjacent | 0/58 | PolarNeville: `MatrixSplitDSP.lean` |
| `truth-mines/global-alignment-kernel-psd` | `1fb0d5ee37` | 1 | 1 adjacent | 0/58 | PolarNeville: `GlobalAlignmentKernel.lean` |
| `yingchen066/interval-index-lean` | `24d21f052e` | 1 | 1 adjacent | 0/58 | OrthogRange: `IntervalIndex.lean` |
| `zianyan233/online-parallel-scheduling` | `d3333ba993` | 1 | 1 adjacent | 0/58 | FlowTime: `OnlineParallelScheduling.lean` |

---

## 8. Section-by-Section Claim-to-Declaration Mapping (`main.tex` to `PNP/*.lean`)


### 8.1 `PersistentRetro` (24 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `DSST89NodeCopyingAndFatNodeCore` | `PartiallyPersistentLinkedStructures.partiallyPersistentRepresentation` | def | L790 | `propext`, `Classical.choice`, `Quot.sound` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89FullSplitCap_eq_two_mul` | thm | L1214 | `propext` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89_full_split_space_amortized` | thm | L1394 | `propext`, `Classical.choice`, `Quot.sound` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89_full_split_time_amortized` | thm | L1426 | `propext`, `Classical.choice`, `Quot.sound` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89_full_split_below_threshold_counterexample` | thm | L1459 | `propext`, `Quot.sound` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89_star_hub_unbounded_in_degree_counterexample` | thm | L1586 | `propext`, `Classical.choice`, `Quot.sound` |
| `DSST89NodeCopyingAndFatNodeCore` | `dsst89_concrete_parameter_witnesses` | thm | L1658 | `propext` |
| `Dietz89PersistentArrayAndConfluentCore` | `ds87_two_level_o1_amortized_om` | thm | L290 | `propext`, `Classical.choice`, `Quot.sound` |
| `Dietz89PersistentArrayAndConfluentCore` | `dietz89_bracket_reduction` | thm | L420 | `propext` |
| `Dietz89PersistentArrayAndConfluentCore` | `dietz89_fully_persistent_array_theorem` | thm | L555 | `propext`, `Classical.choice`, `Quot.sound` |
| `Dietz89PersistentArrayAndConfluentCore` | `dietz96_sorted_set_linear_space_theorem` | thm | L630 | `propext`, `Classical.choice`, `Quot.sound` |
| `Dietz89PersistentArrayAndConfluentCore` | `fiat_kaplan_self_meld_exp_blowup` | thm | L763 | `propext`, `Classical.choice`, `Quot.sound` |
| `Dietz89PersistentArrayAndConfluentCore` | `fiat_kaplan_effective_depth_bound` | thm | L805 | `propext`, `Classical.choice`, `Quot.sound` |
| `Dietz89PersistentArrayAndConfluentCore` | `cil12_confluent_persistence_bound` | thm | L832 | `propext`, `Classical.choice`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `naive_replay_linear_cost_lb` | thm | L90 | `propext`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `queue_state_eq_enqueues_drop_dequeues` | thm | L292 | `propext`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `dil07_pq_deleteMin_exact` | thm | L553 | `propext`, `Classical.choice`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `dil07_bridge_chain_bound` | thm | L628 | `propext`, `Classical.choice`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `dil07_strictly_beats_naive_replay` | thm | L779 | `propext`, `Classical.choice`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `dil07_partial_to_full_checkpointing` | thm | L826 | `propext`, `Classical.choice`, `Quot.sound` |
| `DIL07RetroactiveBridgeAndCheckpointingCore` | `pippenger97_pure_vs_impure_lisp_separation` | thm | L940 | `propext`, `Classical.choice`, `Quot.sound` |
| `PersistentAndRetroactiveStructuresAtlas` | `confluentDAGToSLP_varLen_eq_pathCount` | thm | L310 | `propext`, `Classical.choice`, `Quot.sound` |
| `PersistentAndRetroactiveStructuresAtlas` | `ncStoreToHeap_disj_fresh` | thm | L422 | `propext` |
| `PersistentAndRetroactiveStructuresAtlas` | `persistent_and_retroactive_unconditional_core` | thm | L474 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.2 `LCARMQ` (11 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `HarelTarjan84SchieberVishkin88LCACore` | `Tree.lowest_common_ancestor_of_depth_minimum` | thm | L1001 | `propext`, `Classical.choice`, `Quot.sound` |
| `HarelTarjan84SchieberVishkin88LCACore` | `Tree.findSubtree_spec` | thm | L1822 | `propext`, `Classical.choice`, `Quot.sound` |
| `HarelTarjan84SchieberVishkin88LCACore` | `Tree.mem_sub_iff_in_pre_interval` | thm | L1935 | `propext`, `Classical.choice`, `Quot.sound` |
| `HarelTarjan84SchieberVishkin88LCACore` | `Tree.mem_rootPath_iff_inSubtree` | thm | L2063 | `propext`, `Classical.choice`, `Quot.sound` |
| `HarelTarjan84SchieberVishkin88LCACore` | `Tree.alphaAck_concrete_bounds` | thm | L3089 | `propext`, `Classical.choice`, `Quot.sound` |
| `BenderFarachColton00PlusMinusRMQCore` | `gbt84_cartesian_equivalence` | thm | L662 | `propext`, `Classical.choice`, `Quot.sound` |
| `BenderFarachColton00PlusMinusRMQCore` | `bfc_linear_preprocessing_bound` | thm | L1868 | `propext`, `Classical.choice`, `Quot.sound` |
| `FischerHeun11SuccinctRMQTheorem` | `rmqEquiv_iff_cartesian_eq` | thm | L281 | `propext`, `Classical.choice`, `Quot.sound` |
| `FischerHeun11SuccinctRMQTheorem` | `four_mul_add_one_mul_centralBinom_sq` | thm | L353 | `propext`, `Classical.choice`, `Quot.sound` |
| `FischerHeun11SuccinctRMQTheorem` | `fh11_catalan_lower_bound` | thm | L383 | `propext`, `Classical.choice`, `Quot.sound` |
| `FischerHeun11SuccinctRMQTheorem` | `fhQuery_array_free_exact` | thm | L1378 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.3 `TreapHistory` (11 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `SeidelAragon96TreapLawAndDepthCore` | `key_tree_law_and_expected_depth` | thm | L3103 | `propext`, `Classical.choice`, `Quot.sound` |
| `SeidelAragon96TreapLawAndDepthCore` | `skewTreap_valid` | thm | L3334 | `propext`, `Quot.sound` |
| `SeidelAragon96TreapLawAndDepthCore` | `skewTreap_edgeDepth_linear` | thm | L3352 | `propext`, `Classical.choice`, `Quot.sound` |
| `SeidelAragon96TreapLawAndDepthCore` | `rotationWorstTreap_root_rotationCost` | thm | L3395 | `propext` |
| `BlellochReidMiller98ParallelTreapCore` | `TreapSet.valid_treapUnion` | thm | L910 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlellochReidMiller98ParallelTreapCore` | `TreapSet.valid_treapInter` | thm | L1081 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlellochReidMiller98ParallelTreapCore` | `TreapSet.valid_treapDiff` | thm | L1248 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlellochReidMiller98ParallelTreapCore` | `parallelSetOp_sublinear_separation` | thm | L1544 | `propext`, `Classical.choice`, `Quot.sound` |
| `NaorTeague01HistoryIndepAndUniqueRepCore` | `snyder77_bst_sqrt_lower_bound` | thm | L1287 | `propext`, `Classical.choice`, `Quot.sound` |
| `NaorTeague01HistoryIndepAndUniqueRepCore` | `anderssonOttmann95_upper_bound_construction` | thm | L763 | `propext`, `Classical.choice`, `Quot.sound` |
| `NaorTeague01HistoryIndepAndUniqueRepCore` | `micciancio97_oblivious_vs_adaptive_separation` | thm | L1387 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.4 `CuckooTwoCore` (10 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `PaghRodlerSharpLoadAndStashCore` | `subcritical_comp_union_tail` | thm | L1722 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaghRodlerSharpLoadAndStashCore` | `kmw10_stash_convention_equiv` | thm | L2019 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaghRodlerSharpLoadAndStashCore` | `pagh_rodler_dm03_sharp_phase_transition` | thm | L3467 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaghRodlerSharpLoadAndStashCore` | `dm03_subcritical_branching_dual` | thm | L2095 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaghRodlerSharpLoadAndStashCore` | `pitman_labeled_tree_lb` | thm | L2637 | `propext`, `Classical.choice`, `Quot.sound` |
| `KAryCuckooTwoCoreOrientabilityCore` | `peelLoadCurve_one_sub_exp` | thm | L474 | `propext`, `Classical.choice`, `Quot.sound` |
| `KAryCuckooTwoCoreOrientabilityCore` | `orientCurve_one_sub_exp` | thm | L1144 | `propext`, `Classical.choice`, `Quot.sound` |
| `KAryCuckooTwoCoreOrientabilityCore` | `kary_peel_vs_orient_separation` | thm | L1663 | `propext`, `Classical.choice`, `Quot.sound` |
| `BucketizedCuckooAndF2RetrievalCore` | `bucketOrientableSub_iff_hall` | thm | L105 | `propext`, `Classical.choice`, `Quot.sound` |
| `BucketizedCuckooAndF2RetrievalCore` | `retrieval_space_pigeonhole_lb` | thm | L1201 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.5 `TreeCutSearch` (10 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Karger00GMW24TwoRespectingCutCore` | `treeCut_characterization` | thm | L364 | `propext`, `Classical.choice`, `Quot.sound` |
| `Karger00GMW24TwoRespectingCutCore` | `karger00_mwu_packing_convergence` | thm | L1539 | `propext`, `Classical.choice`, `Quot.sound` |
| `Karger00GMW24TwoRespectingCutCore` | `cut_submodular_identity` | thm | L1645 | `propext`, `Classical.choice`, `Quot.sound` |
| `Karger00GMW24TwoRespectingCutCore` | `mn20_submatrix_entry_from_cut_queries` | thm | L2956 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCIK23OnakParys06TreeSearchCore` | `SearchTreesOnTrees.searchTreesOnTrees` | def | L2703 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCIK23OnakParys06TreeSearchCore` | `onakParys06_greedy_visible_rank_optimal` | thm | L3419 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCIK23OnakParys06TreeSearchCore` | `schaffer89_bcik23_op06_separation` | thm | L3489 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeContractionTwoRespectingBridgeCore` | `tutte_doubleEdges_karger_invariance` | thm | L208 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeContractionTwoRespectingBridgeCore` | `weightedToFlowGraph_boundary_eq_cutSetVal` | thm | L295 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeContractionTwoRespectingBridgeCore` | `monge_submodular_iff_krv_boundary_submodular` | thm | L340 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.6 `CompGeom` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `KS86Chan96OutputSensitiveHullCore` | `chan96_tangents_logarithmic_orientation_tests` | thm | L2611 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `ks86_fixed_h_compTree_lb` | thm | L3072 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `ks86_median_via_bfprt` | thm | L2786 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `ks86_mbc_work_le` | thm | L2988 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `chan96_repeated_squaring_work_le` | thm | L3308 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `chan96_naive_doubling_cost_ge` | thm | L3323 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `chan96_3d_dobkin_kirkpatrick_work_le` | thm | L3361 | `propext`, `Classical.choice`, `Quot.sound` |
| `KS86Chan96OutputSensitiveHullCore` | `planarConvexHull_of_ks86_and_chan96` | thm | L3387 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `yao81_linear_tree_impossibility` | thm | L1532 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `lubiw_racz91_unconditional_linear_alignment_filter_lb` | thm | L1153 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `lubiw_racz91_integer_distinctness_lb_of_interface` | thm | L1134 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao81LubiwRacz91GeomDecisionTreeLBCore` | `yao81_quadratic_hull_lb_of_milnorThom` | thm | L1657 | `propext`, `Classical.choice`, `Quot.sound` |
| `Chazelle91PolygonTriangSweepLineTheorem` | `diagonalAndTriangulationDefinitions` | def | L132 | `propext`, `Classical.choice`, `Quot.sound` |
| `Chazelle91PolygonTriangSweepLineTheorem` | `BentleyOttmann.bentleyOttmann_referenceSweep` | thm | L3373 | `propext`, `Classical.choice`, `Quot.sound` |
| `Chazelle91PolygonTriangSweepLineTheorem` | `chazelle91_linear_visibility_triangulation_bound` | thm | L544 | `propext`, `Quot.sound` |
| `Chazelle91PolygonTriangSweepLineTheorem` | `chazelle_edelsbrunner92_work_and_space` | thm | L3478 | `propext`, `Classical.choice`, `Quot.sound` |
| `Chazelle91PolygonTriangSweepLineTheorem` | `balaban95_optimal_time_linear_space` | thm | L3492 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.7 `OrthogRange` (15 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Bentley75LeeWong77KdTreeLBCore` | `bentley75_kdBuild_perm_and_space` | thm | L466 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bentley75LeeWong77KdTreeLBCore` | `bentley75_kdReport_iff` | thm | L575 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bentley75LeeWong77KdTreeLBCore` | `bentley75_1d_kdReport_work_log` | thm | L1458 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bentley75LeeWong77KdTreeLBCore` | `splitOnly_duplicate_exactQuery_sqrt_collapse` | thm | L862 | `propext`, `Classical.choice`, `Quot.sound` |
| `Willard85Chazelle88RangeCascadingCore` | `lueker78_canonical_decomposition_correct` | thm | L213 | `propext`, `Classical.choice`, `Quot.sound` |
| `Willard85Chazelle88RangeCascadingCore` | `willard85_layered_query_upper` | thm | L715 | `propext`, `Classical.choice`, `Quot.sound` |
| `Willard85Chazelle88RangeCascadingCore` | `chazelle86_3sided_pst_correct` | thm | L797 | `propext`, `Classical.choice`, `Quot.sound` |
| `Willard85Chazelle88RangeCascadingCore` | `chazelle88_2d_counting_linear_space` | thm | L964 | `propext`, `Classical.choice`, `Quot.sound` |
| `Willard85Chazelle88RangeCascadingCore` | `chazelle88_2d_reporting_tradeoffs` | thm | L1172 | `propext`, `Classical.choice`, `Quot.sound` |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `patrascu07_chronogram_epoch_partition` | thm | L2459 | `propext`, `Classical.choice`, `Quot.sound` |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `patrascu07_dynamic_group_omega_log_sq` | thm | L2495 | `propext`, `Classical.choice`, `Quot.sound` |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `aal10_pointer_machine_query_lb` | thm | L2830 | `propext`, `Classical.choice`, `Quot.sound` |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `aal09_3d_pointer_machine_optimal` | thm | L3046 | `propext`, `Classical.choice`, `Quot.sound` |
| `Patrascu07AAL10OrthogRangeLBTheorem` | `aal10_dimension_threshold_dichotomy` | thm | L3139 | `propext`, `Classical.choice`, `Quot.sound` |
| `OrthogonalRangeAndKdTreeLBAtlas` | `kd_trees_range_trees_and_lb_synthesis` | thm | L407 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.8 `FlowTime` (21 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `MultiprocessorSRPTFlowTimeCore` | `single_machine_srpt_optimal_contrast` | thm | L497 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lr07_m2_srpt_break` | thm | L633 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lr07_srpt_logP_upper` | thm | L2009 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lr07_srpt_log_n_div_m_upper` | thm | L2092 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lr07_srpt_log_min_upper` | thm | L2181 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `preemptive_unit_density_lb` | thm | L2846 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lllrk84_3sat_to_pwcr_strong_np_complete` | thm | L3177 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiprocessorSRPTFlowTimeCore` | `lllrk84_3sat_to_pptf_strong_np_complete` | thm | L3488 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `mpt94_deterministic_nonclairvoyant_omega_n_cbrt` | thm | L874 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `mpt94_k12_periodic_witness` | thm | L813 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `kp00_setf_pointwise_alive_bound` | thm | L1341 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `kp00_setf_resource_augmentation` | thm | L1696 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `pstw02_srpt_one_competitive` | thm | L2724 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `pstw02_speed_threshold_tight` | thm | L2793 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpeedAugmentationAndNonClairvoyantCore` | `bl04_geometric_hazard_bound` | thm | L2838 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `hdf_fractional_optimal` | thm | L335 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `blmsp06_hdf1_blowup_general` | thm | L1280 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `blmsp06_p40_hdf1_witness` | thm | L1551 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `blmsp06_hdf_speed_augmentation` | thm | L1749 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `blmsp06_p40_hdf32_collapse` | thm | L1823 | `propext`, `Classical.choice`, `Quot.sound` |
| `WeightedFlowTimeCompetitiveBarriersCore` | `bc09_speed_one_omega_one_impossibility` | thm | L1226 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.9 `AsyncIter` (15 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BertsekasAsyncBoxConvergenceCore` | `totallyAsynchronousIterationModel` | def | L147 | `propext`, `Classical.choice`, `Quot.sound` |
| `BertsekasAsyncBoxConvergenceCore` | `bertsekas_stage_time_sequence` | thm | L651 | `propext`, `Classical.choice`, `Quot.sound` |
| `BertsekasAsyncBoxConvergenceCore` | `bertsekas83_totally_asynchronous_convergence` | thm | L683 | `propext`, `Classical.choice`, `Quot.sound` |
| `BertsekasAsyncBoxConvergenceCore` | `bertsekas83_discrete_box_convergence` | thm | L743 | `propext`, `Classical.choice`, `Quot.sound` |
| `BertsekasAsyncBoxConvergenceCore` | `bertsekas83_weighted_max_contraction_continuous` | thm | L870 | `propext`, `Classical.choice`, `Quot.sound` |
| `BertsekasAsyncBoxConvergenceCore` | `bertsekas83_euclidean_contraction_async_divergence` | thm | L1075 | `propext`, `Classical.choice`, `Quot.sound` |
| `ChazanMirankerChaoticSpectralCore` | `chazanMiranker69_sufficiency` | thm | L791 | `propext`, `Classical.choice`, `Quot.sound` |
| `ChazanMirankerChaoticSpectralCore` | `chazanMiranker69_necessity_divergence` | thm | L932 | `propext`, `Classical.choice`, `Quot.sound` |
| `ChazanMirankerChaoticSpectralCore` | `chazanMiranker69_chaotic_relaxation_iff` | thm | L1101 | `propext`, `Classical.choice`, `Quot.sound` |
| `ChazanMirankerChaoticSpectralCore` | `chazanMiranker69_rho_eq_one_boundary_witness` | thm | L1132 | `propext`, `Classical.choice`, `Quot.sound` |
| `ChazanMirankerChaoticSpectralCore` | `baudet78_p_contraction_convergence` | thm | L1227 | `propext`, `Classical.choice`, `Quot.sound` |
| `FrommerSzyldMultisplittingAsyncAtlas` | `frommerSzyld00_weak_regular_m_matrix_convergence` | thm | L374 | `propext`, `Classical.choice`, `Quot.sound` |
| `FrommerSzyldMultisplittingAsyncAtlas` | `frommerSzyld00_h_matrix_jacobi_convergence` | thm | L448 | `propext`, `Classical.choice`, `Quot.sound` |
| `FrommerSzyldMultisplittingAsyncAtlas` | `ekn92_totally_async_nonlinear_paracontraction_convergence` | thm | L674 | `propext`, `Classical.choice`, `Quot.sound` |
| `FrommerSzyldMultisplittingAsyncAtlas` | `condon_ssg_totally_asynchronous_value_iteration_converges` | thm | L1000 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.10 `KrylovStab` (19 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `FaberManteuffelShortRecurrenceBarrierCore` | `hasBandwidthArnoldi_of_adjoint_in_span` | thm | L188 | `propext`, `Classical.choice`, `Quot.sound` |
| `FaberManteuffelShortRecurrenceBarrierCore` | `faberManteuffel_obstruction_witnesses` | thm | L812 | `propext`, `Classical.choice`, `Quot.sound` |
| `FaberManteuffelShortRecurrenceBarrierCore` | `isLeast_norm_sub_gmresIterate` | thm | L908 | `propext`, `Classical.choice`, `Quot.sound` |
| `FaberManteuffelShortRecurrenceBarrierCore` | `cgnrIter_sub_mem_normalKrylov` | thm | L1057 | `propext`, `Classical.choice`, `Quot.sound` |
| `FaberManteuffelShortRecurrenceBarrierCore` | `nrt92_three_way_solver_separation` | thm | L1309 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `paige_1976_ritz_orthogonality_loss_theorem` | thm | L648 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `paige_single_step_orthogonality_bound` | thm | L1168 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `paige_greenbaum_ritz_eigenvalue_proximity` | thm | L1234 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `greenbaum_exact_arithmetic_cluster_equivalence` | thm | L1424 | `propext`, `Classical.choice`, `Quot.sound` |
| `PaigeGreenbaumFinitePrecisionLanczosCore` | `greenbaum_cluster_chebyshev_bound` | thm | L1878 | `propext`, `Classical.choice`, `Quot.sound` |
| `KreissSmallPowerAndIrreducibleTheorem` | `matrix_resolvent_le_of_power_bounded` | thm | L1220 | `propext`, `Classical.choice`, `Quot.sound` |
| `KreissSmallPowerAndIrreducibleTheorem` | `kreiss_upper_spijker_power_bound` | thm | L1612 | `propext`, `Classical.choice`, `Quot.sound` |
| `KreissSmallPowerAndIrreducibleTheorem` | `matrix_pow_le_of_resolvent_bound` | thm | L2013 | `propext`, `Classical.choice`, `Quot.sound` |
| `KreissSmallPowerAndIrreducibleTheorem` | `isSupportIrreducible_iff_no_permuted_zero_lower_block` | thm | L2244 | `propext`, `Classical.choice`, `Quot.sound` |
| `KrylovStabilityAndResolventAtlas` | `discharged_wanted_kreiss_two_branch` | thm | L74 | `propext`, `Classical.choice`, `Quot.sound` |
| `KrylovStabilityAndResolventAtlas` | `discharged_wanted_irreducible_permutation_equivalence` | thm | L86 | `propext`, `Classical.choice`, `Quot.sound` |
| `KrylovStabilityAndResolventAtlas` | `discreteKreiss_two_sided_sandwich` | thm | L128 | `propext`, `Classical.choice`, `Quot.sound` |
| `KrylovStabilityAndResolventAtlas` | `pseudospectrum_perturbation_and_normal_equivalence` | thm | L208 | `propext`, `Classical.choice`, `Quot.sound` |
| `KrylovStabilityAndResolventAtlas` | `continuous_kreiss_resolvent_euler_and_normal_exp` | thm | L557 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.11 `AccSum` (14 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ShewchukExpansionArithmeticCore` | `fl_sub_eq_sub` | thm | L585 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShewchukExpansionArithmeticCore` | `fastTwoSum_exact` | thm | L858 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShewchukExpansionArithmeticCore` | `twoSum_exact` | thm | L880 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShewchukExpansionArithmeticCore` | `shewchuk_concrete_witness` | thm | L2553 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `abs_nearest_roundoff_le_min_and_isFloat` | thm | L78 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `sumK_error_bound` | thm | L743 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `twoProd_exact` | thm | L857 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `dotK_error_bound` | thm | L976 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `neumaierSum_error_bound` | thm | L1095 | `propext`, `Classical.choice`, `Quot.sound` |
| `PriestAndSumKVectorTransformCore` | `kahan_fails_neumaier_exact_witness` | thm | L1272 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccSumFaithfulSummationAtlas` | `extractVector_exact_spec` | thm | L665 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccSumFaithfulSummationAtlas` | `accSum_faithful_of_four_n_u_le_one` | thm | L1250 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccSumFaithfulSummationAtlas` | `accSum_general_four_n_u_faithful` | thm | L1391 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccSumFaithfulSummationAtlas` | `f1_guard_necessity_separation` | thm | L1496 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.12 `PolarNeville` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `KenneyLaubScaledPolarIterationCore` | `bjorckBowie_cubic_defect` | thm | L468 | `propext`, `Classical.choice`, `Quot.sound` |
| `KenneyLaubScaledPolarIterationCore` | `bjorckBowie_order_p_error_bounds` | thm | L549 | `propext`, `Classical.choice`, `Quot.sound` |
| `KenneyLaubScaledPolarIterationCore` | `newtonSchulz_stability_boundary` | thm | L699 | `propext`, `Classical.choice`, `Quot.sound` |
| `KenneyLaubScaledPolarIterationCore` | `higham_optimal_spectral_scaling` | thm | L954 | `propext`, `Classical.choice`, `Quot.sound` |
| `QDWHZolotarevPolarBoundsCore` | `qdwh_strict_progress` | thm | L765 | `propext`, `Classical.choice`, `Quot.sound` |
| `QDWHZolotarevPolarBoundsCore` | `qdwh_six_step_double_precision_convergence` | thm | L808 | `propext`, `Classical.choice`, `Quot.sound` |
| `QDWHZolotarevPolarBoundsCore` | `qdwh_qr_eq_dwhMat` | thm | L893 | `propext`, `Classical.choice`, `Quot.sound` |
| `QDWHZolotarevPolarBoundsCore` | `qdwh_qr_condition_sqrt_advantage` | thm | L975 | `propext`, `Classical.choice`, `Quot.sound` |
| `QDWHZolotarevPolarBoundsCore` | `qdwh_matrix_six_step_convergence` | thm | L1090 | `propext`, `Classical.choice`, `Quot.sound` |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `fitzGeraldHorn_dim2` | thm | L311 | `propext`, `Classical.choice`, `Quot.sound` |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `fitzGeraldHorn_sufficiency` | thm | L393 | `propext`, `Classical.choice`, `Quot.sound` |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `fitzGeraldHorn_necessity` | thm | L1035 | `propext`, `Classical.choice`, `Quot.sound` |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `fitzGeraldHorn_complete_threshold` | thm | L1111 | `propext`, `Classical.choice`, `Quot.sound` |
| `FitzGeraldHornEntrywisePSDPowerTheorem` | `fitzGeraldHorn_concrete_3x3_sqrt_counterexample` | thm | L1072 | `propext`, `Classical.choice`, `Quot.sound` |
| `GascaPenaNevilleTotalPositivityTheorem` | `hasPositiveMinors_of_neville_lift` | thm | L943 | `propext`, `Classical.choice`, `Quot.sound` |
| `GascaPenaNevilleTotalPositivityTheorem` | `hasPositiveMinors_iff_initial_minors_pos` | thm | L1028 | `propext`, `Classical.choice`, `Quot.sound` |
| `GascaPenaNevilleTotalPositivityTheorem` | `neville_tp_ldu_factorization` | thm | L1056 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.13 `TrellisPSWF` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ForneyViterbiConvolutionalMLSDCore` | `conv75_transfer_function_exact` | thm | L1022 | `propext`, `Classical.choice`, `Quot.sound` |
| `ForneyViterbiConvolutionalMLSDCore` | `bsc_pairwise_bhattacharyya_bound` | thm | L1098 | `propext`, `Classical.choice`, `Quot.sound` |
| `ForneyViterbiConvolutionalMLSDCore` | `viterbi67_bsc_union_bound` | thm | L1171 | `propext`, `Classical.choice`, `Quot.sound` |
| `ForneyViterbiConvolutionalMLSDCore` | `hmm_viterbi_deduction` | thm | L1238 | `propext`, `Classical.choice`, `Quot.sound` |
| `ForneyViterbiConvolutionalMLSDCore` | `posterior_viterbi_deduction` | thm | L1283 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCJRSymbolAPPAndWolfTrellisTheorem` | `wolf78_live_states_card_mul_past_future` | thm | L1085 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCJRSymbolAPPAndWolfTrellisTheorem` | `wolf78_state_complexity_le_min` | thm | L1175 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCJRSymbolAPPAndWolfTrellisTheorem` | `wolf78_permutation_complexity_gap` | thm | L1274 | `propext`, `Classical.choice`, `Quot.sound` |
| `DonohoStarkMissingBandL1RecoveryCore` | `donohoStark89_l1_stable_noisy_recovery` | thm | L636 | `propext`, `Classical.choice`, `Quot.sound` |
| `DonohoStarkMissingBandL1RecoveryCore` | `donohoStark89_dual_missing_time_recovery` | thm | L740 | `propext`, `Classical.choice`, `Quot.sound` |
| `DonohoStarkMissingBandL1RecoveryCore` | `donohoStark89_zmod9_picket_fence_failure` | thm | L855 | `propext`, `Classical.choice`, `Quot.sound` |
| `DonohoStarkMissingBandL1RecoveryCore` | `donohoStark89_zmod4_equality_boundary` | thm | L920 | `propext`, `Classical.choice`, `Quot.sound` |
| `DonohoStarkMissingBandL1RecoveryCore` | `donohoStark89_almt_nsp_bridge` | thm | L1061 | `propext`, `Classical.choice`, `Quot.sound` |
| `SlepianLandauPollakPSWFDimensionCore` | `slepianPollak61_L_commutes_F_and_K` | thm | L679 | `propext`, `Classical.choice`, `Quot.sound` |
| `SlepianLandauPollakPSWFDimensionCore` | `landauPollak61_angle_uncertainty_curve` | thm | L854 | `propext`, `Classical.choice`, `Quot.sound` |
| `SlepianLandauPollakPSWFDimensionCore` | `landauPollak62_eigenvalue_plunge` | thm | L979 | `propext`, `Classical.choice`, `Quot.sound` |
| `SlepianLandauPollakPSWFDimensionCore` | `landauPollak62_kolmogorov_n_width_exact` | thm | L1051 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.14 `BIBOFIR` (23 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `VetterliKovacevicBIBOConvolutionCore` | `integrable_kernel_bounded_signal_convolution` | thm | L312 | `propext`, `Classical.choice`, `Quot.sound` |
| `VetterliKovacevicBIBOConvolutionCore` | `discrete_bibo_forward` | thm | L512 | `propext`, `Classical.choice`, `Quot.sound` |
| `VetterliKovacevicBIBOConvolutionCore` | `discrete_bibo_sharp_norm` | thm | L539 | `propext`, `Classical.choice`, `Quot.sound` |
| `VetterliKovacevicBIBOConvolutionCore` | `discrete_bibo_iff_summable` | thm | L567 | `propext`, `Classical.choice`, `Quot.sound` |
| `VetterliKovacevicBIBOConvolutionCore` | `fir_bibo_stable_and_sharp_gain` | thm | L616 | `propext`, `Classical.choice`, `Quot.sound` |
| `VetterliKovacevicBIBOConvolutionCore` | `witness_three_tap_fir_bibo_gain` | thm | L629 | `propext`, `Classical.choice`, `Quot.sound` |
| `FejerRealLineL1FourierCore` | `integral_fejerKernel` | thm | L419 | `propext`, `Classical.choice`, `Quot.sound` |
| `FejerRealLineL1FourierCore` | `fejerMean_eq_convolution` | thm | L526 | `propext`, `Classical.choice`, `Quot.sound` |
| `FejerRealLineL1FourierCore` | `tendsto_eLpNorm_approxIdentity_sub` | thm | L599 | `propext`, `Classical.choice`, `Quot.sound` |
| `FejerRealLineL1FourierCore` | `tendsto_eLpNorm_sub_fejerMean` | thm | L742 | `propext`, `Classical.choice`, `Quot.sound` |
| `FejerRealLineL1FourierCore` | `wiener32_tauberian_bounded` | thm | L2145 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandauMultiBandSamplingDensityCore` | `multiband_tail_sampling_bound` | thm | L2506 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandauMultiBandSamplingDensityCore` | `landau67_multiband_sampling_density` | thm | L2806 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandauMultiBandSamplingDensityCore` | `landau67_multiband_interpolation_density` | thm | L3106 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandauMultiBandSamplingDensityCore` | `landau67_multiband_riesz_density_eq` | thm | L3424 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandauMultiBandSamplingDensityCore` | `witness_multiband_subnyquist_density` | thm | L3441 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `delavallee_poussin_pointwise_lb` | thm | L1461 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `delavallee_poussin_dual_measure_lb` | thm | L1512 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_alternation_suff_and_unique` | thm | L1550 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_alternation_necessary` | thm | L1915 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_extremum_count_bound` | thm | L2512 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_markov_transition_degree_lb` | thm | L2776 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParksMcClellanEquirippleFIRTheorem` | `parksMcClellan_signal_processing_quad_synthesis` | thm | L2858 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.15 `WaveletScattering` (21 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `MallatScatteringEnergyAndDeformationCore` | `tsum_lintegral_windowedScattering_eq` | thm | L1887 | `propext`, `Quot.sound`, `Classical.choice` |
| `MallatScatteringEnergyAndDeformationCore` | `angularFourierL2_translateSig_sub` | thm | L868 | `propext`, `Quot.sound`, `Classical.choice` |
| `MallatScatteringEnergyAndDeformationCore` | `windowedScattering_lipschitz_deformation` | thm | L3363 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `daubechies_bezout_identity` | thm | L300 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `daubechiesTrigNormSq_qmf` | thm | L424 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `daubechiesTrigNormSq_order_two_mul_zero_at_pi` | thm | L654 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `d4ScalingFilter_qmf` | thm | L1494 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `d4_modulationMatrix_unitary` | thm | L2821 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `mallat_l2_qmf_of_orthonormal_translates` | thm | L2464 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `qmfModulationMatrix_unitary_iff` | thm | L2553 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `cubicBSplineFourier_zero` | thm | L2867 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `cubicBSpline_sinc4_admissibility_bracket` | thm | L2901 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `cubicBSplineGram_riesz_lower_bound` | thm | L3016 | `propext`, `Quot.sound`, `Classical.choice` |
| `DaubechiesCompactWaveletBezoutCore` | `battleLemarieLowPass_qmf_and_unitary` | thm | L3132 | `propext`, `Quot.sound`, `Classical.choice` |
| `LawtonTransferOperatorOrthonormalityCore` | `lawton_orthonormal_of_simple_of_integral_one` | thm | L2194 | `propext`, `Quot.sound`, `Classical.choice` |
| `LawtonTransferOperatorOrthonormalityCore` | `lawton_simple_of_orthonormal` | thm | L2510 | `propext`, `Quot.sound`, `Classical.choice` |
| `LawtonTransferOperatorOrthonormalityCore` | `lawton_orthonormality_iff_simple` | thm | L2529 | `propext`, `Quot.sound`, `Classical.choice` |
| `LawtonTransferOperatorOrthonormalityCore` | `cohen3_lawtonTransfer_fixes_boxAutocorr` | thm | L3471 | `propext`, `Quot.sound`, `Classical.choice` |
| `VaidyanathanParaunitaryLatticeTheorem` | `dvn88_householder_factorization_completeness` | thm | L1855 | `propext`, `Classical.choice`, `Quot.sound` |
| `VaidyanathanParaunitaryLatticeTheorem` | `vaidyanathan_householder_lattice_iff` | thm | L1963 | `propext`, `Classical.choice`, `Quot.sound` |
| `VaidyanathanParaunitaryLatticeTheorem` | `toLaurentMat_causalSynthesis` | thm | L1984 | `propext`, `Classical.choice`, `Quot.sound` |
