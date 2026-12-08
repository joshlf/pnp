# Artifact Map for `queueing-routing-caching-and-percolation-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

This document maps every technical claim, theorem, structure, counterexample witness, `WantedExt` discharge, and cross-module link in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (pinned public mirror commit `2ebc29e10b5633d66b7b7ae2a555384edc77e72a`; all 60 source files verified with `0` source drift and `60/60` Lake build-trace text-hash agreement).

All 60 modules (15 four-module clusters across 4 thematic tracks) were kernel-audited in Lean 4.34.0 `CoreM` via native `Lean.collectAxioms` and `!Lean.isNoncomputable` over precompiled `.olean` artifacts (`362,616,640` bytes / `345.82` MiB), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), **zero `native_decide` calls**, and **zero `maxHeartbeats` overrides**. Totals count `16,489` owned declarations (`= raw`, `0` cross-module duplicates under `env.getModuleIdxFor?`), `102,097` POSIX `wc -l` lines (`102,098` physical lines, since `OnlineSetCoverDerandAndSteinerNetworkTheorem.lean` has no trailing newline), and `86,319` logical lines outside comments.


---

## 1. Cluster and Track Summary (Native `CoreM` Metrics)

| Track / Cluster (`PNP/`) | Primary Literature Coverage | Files | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Zero-Mathlib | `.olean` (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `TwoChoices` | ABKU '99 / Mitzenmacher '01 / Voecking '03 / BCSV '06 / LM '06 / PTW '15 | 4 | 8,110 | 6,984 | 741 | 720 | 75 | 337 | 404 | 724 | 17 (17/0) | 1/4 | 21.12 |
| `SamplePathPASTA` | Little '61 / Brumelle '71 / Stidham '74 / DB '78 / HS '80 / Wolff '82 / GW '89 / MW '90 / Miyazawa '94 | 4 | 4,446 | 3,568 | 445 | 429 | 0 | 101 | 344 | 419 | 26 (26/0) | 1/4 | 7.70 |
| `ProductForm` | Burke '56 / Jackson '57/'63 / Reich '57 / GN '67 / Buzen '73 / BCMP '75 / Kelly '75/'76 / Schassberger '77/'78 / RL '80 / Walrand '83 / Whittle '85 | 4 | 6,348 | 5,442 | 1,212 | 802 | 117 | 453 | 759 | 1,200 | 12 (4/8) | 1/4 | 14.94 |
| `HeavyTraffic` | GMR '02 / Stolyar '04 / GNT '06 / ES '12 / SW '12 / BDF '16 / MS '16 / EG '18 / MBvLW '18 | 4 | 5,219 | 4,247 | 385 | 328 | 24 | 142 | 243 | 368 | 17 (17/0) | 1/4 | 14.90 |
| `ExactSampling` | Loynes '62 / PW '96/'98 / Fill '98 / FT '98 / MG '98 / DF '99 / HN '99 / FMMR '00 / Wilson '00 | 4 | 4,351 | 3,418 | 484 | 407 | 119 | 228 | 256 | 484 | 0 (0/0) | 1/4 | 7.85 |
| *Track 1 Subtotal (5 clusters, 20 modules)* |  | 20 | 28,474 | 23,659 | 3,267 | 2,686 | 335 | 1,261 | 2,006 | 3,195 | 72 (64/8) | 5/20 | 66.51 |
| `CVRP` | DR '59 / HRK '85 / AG '87/'90 / LLM '91 / HK '98 / BDO '06 / BTV '23 / JS '23 / MZ '23/'25 / FMRS '25 | 4 | 6,048 | 4,946 | 785 | 755 | 94 | 420 | 365 | 784 | 1 (1/0) | 1/4 | 13.60 |
| `PCSTkMST` | GLV '87 / BGSLW '93 / CRW '04 / Garg '05 / BCKLMM '07 / FFFP '07 / ABHK '11 / CKP '12 / BMWW '23 / AGHJM '24 | 4 | 6,527 | 5,347 | 1,179 | 740 | 131 | 549 | 630 | 1,179 | 0 (0/0) | 1/4 | 19.50 |
| `BuyAtBulk` | AA '97 / SCRS '01 / Talwar '02 / GKR '03 / Andrews '04 / CK '05 / GI '06 / MMP '08 / GMM '09 / CHKS '10 / GR '10 | 4 | 4,887 | 3,931 | 847 | 795 | 9 | 313 | 534 | 846 | 1 (1/0) | 1/4 | 12.55 |
| `GAPScheduling` | HK '56 / GJ '78 / LRK '78 / Queyranne '93 / ST '93 / HSSW '97 / DD '00 / Skutella '01 / GQSSW '02 / AM '09 / BK '09/'10 | 4 | 7,834 | 6,524 | 1,110 | 900 | 78 | 385 | 725 | 1,107 | 3 (3/0) | 1/4 | 24.28 |
| *Track 2 Subtotal (4 clusters, 16 modules)* |  | 16 | 25,296 | 20,748 | 3,921 | 3,190 | 312 | 1,667 | 2,254 | 3,916 | 5 (5/0) | 4/16 | 69.93 |
| `OnlinePrimalDual` | IW '91 / AAP '93 / GW '95 / BC '97 / AAPW '01 / AAABN '06/'09 / BN '09 | 4 | 7,315 | 6,184 | 944 | 884 | 17 | 238 | 706 | 909 | 35 (35/0) | 1/4 | 15.81 |
| `GenCaching` | Irani '02 / Young '02 / BBN '12 / CWMX '12 / CS '15 / ACER '19 | 4 | 7,054 | 5,918 | 1,197 | 853 | 83 | 302 | 895 | 1,187 | 10 (9/1) | 1/4 | 21.09 |
| `KMeans` | Matousek '00 / Kanungo '04 / ADHP '09 / ADK '09 / MNV '12 / ACKS '15 / MMSW '16 / LSW '17 / FRS '19 / ANFSW '20 | 4 | 7,461 | 6,492 | 1,913 | 683 | 238 | 1,284 | 629 | 1,901 | 12 (12/0) | 1/4 | 63.49 |
| *Track 3 Subtotal (3 clusters, 12 modules)* |  | 12 | 21,830 | 18,594 | 4,054 | 2,420 | 338 | 1,824 | 2,230 | 3,997 | 57 (56/1) | 3/12 | 100.39 |
| `CubeIsoperimetry` | Borell '75/'85 / Bobkov '97 / MOO '10 / KO '12 / DMN '13/'16 / Eldan '15 / MN '15 / KKO '18 | 4 | 9,159 | 8,495 | 1,650 | 721 | 222 | 646 | 1,004 | 1,566 | 84 (63/21) | 1/4 | 45.06 |
| `ContinuumPercolation` | Gilbert '61 / Hall '85 / Janson '86 / BK '89 / Roy '90 / Alexander '96 / MR '96 / Penrose '96 / OSSS '05 / Gouere '08 / DCRT '20 | 4 | 6,079 | 5,189 | 553 | 445 | 48 | 252 | 301 | 532 | 21 (21/0) | 1/4 | 15.96 |
| `Repetitiveness` | SS '82 / KP '18 / NOP '21 / Navarro '22 / KNP '23 | 4 | 11,259 | 9,634 | 3,044 | 2,663 | 420 | 1,844 | 1,200 | 3,029 | 15 (15/0) | 1/4 | 47.97 |
| *Track 4 Subtotal (3 clusters, 12 modules)* |  | 12 | 26,497 | 23,318 | 5,247 | 3,829 | 690 | 2,742 | 2,505 | 5,127 | 120 (99/21) | 3/12 | 108.99 |
| ****Grand Total (15 clusters, 60 modules)**** | All 4 tracks | **60** | **102,097** | **86,319** | **16,489** | **12,125** | **1,675** | **7,494** | **8,995** | **16,235** | **254 (224/30)** | **15/60** | **345.82** |

---

## 2. Per-Module Native `CoreM` Audit Table (All 60 Modules)

| Module (`PNP/<Module>.lean`) | Cluster | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `BalancedAllocationsLayeredInductionCore` | `TwoChoices` | 2,709 | 2,402 | 297 | 287 | 41 | 132 | 165 | 293 | 4 (4/0) | 20 | 5,726,120 |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `TwoChoices` | 3,202 | 2,821 | 244 | 236 | 20 | 103 | 141 | 234 | 10 (10/0) | 24 | 11,357,624 |
| `SupermarketMeanFieldDoublyExpTheorem` | `TwoChoices` | 1,714 | 1,444 | 193 | 190 | 14 | 101 | 92 | 190 | 3 (3/0) | 22 | 4,792,184 |
| `PowerOfTwoChoicesAndSupermarketAtlas` | `TwoChoices` | 485 | 317 | 7 | 7 | 0 | 1 | 6 | 7 | 0 (0/0) | 0 | 270,080 |
| `BrumelleHeymanStidhamAndOperationalCore` | `SamplePathPASTA` | 1,908 | 1,589 | 231 | 221 | 0 | 50 | 181 | 215 | 16 (16/0) | 17 | 3,713,688 |
| `WolffPASTAAndAntiPASTAConservationCore` | `SamplePathPASTA` | 821 | 633 | 94 | 88 | 0 | 31 | 63 | 89 | 5 (5/0) | 17 | 1,673,856 |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `SamplePathPASTA` | 1,201 | 974 | 105 | 105 | 0 | 14 | 91 | 100 | 5 (5/0) | 19 | 2,276,392 |
| `SamplePathConservationAndPASTAAtlas` | `SamplePathPASTA` | 516 | 372 | 15 | 15 | 0 | 6 | 9 | 15 | 0 (0/0) | 0 | 414,368 |
| `JacksonQuasiReversibilityCore` | `ProductForm` | 3,433 | 3,184 | 585 | 239 | 36 | 180 | 405 | 573 | 12 (4/8) | 26 | 9,230,064 |
| `GordonNewellBuzenMVAConvolutionCore` | `ProductForm` | 1,353 | 1,119 | 253 | 239 | 40 | 88 | 165 | 253 | 0 (0/0) | 14 | 2,833,408 |
| `BCMPMulticlassInsensitivityCore` | `ProductForm` | 1,070 | 818 | 369 | 319 | 41 | 185 | 184 | 369 | 0 (0/0) | 14 | 3,317,408 |
| `ProductFormQueueingAndInsensitivityAtlas` | `ProductForm` | 492 | 321 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | 0 | 280,496 |
| `LyapunovDriftStateSpaceCollapseCore` | `HeavyTraffic` | 1,452 | 1,137 | 134 | 119 | 0 | 33 | 101 | 132 | 2 (2/0) | 17 | 7,528,184 |
| `CrossbarHeavyTrafficConeScalingCore` | `HeavyTraffic` | 1,175 | 1,013 | 62 | 43 | 0 | 21 | 41 | 59 | 3 (3/0) | 18 | 2,484,152 |
| `ErlangAQEDAndJSQUniversalityTheorem` | `HeavyTraffic` | 2,085 | 1,784 | 184 | 161 | 24 | 88 | 96 | 172 | 12 (12/0) | 17 | 5,088,920 |
| `HeavyTrafficStateSpaceCollapseAndQEDAtlas` | `HeavyTraffic` | 507 | 313 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | 0 | 518,952 |
| `ProppWilsonMonotoneCFTPCore` | `ExactSampling` | 1,236 | 963 | 172 | 133 | 49 | 76 | 96 | 172 | 0 (0/0) | 1 | 3,043,232 |
| `FillInterruptibleExactSamplingCore` | `ExactSampling` | 1,270 | 1,053 | 158 | 141 | 25 | 81 | 77 | 158 | 0 (0/0) | 1 | 2,148,880 |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `ExactSampling` | 1,370 | 1,107 | 146 | 125 | 45 | 68 | 78 | 146 | 0 (0/0) | 1 | 2,740,272 |
| `ExactStationarySamplingAndCFTPAtlas` | `ExactSampling` | 475 | 295 | 8 | 8 | 0 | 3 | 5 | 8 | 0 (0/0) | 0 | 299,504 |
| `CVRPIteratedTourPartitioningCore` | `CVRP` | 3,266 | 2,856 | 464 | 445 | 49 | 246 | 218 | 464 | 0 (0/0) | 18 | 7,864,968 |
| `TreeCVRPHardnessAndPTASSeparationCore` | `CVRP` | 1,738 | 1,394 | 257 | 246 | 43 | 150 | 107 | 256 | 1 (1/0) | 17 | 4,201,128 |
| `SubAlphaPlusOneCVRPDichotomyCore` | `CVRP` | 730 | 528 | 56 | 56 | 2 | 24 | 32 | 56 | 0 (0/0) | 16 | 1,659,768 |
| `CapacitatedVehicleRoutingAtlas` | `CVRP` | 314 | 168 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | 0 | 530,904 |
| `PCSTLMPPruningAndCutLPGapCore` | `PCSTkMST` | 2,019 | 1,653 | 326 | 317 | 1 | 92 | 234 | 326 | 0 (0/0) | 14 | 6,195,728 |
| `SubTwoPCSTCombinerAndMoatCore` | `PCSTkMST` | 921 | 671 | 108 | 102 | 2 | 26 | 82 | 108 | 0 (0/0) | 13 | 3,093,400 |
| `KMSTLagrangeanAndMinExcessCore` | `PCSTkMST` | 3,205 | 2,823 | 733 | 309 | 128 | 428 | 305 | 733 | 0 (0/0) | 14 | 10,772,392 |
| `PCSTKMSTAndOrienteeringAtlas` | `PCSTkMST` | 382 | 200 | 12 | 12 | 0 | 3 | 9 | 12 | 0 (0/0) | 0 | 387,320 |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `BuyAtBulk` | 2,898 | 2,534 | 467 | 432 | 6 | 189 | 278 | 466 | 1 (1/0) | 19 | 6,854,824 |
| `SingleSinkBuyAtBulkConstCore` | `BuyAtBulk` | 1,146 | 847 | 267 | 251 | 0 | 88 | 179 | 267 | 0 (0/0) | 19 | 4,174,664 |
| `NonUniformJunctionTreeAndHardnessCore` | `BuyAtBulk` | 523 | 383 | 104 | 103 | 3 | 36 | 68 | 104 | 0 (0/0) | 16 | 1,424,928 |
| `BuyAtBulkNetworkDesignAtlas` | `BuyAtBulk` | 320 | 167 | 9 | 9 | 0 | 0 | 9 | 9 | 0 (0/0) | 0 | 706,632 |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `GAPScheduling` | 1,938 | 1,583 | 265 | 213 | 14 | 52 | 213 | 265 | 0 (0/0) | 11 | 4,230,416 |
| `CompletionTimePolytopeAndPrecedenceCore` | `GAPScheduling` | 3,489 | 3,071 | 589 | 468 | 41 | 232 | 357 | 586 | 3 (3/0) | 15 | 13,549,120 |
| `SkutellaConvexQPSchedulingAndUGCCore` | `GAPScheduling` | 2,045 | 1,686 | 249 | 212 | 23 | 101 | 148 | 249 | 0 (0/0) | 14 | 7,291,536 |
| `GAPAndWeightedCompletionSchedulingAtlas` | `GAPScheduling` | 362 | 184 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | 0 | 391,328 |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `OnlinePrimalDual` | 1,980 | 1,636 | 304 | 295 | 4 | 68 | 236 | 285 | 19 (19/0) | 17 | 4,789,904 |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `OnlinePrimalDual` | 1,644 | 1,393 | 246 | 243 | 4 | 116 | 130 | 241 | 5 (5/0) | 17 | 5,074,232 |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `OnlinePrimalDual` | 3,059 | 2,676 | 387 | 339 | 9 | 54 | 333 | 376 | 11 (11/0) | 17 | 5,902,496 |
| `OnlinePrimalDualPackingRoutingAndNetworkAtlas` | `OnlinePrimalDual` | 632 | 479 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | 0 | 809,984 |
| `CoveringKnapsackCoverInequalitiesCore` | `GenCaching` | 860 | 655 | 117 | 106 | 0 | 14 | 103 | 115 | 2 (2/0) | 14 | 1,420,888 |
| `LandlordVariableSizeCachingCore` | `GenCaching` | 2,266 | 1,930 | 341 | 310 | 10 | 78 | 263 | 336 | 5 (5/0) | 23 | 5,849,504 |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `GenCaching` | 3,498 | 3,063 | 733 | 431 | 73 | 210 | 523 | 730 | 3 (2/1) | 16 | 14,575,656 |
| `GeneralizedCachingAndKnapsackCoverAtlas` | `GenCaching` | 430 | 270 | 6 | 6 | 0 | 0 | 6 | 6 | 0 (0/0) | 0 | 265,728 |
| `Kanungo04KMeansLocalSearchNineGapCore` | `KMeans` | 2,651 | 2,290 | 533 | 336 | 49 | 350 | 183 | 526 | 7 (7/0) | 13 | 19,057,472 |
| `Ahmadian19KMeansPrimalDualLMPCore` | `KMeans` | 1,023 | 794 | 95 | 95 | 0 | 23 | 72 | 92 | 3 (3/0) | 11 | 3,438,776 |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `KMeans` | 3,421 | 3,224 | 1,275 | 242 | 189 | 911 | 364 | 1,273 | 2 (2/0) | 6 | 43,800,168 |
| `EuclideanAndMetricKMeansApproxTheorem` | `KMeans` | 366 | 184 | 10 | 10 | 0 | 0 | 10 | 10 | 0 (0/0) | 0 | 282,064 |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `CubeIsoperimetry` | 1,743 | 1,484 | 172 | 172 | 2 | 39 | 133 | 158 | 14 (14/0) | 14 | 4,211,184 |
| `Borell1DHeatFlowAndStabilityCore` | `CubeIsoperimetry` | 3,499 | 3,298 | 509 | 314 | 11 | 141 | 368 | 466 | 43 (31/12) | 15 | 15,376,840 |
| `DiscreteSoSMajorityIsStablestTheorem` | `CubeIsoperimetry` | 3,497 | 3,387 | 916 | 182 | 209 | 466 | 450 | 889 | 27 (18/9) | 13 | 27,440,152 |
| `GaussianStabilityInverseAndCubeAtlas` | `CubeIsoperimetry` | 420 | 326 | 53 | 53 | 0 | 0 | 53 | 53 | 0 (0/0) | 0 | 222,152 |
| `PoissonBooleanUniquenessAndRSWCore` | `ContinuumPercolation` | 2,408 | 2,099 | 286 | 218 | 8 | 128 | 158 | 279 | 7 (7/0) | 22 | 7,828,352 |
| `HeterogeneousBooleanGouereAndCoverageCore` | `ContinuumPercolation` | 1,061 | 892 | 60 | 60 | 0 | 25 | 35 | 50 | 10 (10/0) | 17 | 2,427,792 |
| `HighDimContinuumSharpnessAndGilbertCore` | `ContinuumPercolation` | 2,267 | 2,045 | 198 | 158 | 40 | 99 | 99 | 194 | 4 (4/0) | 18 | 5,951,328 |
| `ContinuumPercolationBooleanAtlas` | `ContinuumPercolation` | 343 | 153 | 9 | 9 | 0 | 0 | 9 | 9 | 0 (0/0) | 0 | 528,904 |
| `KNP23SubstringComplexityDeltaCore` | `Repetitiveness` | 3,362 | 2,842 | 951 | 925 | 74 | 632 | 319 | 950 | 1 (1/0) | 22 | 15,060,640 |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `Repetitiveness` | 3,476 | 2,966 | 783 | 569 | 224 | 680 | 103 | 778 | 5 (5/0) | 18 | 9,232,824 |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `Repetitiveness` | 3,498 | 3,141 | 1,115 | 1,001 | 66 | 396 | 719 | 1,106 | 9 (9/0) | 9 | 23,618,456 |
| `RepetitivenessMeasuresHierarchyAtlas` | `Repetitiveness` | 923 | 685 | 195 | 168 | 56 | 136 | 59 | 195 | 0 (0/0) | 0 | 2,384,304 |

---

## 3. Complete Inventory of All 254 `noncomputable` Declarations (224 Exported, 30 Private)

| No. | Cluster | Module | Declaration | Vis. | Line (`sL`) | Axioms |
|---:|---|---|---|---|---:|---|
| 1 | `TwoChoices` | `BalancedAllocationsLayeredInductionCore` | `unifExpect` | exp | L393 | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `TwoChoices` | `BalancedAllocationsLayeredInductionCore` | `unifProb` | exp | L397 | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `TwoChoices` | `BalancedAllocationsLayeredInductionCore` | `layeredRec` | exp | L891 | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `TwoChoices` | `BalancedAllocationsLayeredInductionCore` | `abkuKStop` | exp | L1071 | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `phiD` | exp | L280 | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `vockingRec` | exp | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `normLoad` | exp | L1616 | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `phiPot` | exp | L1623 | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `psiPot` | exp | L1627 | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `coshPot` | exp | L1631 | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `rankProb` | exp | L1645 | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `rankBias` | exp | L1649 | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `normStep` | exp | L1699 | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `TwoChoices` | `AlwaysGoLeftAndHeavilyLoadedGapCore` | `onePlusBetaExpect` | exp | L1703 | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `TwoChoices` | `SupermarketMeanFieldDoublyExpTheorem` | `lyapDelta` | exp | L421 | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `TwoChoices` | `SupermarketMeanFieldDoublyExpTheorem` | `lyapWeight` | exp | L427 | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `TwoChoices` | `SupermarketMeanFieldDoublyExpTheorem` | `empTail` | exp | L953 | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `arrCount` | exp | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `custCost` | exp | L274 | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `sysCostRate` | exp | L278 | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `queueLengthProcess` | exp | L511 | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `sysWorkDensity` | exp | L1044 | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `queueWorkDensity` | exp | L1051 | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `inServiceWorkDensity` | exp | L1056 | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `sysWorkProcess` | exp | L1170 | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `gg1VirtualWait` | exp | L1251 | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opSystemThroughput` | exp | L1693 | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opDeviceThroughput` | exp | L1697 | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opUtilization` | exp | L1701 | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opServiceTime` | exp | L1705 | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opVisitRatio` | exp | L1709 | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opServiceDemand` | exp | L1713 | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `SamplePathPASTA` | `BrumelleHeymanStidhamAndOperationalCore` | `opTotalDemand` | exp | L1717 | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `SamplePathPASTA` | `WolffPASTAAndAntiPASTAConservationCore` | `wolffDeltaM` | exp | L135 | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `SamplePathPASTA` | `WolffPASTAAndAntiPASTAConservationCore` | `wolffMartingale` | exp | L141 | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `SamplePathPASTA` | `WolffPASTAAndAntiPASTAConservationCore` | `wolffArrivalSum` | exp | L147 | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `SamplePathPASTA` | `WolffPASTAAndAntiPASTAConservationCore` | `wolffTimeSum` | exp | L153 | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `SamplePathPASTA` | `WolffPASTAAndAntiPASTAConservationCore` | `palmExpect` | exp | L562 | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `SamplePathPASTA` | `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.totalDriftIntegral` | exp | L176 | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `SamplePathPASTA` | `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.gwLamHat` | exp | L595 | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `SamplePathPASTA` | `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.gwWBar` | exp | L599 | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `SamplePathPASTA` | `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.gwLHatInd` | exp | L604 | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `SamplePathPASTA` | `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.gwLTilde` | exp | L609 | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `ProductForm` | `JacksonQuasiReversibilityCore` | `mmsWeight` | exp | L2787 | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `ProductForm` | `JacksonQuasiReversibilityCore` | `mmsEq` | exp | L2823 | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `ProductForm` | `JacksonQuasiReversibilityCore` | `tandemJointEq` | exp | L2912 | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `ProductForm` | `JacksonQuasiReversibilityCore` | `neumannTraffic` | exp | L3077 | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `ProductForm` | `JacksonQuasiReversibilityCore` | `eventualVal` | priv | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `ProductForm` | `JacksonQuasiReversibilityCore` | `staySet` | priv | L585 | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `ProductForm` | `JacksonQuasiReversibilityCore` | `staySetFrom` | priv | L640 | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `ProductForm` | `JacksonQuasiReversibilityCore` | `bdNeighbors` | priv | L864 | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `ProductForm` | `JacksonQuasiReversibilityCore` | `finBox` | priv | L888 | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `ProductForm` | `JacksonQuasiReversibilityCore` | `revProcess` | priv | L1453 | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `ProductForm` | `JacksonQuasiReversibilityCore` | `revKernel` | priv | L1616 | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `ProductForm` | `JacksonQuasiReversibilityCore` | `rev` | priv | L1872 | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `HeavyTraffic` | `LyapunovDriftStateSpaceCollapseCore` | `vecNorm` | exp | L109 | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `HeavyTraffic` | `LyapunovDriftStateSpaceCollapseCore` | `unifUnitVec` | exp | L1288 | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `HeavyTraffic` | `CrossbarHeavyTrafficConeScalingCore` | `matNorm` | exp | L97 | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `HeavyTraffic` | `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj` | exp | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `HeavyTraffic` | `CrossbarHeavyTrafficConeScalingCore` | `pgf` | exp | L579 | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `stdNormalPDF` | exp | L99 | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `stdNormalCDF` | exp | L103 | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `stdNormalHazard` | exp | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `halfinWhittMMNLimit` | exp | L594 | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `gmrDelayLimit` | exp | L622 | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `erlangAWeight` | exp | L770 | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `erlangADelayProbBalanced` | exp | L935 | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `erlangADrift` | exp | L1100 | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `ouSteinDeriv` | exp | L1232 | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `ouSteinSecondDeriv` | exp | L1237 | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `jsqdMissProbWithRepl` | exp | L1850 | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `HeavyTraffic` | `ErlangAQEDAndJSQUniversalityTheorem` | `jsqdMissProbWOR` | exp | L1854 | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `CVRP` | `TreeCVRPHardnessAndPTASSeparationCore` | `treeBranch` | exp | L1533 | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `BuyAtBulk` | `BuyAtBulkSubadditiveAndTreeRedCore` | `pwlLowerEnvelope` | exp | L522 | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `GAPScheduling` | `CompletionTimePolytopeAndPrecedenceCore` | `listSchedPos` | exp | L674 | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `GAPScheduling` | `CompletionTimePolytopeAndPrecedenceCore` | `listSchedCompletion` | exp | L680 | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `GAPScheduling` | `CompletionTimePolytopeAndPrecedenceCore` | `gqsswEnvelope` | exp | L766 | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `packNormWeight` | exp | L202 | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `PackingEnvelope.B` | exp | L243 | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackStep` | exp | L269 | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackItemLoop` | exp | L279 | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackFuel` | exp | L287 | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackPrefix` | exp | L292 | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackRun` | exp | L303 | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackDual` | exp | L770 | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackPrimal` | exp | L776 | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `phaseCap` | exp | L1126 | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `BoxState.init` | exp | L1150 | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `residualDemand` | exp | L1157 | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `unsatCover` | exp | L1162 | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxStep` | exp | L1182 | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxConstraintLoop` | exp | L1191 | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxStepSize` | exp | L1200 | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxFuel` | exp | L1236 | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxPrefix` | exp | L1244 | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `OnlinePrimalDual` | `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxPhaseRun` | exp | L1255 | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `OnlinePrimalDual` | `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapBound` | exp | L93 | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `OnlinePrimalDual` | `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapEdgeCost` | exp | L212 | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `OnlinePrimalDual` | `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93Step` | exp | L243 | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `OnlinePrimalDual` | `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93Prefix` | exp | L254 | `propext`, `Classical.choice`, `Quot.sound` |
| 101 | `OnlinePrimalDual` | `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93Run` | exp | L261 | `propext`, `Classical.choice`, `Quot.sound` |
| 102 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `onlineFailPot` | exp | L292 | `propext`, `Classical.choice`, `Quot.sound` |
| 103 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `onlineCoupledPot` | exp | L301 | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09OnlineStep` | exp | L324 | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09OnlinePrefix` | exp | L501 | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06CutStep` | exp | L653 | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06CutLoop` | exp | L662 | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06StepDelta` | exp | L671 | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06Fuel` | exp | L688 | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06Prefix` | exp | L694 | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06Run` | exp | L704 | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `OnlinePrimalDual` | `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `harmonicReal` | exp | L1154 | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `GenCaching` | `CoveringKnapsackCoverInequalitiesCore` | `gapNaivePoint` | exp | L215 | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `GenCaching` | `CoveringKnapsackCoverInequalitiesCore` | `activeCandidates` | exp | L445 | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `GenCaching` | `LandlordVariableSizeCachingCore` | `landlordPotentialInt` | exp | L483 | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `GenCaching` | `LandlordVariableSizeCachingCore` | `nonIntCounterexSpec` | exp | L687 | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `GenCaching` | `LandlordVariableSizeCachingCore` | `landlordPotentialReal` | exp | L762 | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `GenCaching` | `LandlordVariableSizeCachingCore` | `cruelSeq` | exp | L858 | `propext`, `Classical.choice`, `Quot.sound` |
| 119 | `GenCaching` | `LandlordVariableSizeCachingCore` | `geomSizeClass` | exp | L1877 | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `GenCaching` | `RandomizedGeneralizedCachingAndHardnessTheorem` | `bbnExpUpdate` | exp | L186 | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `GenCaching` | `RandomizedGeneralizedCachingAndHardnessTheorem` | `harmonic` | exp | L876 | `propext`, `Classical.choice`, `Quot.sound` |
| 122 | `GenCaching` | `RandomizedGeneralizedCachingAndHardnessTheorem` | `ufpCorePairEquiv` | priv | L1353 | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `eucDist` | exp | L104 | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `clusterCentroid` | exp | L210 | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `distToSetSq` | exp | L278 | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `kmeansCost` | exp | L298 | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo1DCost` | exp | L979 | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `finsetCent` | exp | L2038 | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `KMeans` | `Kanungo04KMeansLocalSearchNineGapCore` | `finsetCost` | exp | L2042 | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `KMeans` | `Ahmadian19KMeansPrimalDualLMPCore` | `euclidMetricDist` | exp | L100 | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `KMeans` | `Ahmadian19KMeansPrimalDualLMPCore` | `metricDistToSetSq` | exp | L108 | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `KMeans` | `Ahmadian19KMeansPrimalDualLMPCore` | `metricKMeansCost` | exp | L124 | `propext`, `Classical.choice`, `Quot.sound` |
| 133 | `KMeans` | `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `adhp09Threshold` | exp | L118 | `propext`, `Classical.choice`, `Quot.sound` |
| 134 | `KMeans` | `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `planarPoint` | exp | L651 | `propext`, `Classical.choice`, `Quot.sound` |
| 135 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.stdGaussianPDF` | exp | L66 | `propext`, `Classical.choice`, `Quot.sound` |
| 136 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.stdGaussianCDF` | exp | L147 | `propext`, `Classical.choice`, `Quot.sound` |
| 137 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.stdGaussianQuantile` | exp | L276 | `propext`, `Classical.choice`, `Quot.sound` |
| 138 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.gaussianIsoProfile` | exp | L370 | `propext`, `Classical.choice`, `Quot.sound` |
| 139 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.invStdGaussianPDF` | exp | L505 | `propext`, `Classical.choice`, `Quot.sound` |
| 140 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkovFlow` | exp | L708 | `propext`, `Classical.choice`, `Quot.sound` |
| 141 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkovTwoPointLHS` | exp | L891 | `propext`, `Classical.choice`, `Quot.sound` |
| 142 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkovTwoPointRHS` | exp | L895 | `propext`, `Classical.choice`, `Quot.sound` |
| 143 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeExpect` | exp | L983 | `propext`, `Classical.choice`, `Quot.sound` |
| 144 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeGradCoord` | exp | L1065 | `propext`, `Classical.choice`, `Quot.sound` |
| 145 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeGradNorm` | exp | L1070 | `propext`, `Classical.choice`, `Quot.sound` |
| 146 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeProb` | exp | L1249 | `propext`, `Classical.choice`, `Quot.sound` |
| 147 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeL1Boundary` | exp | L1303 | `propext`, `Classical.choice`, `Quot.sound` |
| 148 | `CubeIsoperimetry` | `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.cubeVariance` | exp | L1307 | `propext`, `Classical.choice`, `Quot.sound` |
| 149 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.stdGaussian` | exp | L56 | `propext`, `Classical.choice`, `Quot.sound` |
| 150 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.stdGaussianPi` | exp | L58 | `propext`, `Classical.choice`, `Quot.sound` |
| 151 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.correlatedGaussian` | exp | L208 | `propext`, `Classical.choice`, `Quot.sound` |
| 152 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.bivariateGaussianPDF` | exp | L214 | `propext`, `Classical.choice`, `Quot.sound` |
| 153 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.correlatedGaussianPi` | exp | L336 | `propext`, `Classical.choice`, `Quot.sound` |
| 154 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.qIntegrand` | exp | L415 | `propext`, `Classical.choice`, `Quot.sound` |
| 155 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.corrOrthant` | exp | L430 | `propext`, `Classical.choice`, `Quot.sound` |
| 156 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianQuadrant` | exp | L498 | `propext`, `Classical.choice`, `Quot.sound` |
| 157 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.qDeriv1` | exp | L559 | `propext`, `Classical.choice`, `Quot.sound` |
| 158 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.qDeriv2` | exp | L562 | `propext`, `Classical.choice`, `Quot.sound` |
| 159 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.bivQ` | exp | L676 | `propext`, `Classical.choice`, `Quot.sound` |
| 160 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouKernel` | exp | L918 | `propext`, `Classical.choice`, `Quot.sound` |
| 161 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouKernelDx` | exp | L921 | `propext`, `Classical.choice`, `Quot.sound` |
| 162 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouKernelDxx` | exp | L924 | `propext`, `Classical.choice`, `Quot.sound` |
| 163 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouFlow` | exp | L928 | `propext`, `Classical.choice`, `Quot.sound` |
| 164 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouFlowDeriv1` | exp | L1143 | `propext`, `Classical.choice`, `Quot.sound` |
| 165 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouFlowDeriv2` | exp | L1145 | `propext`, `Classical.choice`, `Quot.sound` |
| 166 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.borellEnergy` | exp | L1294 | `propext`, `Classical.choice`, `Quot.sound` |
| 167 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.probHermite` | exp | L2838 | `propext`, `Classical.choice`, `Quot.sound` |
| 168 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.normHermite` | exp | L3037 | `propext`, `Classical.choice`, `Quot.sound` |
| 169 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.hermiteProd` | exp | L3056 | `propext`, `Classical.choice`, `Quot.sound` |
| 170 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.rotVec` | exp | L3097 | `propext`, `Classical.choice`, `Quot.sound` |
| 171 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.rotVec'` | exp | L3100 | `propext`, `Classical.choice`, `Quot.sound` |
| 172 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.rotStep` | exp | L3103 | `propext`, `Classical.choice`, `Quot.sound` |
| 173 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.rotL1Sens` | exp | L3223 | `propext`, `Classical.choice`, `Quot.sound` |
| 174 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.hermiteCoeff` | exp | L3259 | `propext`, `Classical.choice`, `Quot.sound` |
| 175 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.hermiteProjLt` | exp | L3262 | `propext`, `Classical.choice`, `Quot.sound` |
| 176 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianExpect` | exp | L3265 | `propext`, `Classical.choice`, `Quot.sound` |
| 177 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianL2Sq` | exp | L3267 | `propext`, `Classical.choice`, `Quot.sound` |
| 178 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianVar` | exp | L3269 | `propext`, `Classical.choice`, `Quot.sound` |
| 179 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianFourierTail` | exp | L3272 | `propext`, `Classical.choice`, `Quot.sound` |
| 180 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `ouDC` | priv | L1044 | `propext`, `Classical.choice`, `Quot.sound` |
| 181 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `ouEnv` | priv | L1046 | `propext`, `Classical.choice`, `Quot.sound` |
| 182 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `qHTerm` | priv | L1352 | `propext`, `Classical.choice`, `Quot.sound` |
| 183 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `ouC1` | priv | L1355 | `propext`, `Classical.choice`, `Quot.sound` |
| 184 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `ouC2` | priv | L1356 | `propext`, `Classical.choice`, `Quot.sound` |
| 185 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `indPos` | priv | L1936 | `propext`, `Classical.choice`, `Quot.sound` |
| 186 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `indNeg` | priv | L1937 | `propext`, `Classical.choice`, `Quot.sound` |
| 187 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `indZero` | priv | L1938 | `propext`, `Classical.choice`, `Quot.sound` |
| 188 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `gLex` | priv | L1946 | `propext`, `Classical.choice`, `Quot.sound` |
| 189 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `polyL1` | priv | L2218 | `propext`, `Classical.choice`, `Quot.sound` |
| 190 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `hybE` | priv | L2305 | `propext`, `Classical.choice`, `Quot.sound` |
| 191 | `CubeIsoperimetry` | `Borell1DHeatFlowAndStabilityCore` | `cltC` | priv | L2381 | `propext`, `Classical.choice`, `Quot.sound` |
| 192 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.PseudoExpectation.evalPE` | exp | L247 | `propext`, `Classical.choice`, `Quot.sound` |
| 193 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.PseudoExpectation.pullback` | exp | L252 | `propext`, `Classical.choice`, `Quot.sound` |
| 194 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.noisePolyV` | exp | L339 | `propext`, `Classical.choice`, `Quot.sound` |
| 195 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.borellHessLipConst` | exp | L537 | `propext`, `Classical.choice`, `Quot.sound` |
| 196 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.cubeDeriv` | exp | L794 | `propext`, `Classical.choice`, `Quot.sound` |
| 197 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.expectBoolCorr` | exp | L810 | `propext`, `Classical.choice`, `Quot.sound` |
| 198 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.fIndPoly` | exp | L968 | `propext`, `Classical.choice`, `Quot.sound` |
| 199 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.expectIndPoly` | exp | L970 | `propext`, `Classical.choice`, `Quot.sound` |
| 200 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.fourierIndPoly` | exp | L973 | `propext`, `Classical.choice`, `Quot.sound` |
| 201 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.infIndPoly` | exp | L976 | `propext`, `Classical.choice`, `Quot.sound` |
| 202 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.noiseStabIndPoly` | exp | L980 | `propext`, `Classical.choice`, `Quot.sound` |
| 203 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.randomDictatorPE` | exp | L1057 | `propext`, `Classical.choice`, `Quot.sound` |
| 204 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.bernsteinPoly` | exp | L1184 | `propext`, `Classical.choice`, `Quot.sound` |
| 205 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.gaussianCentroid` | exp | L3035 | `propext`, `Classical.choice`, `Quot.sound` |
| 206 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.centroidDeficit` | exp | L3039 | `propext`, `Classical.choice`, `Quot.sound` |
| 207 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.stabDeficit` | exp | L3042 | `propext`, `Classical.choice`, `Quot.sound` |
| 208 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.gaussianHalfspace` | exp | L3045 | `propext`, `Classical.choice`, `Quot.sound` |
| 209 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.eldanSlab` | exp | L3048 | `propext`, `Classical.choice`, `Quot.sound` |
| 210 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `cexI` | priv | L43 | `propext`, `Classical.choice`, `Quot.sound` |
| 211 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `elC` | priv | L1582 | `propext`, `Classical.choice`, `Quot.sound` |
| 212 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `b2P` | priv | L1687 | `propext`, `Classical.choice`, `Quot.sound` |
| 213 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `bTm` | priv | L1690 | `propext`, `Classical.choice`, `Quot.sound` |
| 214 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `tNm` | priv | L1694 | `propext`, `Classical.choice`, `Quot.sound` |
| 215 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `ebP` | priv | L2264 | `propext`, `Classical.choice`, `Quot.sound` |
| 216 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `ecP` | priv | L2265 | `propext`, `Classical.choice`, `Quot.sound` |
| 217 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `cdP` | priv | L2267 | `propext`, `Classical.choice`, `Quot.sound` |
| 218 | `CubeIsoperimetry` | `DiscreteSoSMajorityIsStablestTheorem` | `eCd` | priv | L2269 | `propext`, `Classical.choice`, `Quot.sound` |
| 219 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `planeE0` | exp | L93 | `propext`, `Classical.choice`, `Quot.sound` |
| 220 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `lensArea` | exp | L114 | `propext`, `Classical.choice`, `Quot.sound` |
| 221 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `luneFraction` | exp | L118 | `propext`, `Classical.choice`, `Quot.sound` |
| 222 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `lensAntideriv` | exp | L144 | `propext`, `Classical.choice`, `Quot.sound` |
| 223 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `nbStepOp` | exp | L418 | `propext`, `Classical.choice`, `Quot.sound` |
| 224 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `gilbertPhi` | exp | L422 | `propext`, `Classical.choice`, `Quot.sound` |
| 225 | `ContinuumPercolation` | `PoissonBooleanUniquenessAndRSWCore` | `poissonBoxMeasure` | exp | L1110 | `propext`, `Classical.choice`, `Quot.sound` |
| 226 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `unitBallVolENN` | exp | L85 | `propext`, `Classical.choice`, `Quot.sound` |
| 227 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `unitBallVolReal` | exp | L89 | `propext`, `Classical.choice`, `Quot.sound` |
| 228 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `radiusMoment` | exp | L111 | `propext`, `Classical.choice`, `Quot.sound` |
| 229 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `hetBranchOp` | exp | L149 | `propext`, `Classical.choice`, `Quot.sound` |
| 230 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `hallSingleBallVolumeLB` | exp | L256 | `propext`, `Classical.choice`, `Quot.sound` |
| 231 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `hallBranchingClusterUB` | exp | L264 | `propext`, `Classical.choice`, `Quot.sound` |
| 232 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `hallThreshold` | exp | L269 | `propext`, `Classical.choice`, `Quot.sound` |
| 233 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `radiusTailMoment` | exp | L453 | `propext`, `Classical.choice`, `Quot.sound` |
| 234 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `pareto3Density` | exp | L671 | `propext`, `Classical.choice`, `Quot.sound` |
| 235 | `ContinuumPercolation` | `HeterogeneousBooleanGouereAndCoverageCore` | `pareto3Measure` | exp | L681 | `propext`, `Classical.choice`, `Quot.sound` |
| 236 | `ContinuumPercolation` | `HighDimContinuumSharpnessAndGilbertCore` | `harmAvg` | exp | L1108 | `propext`, `Classical.choice`, `Quot.sound` |
| 237 | `ContinuumPercolation` | `HighDimContinuumSharpnessAndGilbertCore` | `harmAvgFrom` | exp | L1332 | `propext`, `Classical.choice`, `Quot.sound` |
| 238 | `ContinuumPercolation` | `HighDimContinuumSharpnessAndGilbertCore` | `unitBallVolENN` | exp | L2055 | `propext`, `Classical.choice`, `Quot.sound` |
| 239 | `ContinuumPercolation` | `HighDimContinuumSharpnessAndGilbertCore` | `unitBallVolReal` | exp | L2059 | `propext`, `Classical.choice`, `Quot.sound` |
| 240 | `Repetitiveness` | `KNP23SubstringComplexityDeltaCore` | `buildAttractorBlockTree` | exp | L2050 | `propext`, `Classical.choice`, `Quot.sound` |
| 241 | `Repetitiveness` | `SS82BidirectionalMacroAndKP18UniversalityCore` | `bmsSize` | exp | L169 | `propext`, `Classical.choice`, `Quot.sound` |
| 242 | `Repetitiveness` | `SS82BidirectionalMacroAndKP18UniversalityCore` | `lz77SelfSize` | exp | L468 | `propext`, `Classical.choice`, `Quot.sound` |
| 243 | `Repetitiveness` | `SS82BidirectionalMacroAndKP18UniversalityCore` | `lz77NoSize` | exp | L474 | `propext`, `Classical.choice`, `Quot.sound` |
| 244 | `Repetitiveness` | `SS82BidirectionalMacroAndKP18UniversalityCore` | `rlslpSize` | exp | L757 | `propext`, `Classical.choice`, `Quot.sound` |
| 245 | `Repetitiveness` | `SS82BidirectionalMacroAndKP18UniversalityCore` | `slpSize` | exp | L763 | `propext`, `Classical.choice`, `Quot.sound` |
| 246 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `zCoin` | exp | L655 | `propext`, `Quot.sound` |
| 247 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `zCoinSum` | exp | L660 | `propext`, `Quot.sound` |
| 248 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `blockExtraCoin` | exp | L754 | `propext`, `Quot.sound` |
| 249 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `symExtra2` | exp | L1904 | `propext`, `Quot.sound` |
| 250 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `wordExtra2Aux` | exp | L1914 | `propext`, `Quot.sound` |
| 251 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `localExtra2` | exp | L2099 | `propext`, `Quot.sound` |
| 252 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `ovDeduct` | exp | L2180 | `propext`, `Quot.sound` |
| 253 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `emdcpUScore` | exp | L2198 | `propext`, `Classical.choice`, `Quot.sound` |
| 254 | `Repetitiveness` | `KP18StringAttractorNPCompleteAndAccessTheorem` | `emdcpGapBonus` | exp | L2203 | `propext`, `Classical.choice`, `Quot.sound` |

---

## 4. Strictly Excluded Legacy/Barrier Declarations (31 Declarations)

Every declaration whose direct 1-hop `getUsedConstants` over type (`tf`) or proof term (`vf`) references legacy unclocked `InPolySigma2`/`InPolySigma3` or `AlgorithmicLowerBoundHypothesis` (`0` reference `TimeSpaceDecider`) is excluded from all technical claims in `main.tex`. Extending the scan transitively across imported companion-atlas proof terms identifies `+7` additional atlas bridges pulling `InPolySigma3` (`product_form_queueing_and_insensitivity_unconditional_core` L367; `bridge_lyapunov_ssc_and_dpp_core` L147; `bridge_crossbar_cone_and_transform_moments` L244; `bridge_erlang_a_qed_stein_and_jsq_universality` L304 [invoking Excluded Row 1 at L352-353]; `bridge_monotone_fill_wilson_and_jvv86_exact_upgrade` L134; `bridge_foss_tweedie_anti_cftp_and_phase_transition` L225; `cvrp_bridge_sub_three_halves_tsp_and_subtour_lp` L219), plus `2` bridges (`buy_at_bulk_bridge_metric_ufl` L225, `cvrp_bridge_euclidean_ptas_and_sublinear_mst` L241) mentioning `Peano` as a term inside unconditional `SATCertificate.satCert_nat_iff`. All `45` core modules and every `Clean Replacement` below have `0` direct and `0` transitive `InPoly*`/`Peano` dependencies:

| No. | Cluster | Module | Excluded Declaration | Kind | Line (`sL`) | Flagged Dependency | Clean Replacement |
|---:|---|---|---|---|---:|---|---|
| 1 | `TwoChoices` | `PowerOfTwoChoicesAndSupermarketAtlas` | `power_of_two_choices_and_supermarket_unconditional_core` | thm | L338 | proof: `InPolySigma3`, `InPolySigma2` | `bridge_abku99_layered_induction_and_ik10_concentration` (L125), `bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load` (L196), `bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket` (L272) |
| 2 | `TwoChoices` | `PowerOfTwoChoicesAndSupermarketAtlas` | `power_of_two_choices_and_supermarket_grand_atlas` | thm | L449 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `bridge_abku99_layered_induction_and_ik10_concentration` (L125), `bridge_vocking03_bcsv06_ptw15_asymmetry_and_heavy_load` (L196), `bridge_mitzenmacher01_luczak_mcdiarmid06_supermarket` (L272) |
| 3 | `SamplePathPASTA` | `SamplePathConservationAndPASTAAtlas` | `unconditional_sample_path_and_pasta_atlas` | thm | L362 | proof: `InPolySigma3`, `InPolySigma2` | `continuous_conservation_and_operational_core` (L86), `brumelle_operational_and_trap_witnesses` (L150), `pinsker_antipasta_tv_chi_sq_bridge` (L208) |
| 4 | `SamplePathPASTA` | `SamplePathConservationAndPASTAAtlas` | `sample_path_conservation_and_pasta_grand_atlas` | thm | L486 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `continuous_conservation_and_operational_core` (L86), `brumelle_operational_and_trap_witnesses` (L150), `pinsker_antipasta_tv_chi_sq_bridge` (L208) |
| 5 | `ProductForm` | `ProductFormQueueingAndInsensitivityAtlas` | `product_form_queueing_and_insensitivity_grand_atlas` | thm | L455 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `bridge_bcmp_type1_vs_dai95_reentrant_instability` (L138), `bridge_closed_convolution_mva_nisan_and_rothvoss` (L218), `bridge_kelly_whittle_gsmp_begk_and_oll` (L293), and core-module theorems |
| 6 | `HeavyTraffic` | `HeavyTrafficStateSpaceCollapseAndQEDAtlas` | `heavy_traffic_ssc_and_qed_unconditional_core` | thm | L371 | proof: `InPolySigma3`, `InPolySigma2` | `stolyar04_crp_1d_ssc_drift` (L558), `queueing_transform_moment_limits` (L895), `mbvlw18_jsqd_subthreshold_breakdown` (L2001), and core-module theorems |
| 7 | `HeavyTraffic` | `HeavyTrafficStateSpaceCollapseAndQEDAtlas` | `heavy_traffic_ssc_and_qed_grand_atlas` | thm | L472 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `stolyar04_crp_1d_ssc_drift` (L558), `queueing_transform_moment_limits` (L895), `mbvlw18_jsqd_subthreshold_breakdown` (L2001), and core-module theorems |
| 8 | `ExactSampling` | `ExactStationarySamplingAndCFTPAtlas` | `exact_stationary_sampling_and_cftp_unconditional_core` | thm | L332 | proof: `InPolySigma3`, `InPolySigma2` | `bridge_cftp_and_derandomized_walks` (L284), `proppWilson_unbounded_cftp_exact` (L743), `murdochGreen98_grid_dominating_envelope` (L1351), and core-module theorems |
| 9 | `ExactSampling` | `ExactStationarySamplingAndCFTPAtlas` | `exact_stationary_sampling_and_cftp_grand_atlas` | thm | L435 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `bridge_cftp_and_derandomized_walks` (L284), `proppWilson_unbounded_cftp_exact` (L743), `murdochGreen98_grid_dominating_envelope` (L1351), and core-module theorems |
| 10 | `CVRP` | `CapacitatedVehicleRoutingAtlas` | `cvrp_bridge_classical_and_bounded_arith_barriers` | thm | L260 | type: `InPolySigma3`, `InPolySigma2` | `cvrp_itp_core_synthesis` (L105), `tree_cvrp_hardness_and_ptas_synthesis` (L139), `sub_alpha_plus_one_cvrp_synthesis` (L179) |
| 11 | `CVRP` | `CapacitatedVehicleRoutingAtlas` | `capacitated_vehicle_routing_unconditional_atlas` | thm | L280 | type: `InPolySigma3`, `InPolySigma2` | `cvrp_itp_core_synthesis` (L105), `tree_cvrp_hardness_and_ptas_synthesis` (L139), `sub_alpha_plus_one_cvrp_synthesis` (L179) |
| 12 | `CVRP` | `CapacitatedVehicleRoutingAtlas` | `capacitated_vehicle_routing_grand_barrier_peano_capstone` | thm | L303 | type: `InPolySigma3`, `InPolySigma2`; proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `cvrp_itp_core_synthesis` (L105), `tree_cvrp_hardness_and_ptas_synthesis` (L139), `sub_alpha_plus_one_cvrp_synthesis` (L179) |
| 13 | `PCSTkMST` | `PCSTKMSTAndOrienteeringAtlas` | `pcst_kmst_orienteering_grand_barrier_peano_capstone` | thm | L354 | proof: `InPolySigma3`, `InPolySigma2`, `AlgorithmicLowerBoundHypothesis`; also `Peano` | `pcst_kmst_and_orienteering_atlas` (L308) |
| 14 | `BuyAtBulk` | `BuyAtBulkNetworkDesignAtlas` | `buy_at_bulk_bridge_classical_and_bounded_arith_barriers` | thm | L257 | type: `InPolySigma3`, `InPolySigma2` | `subadditive_and_tree_reduction_synthesis` (L107), `single_sink_and_two_metric_synthesis` (L138), `nonuniform_junction_tree_and_hardness_synthesis` (L175) |
| 15 | `BuyAtBulk` | `BuyAtBulkNetworkDesignAtlas` | `buy_at_bulk_network_design_unconditional_atlas` | thm | L284 | type: `InPolySigma3`, `InPolySigma2` | `subadditive_and_tree_reduction_synthesis` (L107), `single_sink_and_two_metric_synthesis` (L138), `nonuniform_junction_tree_and_hardness_synthesis` (L175) |
| 16 | `BuyAtBulk` | `BuyAtBulkNetworkDesignAtlas` | `buy_at_bulk_grand_barrier_peano_capstone` | thm | L309 | type: `InPolySigma3`, `InPolySigma2`; proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `subadditive_and_tree_reduction_synthesis` (L107), `single_sink_and_two_metric_synthesis` (L138), `nonuniform_junction_tree_and_hardness_synthesis` (L175) |
| 17 | `GAPScheduling` | `GAPAndWeightedCompletionSchedulingAtlas` | `gap_and_weighted_completion_grand_barrier_peano_capstone` | thm | L350 | type: `InPolySigma3`, `InPolySigma2`; proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `gap_and_weighted_completion_scheduling_atlas` (L332) |
| 18 | `OnlinePrimalDual` | `OnlinePrimalDualPackingRoutingAndNetworkAtlas` | `online_pd_routing_unconditional_atlas` | thm | L474 | proof: `InPolySigma3`, `InPolySigma2` | `online_primal_dual_packing_routing_network_triad` (L105), `online_vs_offline_steiner_network_dichotomy` (L306) |
| 19 | `OnlinePrimalDual` | `OnlinePrimalDualPackingRoutingAndNetworkAtlas` | `online_pd_routing_grand_barrier_peano_capstone` | thm | L580 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `online_primal_dual_packing_routing_network_triad` (L105), `online_vs_offline_steiner_network_dichotomy` (L306) |
| 20 | `GenCaching` | `GeneralizedCachingAndKnapsackCoverAtlas` | `generalized_caching_and_knapsack_cover_unconditional_core` | thm | L299 | proof: `InPolySigma3`, `InPolySigma2` | `bridge_covering_kc_and_grigoriev_knapsack_sos` (L118), `bridge_young02_landlord_and_irani02_size_classes` (L164), `bridge_bbn12_acer19_and_cwmx12_hardness` (L232) |
| 21 | `GenCaching` | `GeneralizedCachingAndKnapsackCoverAtlas` | `generalized_caching_and_knapsack_cover_grand_atlas` | thm | L400 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `bridge_covering_kc_and_grigoriev_knapsack_sos` (L118), `bridge_young02_landlord_and_irani02_size_classes` (L164), `bridge_bbn12_acer19_and_cwmx12_hardness` (L232) |
| 22 | `KMeans` | `EuclideanAndMetricKMeansApproxTheorem` | `euclidean_and_metric_kmeans_grand_barrier_peano_capstone` | thm | L344 | proof: `InPolySigma3`, `InPolySigma2`, `AlgorithmicLowerBoundHypothesis`; also `Peano` | `euclidean_and_metric_kmeans_approx_atlas` (L321) |
| 23 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.mk._flat_ctor` | def | L0 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 24 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.casesOn` | def | L379 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 25 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.mk` | ctor | L379 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 26 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.rec` | rec | L379 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 27 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.recOn` | def | L379 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 28 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.grandSynthesis` | thm | L397 | type: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 29 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.gaussian_stability_inverse_and_cube_atlas` | thm | L407 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `discreteCubeIsoperimetryAndFourierAtlas_proved` (L125), `borellHeatFlowAndUnconditionalMISAtlas_proved` (L227), `discreteSoSFollmerAndLocalizationAtlas_proved` (L352) |
| 30 | `ContinuumPercolation` | `ContinuumPercolationBooleanAtlas` | `continuum_percolation_boolean_grand_barrier_peano_capstone` | thm | L324 | proof: `InPolySigma3`, `InPolySigma2`, `AlgorithmicLowerBoundHypothesis`; also `Peano` | `continuum_percolation_boolean_atlas` (L299) |
| 31 | `Repetitiveness` | `RepetitivenessMeasuresHierarchyAtlas` | `repetitiveness_hierarchy_grand_barrier_peano_capstone` | thm | L892 | proof: `AlgorithmicLowerBoundHypothesis`; also `Peano` | `repetitiveness_measures_complete_atlas` (L740) |

---

## 5. Complete `Peano` Hypothesis Ledger (27 Declarations; 0 in Core Modules)

`FFL.FirstOrder.Arithmetic.Peano` appears in `0/45` core modules and strictly in `27` atlas declarations: `15` terminal Class B capstones (one per cluster, all also in Section 4) plus the `CubeIsoperimetry` structure `GaussianStabilityInverseAndCubeAtlas` (L379), its `6` fields, and `5` structure-generated constants (`15 + 1 + 6 + 5 = 27`). All `27` are excluded from technical claims.

| No. | Cluster | Module | Declaration | Kind | Line (`sL`) | Also in §4? |
|---:|---|---|---|---|---:|---|
| 1 | `TwoChoices` | `PowerOfTwoChoicesAndSupermarketAtlas` | `power_of_two_choices_and_supermarket_grand_atlas` | thm | L449 | Yes |
| 2 | `SamplePathPASTA` | `SamplePathConservationAndPASTAAtlas` | `sample_path_conservation_and_pasta_grand_atlas` | thm | L486 | Yes |
| 3 | `ProductForm` | `ProductFormQueueingAndInsensitivityAtlas` | `product_form_queueing_and_insensitivity_grand_atlas` | thm | L455 | Yes |
| 4 | `HeavyTraffic` | `HeavyTrafficStateSpaceCollapseAndQEDAtlas` | `heavy_traffic_ssc_and_qed_grand_atlas` | thm | L472 | Yes |
| 5 | `ExactSampling` | `ExactStationarySamplingAndCFTPAtlas` | `exact_stationary_sampling_and_cftp_grand_atlas` | thm | L435 | Yes |
| 6 | `CVRP` | `CapacitatedVehicleRoutingAtlas` | `capacitated_vehicle_routing_grand_barrier_peano_capstone` | thm | L303 | Yes |
| 7 | `PCSTkMST` | `PCSTKMSTAndOrienteeringAtlas` | `pcst_kmst_orienteering_grand_barrier_peano_capstone` | thm | L354 | Yes |
| 8 | `BuyAtBulk` | `BuyAtBulkNetworkDesignAtlas` | `buy_at_bulk_grand_barrier_peano_capstone` | thm | L309 | Yes |
| 9 | `GAPScheduling` | `GAPAndWeightedCompletionSchedulingAtlas` | `gap_and_weighted_completion_grand_barrier_peano_capstone` | thm | L350 | Yes |
| 10 | `OnlinePrimalDual` | `OnlinePrimalDualPackingRoutingAndNetworkAtlas` | `online_pd_routing_grand_barrier_peano_capstone` | thm | L580 | Yes |
| 11 | `GenCaching` | `GeneralizedCachingAndKnapsackCoverAtlas` | `generalized_caching_and_knapsack_cover_grand_atlas` | thm | L400 | Yes |
| 12 | `KMeans` | `EuclideanAndMetricKMeansApproxTheorem` | `euclidean_and_metric_kmeans_grand_barrier_peano_capstone` | thm | L344 | Yes |
| 13 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.mk._flat_ctor` | def | L0 | Yes |
| 14 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas` | ind | L379 | No (`Peano`-only field/ind) |
| 15 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.casesOn` | def | L379 | Yes |
| 16 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.mk` | ctor | L379 | Yes |
| 17 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.rec` | rec | L379 | Yes |
| 18 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.recOn` | def | L379 | Yes |
| 19 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.cubeIso` | thm | L381 | No (`Peano`-only field/ind) |
| 20 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.borellMIS` | thm | L383 | No (`Peano`-only field/ind) |
| 21 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.sosFollmer` | thm | L385 | No (`Peano`-only field/ind) |
| 22 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.moo10Atlas` | thm | L387 | No (`Peano`-only field/ind) |
| 23 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.naturalProofs` | thm | L390 | No (`Peano`-only field/ind) |
| 24 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.GaussianStabilityInverseAndCubeAtlas.grandSynthesis` | thm | L397 | Yes |
| 25 | `CubeIsoperimetry` | `GaussianStabilityInverseAndCubeAtlas` | `PNP.GaussianStabilityAtlas.gaussian_stability_inverse_and_cube_atlas` | thm | L407 | Yes |
| 26 | `ContinuumPercolation` | `ContinuumPercolationBooleanAtlas` | `continuum_percolation_boolean_grand_barrier_peano_capstone` | thm | L324 | Yes |
| 27 | `Repetitiveness` | `RepetitivenessMeasuresHierarchyAtlas` | `repetitiveness_hierarchy_grand_barrier_peano_capstone` | thm | L892 | Yes |

---

## 6. Discharged `facebookresearch/atlas-lean@ecdb4691` `WantedExt` Specifications (15 Files, 26 Obligations) & Explicit Non-Discharges

| Cluster | External `WantedExt` File | Lines | `theorem_wanted` Specs | Mode | Discharging Declaration(s) |
|---|---|---:|---:|---|---|
| `ProductForm` | `WantedExt/Probability/BirthDeathReversibilityWanted.lean` | 75 | 1 (`stationary_birth_death_reversible`) | Verbatim name + pure Mathlib type | `JacksonQuasiReversibilityCore`: `stationary_birth_death_reversible` (L2386) |
| `HeavyTraffic` | `WantedExt/Probability/QueueingTransformMomentsWanted.lean` | 66 | 1 (`queueing_transform_moment_limits`) | Verbatim name + `PNP`-local `pgf` | `CrossbarHeavyTrafficConeScalingCore`: `queueing_transform_moment_limits` (L895) |
| `CVRP` | `WantedExt/Complexity/NPComplete/CVRPWanted.lean` | 119 | 2 (`cvrp_mem_NP`, `satDec_polyManyOneRed_cvrp`) | Structural `PNP`-local `3-SAT` | `TreeCVRPHardnessAndPTASSeparationCore`: `verifyCVRP_iff` (L155), `sat3_reduces_to_cvrp` (L525) |
| `CVRP` | `WantedExt/Complexity/NPComplete/CapacitatedVehicleRoutingTreesWanted.lean` | 123 | 2 (`capacitatedVehicleRoutingTrees_mem_NP`, `satDec_polyManyOneRed_capacitatedVehicleRoutingTrees`) | Structural `PNP`-local `3-SAT` | `TreeCVRPHardnessAndPTASSeparationCore`: `sat3_reduces_to_tcvrp` (L1194) |
| `PCSTkMST` | `WantedExt/Complexity/NPComplete/OrienteeringWanted.lean` | 79 | 1 (`orienteering_npComplete`) | Structural `PNP`-local `3-SAT` | `KMSTLagrangeanAndMinExcessCore`: `orienteering_np_cert_iff` (L585), `glv87_3sat_to_orienteering_np_hard` (L3163) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/GeneralizedAssignmentWanted.lean` | 57 | 2 (`generalizedAssignment_mem_NP`, `satDec_polyManyOneRed_generalizedAssignment`) | Structural `PNP`-local `3-SAT` | `ShmoysTardosGAPBicriteriaRoundingCore`: `checkDiscreteGAPAssign_eq_true_iff` (L1710), `gj79_generalized_assignment_np_complete_reduction` (L1900) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/TotalCompletionTimeWithReleaseTimesWanted.lean` | 71 | 2 (`totalCompletionTimeWithReleaseTimes_mem_NP`, `satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes`) | Structural `PNP`-local `3-SAT` | `CompletionTimePolytopeAndPrecedenceCore`: `checkTotalCompletionRelease_eq_true_iff` (L1062), `total_completion_release_np_complete_reduction` (L1854) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/WeightedCompletionTimeWithReleaseTimesWanted.lean` | 130 | 2 (`weightedCompletionTimeWithReleaseTimes_mem_NP`, `satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes`) | Structural `PNP`-local `3-SAT` | `CompletionTimePolytopeAndPrecedenceCore`: `checkWeightedCompletionRelease_eq_true_iff` (L1100), `weighted_completion_release_np_complete_reduction` (L1914) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/PrecedenceWeightedCompletionWanted.lean` | 63 | 2 (`precedenceWeightedCompletion_mem_NP`, `satDec_polyManyOneRed_precedenceWeightedCompletion`) | Structural `PNP`-local `3-SAT` | `CompletionTimePolytopeAndPrecedenceCore`: `checkPrecWCOrder_eq_true_iff` (L1961), `lrk78_prec_weighted_completion_np_complete_reduction` (L3228) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/PrecedenceWeightedCompletionUnitLengthsWanted.lean` | 71 | 2 (`precedenceWeightedCompletionUnitLengths_mem_NP`, `satDec_polyManyOneRed_precedenceWeightedCompletionUnitLengths`) | Structural `PNP`-local `3-SAT` | `CompletionTimePolytopeAndPrecedenceCore`: `checkPrecWCOrder_eq_true_iff` (L1961), `lrk78_prec_weighted_completion_np_complete_reduction` (L3228) |
| `GAPScheduling` | `WantedExt/Complexity/NPComplete/UnitParallelTaskCompletionTimeWanted.lean` | 73 | 2 (`unitParallelTaskCompletionTime_mem_NP`, `satDec_polyManyOneRed_unitParallelTaskCompletionTime`) | Structural `PNP`-local `3-SAT` | `CompletionTimePolytopeAndPrecedenceCore`: `checkUnitParallelTask_eq_true_iff` (L3301), `dd00_unit_parallel_task_np_complete_reduction` (L3482) |
| `KMeans` | `WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` | 98 | 1 (`planarKMeans_npComplete`) | Structural `PNP`-local `3-SAT`/CNF | `MNV12ACKS15LSW17EuclideanKMeansHardCore`: `planarKMeans_np_cert_iff` (L768), `mnv12_planarKMeans_wanted_discharge` (L2763); `EuclideanAndMetricKMeansApproxTheorem`: `sat_to_planarKMeans_wanted_complete_discharge` (L102) |
| `Repetitiveness` | `WantedExt/Complexity/NPComplete/MinimumStringAttractorWanted.lean` | 97 | 2 (`minimumStringAttractor_mem_NP`, `satDec_polyManyOneRed_minimumStringAttractor`) | Structural `PNP`-local `3-SAT` | `KP18StringAttractorNPCompleteAndAccessTheorem`: `minimumStringAttractor_np_verifier_characterization` (L146), `kp18_3sat_to_k_attractor_and_minimum_attractor` (L450) |
| `Repetitiveness` | `WantedExt/Complexity/NPComplete/ExternalMacroDataCompressionWanted.lean` | 125 | 2 (`externalMacroDataCompression_mem_NP`, `satDec_polyManyOneRed_externalMacroDataCompression`) | Structural `PNP`-local `3-SAT` | `KP18StringAttractorNPCompleteAndAccessTheorem`: `macro_compression_mem_NP` (L614), `ss82_3sat_to_emdcp_and_imdcp` (L3489) |
| `Repetitiveness` | `WantedExt/Complexity/NPComplete/InternalMacroDataCompressionWanted.lean` | 97 | 2 (`internalMacroDataCompression_mem_NP`, `satDec_polyManyOneRed_internalMacroDataCompression`) | Structural `PNP`-local `3-SAT` | `KP18StringAttractorNPCompleteAndAccessTheorem`: `macro_compression_mem_NP` (L614), `ss82_3sat_to_emdcp_and_imdcp` (L3489) |

**Explicit Non-Discharges (Not Counted Above):**

- `WantedExt/Probability/LittlesLawWanted.lean` (`13` L, `0` open `theorem_wanted` at `atlas-lean@ecdb4691`): already discharged upstream in `atlas-lean` (`MathlibExt/Probability/LittlesLaw.lean`).

- `WantedExt/ComputerScience/TerminalSteinerMSTWanted.lean` (`13` L, `0` open `theorem_wanted` at `atlas-lean@ecdb4691`): already discharged upstream in `atlas-lean` (`CSLibExt/Algorithms/Lean/Approximation/TerminalSteinerMST.lean`).

- `WantedExt/Probability/Percolation/ThetaContinuityWanted.lean` (removed / discharged upstream at `atlas-lean@ecdb4691` by `MathlibExt/Probability/Percolation/ThetaContinuityThetaContinuousOnNePc.lean`).

- `WantedExt/Complexity/NPComplete/{SantaClausWanted,UnrelatedMachinesMakespanTwoWanted,GraphBalancingMakespanTwoWanted}.lean`: re-exported inside `GAPAndWeightedCompletionSchedulingAtlas` Bridge 2, but discharged by the separate `SantaClaus` cluster in a companion paper.


---

## 7. Live-Verified External Lean 4 Prior Art (98 Repositories, 444 Unique Files) & Source-Header Credit Omissions

Every file below was fetched live (`HTTP 200 OK`) via `raw.githubusercontent.com` at the pinned commit: `444` unique `.lean` files (`424` proof files of which `420` have `0` `sorry` and `0` custom `axiom`, plus `20` `WantedExt` stubs). Across our `60` frozen module headers, `14/60` modules contain zero external Lean 4 repository citations (`AlwaysGoLeftAndHeavilyLoadedGapCore, MiyazawaRCLAndGlynnWhittCLTCore, ExactStationarySamplingAndCFTPAtlas, PCSTKMSTAndOrienteeringAtlas, SingleSinkBuyAtBulkConstCore, NonUniformJunctionTreeAndHardnessCore, OnlineThroughputRoutingAndVirtualCircuitsCore, LandlordVariableSizeCachingCore, RandomizedGeneralizedCachingAndHardnessTheorem, Ahmadian19KMeansPrimalDualLMPCore, DiscreteSoSMajorityIsStablestTheorem, PoissonBooleanUniquenessAndRSWCore, HeterogeneousBooleanGouereAndCoverageCore, HighDimContinuumSharpnessAndGilbertCore`). Zero precedence claims are made.

| Repository | Pinned Commit | Verified Files | Proof / Stub | Header Citations (of 60) | Clusters & Summary |
|---|---|---:|---|---:|---|
| `facebookresearch/atlas-lean` | `ecdb46911b` | 85 | 65 / 20 | 30/60 | CVRP, ContinuumPercolation, CubeIsoperimetry, ExactSampling, GAPScheduling, GenCaching, HeavyTraffic, KMeans, OnlinePrimalDual, PCSTkMST, ProductForm, Repetitiveness, SamplePathPASTA (21 adjacent, 1 false-friend, 63 overlap): `ListScheduling.lean`, `MetricTSP.lean`, `MetricTSPMatching.lean`, `PrimalDualSetCover.lean`, +81 more |
| `google-deepmind/formal-papers` | `e40841e338` | 84 | 84 / 0 | 41/60 | BuyAtBulk, CVRP, ContinuumPercolation, CubeIsoperimetry, ExactSampling, GAPScheduling, GenCaching, HeavyTraffic, KMeans, OnlinePrimalDual, PCSTkMST, ProductForm, Repetitiveness, SamplePathPASTA, TwoChoices (25 adjacent, 1 false-friend, 58 overlap): `BooleanReverseHypercontractivity.lean`, `DirectedIsoperimetry.lean`, `Hypercontractivity.lean`, `Influence.lean`, +80 more |
| `cslib-community/complexitylib` | `6992f3ef49` | 56 | 56 / 0 | 22/60 | CVRP, ContinuumPercolation, CubeIsoperimetry, ExactSampling, GAPScheduling, GenCaching, HeavyTraffic, KMeans, OnlinePrimalDual, PCSTkMST, Repetitiveness (17 adjacent, 1 false-friend, 38 overlap): `Basic.lean`, `Decode.lean`, `Gonzalez.lean`, `HochbaumShmoys.lean`, +52 more |
| `ShengZhou-dev/LeanQueueingTheory` | `cd0f3eaf3d` | 17 | 17 / 0 | 0/60 | ExactSampling, HeavyTraffic, ProductForm, SamplePathPASTA (17 overlap): `Burke.lean`, `Little.lean`, `LittleBoundary.lean`, `PASTA.lean`, +13 more |
| `openai/math` | `231fff3d84` | 12 | 12 / 0 | 0/60 | ContinuumPercolation, CubeIsoperimetry, ExactSampling, GenCaching, KMeans (4 adjacent, 8 overlap): `GaussianGain.lean`, `Main.lean`, `Main.lean`, `Main.lean`, +8 more |
| `nikhgarg/EconCSLib` | `194edcc95d` | 11 | 11 / 0 | 10/60 | ExactSampling, HeavyTraffic, OnlinePrimalDual, ProductForm, SamplePathPASTA (1 adjacent, 10 overlap): `AdWords.lean`, `QueueLengthPASTA.lean`, `BirthDeathDiffusionScaling.lean`, `Core.lean`, +7 more |
| `TauCetiProject/TauCeti` | `f98bd9c3c2` | 11 | 11 / 0 | 2/60 | ContinuumPercolation, CubeIsoperimetry, ExactSampling, GenCaching (6 adjacent, 5 overlap): `EdgeIsoperimetric.lean`, `Influence.lean`, `Stability.lean`, `Knapsack.lean`, +7 more |
| `Polarnova/FABL` | `164f830312` | 8 | 8 / 0 | 0/60 | CubeIsoperimetry (1 adjacent, 7 overlap): `FKN.lean`, `BooleanInfluence.lean`, `GaussianDisagreement.lean`, `KKL.lean`, +4 more |
| `google-deepmind/formal-papers-2025` | `6ef2753ce1` | 6 | 6 / 0 | 0/60 | CubeIsoperimetry, OnlinePrimalDual, ProductForm, Repetitiveness (3 adjacent, 3 overlap): `SkiRental.lean`, `GlobalHypercontractivity.lean`, `GaussianHypercontractivity.lean`, `OptBWTRL.lean`, +2 more |
| `google-deepmind/formal-papers-2022` | `d343daaa9e` | 5 | 5 / 0 | 0/60 | ContinuumPercolation, ExactSampling, HeavyTraffic, KMeans, ProductForm, SamplePathPASTA (1 adjacent, 2 false-friend, 2 overlap): `StationaryBurke.lean`, `LittlePreemptive.lean`, `CFTP.lean`, `MaxWeight.lean`, +1 more |
| `google-deepmind/formal-papers-2023` | `1e0b608323` | 5 | 5 / 0 | 0/60 | BuyAtBulk, CVRP, OnlinePrimalDual, ProductForm (2 adjacent, 2 false-friend, 1 overlap): `SkiRental.lean`, `VehicleRouting.lean`, `Christofides.lean`, `BurkeStationary.lean`, +1 more |
| `helenkwok/StochCraft` | `92e1eb28b3` | 5 | 5 / 0 | 0/60 | HeavyTraffic, ProductForm, SamplePathPASTA (5 overlap): `ErlangB.lean`, `ErlangC.lean`, `Little.lean`, `MM1.lean`, +1 more |
| `igholami/buy-at-bulk-lean` | `5621e7acc4` | 5 | 5 / 0 | 0/60 | BuyAtBulk (1 adjacent, 4 overlap): `Theorem1.lean`, `NodeGap.lean`, `Main.lean`, `MainApproximation.lean`, +1 more |
| `LeanPool/lean-pool` | `ddacdb6c75` | 5 | 5 / 0 | 0/60 | BuyAtBulk, ContinuumPercolation, CubeIsoperimetry, PCSTkMST, Repetitiveness (2 adjacent, 1 false-friend, 2 overlap): `C126ResolventCompression.lean`, `FunctionalEhrhard.lean`, `EhrhardInequality.lean`, `ExistsIsShapeNormOfAtomLtHalf.lean`, +1 more |
| `roos-j/lean-isoperim` | `7ff0409d71` | 5 | 5 / 0 | 0/60 | CubeIsoperimetry (5 overlap): `Thm_1_1.lean`, `Thm_1_5.lean`, `Thm_1_6.lean`, `3_0_Variants_Bobkov_Inequality.lean`, +1 more |
| `Shilun-Allan-Li/tcslib` | `bd4707b528` | 5 | 5 / 0 | 0/60 | CubeIsoperimetry (5 overlap): `Bobkov.lean`, `Borell.lean`, `GaussianBobkov.lean`, `Invariance.lean`, +1 more |
| `google-deepmind/formal-papers-2026` | `74af66e0ef` | 4 | 4 / 0 | 0/60 | BuyAtBulk, CVRP, CubeIsoperimetry, HeavyTraffic (2 adjacent, 1 false-friend, 1 overlap): `TreeEmbedding.lean`, `VehicleRouting.lean`, `MaxWeight.lean`, `GlobalHypercontractivity.lean` |
| `igholami/online-steiner-forest-lean` | `3849d0427d` | 4 | 4 / 0 | 0/60 | OnlinePrimalDual, PCSTkMST (1 adjacent, 3 overlap): `Main.lean`, `Main.lean`, `TheoremStatements.lean`, `Main.lean` |
| `dsnsgithub/percolation-lean` | `b5b130ba80` | 3 | 3 / 0 | 0/60 | ContinuumPercolation (1 adjacent, 2 overlap): `Solution.lean`, `Uniqueness.lean`, `Sharpness.lean` |
| `licsth/paging-with-delay-formalization` | `0090c27e61` | 3 | 3 / 0 | 0/60 | GenCaching, OnlinePrimalDual (2 adjacent, 1 overlap): `PagingWithDelay.lean`, `Final.lean`, `Final.lean` |
| `random-fields/percolation` | `a230d96c91` | 3 | 3 / 0 | 0/60 | ContinuumPercolation (3 overlap): `BK.lean`, `InfiniteClusterUniqueness.lean`, `RSWHalf.lean` |
| `raresbuhai/sos-lean` | `55c6ed75d2` | 3 | 3 / 0 | 0/60 | CubeIsoperimetry (1 adjacent, 2 overlap): `Basic.lean`, `Boolean.lean`, `FKN.lean` |
| `aaradhyapandeycs/steins-method-lean` | `dbb0306ada` | 2 | 2 / 0 | 0/60 | HeavyTraffic (2 adjacent): `WassersteinBound.lean`, `SteinBounds.lean` |
| `AlexeyMilovanov/BooleanIsoperimetry` | `bdbdde31ea` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry (2 overlap): `Main.lean`, `Effective.lean` |
| `AnirudhG07/LeanBWT-Bzip2` | `743f3ad189` | 2 | 2 / 0 | 0/60 | Repetitiveness (1 adjacent, 1 overlap): `BWT.lean`, `BwtCorrectness.lean` |
| `Beneficial-AI-Foundation/lean-zip` | `9d82a73cae` | 2 | 2 / 0 | 0/60 | Repetitiveness (2 overlap): `LZ77.lean`, `LZ77OptimalCorrect.lean` |
| `chirprush/lean-markov-chains` | `596809cfd0` | 2 | 2 / 0 | 0/60 | ExactSampling, ProductForm (2 adjacent): `Basic.lean`, `Reversible.lean` |
| `epfl-thl2/project-k-median` | `90a3b8ba9e` | 2 | 2 / 0 | 0/60 | KMeans (2 overlap): `Solution.lean`, `Solution.lean` |
| `gbid/power-down-scheduling` | `47eaa7460f` | 2 | 2 / 0 | 0/60 | GAPScheduling, OnlinePrimalDual (2 adjacent): `OfflineBlockEnergy.lean`, `OnlineWindowSplit.lean` |
| `google-deepmind/formal-papers-2020` | `836e7da9aa` | 2 | 2 / 0 | 0/60 | KMeans, Repetitiveness (1 adjacent, 1 overlap): `BWT.lean`, `KMedianConcentration.lean` |
| `google-deepmind/formal-papers-2021` | `004978f6b3` | 2 | 2 / 0 | 0/60 | KMeans, TwoChoices (1 adjacent, 1 false-friend): `KMeansAlgorithm.lean`, `BallsIntoBins.lean` |
| `hendrydong/FormalizeSampling` | `3a71cd4731` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry, ExactSampling (2 adjacent): `LogSobolev.lean`, `DiffusionMain.lean` |
| `IanMcNelly/lean4-tsp-complexity-christofides` | `40039a0386` | 2 | 2 / 0 | 0/60 | CVRP (1 adjacent, 1 overlap): `Christofides.lean`, `TSPComplexity.lean` |
| `imaami/debruijn-q` | `a4e83e13b6` | 2 | 2 / 0 | 0/60 | Repetitiveness (2 adjacent): `LowerBound.lean`, `UpperBound.lean` |
| `KyeYongChoo/fyp_scheduling_algorithms` | `eab864c54b` | 2 | 2 / 0 | 0/60 | GAPScheduling (2 adjacent): `SJFOptimalityGivenSamePast.lean`, `SRTFOptimality.lean` |
| `leanprover/sos` | `fb7ae41760` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry (2 adjacent): `Engine.lean`, `Tactic.lean` |
| `licsth/paging-with-delay-pmd-formalization` | `e3441f0aba` | 2 | 2 / 0 | 0/60 | GenCaching, OnlinePrimalDual (1 adjacent, 1 overlap): `PagingWithDelay.lean`, `Main.lean` |
| `lunjiah/k-median-verification` | `b14b0c3216` | 2 | 2 / 0 | 0/60 | KMeans (2 overlap): `MainResult.lean`, `TheoremOneOne.lean` |
| `or4nge19/MCMC` | `581afc0b97` | 2 | 2 / 0 | 0/60 | ExactSampling (2 adjacent): `MartinBoundary.lean`, `Basic.lean` |
| `roos-j/lean-booleanfun` | `3a75a65610` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry (2 adjacent): `Arrow.lean`, `Basic.lean` |
| `sergei-shteiner/differential-symmetric-max-tsp` | `c3acff3f5b` | 2 | 2 / 0 | 0/60 | CVRP (2 adjacent): `Main.lean`, `MainTheorem.lean` |
| `tejasvi/hamming-cube-poincare-lean` | `a414cc1b37` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry (1 adjacent, 1 overlap): `Assembly.lean`, `Main.lean` |
| `tomhutchcroft/perclib` | `dbf2ec8321` | 2 | 2 / 0 | 0/60 | ContinuumPercolation (1 adjacent, 1 overlap): `SharpnessThreshold.lean`, `UniformVolumeTail.lean` |
| `XinyuanXie-hub/GaussianPerimeter` | `c54671095b` | 2 | 2 / 0 | 0/60 | CubeIsoperimetry (2 adjacent): `LimitBound.lean`, `NazarovLimit.lean` |
| `zijie123123/Sharpness` | `b9c4102c8a` | 2 | 2 / 0 | 0/60 | ContinuumPercolation (1 adjacent, 1 overlap): `Main.lean`, `Russo.lean` |
| `0thernes/ultrametrica` | `d8ebe5eed9` | 1 | 1 / 0 | 0/60 | BuyAtBulk (1 adjacent): `Basic.lean` |
| `3mur/thue-morse-lean` | `e7e802f1e7` | 1 | 1 / 0 | 0/60 | Repetitiveness (1 adjacent): `Basic.lean` |
| `AmShZ/steiner-forest` | `aa0f64af0f` | 1 | 1 / 0 | 0/60 | PCSTkMST (1 overlap): `Main.lean` |
| `asarkar17812/qsd_response_geometry_public` | `a5cf5380fb` | 1 | 1 / 0 | 0/60 | HeavyTraffic (1 adjacent): `UnboundedLyapunovKernel.lean` |
| `blake-holman/quantum-noise-stability-lean` | `65ee72f51b` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Thm_QNoiseStab_theorem_3_4.lean` |
| `bobashopcashier/Mean_Field_Limits_Lean` | `0bffea7846` | 1 | 1 / 0 | 0/60 | TwoChoices (1 adjacent): `ActualGlobalUniqueness.lean` |
| `burgerge/two-processor-session-scheduling` | `28ee5e0d4d` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 adjacent): `MO124631.lean` |
| `CaptainSude/exclusion-percolation-31-36` | `53d8df70b9` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `AdaptiveExchange.lean` |
| `casey2346/trust-aware-learning-augmented-lean-proofs` | `72c9c83570` | 1 | 1 / 0 | 0/60 | OnlinePrimalDual (1 overlap): `SkiRentalBasic.lean` |
| `DBosch0/Gaussian-Comparison-Formalization` | `c66b914958` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Poincare.lean` |
| `drbh/scheduling-proof-exploration` | `6faeb33e9b` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 adjacent): `HierarchySoundness.lean` |
| `hojonathanho/isoperimetric` | `29768f8bee` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Isoperimetric.lean` |
| `human-ai-mathematics/kls-lean` | `1f4d307125` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `ThmCompactBorellLogconcavityEquivalence.lean` |
| `JD-Jones-ASES/graham-lpt-lean` | `c8ed035b40` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 adjacent): `LPTBound.lean` |
| `JD-Jones-ASES/persistent-sos` | `54dc5a01cc` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Main.lean` |
| `joangorting/ainders-l2-makespan-barrier` | `ffcf6a8ed0` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 adjacent): `Stable.lean` |
| `kim-em/isoperimetric` | `919aa52aca` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Planar.lean` |
| `kim-em/lean-zip` | `2f7a63f381` | 1 | 1 / 0 | 0/60 | Repetitiveness (1 overlap): `LZ77.lean` |
| `latentspacetime/tsp-inapproximability` | `cfdde5ade7` | 1 | 1 / 0 | 0/60 | CVRP (1 adjacent): `PathTspCorollary.lean` |
| `lean-dojo/TorchLean` | `71f513f886` | 1 | 1 / 0 | 0/60 | KMeans (1 adjacent): `KMeans.lean` |
| `leanprover/cslib` | `573984db55` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 false-friend): `FairScheduler.lean` |
| `Lemon4ksan/przm` | `fd42ecf092` | 1 | 1 / 0 | 0/60 | Repetitiveness (1 adjacent): `GrammarSingularity.lean` |
| `mahdi-jfri/MetricTSPBelow3Over2` | `46e728bc33` | 1 | 1 / 0 | 4/60 | CVRP (1 overlap): `Main.lean` |
| `mahdi-jfri/tcs-formalizations` | `a0ce13ed0f` | 1 | 1 / 0 | 0/60 | CVRP (1 overlap): `Solution.lean` |
| `mathieu-molina/optimal-online-stochastic-matching-lean` | `3f57125398` | 1 | 1 / 0 | 0/60 | OnlinePrimalDual (1 adjacent): `PoissonOptimalRatio.lean` |
| `mcmorrod-web/lean-complexity-theory` | `e81891ca3f` | 1 | 1 / 0 | 0/60 | BuyAtBulk, GenCaching, PCSTkMST (1 adjacent): `RelaxationGaps.lean` |
| `mmaaz-git/sostactic` | `a00e31e62d` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `Tactic.lean` |
| `mrdouglasny/markov-semigroups` | `0b5dd80ad9` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry, ExactSampling (1 overlap): `EuclideanHypercontractive.lean` |
| `mt0-svg/stochastic-bco` | `335d433e38` | 1 | 1 / 0 | 2/60 | ExactSampling (1 overlap): `Cftp.lean` |
| `nitromannitol/percolation-after-anthropic` | `d1d539ec0f` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `Solution.lean` |
| `nitromannitol/Percolation-Cluster-Homogenization` | `8ca9642993` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `KestenTheorem.lean` |
| `obinnaokechukwu/cycle-gap-lowerbound-lean` | `ff4e1b5313` | 1 | 1 / 0 | 0/60 | TwoChoices (1 overlap): `GapCorollary.lean` |
| `PeaBrane/lr-continuity-lean` | `89e39848c0` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `Main.lean` |
| `Polarnova/ProbabilityApproximation` | `a2fc5bda87` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry, HeavyTraffic (1 adjacent): `Induction.lean` |
| `QNFO/ultrametric-lean` | `6e67359663` | 1 | 1 / 0 | 0/60 | BuyAtBulk (1 adjacent): `Basic.lean` |
| `quentinhaenn/radius-clustering-lean` | `b4a6dcd57f` | 1 | 1 / 0 | 0/60 | KMeans (1 adjacent): `L_clust_npc.lean` |
| `SamuelSchlesinger/analysis-of-boolean-functions` | `8fcfb4c1c2` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `FourierExpansion.lean` |
| `scottnarmstrong/MarkovProcess` | `2486404169` | 1 | 1 / 0 | 0/60 | ExactSampling, ProductForm (1 adjacent): `Generation.lean` |
| `scottnarmstrong/Superdiffusion` | `880be9a903` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `Solution.lean` |
| `sntntHb/bowtie-percolation-lean4` | `280b11142d` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `BowtiePercolation.lean` |
| `T1mberland/lean-log-sobolev` | `1a95157e7d` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `TaylorBound.lean` |
| `TEAM-42KR/site-percolation-square-lattice-lean` | `61c0b721c2` | 1 | 1 / 0 | 0/60 | ContinuumPercolation (1 adjacent): `Final.lean` |
| `teganwilson/CompetitiveRandomOrderCorrelationkClustering-Lean` | `119c6ec864` | 1 | 1 / 0 | 0/60 | KMeans, OnlinePrimalDual (1 adjacent): `Basic.lean` |
| `TheBlankBeyond/mean-busy-date-scheduling` | `de1bfab3f3` | 1 | 1 / 0 | 0/60 | GAPScheduling (1 adjacent): `Dual.lean` |
| `vaclavrozhon/smoothed-kmeans` | `c0c84ce291` | 1 | 1 / 0 | 0/60 | KMeans (1 overlap): `D2Sampling.lean` |
| `vakiliana/streaming-weighted-set-cover` | `b7165e7015` | 1 | 1 / 0 | 0/60 | OnlinePrimalDual (1 adjacent): `Complete.lean` |
| `vkas0812-sys/vrp-capacity-allocation-profiles` | `2a9a5ad52e` | 1 | 1 / 0 | 0/60 | CVRP (1 adjacent): `VrpCapacityAllocationProofs.lean` |
| `vltanh/lean4-banach-probability` | `99a20ee58a` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 overlap): `Vector.lean` |
| `xukai92/mcmc-lean` | `3b97645ff5` | 1 | 1 / 0 | 0/60 | ExactSampling (1 adjacent): `GreedyTransportCompleteness.lean` |
| `yuanchenyang/lean_low_rank_univariate_sos` | `1fccd921a4` | 1 | 1 / 0 | 0/60 | CubeIsoperimetry (1 adjacent): `RankTwoMain.lean` |
| `zianyan233/circle-facility-location` | `fe8bfe6d94` | 1 | 1 / 0 | 0/60 | KMeans (1 adjacent): `CircleFacilityLocation.lean` |
| `zianyan233/euclidean-lp-facility-location` | `88f9f0e3ae` | 1 | 1 / 0 | 0/60 | KMeans (1 adjacent): `EuclideanLpFacility.lean` |
| `zianyan233/online-parallel-scheduling` | `d3333ba993` | 1 | 1 / 0 | 0/60 | GAPScheduling, OnlinePrimalDual (1 adjacent): `OnlineParallelScheduling.lean` |

---

## 8. Section-by-Section Claim-to-Declaration Mapping (`main.tex` -> `PNP/*.lean`)


### 8.1 `TwoChoices` (32 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BalancedAllocationsLayeredInductionCore` | `runGreedyD` | def | L311 | `propext` |
| `BalancedAllocationsLayeredInductionCore` | `greedyD_height_prob_eq` | thm | L869 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `chernoff_e_seqHitCount` | thm | L666 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `layeredRec_closed_form` | thm | L914 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `layeredRec_fixed_point` | thm | L948 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `layeredRec_half_d2_explosion` | thm | L1034 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `abkuKStop_spec` | thm | L1152 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `greedyD_layer_step_prob` | thm | L1228 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `abku99_d_choice_max_load_whp` | thm | L1603 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `d1_max_load_upper_bound` | thm | L1759 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `d1_exact_load_neg_corr` | thm | L2164 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `d1_max_load_lower_bound_general` | thm | L2407 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `d1_max_load_omega_log_div_loglog` | thm | L2550 | `propext`, `Classical.choice`, `Quot.sound` |
| `BalancedAllocationsLayeredInductionCore` | `abku99_d1_vs_d2_exponential_chasm` | thm | L2668 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `d1_heavily_loaded_quadPot_exact` | thm | L3065 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `phiD_spec` | thm | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `phiD_two_eq_golden` | thm | L298 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `vocking_beats_abku_leading_const` | thm | L314 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `vocking03_horizon_bound` | thm | L469 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `alwaysGoLeft_group_prob_le` | thm | L636 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `exact_n4_m4_finite_hierarchy` | thm | L1581 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `ptw15_cosh_potential_contraction` | thm | L2565 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `ptw15_m_independent_potential_ceiling` | thm | L2881 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlwaysGoLeftAndHeavilyLoadedGapCore` | `ptw15_witness_neg_half_vs_pos_three_quarters` | thm | L2911 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `sqdEquil_stationary` | thm | L174 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `mitzenmacher01_sqd_equilibrium_unique` | thm | L204 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `mitzenmacher01_mean_queue_chasm` | thm | L293 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `mitzenmacher01_supercritical_11_10_blowup` | thm | L875 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `empTail` | def | L953 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `sqd_finite_n_generator_eq_fluid` | thm | L1129 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `mitzenmacher01_weighted_lyapunov_exp_convergence` | thm | L597 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupermarketMeanFieldDoublyExpTheorem` | `luczak_mcdiarmid06_integrality_snap` | thm | L1633 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.2 `SamplePathPASTA` (42 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BrumelleHeymanStidhamAndOperationalCore` | `ContArrivalStream` | ind | L92 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `ContCostProcess` | ind | L259 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `heyman_stidham80_finite_horizon_bracket` | thm | L306 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `heyman_stidham80_continuous_H_eq_lambda_G` | thm | L382 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `stidham74_positive_rate_forces_wk_div_ak_zero` | thm | L552 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `little61_stationary_L_eq_lambda_W` | thm | L593 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `stidham74_wk_over_ak_boundary_trap` | thm | L609 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `sysWorkProcess` | def | L1170 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `integral_sysWorkDensity` | thm | L1159 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `brumelle71_continuous_work_in_system_limit` | thm | L1190 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `brumelle71_gg1_virtual_wait_eq_system_work` | thm | L1272 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `brumelle71_exact_23_16_covariance_witness` | thm | L1501 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `OperationalNetwork` | ind | L1658 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `denning_buzen78_utilization_and_forced_flow` | thm | L1743 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `denning_buzen78_interactive_response_law` | thm | L1765 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `denning_buzen78_interactive_bottleneck_bounds` | thm | L1781 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `denning_buzen78_nonflow_balance_perturbation` | thm | L1823 | `propext`, `Classical.choice`, `Quot.sound` |
| `BrumelleHeymanStidhamAndOperationalCore` | `denning_buzen78_bottleneck_crossover_witness` | thm | L1839 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `WolffLAAPartition` | ind | L94 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `wolffMartingale` | def | L141 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `wolff82_laa_martingale_zero_mean` | thm | L209 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `wolff82_laa_martingale_l2_bound` | thm | L244 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `wolff82_ergodic_pasta_almost_sure` | thm | L496 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `wolff82_anticipation_breaks_pasta` | thm | L540 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `palmExpect` | def | L562 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `melamed_whitt90_asta_covariance_identity` | thm | L572 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `melamed_whitt90_distributional_asta_iff` | thm | L641 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `melamed_whitt90_upward_antipasta_tv_quarter` | thm | L679 | `propext`, `Classical.choice`, `Quot.sound` |
| `SamplePathConservationAndPASTAAtlas` | `pinsker_antipasta_tv_chi_sq_bridge` | thm | L208 | `propext`, `Classical.choice`, `Quot.sound` |
| `WolffPASTAAndAntiPASTAConservationCore` | `melamed_whitt90_nonpoisson_asta_and_moment_only_trap` | thm | L740 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.CadlagPiecewiseTrajectory` | ind | L81 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.miyazawa94_finite_horizon_rcl` | thm | L190 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.cadlagJump_eq_rightLim_sub_leftLim` | thm | L159 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.miyazawa94_integrability_counterexample` | thm | L508 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_indirect_centered_identity` | thm | L622 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_slutsky_bounded_lipschitz` | thm | L724 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_fclt_equivalence` | thm | L824 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_known_lambda_fclt` | thm | L886 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_asymptotic_variance_equivalence` | thm | L1071 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.glynn_whitt89_antithetic_counterexample` | thm | L1162 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.miyazawa94_stationary_rcl` | thm | L352 | `propext`, `Classical.choice`, `Quot.sound` |
| `MiyazawaRCLAndGlynnWhittCLTCore` | `PNP.MiyazawaRCLAndGlynnWhittCLT.miyazawa94_mg1_workload_rcl_pollaczek_khinchin` | thm | L490 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.3 `ProductForm` (37 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `JacksonQuasiReversibilityCore` | `stationary_birth_death_reversible` | thm | L2386 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `burke_1956_mms_time_reversible` | thm | L2857 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `mmsEq_hasSum_one` | thm | L2832 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `mmsEq_departure_flux` | thm | L2844 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `dtmc_reversible_iff_kolmogorov_cycle` | thm | L2690 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `rateMatrix_reversible_iff_kolmogorov_cycle` | thm | L2735 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `cycle_three_balanced_vs_imbalanced_witness` | thm | L3382 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `OpenJacksonNet` | ind | L3028 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `neumannTraffic` | def | L3077 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `jackson_traffic_neumann_unique` | thm | L3083 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `jacksonProdMeasure` | def | L3125 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `jackson_prodMeasure_hasSum_one` | thm | L3130 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `jackson_1957_1963_local_and_global_balance` | thm | L3192 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `jackson_two_station_feedback_witness` | thm | L3413 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `reich_1957_tandem_product_and_sojourn` | thm | L2924 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `md1_interdeparture_not_poisson` | thm | L3002 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `ClosedNetwork` | ind | L92 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `gordon_newell_local_balance` | thm | L360 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `gordon_newell_1967_product_form` | thm | L425 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `buzen_1973_convolution_eq_normConst` | thm | L692 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `buzen_1973_performance_identities` | thm | L793 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `reiser_lavenberg_1980_arrival_theorem` | thm | L899 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `mvaRun` | def | L928 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `mva_1980_equivalence_with_gordon_newell` | thm | L1048 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `gn73_three_station_witness` | thm | L1130 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `mva_is_delay_vs_naive_witness` | thm | L1229 | `propext`, `Classical.choice`, `Quot.sound` |
| `GordonNewellBuzenMVAConvolutionCore` | `finite_buffer_b2_eq_1_blocking_failure` | thm | L1306 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `bcmp_1975_phase_insensitivity` | thm | L600 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `bcmp_1975_mean_matched_macro_invariance` | thm | L655 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `bcmp_1975_class_phase_local_balance` | thm | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `kelly_1975_symmetric_queue_quasi_reversible` | thm | L782 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `whittle_1985_partial_balance_vs_global_only` | thm | L819 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `bcmp_heterogeneous_fcfs_breakdown_witness` | thm | L1009 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProductFormQueueingAndInsensitivityAtlas` | `bridge_bcmp_type1_vs_dai95_reentrant_instability` | thm | L138 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `burke_1956_departure_poisson_and_past_indep` | thm | L2881 | `propext`, `Classical.choice`, `Quot.sound` |
| `JacksonQuasiReversibilityCore` | `walrand_1983_cascade_product_form` | thm | L3314 | `propext`, `Classical.choice`, `Quot.sound` |
| `BCMPMulticlassInsensitivityCore` | `schassberger_1977_gsmp_insensitivity` | thm | L880 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.4 `HeavyTraffic` (43 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `LyapunovDriftStateSpaceCollapseCore` | `IsCRPCondition` | ind | L372 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `stolyar04_crp_maxweight_perp_pressure` | thm | L389 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `unused_service_perp_complementarity_nonpos` | thm | L476 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `perp_unused_service_quad_drop` | thm | L504 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `stolyar04_crp_1d_ssc_drift` | thm | L558 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `stolyar04_non_crp_2d_cone_counterexample` | thm | L623 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `shah_wischik12_multiplicative_ssc_ratio_bound` | thm | L731 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `shah_wischik12_multiplicative_cone_tail` | thm | L758 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `gnt06_drift_plus_penalty_tradeoff` | thm | L797 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `gnt06_dpp_policy_dominance` | thm | L843 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `stationary_kernel_expect_eq` | thm | L958 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `eryilmaz_srikant12_thm1_perp_moment_bounds` | thm | L1099 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `parallel_unused_service_cross_term_cancellation` | thm | L1316 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `eryilmaz_srikant12_thm3_jsq_perp_drift` | thm | L1363 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `jsq_n4_quadratic_perp_drift_witness` | thm | L1422 | `propext`, `Classical.choice`, `Quot.sound` |
| `LyapunovDriftStateSpaceCollapseCore` | `eryilmaz_srikant12_thm2_heavy_traffic_upper_bound` | thm | L1344 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj` | def | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj_orth_complement` | thm | L161 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj_perm_const` | thm | L207 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj_basis_normSq` | thm | L237 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbarConeProj_uncorrelated_variance` | thm | L290 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `maguluri_srikant16_heavy_traffic_mean_limit` | thm | L426 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `correlated_arrivals_break_ms16_scaling` | thm | L505 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `crossbar_i2_non_cone_residual_witness` | thm | L535 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `pgf` | def | L579 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `queueing_transform_moment_limits` | thm | L895 | `propext`, `Classical.choice`, `Quot.sound` |
| `CrossbarHeavyTrafficConeScalingCore` | `queueing_transform_ereal_witness` | thm | L1100 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `stdNormalHazard_strictMono` | thm | L357 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `stdNormalHazard_mills_bounds` | thm | L401 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `gmrDelayLimit` | def | L622 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `gmrDelayLimit_mem_Ioo` | thm | L626 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `gmrDelayLimit_strictAnti` | thm | L635 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `gmrDelayLimit_tendsto_mmn_at_zero_abandon` | thm | L677 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `erlangA_birth_death_invariant_on_real` | thm | L797 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `mmn_nonpositive_beta_diverges` | thm | L864 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `gmr02_finite_R_poisson_witness` | thm | L1075 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `bdf16_ou_stein_gradient_le_one` | thm | L1386 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `bdf16_ou_stein_second_deriv_le_two` | thm | L1530 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `bdf16_wasserstein_inv_sqrt_rate` | thm | L1666 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `jsq_arrival_preserves_layers_ge_three` | thm | L1763 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `eg18_2d_qed_reflected_lyapunov` | thm | L1807 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `mbvlw18_jsqd_universality_sufficiency` | thm | L1939 | `propext`, `Classical.choice`, `Quot.sound` |
| `ErlangAQEDAndJSQUniversalityTheorem` | `mbvlw18_jsqd_subthreshold_breakdown` | thm | L2001 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.5 `ExactSampling` (33 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ProppWilsonMonotoneCFTPCore` | `RandomMapChain` | ind | L93 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `proppWilson_unbounded_cftp_exact` | thm | L743 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `coalesce_implies_unique_stationary` | thm | L822 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `coalesced_iff_extremal` | thm | L494 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `patienceChain` | def | L877 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `patienceChain_T2_abort_tv_bias` | thm | L943 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProppWilsonMonotoneCFTPCore` | `fwdEval_coalesce_not_frozen` | thm | L1030 | `propext` |
| `ProppWilsonMonotoneCFTPCore` | `letac_injective_no_finite_coalescence` | thm | L1069 | `#[]` |
| `ProppWilsonMonotoneCFTPCore` | `letacBinary_t10_nonzero` | thm | L1143 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `fillJointDist` | def | L509 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `fill98_bayes_factor_invariance` | thm | L689 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `fill98_zero_bias` | thm | L726 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `patienceChain_fill98_zero_bias_all_roots` | thm | L761 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `fmmr00_generalized_fill_user_unbiased` | thm | L874 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `fmmr00_rejection_envelope_equiv` | thm | L956 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `wilson00_stationary_fixed_point` | thm | L1015 | `propext`, `Classical.choice`, `Quot.sound` |
| `FillInterruptibleExactSamplingCore` | `wilson00_readOnce_tv_le` | thm | L1168 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `HasCoalescingBlockSRS` | def | L205 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `HasDoeblinMinorization` | def | L213 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `IsUniformlyErgodic` | def | L219 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `fossTweedie98_cftp_iff_doeblin_uniform_ergodic` | thm | L737 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `dobrushin_tvDist_contraction` | thm | L227 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `bijection_coupling_never_coalesces` | thm | L751 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `loynes_bwdEval_lindley_eq` | thm | L115 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `loynes_lindley_not_uniform_coalescent` | thm | L172 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `IsAntitoneStep` | def | L776 | `#[]` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `crossed_nested_interval` | thm | L818 | `#[]` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `crossed_coalesce_iff` | thm | L831 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `hcGlauberChain_inducedKernel` | thm | L889 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `hcCrossed_coalesce_of_eq` | thm | L1002 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `k2_and_p3_anti_monotone_cftp_witness` | thm | L1044 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `murdochGreen98_total_multigamma_k_image_collapse` | thm | L1199 | `propext`, `Classical.choice`, `Quot.sound` |
| `FossTweedieBackwardSRSAndAntiCFTPCore` | `murdochGreen98_grid_dominating_envelope` | thm | L1351 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.6 `CVRP` (30 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `CVRPIteratedTourPartitioningCore` | `CVRPMetric` | ind | L145 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `SplittableCVRPSolution` | ind | L866 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `hrk85_radial_lower_bound_splittable` | thm | L885 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `bdo06_radial_internal_slack_lb` | thm | L2429 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `hrk85_opt_tsp_le_cvrp` | thm | L626 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `customerCycle_le_fullTour` | thm | L651 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `nonMetric4_tsp_over_cvrp_counterexample` | thm | L3104 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `hrk85_exact_q_shift_cyclic_average` | thm | L1173 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `ag90_path_q_shift_exact_average` | thm | L1575 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `hrk85_cyclic_itp_approx_bound` | thm | L1301 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `ag90_splittable_itp_approx_bound` | thm | L1724 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `ag87_unsplittable_bounded_capacity_approx` | thm | L2002 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `cvrp7_complete_witness` | thm | L3050 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `sat3_reduces_to_cvrp` | thm | L525 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `verifyCVRP_iff` | thm | L155 | `propext`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `sat3_reduces_to_tcvrp` | thm | L1194 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `llm91_partition_reduces_to_tcvrp` | thm | L1084 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `llm91_six_node_broom_three_halves_witness` | thm | L1276 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `tree_exists_balanced_centroid` | thm | L1665 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `btv23_weighted_detour_identity` | thm | L114 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `btv23_markov_heavy_detour_bound` | thm | L168 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `fmrs25_bernoulli_ceil_half_le_three_quarters` | thm | L407 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `fmrs25_lp_guided_alpha_plus_one_plus_ln2` | thm | L604 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `log_two_lt_rational_bound` | thm | L583 | `propext`, `Classical.choice`, `Quot.sound` |
| `CVRPIteratedTourPartitioningCore` | `bdo06_cubic_slack_dichotomy` | thm | L2541 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `hk98_splittable_tree_three_halves` | thm | L1418 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `mz25_three_tier_packing_bound` | thm | L1478 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `btv23_splittable_sub_alpha_plus_one` | thm | L236 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubAlphaPlusOneCVRPDichotomyCore` | `fmrs25_combinatorial_alpha_plus_seven_quarters` | thm | L444 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeCVRPHardnessAndPTASSeparationCore` | `mz23_demand_rounding_cost_bound` | thm | L1438 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.7 `PCSTkMST` (34 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `PCSTLMPPruningAndCutLPGapCore` | `PCSTInst` | ind | L103 | `propext`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `PCSTDualPacking` | ind | L458 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `PCSTSetPrimal` | ind | L274 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `pcst_set_weak_duality` | thm | L485 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `pcst_dual_le_integral_cost` | thm | L561 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `BGSLWPrimal` | ind | L178 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `bgslw93_cycle_cut_lp_gap_parametric` | thm | L1273 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `bgslw93_general_threshold_rounding` | thm | L659 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `PCSTGWMoatRun` | ind | L1301 | `propext`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `pcst_contracted_tree_active_deg_bound` | thm | L1340 | `propext`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `fffp07_gw_reverse_delete_lmp_theorem` | thm | L1356 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `fffp12_sp_globally_optimal_subtree` | thm | L1722 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTLMPPruningAndCutLPGapCore` | `fffp07_twelve_node_strong_pruning_counterexample` | thm | L1921 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `abhk11_sub_two_combiner_theorem` | thm | L222 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `abhk11_five_node_vt3_violation_witness` | thm | L472 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `aghjm24_general_potential_combiner` | thm | L581 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `aghjm24_sub_17994_pcst_bound_and_landscape` | thm | L624 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `kmst_lagrangian_weak_duality` | thm | L103 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `kmst_cut_lp_gap_two_witness` | thm | L212 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `crw04_bipoint_lmp_convex_combination` | thm | L675 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `crw04_lagrangian_three_approx_kmst` | thm | L875 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubTwoPCSTCombinerAndMoatCore` | `crw04_threshold_jump_discontinuity_witness` | thm | L747 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `GargBMWWKernelPruningCert` | ind | L128 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `garg05_bmww23_kmst_two_approx_theorem` | thm | L165 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `garg05_bmww23_neutral_potential_invariance` | thm | L201 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `bcklmm07_segment_excess_budget_theorem` | thm | L313 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `ckp12_two_plus_eps_orienteering_theorem` | thm | L452 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `OrienteeringInstance` | def | L479 | `#[]` |
| `KMSTLagrangeanAndMinExcessCore` | `orienteering_np_cert_iff` | thm | L585 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `sipser_3sat_to_dirSTHamPath_iff` | thm | L3128 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `dirToUndir_stHamPath_iff` | thm | L1349 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `gt39_st_ham_path_to_orienteering_reduction` | thm | L796 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMSTLagrangeanAndMinExcessCore` | `glv87_3sat_to_orienteering_np_hard` | thm | L3163 | `propext`, `Classical.choice`, `Quot.sound` |
| `PCSTKMSTAndOrienteeringAtlas` | `pcst_kmst_and_orienteering_atlas` | thm | L308 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.8 `BuyAtBulk` (42 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BuyAtBulkSubadditiveAndTreeRedCore` | `ConcaveNonnegCost` | ind | L111 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `concave_implies_subadditive` | thm | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `superadditive_square_failure_witness` | thm | L408 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `DoublingCapacityGrid` | ind | L425 | `#[]` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `SubadditiveCost` | ind | L98 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `pwlLowerEnvelope` | def | L522 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_subadditive_doubling_envelope_sandwich` | thm | L485 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_concave_linearization_two_approx` | thm | L538 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_max_cable_envelope_sandwich` | thm | L642 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_rational_concave_witness` | thm | L706 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `RootedTree` | ind | L814 | `propext`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `bbGraphCost` | def | L808 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_tree_routing_optimal` | thm | L977 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `AlphaTreeDist` | ind | L1266 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_tree_embedding_expected_cost_le_alpha_opt` | thm | L1296 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_parametric_o_alpha_approx` | thm | L1464 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `aa97_lifted_tree_cost_le_tree_cost` | thm | L1346 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `SingleSinkFlow` | ind | L1499 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `concave_single_sink_acyclic_opt` | thm | L2523 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `scrs01_cable_buy_at_bulk_two_approx_tree` | thm | L2713 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `cable_envelope_le_two_mul_bundle` | thm | L2605 | `propext`, `Classical.choice`, `Quot.sound` |
| `BuyAtBulkSubadditiveAndTreeRedCore` | `scrs01_eight_sevenths_cyclic_separation_witness` | thm | L2772 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `SSBBPipeLP` | ind | L214 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `talwar02_cut_capacity_lower_bound` | thm | L292 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `talwar02_lp_weak_duality` | thm | L387 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `talwar02_lp_integrality_gap_witness` | thm | L457 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `CostDistanceTreeInstance` | ind | L698 | `propext`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `mmp08_halving_step_bound` | thm | L975 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `mmp08_nonuniform_ssbb_to_cost_distance` | thm | L1095 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `mmp08_two_metric_91x_failure_witness` | thm | L1118 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `chks10_greedy_harmonic_peeling_bound` | thm | L159 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `chks10_log4_h_approx` | thm | L248 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `ck05_vs_chks10_asymptotic_tower` | thm | L318 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `inP_implies_inZPTIMEPolylog` | thm | L408 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `andrews04_exponent_hierarchy` | thm | L440 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `andrews04_uniform_and_nonuniform_hardness` | thm | L509 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `gmm09_constant_factor_single_sink` | thm | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `talwar02_constant_integrality_gap` | thm | L415 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `gkr03_rent_or_buy_expected_cost` | thm | L611 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `gr10_core_detouring_20_42` | thm | L659 | `propext`, `Classical.choice`, `Quot.sound` |
| `SingleSinkBuyAtBulkConstCore` | `mmp08_cost_distance_log_k_approx` | thm | L1069 | `propext`, `Classical.choice`, `Quot.sound` |
| `NonUniformJunctionTreeAndHardnessCore` | `junction_tree_reduces_to_two_mmp08` | thm | L97 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.9 `GAPScheduling` (40 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ShmoysTardosGAPBicriteriaRoundingCore` | `st93BipartiteMatrix` | def | L464 | `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `st93_bipartite_isTotallyUnimodular` | thm | L471 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `st93_slot_lp_basic_solution_zero_one` | thm | L489 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `bipartite_fractional_to_integral_matching` | thm | L1255 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `GAPPrunedLPSol` | ind | L143 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `shmoys_tardos_bicriteria_rounding` | thm | L1342 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `unpruned_gap_parametric_K_blowup` | thm | L1562 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `unpruned_gap_100x_blowup_witness` | thm | L1595 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `queyranne_supermodular` | thm | L331 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `perm_completion_in_queyranne_polytope` | thm | L401 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `perm_completion_tight_on_prefix` | thm | L423 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `queyranne_smith_linear_minimization` | thm | L454 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `hssw97_prec_two_approx` | thm | L530 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `IntervalLPSol` | ind | L582 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `hssw97_interval_lp_eight_approx` | thm | L606 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `gqssw_exact_exp_kernel_integral` | thm | L818 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `PreemptiveAlphaSchedule` | ind | L716 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `gqssw02_alpha_point_e_over_e_minus_one_approx` | thm | L853 | `propext`, `Classical.choice`, `Quot.sound` |
| `GAPAndWeightedCompletionSchedulingAtlas` | `skutella_gqssw_hssw_ratio_ladder` | thm | L129 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutellaM_psd` | thm | L307 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutellaF` | def | L289 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutellaF_convex` | thm | L441 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutella_expected_alg_eq_exact_prob_sum` | thm | L649 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutella01_three_halves_approx` | thm | L814 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutella_refutes_max_D_QPhalf_le_opt` | thm | L875 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `skutella_witness_exact_verification` | thm | L987 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `am09_exact_opt_equivalence` | thm | L1686 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `am09_three_cycle_witness` | thm | L1707 | `propext`, `Classical.choice`, `Quot.sound` |
| `ShmoysTardosGAPBicriteriaRoundingCore` | `gj79_generalized_assignment_np_complete_reduction` | thm | L1900 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `total_completion_release_np_complete_reduction` | thm | L1854 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `weighted_completion_release_np_complete_reduction` | thm | L1914 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `lrk78_prec_weighted_completion_np_complete_reduction` | thm | L3228 | `propext`, `Classical.choice`, `Quot.sound` |
| `CompletionTimePolytopeAndPrecedenceCore` | `dd00_unit_parallel_task_np_complete_reduction` | thm | L3482 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `bk09_soundness_lower_bound` | thm | L1746 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `bk09_layered_completeness_upper_bound` | thm | L1865 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `bk09_two_minus_eps_ratio_gap` | thm | L1962 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `bk09_concrete_staircase_vs_complete_gap` | thm | L2021 | `propext`, `Classical.choice`, `Quot.sound` |
| `SkutellaConvexQPSchedulingAndUGCCore` | `bk09_ugc_conditional_two_minus_eps_hardness` | thm | L2005 | `propext`, `Classical.choice`, `Quot.sound` |
| `GAPAndWeightedCompletionSchedulingAtlas` | `sseh_to_ugc_to_bk09_prec_hardness_transfer` | thm | L231 | `propext`, `Classical.choice`, `Quot.sound` |
| `GAPAndWeightedCompletionSchedulingAtlas` | `gap_and_weighted_completion_scheduling_atlas` | thm | L332 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.10 `OnlinePrimalDual` (41 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `PackingLP` | ind | L90 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `PackingEnvelope` | ind | L221 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackRun` | def | L303 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackRun_dual_monotone` | thm | L763 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackRun_dual_feasible` | thm | L782 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09PackPrimal` | def | L776 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_online_packing_log_dB_competitive` | thm | L807 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_online_packing_log_n_specialization` | thm | L900 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_packing_witness` | thm | L948 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `BoxCoveringLP` | ind | L1016 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09BoxPhaseRun` | def | L1255 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_box_phase_competitive` | thm | L1776 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_box_eleven_vs_unconstrained_two_witness` | thm | L1918 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `ThroughputRoutingInst` | ind | L177 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93Run` | def | L261 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93_weighted_throughput_competitive` | thm | L476 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93_throughput_competitive` | thm | L561 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapBound_le_log` | thm | L115 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aap93_p8_b4_witness` | thm | L582 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `timeExpandInst` | def | L1002 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapw01_known_duration_throughput` | thm | L1107 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapw01_single_phase_log_congestion` | thm | L1422 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapw01_unknown_duration_nonpreemptive_lb` | thm | L1141 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapw01_non_rerouting_sqrt_m_congestion_lb` | thm | L1262 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `onlineCoupledPot` | def | L301 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09_pessimistic_conditional_identity` | thm | L134 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09_online_step_nonincreasing` | thm | L337 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09_online_pessimistic_derand` | thm | L517 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn09_pessimistic_nine_sixteenths_witness` | thm | L252 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `CutCoveringNetInst` | ind | L619 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06Run` | def | L704 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `aaabn06_fractional_cut_covering_and_tree_lift` | thm | L1088 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `diamondGraph` | def | L1362 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `OnlineSteinerStrategy` | ind | L1969 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `iw91_diamond_lower_bound` | thm | L2620 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `iw91_d4_d8_witness` | thm | L2729 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `bc97_scale_moat_packing_bound` | thm | L2883 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlinePrimalDualPackingAndBoxCoveringCore` | `bn09_box_doubling_competitive` | thm | L1866 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineThroughputRoutingAndVirtualCircuitsCore` | `aapw01_rerouting_log_congestion` | thm | L1619 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `iw91_greedy_log_k_upper_bound` | thm | L1203 | `propext`, `Classical.choice`, `Quot.sound` |
| `OnlineSetCoverDerandAndSteinerNetworkTheorem` | `bc97_online_steiner_forest_log_k` | thm | L3029 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.11 `GenCaching` (34 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `CoveringKnapsackCoverInequalitiesCore` | `MinKnapsackInst` | ind | L87 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `kcInequality_valid_for_integral_cover` | thm | L363 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `IsKCDualFeas` | def | L385 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `kc_weak_duality` | thm | L417 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `carnesShmoys_primal_dual_two_approx` | thm | L709 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `carnesShmoys_two_approx_vs_kcLP` | thm | L733 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `kcLP_integrality_gap_approaches_two` | thm | L771 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `naiveLP_unbounded_integrality_gap` | thm | L224 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoveringKnapsackCoverInequalitiesCore` | `naiveLP_gap_91_witness` | thm | L311 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `JointTrace` | ind | L246 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `landlord_serve_request_exists` | thm | L630 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `young02_landlord_int_competitive` | thm | L571 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `young02_landlord_real_competitive` | thm | L813 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `young02_noninteger_potential_counterexample` | thm | L705 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `cruelSeq` | def | L858 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `deterministic_caching_competitive_lb` | thm | L1106 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `consecutiveOnes_isTotallyUnimodular` | thm | L1286 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `tu_boxLP_integral_rounding` | thm | L1493 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `IntervalCoverInst` | ind | L1821 | `#[]` |
| `LandlordVariableSizeCachingCore` | `irani02_offline_log_approx` | thm | L1921 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `BBNExpTrace` | ind | L216 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `bbn12_online_fractional_O_log_k` | thm | L430 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `uniform_size_exact_dependent_rounding` | thm | L569 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `acer19_geometric_series_rounding_slack` | thm | L775 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `acer19_dyadic_product_cache_feasible` | thm | L816 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `cwmx12_belady_min_4_vs_5_witness` | thm | L1053 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `reduce3SATToUFP_iff` | thm | L2465 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `reduceUFPToFaultCaching_iff` | thm | L2696 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `cwmx12_fault_caching_poly_val_reduction` | thm | L3413 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `cwmx12_fault_caching_isStronglyNPHard` | thm | L3485 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `bbn12_randomized_O_log_sq_k` | thm | L749 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `acer19_optimal_O_log_k_generalized_caching` | thm | L861 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandlordVariableSizeCachingCore` | `irani02_online_multiclass_lift` | thm | L2255 | `propext`, `Classical.choice`, `Quot.sound` |
| `RandomizedGeneralizedCachingAndHardnessTheorem` | `randomized_caching_harmonic_lower_bound` | thm | L907 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.12 `KMeans` (36 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Kanungo04KMeansLocalSearchNineGapCore` | `bias_variance_identity` | thm | L220 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `centroid_minimizes_clusterCost` | thm | L245 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo04_p_swap_approx_ratio` | thm | L835 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo04_one_swap_twenty_five` | thm | L920 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo1D_interior_lloyd_fixed_point` | thm | L1005 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo1D_is_one_swap_local_opt` | thm | L1150 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo1D_ratio_tendsto_nine` | thm | L1384 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `kanungo1D_two_swap_improves_by_16` | thm | L1424 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `metric_high_girth_p_swap_exact_nine` | thm | L1540 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `pg23_two_swap_exact_nine_witness` | thm | L1712 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `adk09_uniform_first_center_expectation` | thm | L1779 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `adk09_d2_sampling_cluster_expectation` | thm | L1797 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `matousek00_approx_centroid_set_ptas` | thm | L1884 | `propext`, `Classical.choice`, `Quot.sound` |
| `Kanungo04KMeansLocalSearchNineGapCore` | `matousek00_grid_net_cover` | thm | L1973 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `MetricDist` | ind | L87 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `lagrangian_weak_duality` | thm | L142 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `anfsw20_euclidean_multi_facility_charge` | thm | L572 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `euclidean_weighted_variance_identity` | thm | L449 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `metric_star_breaks_euclidean_separation` | thm | L357 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `anfsw20_general_metric_nine_lmp` | thm | L253 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `anfsw20_euclidean_lmp_breaks_nine_barrier` | thm | L682 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `anfsw20_cubic_and_constant_hierarchy` | thm | L793 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `euclid_linf_box_doubling` | thm | L870 | `propext`, `Classical.choice`, `Quot.sound` |
| `Ahmadian19KMeansPrimalDualLMPCore` | `doubling_packing_bound` | thm | L937 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `adhp09_simpleMaxCut_to_euclidean2Means_iff` | thm | L391 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `adhp09_threeSAT_to_euclidean2Means_iff` | thm | L574 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `RatCode` | def | L621 | `#[]` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `planarKMeans_np_cert_iff` | thm | L768 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `mnv12_planarKMeans_wanted_discharge` | thm | L2763 | `propext`, `Classical.choice`, `Quot.sound` |
| `EuclideanAndMetricKMeansApproxTheorem` | `sat_to_planarKMeans_wanted_complete_discharge` | thm | L102 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `lsw17_triangleFree_cluster_vc_bound` | thm | L2949 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `lsw_k3_guard_and_p4_c4_excess_witnesses` | thm | L3129 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `lsw17_global_kmeans_vc_gap` | thm | L3178 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `acks15_jl_kmeans_cost_preservation` | thm | L2796 | `propext`, `Classical.choice`, `Quot.sound` |
| `MNV12ACKS15LSW17EuclideanKMeansHardCore` | `lsw17_constant_apx_gap_1_0013` | thm | L3377 | `propext`, `Classical.choice`, `Quot.sound` |
| `EuclideanAndMetricKMeansApproxTheorem` | `euclidean_and_metric_kmeans_approx_atlas` | thm | L321 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.13 `CubeIsoperimetry` (37 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.gaussianIsoProfile` | def | L370 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.hasDerivAt_gaussianIsoProfile` | thm | L423 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.gaussianIsoProfile_mul_secondDeriv` | thm | L437 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkov_two_point` | thm | L929 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkov_cube_tensorization` | thm | L1116 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkov_cube_set_isoperimetry` | thm | L1282 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.l1_poincare_cube_set` | thm | L1416 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.gaussianIsoProfile_ge_mills` | thm | L1485 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.bobkov_beats_l1_poincare_asymptotic` | thm | L1541 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.sparse_hammingBall_zero_beats_poincare` | thm | L1691 | `propext`, `Classical.choice`, `Quot.sound` |
| `Bobkov97DiscreteCubeIsoperimetryCore` | `PNP.Bobkov97.sparse_hammingBall_one_beats_poincare` | thm | L1717 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.hasDerivAt_corrOrthant_rho` | thm | L731 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.gaussianQuadrant_half_eq` | thm | L808 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.ouFlow_heat_pde` | thm | L1177 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.borellEnergy_deriv_eq` | thm | L1574 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.borell_kernel_contraction_oneD` | thm | L1793 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.twoFunctionBorell_oneD` | thm | L1825 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.twoFunctionBorell_kernel_fin` | thm | L1868 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.twoFunctionBorell_fin` | thm | L1915 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.gaussian_halfspace_saturates_borell` | thm | L3266 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.not_borellGaussianIsoperimetry_of_balanced_half` | thm | L2112 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.stdBinomEnsemble_vs_stdGaussianPi_taylor3` | thm | L2437 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.moo10_majority_is_stablest_unconditional` | thm | L2733 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.moo10_majority_is_stablest_balanced_pm_unconditional` | thm | L2802 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.dmn16_fourier_sos_hypercontractivity_2_4` | thm | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.twoPoint_gaussianQuadrant_bound` | thm | L697 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.discrete_borell_induction` | thm | L847 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.IsBoolCubeLowInfPE` | ind | L1027 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.dmn16_sos_majority_is_stablest_certificate` | thm | L3014 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.dmn16_discrete_majority_is_stablest` | thm | L3021 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.dmn16_deg6_rules_out_random_dictator` | thm | L1071 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.kko_rotL1Sens_subadditive` | thm | L3226 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.rotL1Sens_pi_div_two` | thm | L3343 | `propext`, `Classical.choice`, `Quot.sound` |
| `Borell1DHeatFlowAndStabilityCore` | `PNP.Borell1D.kko18_fourier_tail_lower_bound` | thm | L3383 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.mn15_l1_halfspace_of_centroidDeficit` | thm | L3368 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.eldan15_symmetric_slab_witness` | thm | L3327 | `propext`, `Classical.choice`, `Quot.sound` |
| `DiscreteSoSMajorityIsStablestTheorem` | `PNP.DiscreteSoS.FollmerStochasticCalculusInterface` | ind | L3470 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.14 `ContinuumPercolation` (34 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `PoissonBooleanUniquenessAndRSWCore` | `volume_lensSet_eq` | thm | L323 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `volume_luneSet_div_pi` | thm | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `nbStepOp` | def | L418 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `gilbertPhi` | def | L422 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `gilbert61_nbStepOp_contraction` | thm | L647 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `gilbert61_nonbacktracking_Ec_gt_seven_fourths` | thm | L893 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `poissonBoxMeasure` | def | L1110 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `harris_fkg_pi_prob` | thm | L980 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `fkg_poisson_box_discretized` | thm | L1119 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `poisson_box_event_lipschitz` | thm | L2201 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `laminar_trifurcation_card_le` | thm | L1171 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `planar_grid_occupied_vacant_duality` | thm | L1552 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `meester_roy96_continuum_uniqueness` | thm | L1359 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `roy90_theta_at_lambda_c_eq_zero` | thm | L2311 | `propext`, `Classical.choice`, `Quot.sound` |
| `PoissonBooleanUniquenessAndRSWCore` | `alexander96_lambda_c_eq_lambda_c_star` | thm | L2360 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `hetBranchOp` | def | L149 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `hallBranchingClusterUB` | def | L264 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `hallSingleBallVolumeLB` | def | L256 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `hall85_branchOp_contraction` | thm | L187 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `hall85_lambda_T_pos_iff_moment_2d_finite` | thm | L278 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `gouere08_renormalization_tendsto_zero` | thm | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `gouere08_lambda_c_pos_iff_moment_d_finite` | thm | L575 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `gouere08_vs_hall85_pareto_alpha3_separation` | thm | L782 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `janson86_uncovered_probability_lower` | thm | L946 | `propext`, `Classical.choice`, `Quot.sound` |
| `HeterogeneousBooleanGouereAndCoverageCore` | `janson86_covering_threshold_asymptotic` | thm | L973 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `osss_covariance_le` | thm | L905 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `osss_randomized_covariance_le` | thm | L1016 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `dcrt20_sharpness_dichotomy` | thm | L1957 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `dcrt20_exponent_dominates_hall_gouere` | thm | L1045 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `penrose96_ball_overlap_volume_le` | thm | L2094 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `penrose96_unitBallVol_subcube_lb` | thm | L2128 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `penrose96_vs_formal_papers_slack_gap` | thm | L2214 | `propext`, `Classical.choice`, `Quot.sound` |
| `HighDimContinuumSharpnessAndGilbertCore` | `penrose96_high_dim_lambda_c_vd_tendsto_one` | thm | L2186 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContinuumPercolationBooleanAtlas` | `continuum_percolation_boolean_atlas` | thm | L299 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.15 `Repetitiveness` (29 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `KNP23SubstringComplexityDeltaCore` | `knp23_delta_le_gamma` | thm | L589 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `kp18_gamma_le_b` | thm | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `bms_le_lz77Self` | thm | L517 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `navarro21_z_self_le_g_rl` | thm | L1354 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `kp18_navarro21_repetitiveness_hierarchy` | thm | L1411 | `propext`, `Classical.choice`, `Quot.sound` |
| `RepetitivenessMeasuresHierarchyAtlas` | `bwtDollarRuns` | def | L312 | `propext` |
| `RepetitivenessMeasuresHierarchyAtlas` | `kp18_gamma_le_two_bwt_runs` | thm | L681 | `propext`, `Classical.choice`, `Quot.sound` |
| `RepetitivenessMeasuresHierarchyAtlas` | `isStringAttractor_bwtRunBoundaryAttractor` | thm | L523 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `lz77No_length_le_two_pow_pred` | thm | L1454 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `lz77No_vs_rlslp_a1024_counterexample` | thm | L1637 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `knp23_wm_gamma_over_delta_log_separation` | thm | L1216 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `wmWord_concrete_witnesses` | thm | L1166 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `thue_morse_gamma_four_guard` | thm | L1358 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `nop21_fibWord_bms_le_four` | thm | L1874 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `nop21_fibWord_lz77Self_eq` | thm | L2586 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS82BidirectionalMacroAndKP18UniversalityCore` | `nop21_fibonacci_z_over_b_log_separation` | thm | L2618 | `propext`, `Classical.choice`, `Quot.sound` |
| `RepetitivenessMeasuresHierarchyAtlas` | `bwtRuns_vs_lz77Self_bidirectional_incomparability` | thm | L713 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `buildAttractorBlockTree` | def | L2050 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `attractorBlockTree_space_bound` | thm | L1937 | `propext`, `Classical.choice`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `kp18_attractor_block_tree_random_access` | thm | L88 | `propext`, `Classical.choice`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `MinimumStringAttractorFeasible` | def | L129 | `propext`, `Classical.choice`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `ExternalMacroDataCompressionFeasible` | def | L493 | `#[]` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `InternalMacroDataCompressionFeasible` | def | L498 | `#[]` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `minimumStringAttractor_np_verifier_characterization` | thm | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `macro_compression_mem_NP` | thm | L614 | `propext`, `Classical.choice`, `Quot.sound` |
| `KNP23SubstringComplexityDeltaCore` | `linearize3DM` | def | L2325 | `propext`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `kp18_3sat_to_k_attractor_and_minimum_attractor` | thm | L450 | `propext`, `Classical.choice`, `Quot.sound` |
| `KP18StringAttractorNPCompleteAndAccessTheorem` | `ss82_3sat_to_emdcp_and_imdcp` | thm | L3489 | `propext`, `Classical.choice`, `Quot.sound` |
| `RepetitivenessMeasuresHierarchyAtlas` | `repetitiveness_measures_complete_atlas` | thm | L740 | `propext`, `Classical.choice`, `Quot.sound` |
