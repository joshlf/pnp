# Artifact Map for `stochastic-online-clustering-and-scheduling-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

This document maps every technical claim, theorem, structure, counterexample witness, `WantedExt` discharge, and cross-module bridge in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (pinned public mirror commit `50ba57e5f26d245f143431b9c878fb14ab6d5c0b`; all 64 source files verified with zero source drift and zero `.olean` byte-size drift against the live compiled workspace).

All 64 modules (16 four-module clusters across 4 thematic tracks) were kernel-audited in Lean 4.34.0 `CoreM` via native `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` artifacts (`391,957,232` bytes / `373.80` MiB), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), **zero `native_decide` calls**, and **zero `maxHeartbeats` overrides**. Totals count `16,767` raw and `16,767` owned declarations (`0` cross-module duplicates under `env.getModuleIdxFor?`). All `64` files have trailing newlines (`118,710` POSIX `wc -l` lines = `118,710` physical lines; `99,457` logical lines).


---

## 1. Cluster and Track Summary (Native `CoreM` Metrics)

| Track / Cluster (`PNP/`) | Primary Literature Coverage | Files | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `PandoraBox` | Hyafil–Rivest '76 / Weitzman '79 / Doval '18 / BK '19 / CGTTZ '20 / BC '23 / FLL '23 | 4 | 6,250 | 4,973 | 1,180 | 1,095 | 423 | 682 | 498 | 1,150 | 30 (`30/0`) | 2/4 | 14.91 |
| `PriceOfInfo` | KWW '16 / Singla '18 / GJSS '19 / EHLM '19 / BFLL '20/'23 | 4 | 7,186 | 5,966 | 924 | 806 | 28 | 223 | 701 | 885 | 39 (`38/1`) | 3/4 | 14.06 |
| `StochProbing` | DGV '08 / GN '13 / AN '16 / GNS '16 & '17 / BSZ '19 | 4 | 7,725 | 6,533 | 941 | 900 | 140 | 287 | 654 | 922 | 19 (`19/0`) | 3/4 | 18.10 |
| `PeerElicit` | LPS '08 / DG '13 / FZ '16 / SAFP '16 / KS '19 / Kong '20/'24 / FK '21 / KPLST '23 | 4 | 3,933 | 3,018 | 451 | 451 | 5 | 85 | 366 | 433 | 18 (`18/0`) | 3/4 | 9.52 |
| *Track 1 Subtotal (4 clusters)* | *16 modules* | *16* | *25,094* | *20,490* | *3,496* | *3,252* | *596* | *1,277* | *2,219* | *3,390* | *106 (`105/1`)* | *11/16* | *56.59* |
| `IterativeRounding` | KV '94 / FR '94 / Jain '01 / Goemans '06 / GGTW '09 / LNSS '09 / SL '15 | 4 | 10,997 | 9,607 | 1,736 | 1,710 | 176 | 641 | 1,095 | 1,733 | 3 (`3/0`) | 2/4 | 39.97 |
| `SantaClaus` | DFL '82 / LST '90 / BD '05 / BS '06 / AMO '11 / HSS '11 / AFS '12 / Svensson '12 / EKS '14 / Polacek–Svensson '16 / AKS '17 / JR '17 / DRZ '20 | 4 | 5,413 | 4,185 | 1,044 | 1,029 | 177 | 387 | 657 | 1,043 | 1 (`1/0`) | 2/4 | 13.29 |
| `SpeedScaling` | YDS '95 / AF '07 / BKP '07 / ALW '10 / BPS '10 / BCP '13 / AMS '14 | 4 | 8,220 | 6,898 | 931 | 810 | 20 | 204 | 727 | 888 | 43 (`40/3`) | 3/4 | 19.01 |
| `MaxWeightBackpressure` | KHM '87 / LK '91 / TE '92 / Bramson '94 / Dai '95 / MMAW '99 | 4 | 3,285 | 2,448 | 343 | 263 | 25 | 106 | 237 | 332 | 11 (`10/1`) | 3/4 | 7.39 |
| *Track 2 Subtotal (4 clusters)* | *16 modules* | *16* | *27,915* | *23,138* | *4,054* | *3,812* | *398* | *1,338* | *2,716* | *3,996* | *58 (`54/4`)* | *10/16* | *79.65* |
| `OnlineFL` | Meyerson '01 / ABUVH '04 / Fotakis '06, '07 & '08 | 4 | 7,282 | 6,064 | 768 | 711 | 44 | 246 | 522 | 768 | 0 | 3/4 | 15.77 |
| `MetricKMedian` | CFN '77 / KH '79 / JV '01 / CGTS '02 / JMS '02 / Arya et al. '04 / CL '12 / LS '16 / BPRST '17 | 4 | 7,343 | 6,204 | 1,022 | 874 | 177 | 582 | 440 | 1,020 | 2 (`2/0`) | 3/4 | 21.46 |
| `HierClustering` | Dasgupta '16 / CC '17 / MW '17 & '23 / CCN '19 / CKMM '19 | 4 | 8,549 | 7,321 | 1,175 | 846 | 308 | 686 | 489 | 1,175 | 0 | 3/4 | 29.51 |
| `UltrametricFit` | KM '86 / FKW '95 / ABFPT '98 / WCT '99 / AC '11 / CDKPT '24 | 4 | 9,381 | 8,257 | 1,065 | 739 | 131 | 580 | 485 | 1,040 | 25 (`25/0`) | 3/4 | 37.82 |
| `CorrClust` | BBC '04 / CGW '05 / DEFI '06 / ACN '08 / CMSY '15 | 4 | 11,546 | 10,069 | 1,362 | 1,203 | 198 | 446 | 916 | 1,337 | 25 (`25/0`) | 3/4 | 71.15 |
| *Track 3 Subtotal (5 clusters)* | *20 modules* | *20* | *44,101* | *37,915* | *5,392* | *4,373* | *858* | *2,540* | *2,852* | *5,340* | *52 (`52/0`)* | *15/20* | *175.72* |
| `ConstrainedMNL` | RSS '10 / SZ '13 / CW '18 / AAGZ '19 / Sumida et al. '21 / DGZ '22 | 4 | 4,520 | 3,582 | 344 | 311 | 34 | 152 | 192 | 328 | 16 (`16/0`) | 3/4 | 9.94 |
| `SublinearGraph` | Feige '06 / GR '08 / GRS '11 / ELRS '17 / ABGPRY '18 / ERS '20 | 4 | 4,989 | 3,919 | 863 | 852 | 138 | 339 | 524 | 863 | 0 | 2/4 | 10.52 |
| `CompressedIndexing` | Golynski '07 / Patrascu '08 / PV '10 / VY '13 / BLRSSW '15 / HLR '16 / BHHILR '21 / GJL '21 | 4 | 12,091 | 10,413 | 2,618 | 2,458 | 515 | 2,125 | 493 | 2,618 | 0 | 3/4 | 41.37 |
| *Track 4 Subtotal (3 clusters)* | *12 modules* | *12* | *21,600* | *17,914* | *3,825* | *3,621* | *687* | *2,616* | *1,209* | *3,809* | *16 (`16/0`)* | *8/12* | *61.84* |
| **Grand Total** | **16 clusters (4 tracks)** | **64** | **118,710** | **99,457** | **16,767** | **15,058** | **2,539** | **7,771** | **8,996** | **16,535** | **232 (`227/5`)** | **44/64** | **373.80** |

Choice-free fraction: `7,771 / 16,767 = 46.35%`. Zero-axiom `#[]` fraction: `2,539 / 16,767 = 15.14%`. Uses-choice fraction: `8,996 / 16,767 = 53.65%`. Computable fraction: `16,535 / 16,767 = 98.62%`. Zero-Mathlib modules: `20 / 64 = 31.25%`. Modules at `100%` computability: `30 / 64 = 46.88%` (including all 4 modules in each of `OnlineFL`, `HierClustering`, `SublinearGraph`, and `CompressedIndexing`).


---

## 2. Per-Module Native `CoreM` Audit Table (All 64 Modules)

| Module (`PNP/<Module>.lean`) | Cluster | LoC (`wc -l`) | Logical LoC | Owned Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `WeitzmanPandoraReservationIndexCore` | `PandoraBox` | 1,706 | 1,344 | 330 | 302 | 119 | 161 | 169 | 316 | 14 / 0 | yes (18) | 3,466,312 |
| `DovalNonObligatoryPandoraTwoThresholdCore` | `PandoraBox` | 1,362 | 1,046 | 277 | 244 | 96 | 133 | 144 | 270 | 7 / 0 | no (0) | 3,470,424 |
| `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `PandoraBox` | 1,544 | 1,267 | 131 | 128 | 1 | 34 | 97 | 122 | 9 / 0 | yes (1) | 3,276,248 |
| `CorrelatedPandoraSetCoverHardnessAtlas` | `PandoraBox` | 1,638 | 1,316 | 442 | 421 | 207 | 354 | 88 | 442 | 0 | no (0) | 5,423,072 |
| `SinglaPriceOfInformationFrugalCore` | `PriceOfInfo` | 1,655 | 1,415 | 199 | 157 | 2 | 24 | 175 | 191 | 7 / 1 | yes (17) | 3,742,320 |
| `KWWCappedSurrogateAndDutchSearchCore` | `PriceOfInfo` | 1,631 | 1,285 | 311 | 284 | 5 | 86 | 225 | 301 | 10 / 0 | yes (20) | 2,783,648 |
| `MarkovianAndOnlinePandoraPoITheorem` | `PriceOfInfo` | 2,269 | 1,967 | 260 | 218 | 18 | 71 | 189 | 248 | 12 / 0 | yes (18) | 4,761,184 |
| `PrecedencePandoraTreeVsDAGHardnessAtlas` | `PriceOfInfo` | 1,631 | 1,299 | 154 | 147 | 3 | 42 | 112 | 145 | 9 / 0 | no (0) | 3,452,880 |
| `DeanGoemansVondrakStochasticKnapsackCore` | `StochProbing` | 1,657 | 1,369 | 221 | 215 | 35 | 60 | 161 | 209 | 12 / 0 | yes (18) | 3,660,792 |
| `GuptaNagarajanOuterInnerProbingCRSCore` | `StochProbing` | 2,548 | 2,220 | 254 | 242 | 24 | 53 | 201 | 250 | 4 / 0 | yes (23) | 5,109,944 |
| `AsadpourNazerzadehSubmodularMatroidGapTheorem` | `StochProbing` | 2,357 | 2,089 | 273 | 266 | 30 | 104 | 169 | 271 | 2 / 0 | yes (23) | 6,952,864 |
| `PrefixClosedSubmodularProbingAdaptivityAtlas` | `StochProbing` | 1,163 | 855 | 193 | 177 | 51 | 70 | 123 | 192 | 1 / 0 | no (0) | 3,259,824 |
| `MultiTaskCorrelatedAgreementCore` | `PeerElicit` | 982 | 718 | 143 | 143 | 2 | 11 | 132 | 139 | 4 / 0 | yes (15) | 2,275,112 |
| `ElicitationComplexityHierarchyCore` | `PeerElicit` | 1,572 | 1,289 | 144 | 144 | 3 | 39 | 105 | 136 | 8 / 0 | yes (23) | 4,188,288 |
| `MutualInfoAndDMIPeerPredCore` | `PeerElicit` | 1,043 | 830 | 157 | 157 | 0 | 35 | 122 | 151 | 6 / 0 | yes (18) | 3,163,488 |
| `PeerPredictionElicitationBarrierAtlas` | `PeerElicit` | 336 | 181 | 7 | 7 | 0 | 0 | 7 | 7 | 0 | no (0) | 355,552 |
| `JainSkewSupermodularUncrossingCore` | `IterativeRounding` | 3,437 | 3,000 | 546 | 540 | 53 | 216 | 330 | 544 | 2 / 0 | yes (4) | 11,854,992 |
| `IterativeRoundingSndpAndKEcssCore` | `IterativeRounding` | 3,485 | 3,100 | 725 | 722 | 68 | 291 | 434 | 725 | 0 | yes (4) | 14,848,824 |
| `SinghLauBoundedDegreeTreeCore` | `IterativeRounding` | 3,497 | 3,138 | 460 | 443 | 55 | 134 | 326 | 459 | 1 / 0 | no (0) | 14,933,080 |
| `IterativeRoundingAndDegreeTreeAtlas` | `IterativeRounding` | 578 | 369 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | no (0) | 270,752 |
| `SantaClausConfigLPAndBasicGapCore` | `SantaClaus` | 1,048 | 750 | 244 | 244 | 40 | 95 | 149 | 244 | 0 | yes (14) | 1,892,168 |
| `HypergraphAlternatingTreeSantaClausCore` | `SantaClaus` | 878 | 608 | 155 | 155 | 28 | 51 | 104 | 155 | 0 | yes (1) | 1,624,912 |
| `RestrictedAssignmentConfigLPSubTwoCore` | `SantaClaus` | 740 | 508 | 153 | 153 | 19 | 59 | 94 | 153 | 0 | no (0) | 1,334,264 |
| `GraphBalancingAndSchedulingHardnessAtlas` | `SantaClaus` | 2,747 | 2,319 | 492 | 477 | 90 | 182 | 310 | 491 | 1 / 0 | no (0) | 9,082,920 |
| `YDSCriticalIntervalSpeedScalingCore` | `SpeedScaling` | 3,287 | 2,881 | 425 | 366 | 18 | 89 | 336 | 409 | 13 / 3 | yes (18) | 8,501,872 |
| `BKPOptimalAvailableAndThermalDualityCore` | `SpeedScaling` | 2,882 | 2,485 | 308 | 246 | 0 | 85 | 223 | 287 | 21 / 0 | yes (10) | 7,556,832 |
| `EnergyPlusFlowTimeAmortizedCore` | `SpeedScaling` | 1,519 | 1,185 | 188 | 188 | 2 | 30 | 158 | 182 | 6 / 0 | yes (7) | 3,488,968 |
| `DynamicSpeedScalingAndEnergyDelayAtlas` | `SpeedScaling` | 532 | 347 | 10 | 10 | 0 | 0 | 10 | 10 | 0 | no (0) | 388,664 |
| `CrossbarMWMThroughputVsMaximalCore` | `MaxWeightBackpressure` | 652 | 455 | 60 | 60 | 4 | 29 | 31 | 60 | 0 | yes (11) | 2,098,112 |
| `BackpressureMaxWeightLyapunovCore` | `MaxWeightBackpressure` | 1,612 | 1,355 | 172 | 97 | 14 | 60 | 112 | 167 | 4 / 1 | yes (15) | 2,953,464 |
| `FluidStabilityAndReentrantInstabilityTheorem` | `MaxWeightBackpressure` | 643 | 421 | 106 | 101 | 7 | 17 | 89 | 100 | 6 / 0 | yes (10) | 2,478,168 |
| `MaxWeightBackpressureAndFluidStabilityAtlas` | `MaxWeightBackpressure` | 378 | 217 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | no (0) | 214,784 |
| `MeyersonOnlineFacilityLocationCore` | `OnlineFL` | 2,273 | 1,945 | 221 | 201 | 7 | 39 | 182 | 221 | 0 | yes (19) | 5,751,520 |
| `FotakisOnlineFacilityPrimalDualCore` | `OnlineFL` | 2,660 | 2,306 | 273 | 266 | 5 | 72 | 201 | 273 | 0 | yes (19) | 6,115,568 |
| `OnlineFacilityHSTLowerBoundAndIncrementalTheorem` | `OnlineFL` | 1,934 | 1,567 | 269 | 239 | 32 | 134 | 135 | 269 | 0 | yes (18) | 4,421,512 |
| `OnlineFacilityLocationTightThresholdAtlas` | `OnlineFL` | 415 | 246 | 5 | 5 | 0 | 1 | 4 | 5 | 0 | no (0) | 252,264 |
| `JainVazirani01KMedianBiPointCore` | `MetricKMedian` | 3,057 | 2,621 | 463 | 387 | 77 | 212 | 251 | 462 | 1 / 0 | yes (21) | 10,533,104 |
| `Arya04KMedianPSwapLocalityGapCore` | `MetricKMedian` | 3,014 | 2,711 | 485 | 415 | 100 | 358 | 127 | 484 | 1 / 0 | yes (16) | 9,353,264 |
| `LiSvensson16PseudoApproxKMedianCore` | `MetricKMedian` | 870 | 636 | 66 | 64 | 0 | 9 | 57 | 66 | 0 | yes (12) | 2,368,512 |
| `MetricKMedianBiPointAndSwapTheorem` | `MetricKMedian` | 402 | 236 | 8 | 8 | 0 | 3 | 5 | 8 | 0 | no (0) | 248,992 |
| `Dasgupta16HierCostAndNPHardnessCore` | `HierClustering` | 2,571 | 2,227 | 536 | 349 | 189 | 343 | 193 | 536 | 0 | yes (12) | 9,586,472 |
| `MoseleyWang17DualRevenueAvgLinkCore` | `HierClustering` | 2,250 | 1,928 | 269 | 260 | 33 | 128 | 141 | 269 | 0 | yes (13) | 7,690,672 |
| `CC17SparsestCutAndSSEHardnessCore` | `HierClustering` | 1,126 | 934 | 134 | 121 | 34 | 57 | 77 | 134 | 0 | yes (11) | 3,764,656 |
| `CKMM19AdmissibleUltrametricDissimAtlas` | `HierClustering` | 2,602 | 2,232 | 236 | 116 | 52 | 158 | 78 | 236 | 0 | no (0) | 9,904,880 |
| `FKW95KM86WCT99LInfVsL1UltrametricCore` | `UltrametricFit` | 3,482 | 3,106 | 486 | 297 | 22 | 279 | 207 | 479 | 7 / 0 | yes (14) | 16,083,752 |
| `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `UltrametricFit` | 1,359 | 1,134 | 254 | 183 | 87 | 178 | 76 | 246 | 8 / 0 | yes (8) | 8,250,264 |
| `AilonCharikar11HierPivotLpUltrametricCore` | `UltrametricFit` | 3,441 | 3,131 | 262 | 204 | 16 | 100 | 162 | 254 | 8 / 0 | yes (13) | 12,921,760 |
| `CDKPT24ConstantFactorL1TreeFitAtlas` | `UltrametricFit` | 1,099 | 886 | 63 | 55 | 6 | 23 | 40 | 61 | 2 / 0 | no (0) | 2,397,944 |
| `BBC04CorrelationClustNPAndPTASCore` | `CorrClust` | 3,494 | 2,992 | 578 | 510 | 86 | 225 | 353 | 571 | 7 / 0 | yes (15) | 13,099,392 |
| `ACN08KwikClusterAndTriangleLPGapCore` | `CorrClust` | 2,905 | 2,558 | 312 | 309 | 0 | 63 | 249 | 306 | 6 / 0 | yes (4) | 9,659,280 |
| `CMSY15PiecewiseLPRounding206Core` | `CorrClust` | 2,968 | 2,632 | 279 | 211 | 108 | 128 | 151 | 271 | 8 / 0 | yes (7) | 45,069,432 |
| `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `CorrClust` | 2,179 | 1,887 | 193 | 173 | 4 | 30 | 163 | 189 | 4 / 0 | no (0) | 6,779,360 |
| `MNLTotallyUnimodularLPAndKnapsackHardnessCore` | `ConstrainedMNL` | 1,495 | 1,226 | 132 | 110 | 34 | 89 | 43 | 132 | 0 | yes (14) | 3,448,024 |
| `MNLHyperplaneSwapAndCardFailureCore` | `ConstrainedMNL` | 1,173 | 916 | 107 | 97 | 0 | 22 | 85 | 97 | 10 / 0 | yes (14) | 2,342,592 |
| `MNLBanditEpochUCBAndMinimaxLowerCore` | `ConstrainedMNL` | 1,501 | 1,276 | 94 | 93 | 0 | 39 | 55 | 88 | 6 / 0 | yes (1) | 4,361,704 |
| `ConstrainedMNLChoiceAndBanditSynthesisAtlas` | `ConstrainedMNL` | 351 | 164 | 11 | 11 | 0 | 2 | 9 | 11 | 0 | no (0) | 275,400 |
| `Feige06GR08SublinearDegreeChasmCore` | `SublinearGraph` | 2,006 | 1,631 | 449 | 441 | 99 | 156 | 293 | 449 | 0 | yes (19) | 4,892,184 |
| `GRS11SublinearStarMomentBoundsCore` | `SublinearGraph` | 1,282 | 1,040 | 235 | 232 | 39 | 113 | 122 | 235 | 0 | yes (1) | 3,144,952 |
| `ELRS17ERS20SublinearCliqueCountCore` | `SublinearGraph` | 1,295 | 1,045 | 168 | 168 | 0 | 68 | 100 | 168 | 0 | no (0) | 2,690,888 |
| `SublinearGraphMomentAndCliqueTheorem` | `SublinearGraph` | 406 | 203 | 11 | 11 | 0 | 2 | 9 | 11 | 0 | no (0) | 302,592 |
| `GJL21BalancedSLPAndBLRSSW15HeavyPathCore` | `CompressedIndexing` | 3,351 | 2,831 | 805 | 737 | 192 | 757 | 48 | 805 | 0 | yes (9) | 10,343,360 |
| `BHHILR21GrammarApproxLowerBoundCore` | `CompressedIndexing` | 3,469 | 3,007 | 824 | 804 | 131 | 732 | 92 | 824 | 0 | yes (14) | 16,089,328 |
| `VY13CompressedRandomAccessCellProbeTheorem` | `CompressedIndexing` | 2,671 | 2,287 | 592 | 526 | 158 | 455 | 137 | 592 | 0 | yes (3) | 8,148,560 |
| `CompressedIndexingAndSuccinctRankLBAtlas` | `CompressedIndexing` | 2,600 | 2,288 | 397 | 391 | 34 | 181 | 216 | 397 | 0 | no (0) | 8,800,320 |

---

## 3. Complete Inventory of All 232 `noncomputable` Declarations (227 Exported, 5 Private)

Thirty of the 64 modules are `100%` computable. Across the remaining 34 modules, exactly `232` declarations (`227` exported, `5` private) trigger `Lean.isNoncomputable`, primarily due to real-valued (`Real`) analysis (`Real.exp`, `Real.log`, `Real.sqrt`, `sSup`), measure/Markov kernel spaces, or classical finite-choice extraction. Fifteen exported entries marked `L0` are auto-generated Lean 4 compiler well-founded/structural recursion auxiliaries (`._unary` or `._unsafe_rec`), annotated below with their exact enclosing parent definitions.

| No. | Cluster | Module | Declaration | Visibility | Line |
|---:|---|---|---|---|---|
| 1 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.acceptedBox` | exported | L910 |
| 2 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.claimedVal` | exported | L905 |
| 3 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.expectedUtility` | exported | L930 |
| 4 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.acceptedCap` | exported | L1009 |
| 5 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `weitzmanTreeFrom` | exported | L1188 |
| 6 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `DiscreteBox.maxVal` | exported | L128 |
| 7 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.amortizationSlack` | exported | L1016 |
| 8 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `DiscreteBox.minVal` | exported | L133 |
| 9 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.acceptedInd` | exported | L915 |
| 10 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `descendingOrder` | exported | L1339 |
| 11 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.runWinner` | exported | L892 |
| 12 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `weitzmanTree` | exported | L1371 |
| 13 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `ObligatoryTree.outsideInd` | exported | L920 |
| 14 | `PandoraBox` | `WeitzmanPandoraReservationIndexCore` | `DiscreteBox.reservationPrice` | exported | L458 |
| 15 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `obligOPT` | exported | L513 |
| 16 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `nonObligOPT` | exported | L659 |
| 17 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `obligOPT._unary` | exported | L0 (`obligOPT` at L513) |
| 18 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `backupThreshold` | exported | L133 |
| 19 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `nonObligOPT._unary` | exported | L0 (`nonObligOPT` at L659) |
| 20 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `nonObligOPTUnconstrained._unary` | exported | L0 (`nonObligOPTUnconstrained` at L816) |
| 21 | `PandoraBox` | `DovalNonObligatoryPandoraTwoThresholdCore` | `nonObligOPTUnconstrained` | exported | L816 |
| 22 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `committingVal` | exported | L506 |
| 23 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `gridRoundDown` | exported | L1246 |
| 24 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `backupPointwiseBench` | exported | L575 |
| 25 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `backupCondExp` | exported | L571 |
| 26 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `backupBenchmark` | exported | L615 |
| 27 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `bestCommittingOPT` | exported | L512 |
| 28 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `twoOrderRoundedVal` | exported | L1265 |
| 29 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `twoOrderVal` | exported | L372 |
| 30 | `PandoraBox` | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `bc23TightBoxes` | exported | L942 |
| 31 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `FrugalAlg.run` | exported | L176 |
| 32 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `frugalPandoraAux._unary` | exported | L0 (`frugalPandoraAux` at L214) |
| 33 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `mk3WitnessBoxes` | exported | L1116 |
| 34 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `FrugalAlg.runFrom` | exported | L160 |
| 35 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `frugalPandoraPolicy` | exported | L257 |
| 36 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `frugalPandoraAux` | exported | L214 |
| 37 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `p4WitnessBoxes` | exported | L1330 |
| 38 | `PriceOfInfo` | `SinglaPriceOfInformationFrugalCore` | `_private.PNP.SinglaPriceOfInformationFrugalCore.0.PNP.SinglaPriceOfInformationFrugalCore.p4BellmanUB` | private | L1461 |
| 39 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `kwwWitnessBoxes` | exported | L1469 |
| 40 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `bellmanVal` | exported | L951 |
| 41 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `PandoraBox.aboveCapInd` | exported | L374 |
| 42 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `argmaxFin` | exported | L1138 |
| 43 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `freeInfoSurrogateOpt` | exported | L924 |
| 44 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `maxFeasibleSum` | exported | L892 |
| 45 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `bellmanVal._unary` | exported | L0 (`bellmanVal` at L951) |
| 46 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `dutchSearchAux` | exported | L1165 |
| 47 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `dutchSearchAux._unary` | exported | L0 (`dutchSearchAux` at L1165) |
| 48 | `PriceOfInfo` | `KWWCappedSurrogateAndDutchSearchCore` | `dutchSearchPolicy` | exported | L1196 |
| 49 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFrugalAux` | exported | L909 |
| 50 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFullRunExpect._unary` | exported | L0 (`markovFullRunExpect` at L568) |
| 51 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `MarkovArm.armVal` | exported | L127 |
| 52 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFreeInfoOpt` | exported | L807 |
| 53 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFrugalAux._unary` | exported | L0 (`markovFrugalAux` at L909) |
| 54 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `gjssWitnessArm` | exported | L1538 |
| 55 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `MarkovPolicy.expectExposureFrom` | exported | L456 |
| 56 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFullRunExpect` | exported | L568 |
| 57 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `MarkovArm.advSurplus` | exported | L139 |
| 58 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `gjssWitnessTrans` | exported | L1525 |
| 59 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `markovFrugalPolicy` | exported | L960 |
| 60 | `PriceOfInfo` | `MarkovianAndOnlinePandoraPoITheorem` | `MarkovArm.armVal._unary` | exported | L0 (`MarkovArm.armVal` at L127) |
| 61 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllRedReward` | exported | L1069 |
| 62 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `orDagSeqUtility` | exported | L676 |
| 63 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllSiblingBox` | exported | L466 |
| 64 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `superNodeSurplus` | exported | L292 |
| 65 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllTreeBoxes` | exported | L471 |
| 66 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllRedProb` | exported | L1065 |
| 67 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `orDagRootThreshold` | exported | L683 |
| 68 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllChildBox` | exported | L462 |
| 69 | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfllParentBox` | exported | L458 |
| 70 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.maxEffVal` | exported | L1132 |
| 71 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `rawLPBlowupInst` | exported | L730 |
| 72 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.expectReward` | exported | L499 |
| 73 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.effLPObj` | exported | L689 |
| 74 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.attemptProb` | exported | L503 |
| 75 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.attempted._unsafe_rec` | exported | L0 (`StochKnapsack.attempted` at L314) |
| 76 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.fitted._unsafe_rec` | exported | L0 (`StochKnapsack.fitted` at L323) |
| 77 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.fitProb` | exported | L563 |
| 78 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.effVal` | exported | L567 |
| 79 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.reward._unsafe_rec` | exported | L0 (`StochKnapsack.reward` at L332) |
| 80 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.hFunc` | exported | L803 |
| 81 | `StochProbing` | `DeanGoemansVondrakStochasticKnapsackCore` | `witness7164Inst` | exported | L1483 |
| 82 | `StochProbing` | `GuptaNagarajanOuterInnerProbingCRSCore` | `nonAdapOrderTree` | exported | L493 |
| 83 | `StochProbing` | `GuptaNagarajanOuterInnerProbingCRSCore` | `witness76Inst` | exported | L2258 |
| 84 | `StochProbing` | `GuptaNagarajanOuterInnerProbingCRSCore` | `nonAdapOrderTreeAux._unsafe_rec` | exported | L0 (`nonAdapOrderTreeAux` at L480) |
| 85 | `StochProbing` | `GuptaNagarajanOuterInnerProbingCRSCore` | `alg31ExpectReward` | exported | L1517 |
| 86 | `StochProbing` | `AsadpourNazerzadehSubmodularMatroidGapTheorem` | `vondrakMaxCoverInst` | exported | L1249 |
| 87 | `StochProbing` | `AsadpourNazerzadehSubmodularMatroidGapTheorem` | `witness2924Inst` | exported | L2202 |
| 88 | `StochProbing` | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `witness8315Inst` | exported | L667 |
| 89 | `PeerElicit` | `MultiTaskCorrelatedAgreementCore` | `signScoreMatrix` | exported | L268 |
| 90 | `PeerElicit` | `MultiTaskCorrelatedAgreementCore` | `rank2Singular3Law` | exported | L888 |
| 91 | `PeerElicit` | `MultiTaskCorrelatedAgreementCore` | `sym3Law` | exported | L754 |
| 92 | `PeerElicit` | `MultiTaskCorrelatedAgreementCore` | `posIndScoreMatrix` | exported | L272 |
| 93 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `fzScore` | exported | L431 |
| 94 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `baryWeight` | exported | L836 |
| 95 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `fzScoreHalf` | exported | L436 |
| 96 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `ruObj` | exported | L198 |
| 97 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `calibrationError` | exported | L1205 |
| 98 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `fzWitnessMix` | exported | L531 |
| 99 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `fzWitnessP2` | exported | L524 |
| 100 | `PeerElicit` | `ElicitationComplexityHierarchyCore` | `fzWitnessP1` | exported | L517 |
| 101 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `sym3Bipartite` | exported | L423 |
| 102 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `dmi2UniformNoiseMat` | exported | L914 |
| 103 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `stochChannelK26` | exported | L432 |
| 104 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `dmi2CorrelatedMat` | exported | L910 |
| 105 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `fDiv` | exported | L140 |
| 106 | `PeerElicit` | `MutualInfoAndDMIPeerPredCore` | `fMutualInfo` | exported | L363 |
| 107 | `IterativeRounding` | `JainSkewSupermodularUncrossingCore` | `laminarChildren` | exported | L915 |
| 108 | `IterativeRounding` | `JainSkewSupermodularUncrossingCore` | `jainNodeTokens` | exported | L1194 |
| 109 | `IterativeRounding` | `SinghLauBoundedDegreeTreeCore` | `interCrossCount` | exported | L271 |
| 110 | `SantaClaus` | `GraphBalancingAndSchedulingHardnessAtlas` | `eks14Orient` | exported | L434 |
| 111 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `rightMaxFn` | exported | L1895 |
| 112 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `_private.PNP.YDSCriticalIntervalSpeedScalingCore.0.PNP.YDSCriticalIntervalSpeedScalingCore.refineInstance` | private | L2386 |
| 113 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `avrSchedule` | exported | L1743 |
| 114 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `powerConj` | exported | L101 |
| 115 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `FeasibleSchedule.speed` | exported | L402 |
| 116 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `leftMaxFn` | exported | L1900 |
| 117 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `intervalDensity` | exported | L620 |
| 118 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `ydsBenchmarkDual` | exported | L1797 |
| 119 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `_private.PNP.YDSCriticalIntervalSpeedScalingCore.0.PNP.YDSCriticalIntervalSpeedScalingCore.edfRun` | private | L1026 |
| 120 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `ParallelSchedule.procSpeed` | exported | L2871 |
| 121 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `parallelEnergy` | exported | L2876 |
| 122 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `powerFn` | exported | L96 |
| 123 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `_private.PNP.YDSCriticalIntervalSpeedScalingCore.0.PNP.YDSCriticalIntervalSpeedScalingCore.edfStepAux` | private | L806 |
| 124 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `slotAvg` | exported | L1890 |
| 125 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `dualObjective` | exported | L444 |
| 126 | `SpeedScaling` | `YDSCriticalIntervalSpeedScalingCore` | `scheduleEnergy` | exported | L419 |
| 127 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseRemWork` | exported | L953 |
| 128 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseOAEnergy` | exported | L1025 |
| 129 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseSpeed` | exported | L949 |
| 130 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseFactor` | exported | L971 |
| 131 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `thermalDualObj` | exported | L2555 |
| 132 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaPotential` | exported | L696 |
| 133 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseOptEnergy` | exported | L990 |
| 134 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpSlotAvg` | exported | L1396 |
| 135 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `peakTemp` | exported | L2494 |
| 136 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaCompetitiveRatio` | exported | L79 |
| 137 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpTwoSidedMax` | exported | L1412 |
| 138 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseJobWork` | exported | L945 |
| 139 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpRightMax` | exported | L1401 |
| 140 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseRatio` | exported | L938 |
| 141 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpPower` | exported | L72 |
| 142 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpCompetitiveRatio` | exported | L82 |
| 143 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpLeftMax` | exported | L1406 |
| 144 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `slotTemp` | exported | L2447 |
| 145 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `thermalResponse` | exported | L2348 |
| 146 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `oaStaircaseSlotLen` | exported | L941 |
| 147 | `SpeedScaling` | `BKPOptimalAvailableAndThermalDualityCore` | `bkpPowerConj` | exported | L75 |
| 148 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `fifoLargeJobSlowdown` | exported | L1184 |
| 149 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `bcpPotential` | exported | L349 |
| 150 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `srptLargeJobSlowdown` | exported | L1178 |
| 151 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `quadPower` | exported | L113 |
| 152 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `rpowPower` | exported | L132 |
| 153 | `SpeedScaling` | `EnergyPlusFlowTimeAmortizedCore` | `soloCost` | exported | L229 |
| 154 | `MaxWeightBackpressure` | `BackpressureMaxWeightLyapunovCore` | `stepMean` | exported | L570 |
| 155 | `MaxWeightBackpressure` | `BackpressureMaxWeightLyapunovCore` | `bpAlloc` | exported | L309 |
| 156 | `MaxWeightBackpressure` | `BackpressureMaxWeightLyapunovCore` | `markovLiftKernel` | exported | L499 |
| 157 | `MaxWeightBackpressure` | `BackpressureMaxWeightLyapunovCore` | `_private.PNP.BackpressureMaxWeightLyapunovCore.0.PNP.BackpressureMaxWeightLyapunovCore.tabooOp` | private | L659 |
| 158 | `MaxWeightBackpressure` | `BackpressureMaxWeightLyapunovCore` | `markovChainMeasure` | exported | L511 |
| 159 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `lbfsLyapunov` | exported | L476 |
| 160 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `lkWork2` | exported | L472 |
| 161 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `lkWork1` | exported | L467 |
| 162 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `bramson20Net` | exported | L511 |
| 163 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `fluidScale` | exported | L117 |
| 164 | `MaxWeightBackpressure` | `FluidStabilityAndReentrantInstabilityTheorem` | `luKumarNet` | exported | L292 |
| 165 | `MetricKMedian` | `JainVazirani01KMedianBiPointCore` | `integralToFractionalKMedian` | exported | L266 |
| 166 | `MetricKMedian` | `Arya04KMedianPSwapLocalityGapCore` | `captureMap` | exported | L102 |
| 167 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `slRelax` | exported | L155 |
| 168 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `matMax` | exported | L104 |
| 169 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `fkwOptUltrametric` | exported | L307 |
| 170 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `fkwHalfShiftEps` | exported | L291 |
| 171 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `lInfErr` | exported | L133 |
| 172 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `subdominantUltrametric` | exported | L166 |
| 173 | `UltrametricFit` | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `l1Err` | exported | L100 |
| 174 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `pivotLower` | exported | L162 |
| 175 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `unclampedPivotFit` | exported | L191 |
| 176 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `pivotClamp` | exported | L169 |
| 177 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `nonMetricCexOptTree` | exported | L397 |
| 178 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `pivotInvert` | exported | L175 |
| 179 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `pivotTransform` | exported | L141 |
| 180 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `abfpt98Fit` | exported | L183 |
| 181 | `UltrametricFit` | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `pivotCap` | exported | L129 |
| 182 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `ac11LogLogFactor` | exported | L3314 |
| 183 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `lpErr` | exported | L3310 |
| 184 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `lpPivotExpCost` | exported | L1671 |
| 185 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `lpPivotExpCost._unary` | exported | L0 (`lpPivotExpCost` at L1671) |
| 186 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `lpCostPow` | exported | L3306 |
| 187 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `hierPivotExpCost` | exported | L413 |
| 188 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `hierPivotExpCost._unary` | exported | L0 (`hierPivotExpCost` at L413) |
| 189 | `UltrametricFit` | `AilonCharikar11HierPivotLpUltrametricCore` | `metricBall` | exported | L2670 |
| 190 | `UltrametricFit` | `CDKPT24ConstantFactorL1TreeFitAtlas` | `scaleClusterErr` | exported | L607 |
| 191 | `UltrametricFit` | `CDKPT24ConstantFactorL1TreeFitAtlas` | `threshDiscrep` | exported | L465 |
| 192 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `crossAgreeCount` | exported | L2816 |
| 193 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `optDisagree` | exported | L236 |
| 194 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `truncateSmallClusters` | exported | L2446 |
| 195 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `assignFromSample` | exported | L2784 |
| 196 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `canonClustering` | exported | L2418 |
| 197 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `optAgree` | exported | L240 |
| 198 | `CorrClust` | `BBC04CorrelationClustNPAndPTASCore` | `labelToClustering` | exported | L2557 |
| 199 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `lpPivotExp` | exported | L1474 |
| 200 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `badTrianglesIn` | exported | L176 |
| 201 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `starHalfLP` | exported | L2281 |
| 202 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `kwikEdgeMistakeProb` | exported | L571 |
| 203 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `clusterLPVal` | exported | L2501 |
| 204 | `CorrClust` | `ACN08KwikClusterAndTriangleLPGapCore` | `kwikTriBeta` | exported | L680 |
| 205 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyC` | exported | L414 |
| 206 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyAlpha` | exported | L417 |
| 207 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `kpLpPivotExp` | exported | L2381 |
| 208 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyFPlus` | exported | L421 |
| 209 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyRule` | exported | L438 |
| 210 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyA` | exported | L408 |
| 211 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyB` | exported | L411 |
| 212 | `CorrClust` | `CMSY15PiecewiseLPRounding206Core` | `cmsyKPartiteRule` | exported | L2806 |
| 213 | `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `cgwBallCluster` | exported | L721 |
| 214 | `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `metricBall` | exported | L99 |
| 215 | `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `cgwStepCluster` | exported | L241 |
| 216 | `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `cgwHalfBall` | exported | L235 |
| 217 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `mnlNoPurchaseProb` | exported | L118 |
| 218 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `topKPositiveAssortment` | exported | L703 |
| 219 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `intervalMidpointsGo` | exported | L494 |
| 220 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `rss10CandidateSet` | exported | L858 |
| 221 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `mnlChoiceProb` | exported | L113 |
| 222 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `rss10WitnessWeight` | exported | L255 |
| 223 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `lineCross` | exported | L389 |
| 224 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `criticalPoints` | exported | L466 |
| 225 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `mnlRevenue` | exported | L108 |
| 226 | `ConstrainedMNL` | `MNLHyperplaneSwapAndCardFailureCore` | `intervalMidpoints` | exported | L500 |
| 227 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `mnlRev` | exported | L223 |
| 228 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `cwWeights` | exported | L711 |
| 229 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `mnlObsDist` | exported | L684 |
| 230 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `cwKernel` | exported | L725 |
| 231 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `geomEpochPmf` | exported | L89 |
| 232 | `ConstrainedMNL` | `MNLBanditEpochUCBAndMinimaxLowerCore` | `cwRegret` | exported | L732 |

---

## 4. Strictly Excluded Legacy/Barrier Wrappers (4 Declarations)

Our native `CoreM` dependency scan flagged exactly **4** exported declarations in the 64-module corpus that reference legacy unclocked `InPolySigma2` / `InPolySigma3` predicates or the terminal `AlgorithmicLowerBoundHypothesis` wrapper (`0` declarations reference `TimeSpaceDecider`). **All 4 declarations are strictly excluded from every technical claim in `main.tex`** and replaced by their clean unconditional peer atlases verified in `CoreM` (`tf=[]`, `vf=[]`):

| Cluster | Module | Excluded Declaration | Line (`sL`) | Flagged Dependency | Clean Unconditional Replacement (`sL`, Verified Clean) |
|---|---|---|---|---|---|
| `PandoraBox` | `CorrelatedPandoraSetCoverHardnessAtlas` | `pandora_box_grand_barrier_capstone` | L1614 | `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `pandora_box_optimal_search_master_atlas` (L1548) |
| `StochProbing` | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `stochastic_probing_grand_barrier_peano_capstone` | L1152 | `InPolySigma2`, `InPolySigma3`, `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `stochastic_probing_adaptivity_atlas` (L1128) |
| `UltrametricFit` | `CDKPT24ConstantFactorL1TreeFitAtlas` | `ultrametric_fit_grand_barrier_peano_capstone` | L1090 | `InPolySigma2`, `InPolySigma3`, `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `ultrametric_and_tree_metric_fitting_atlas` (L1044) |
| `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `corr_clust_grand_barrier_capstone` | L2146 | `AlgorithmicLowerBoundHypothesis` (also `[Entailment.Consistent Peano]`) | `corr_clust_multicut_atlas` (L2054) |

---

## 5. Complete `Peano` Hypothesis Ledger (16 Exported Class B Capstones; 0 Class A; 0 Core/Theorem Modules)

Across all 64 modules, `FFL.FirstOrder.Arithmetic.Peano` appears in **0** of the 48 core/theorem modules, **0** Class A internal conjuncts, **0** private lemmas, and **0** helper definitions—strictly confined to **16** exported Class B terminal capstones across the 16 synthesis/atlas modules (`1` per cluster):

- **Class A (`0` theorems):** None in this corpus.

- **Class B (`16` terminal capstones carrying top-level `[Entailment.Consistent Peano]`, one per cluster):** Four of these (`PandoraBox` L1614, `StochProbing` L1152, `UltrametricFit` L1090, `CorrClust` L2146) are also strictly excluded in Section 4 above; the remaining **12** are isolated strictly as optional consistency-conditional capstones, never required by any algorithmic, polyhedral, or lower-bound theorem.

| No. | Class | Cluster | Module | Theorem | Line (`sL`) | Status |
|---:|---|---|---|---|---|---|
| 1 | Class B (top-level hypothesis) | `PandoraBox` | `CorrelatedPandoraSetCoverHardnessAtlas` | `pandora_box_grand_barrier_capstone` | L1614 | Strictly excluded (Section 4) |
| 2 | Class B (top-level hypothesis) | `PriceOfInfo` | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `poi_precedence_pandora_grand_barrier_peano_capstone` | L1600 | Isolated optional capstone |
| 3 | Class B (top-level hypothesis) | `StochProbing` | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `stochastic_probing_grand_barrier_peano_capstone` | L1152 | Strictly excluded (Section 4) |
| 4 | Class B (top-level hypothesis) | `PeerElicit` | `PeerPredictionElicitationBarrierAtlas` | `peer_prediction_elicitation_grand_barrier_peano_capstone` | L321 | Isolated optional capstone |
| 5 | Class B (top-level hypothesis) | `IterativeRounding` | `IterativeRoundingAndDegreeTreeAtlas` | `iterative_rounding_and_degree_tree_grand_atlas` | L538 | Isolated optional capstone |
| 6 | Class B (top-level hypothesis) | `SantaClaus` | `GraphBalancingAndSchedulingHardnessAtlas` | `santaclaus_configlp_grand_barrier_peano_capstone` | L2727 | Isolated optional capstone |
| 7 | Class B (top-level hypothesis) | `SpeedScaling` | `DynamicSpeedScalingAndEnergyDelayAtlas` | `dynamic_speed_scaling_grand_barrier_peano_capstone` | L494 | Isolated optional capstone |
| 8 | Class B (top-level hypothesis) | `MaxWeightBackpressure` | `MaxWeightBackpressureAndFluidStabilityAtlas` | `maxweight_backpressure_and_fluid_stability_grand_atlas` | L350 | Isolated optional capstone |
| 9 | Class B (top-level hypothesis) | `OnlineFL` | `OnlineFacilityLocationTightThresholdAtlas` | `online_facility_location_grand_barrier_peano_capstone` | L390 | Isolated optional capstone |
| 10 | Class B (top-level hypothesis) | `MetricKMedian` | `MetricKMedianBiPointAndSwapTheorem` | `metric_kmedian_grand_barrier_peano_capstone` | L366 | Isolated optional capstone |
| 11 | Class B (top-level hypothesis) | `HierClustering` | `CKMM19AdmissibleUltrametricDissimAtlas` | `hierarchical_clustering_grand_barrier_peano_capstone` | L2573 | Isolated optional capstone |
| 12 | Class B (top-level hypothesis) | `UltrametricFit` | `CDKPT24ConstantFactorL1TreeFitAtlas` | `ultrametric_fit_grand_barrier_peano_capstone` | L1090 | Strictly excluded (Section 4) |
| 13 | Class B (top-level hypothesis) | `CorrClust` | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `corr_clust_grand_barrier_capstone` | L2146 | Strictly excluded (Section 4) |
| 14 | Class B (top-level hypothesis) | `ConstrainedMNL` | `ConstrainedMNLChoiceAndBanditSynthesisAtlas` | `constrained_mnl_grand_barrier_peano_capstone` | L336 | Isolated optional capstone |
| 15 | Class B (top-level hypothesis) | `SublinearGraph` | `SublinearGraphMomentAndCliqueTheorem` | `sublinear_graph_moment_clique_grand_barrier_capstone` | L381 | Isolated optional capstone |
| 16 | Class B (top-level hypothesis) | `CompressedIndexing` | `CompressedIndexingAndSuccinctRankLBAtlas` | `compressed_indexing_and_succinct_rank_grand_capstone` | L2545 | Isolated optional capstone |

---

## 6. Discharged `facebookresearch/atlas-lean` `WantedExt` Specifications (14 Files, 22 Obligations) & Explicit Non-Discharges

Eight clusters provide formal discharges covering **14** open `WantedExt/*Wanted.lean` specification files (**22** open `theorem_wanted` obligations) in [`facebookresearch/atlas-lean@d2418389`](https://github.com/facebookresearch/atlas-lean/tree/d24183892a69db8c643952f7d335601c241eb883):

- **Verbatim theorem-name & exact type-level matches (`2` files, `2` obligations):** `BestResponseCalibrationWanted.lean` (`swapRegret_bestResponse_le_two_mul_calibrationError` at L1350) and `FosterRecurrenceWanted.lean` (`foster_recurrent` at L1150).

- **Verbatim theorem-name match with `PNP`-local encoding (`1` file, `2` obligations):** `CorrelationClusteringWanted.lean` (`correlationClustering_mem_NP` at L515 and `satDec_polyManyOneRed_correlationClustering` at L2392, proving the exact theorem names over `PNP`-local `CorrClustInstance`/`CorrClustYes`/`Formula` rather than bitstring `Cslib.Complexity` encodings).

- **Structural `PNP`-local `NP`-verifier / `3-SAT <=_p` reductions discharging the mathematical problem statements (`11` files, `18` obligations):** Using `PNP`-local problem encodings and complexity definitions (`Satisfiable3SAT` / `Formula3SAT` / `SimpleGraphSpec`) without directly importing `atlas-lean`, `PandoraBox` (`DecisionTreeWanted.lean`), `IterativeRounding` (`GeneralizedSteinerNetworkWanted.lean`, `MinimumKEdgeConnectedSubgraphWanted.lean`, `DegreeConstrainedSpanningTreeWanted.lean`, `DegreeConstrainedSpanningTreeFixedKWanted.lean`), `SantaClaus` (`SantaClausWanted.lean`, `UnrelatedMachinesMakespanTwoWanted.lean`, `GraphBalancingMakespanTwoWanted.lean`), `HierClustering` (`DasguptaHierarchicalClusteringWanted.lean`), and `UltrametricFit` (`HierarchicalTreeClusteringWanted.lean`, `MinimumUltrametricTreeWanted.lean`) prove computable `NP` membership and polynomial-time `3-SAT` many-one reductions.

- **Explicit non-discharges (`8` nearby `WantedExt` files checked verbatim):** `TreePartiallyOrderedKnapsackWanted.lean` (`1` spec) is explicitly noted as *not* discharged by `PriceOfInfo` (`PrecedencePandoraTreeVsDAGHardnessAtlas` L52). `KFacilityLocationWanted.lean` (`2` specs) is referenced solely in the docstrings of `JainVazirani01KMedianBiPointCore` (L98) and `MetricKMedianBiPointAndSwapTheorem` (L94) as an open external specification and is **not** discharged by any theorem in `MetricKMedian`. Six additional related `WantedExt` files (`KMedianWanted.lean`, `MultiCutWanted.lean`, `MultiwayCutWanted.lean`, `FacilityLocationWanted.lean`, `MetricFacilityLocationWanted.lean`, `PartiallyOrderedKnapsackWanted.lean`) are also not discharged in this corpus.

| Cluster | External `atlas-lean` `WantedExt` File (`d2418389`) | Open Specs | Match Mode | Discharging Module & Declaration(s) (`sL`) |
|---|---|---:|---|---|
| `PandoraBox` | `WantedExt/Complexity/NPComplete/DecisionTreeWanted.lean (121 L)` | 2 | Structural (`PNP`-local `3-SAT`) | `CorrelatedPandoraSetCoverHardnessAtlas.checkHRDecisionTree_eq_true_iff` (L188), `hyafil_rivest76_3sat_to_decision_tree_iff` (L1128) |
| `PeerElicit` | `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean (43 L)` | 1 | Exact theorem name & type | `ElicitationComplexityHierarchyCore.swapRegret_bestResponse_le_two_mul_calibrationError` (L1350) |
| `IterativeRounding` | `WantedExt/Complexity/NPComplete/GeneralizedSteinerNetworkWanted.lean (90 L)` | 1 | Structural (`PNP`-local `3-SAT`) | `IterativeRoundingSndpAndKEcssCore.reduce3SATToGSN_wellFormed_and_poly` (L1827), `satisfiable3SAT_iff_gsnFeasible` (L1883), `bridge_atlas_lean_np_complete_discharges` (L375) |
| `IterativeRounding` | `WantedExt/Complexity/NPComplete/MinimumKEdgeConnectedSubgraphWanted.lean (85 L)` | 2 | Structural (`PNP`-local `3-SAT`) | `IterativeRoundingSndpAndKEcssCore.reduce3SATToMinKEdgeConn_wellFormed_and_poly` (L3200), `satisfiable3SAT_iff_minKEdgeConnFeasible` (L3310) |
| `IterativeRounding` | `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeWanted.lean (101 L)` | 2 | Structural (`PNP`-local `3-SAT`) | `SinghLauBoundedDegreeTreeCore.satisfiable3SAT_iff_dcstFeasible` (L3493) |
| `IterativeRounding` | `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeFixedKWanted.lean (95 L)` | 2 | Structural (`PNP`-local `3-SAT`) | `SinghLauBoundedDegreeTreeCore.reduce3SATToDCSTFixedK_wellFormed_and_poly` (L3195), `satisfiable3SAT_iff_dcstFixedKFeasible` (L3243) |
| `SantaClaus` | `WantedExt/Complexity/NPComplete/SantaClausWanted.lean (100 L)` | 1 | Structural (`PNP`-local `3-SAT`) | `GraphBalancingAndSchedulingHardnessAtlas.dfl82_bd05_santa_claus_np_complete_reduction` (L833) |
| `SantaClaus` | `WantedExt/Complexity/NPComplete/UnrelatedMachinesMakespanTwoWanted.lean (73 L)` | 2 | Structural (`PNP`-local `3-SAT`) | `GraphBalancingAndSchedulingHardnessAtlas.lst90_thm5_unrelated_makespan_two_np_complete_reduction` (L1440) |
| `SantaClaus` | `WantedExt/Complexity/NPComplete/GraphBalancingMakespanTwoWanted.lean (69 L)` | 1 | Structural (`PNP`-local `3-SAT`) | `GraphBalancingAndSchedulingHardnessAtlas.eks14_amo11_graph_balancing_makespan_two_np_complete_reduction` (L2597) |
| `MaxWeightBackpressure` | `WantedExt/Probability/FosterRecurrenceWanted.lean (45 L)` | 1 | Exact theorem name & type | `BackpressureMaxWeightLyapunovCore.foster_recurrent` (L1150) |
| `HierClustering` | `WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean (115 L)` | 2 | Structural (`PNP`-local verifier + `3-SAT`) | `Dasgupta16HierCostAndNPHardnessCore.dasgupta_mem_NP_iff` (L282), `dasgupta16_3sat_np_complete_discharge` (L2496) |
| `UltrametricFit` | `WantedExt/Complexity/NPComplete/HierarchicalTreeClusteringWanted.lean (70 L)` | 1 | Structural (`PNP`-local verifier + `3-SAT`) | `FKW95KM86WCT99LInfVsL1UltrametricCore.hierarchicalTreeClustering_in_NP` (L1079), `reduce3SATToHTC_wellFormed` (L2659), `reduce3SATToHTC_iff` (L2666) |
| `UltrametricFit` | `WantedExt/Complexity/NPComplete/MinimumUltrametricTreeWanted.lean (86 L)` | 2 | Structural (`PNP`-local verifier + `3-SAT`) | `FKW95KM86WCT99LInfVsL1UltrametricCore.minimumUltrametricTree_in_NP` (L2829), `reduce3SATToMUT_wellFormed` (L3459), `reduce3SATToMUT_iff` (L3465), `CDKPT24ConstantFactorL1TreeFitAtlas.wanted_ext_htc_and_mut_complete_discharge` (L999) |
| `CorrClust` | `WantedExt/Complexity/NPComplete/CorrelationClusteringWanted.lean (109 L)` | 2 | Verbatim name (`PNP`-local encoding) | `BBC04CorrelationClustNPAndPTASCore.correlationClustering_mem_NP` (L515), `satDec_polyManyOneRed_correlationClustering` (L2392) |

---

## 7. Live-Verified External Lean 4 Prior Art (30 Repositories, 229 Unique Files) & Source-Header Credit Omissions

All **229** unique cited external Lean 4 files across **30** public repositories were live-verified via `raw.githubusercontent.com` (`229/229` HTTP 200 OK). Every one of the `207` non-`WantedExt` external proof files checked contains **0 `sorry`** and **0 custom `axiom`** declarations; the remaining `22` `atlas-lean` `WantedExt` files are open specification stubs (`theorem_wanted`). (Note: an additional `MathlibExt/GameTheory/PeerPrediction/CommonPrior.lean` check appears in the initial `atlas-lean` audit, so `141 + 88` net-new yields `229` unique verified files.) We make **zero precedence claims** on any overlapping theorem and transparently report source-header citation omissions across our 64 frozen modules below (`17/30` repositories carry `0/64` header citations, and `12/64` modules have zero external Lean 4 repository citations in their module headers, including all `4` modules of `StochProbing`).

| External Lean 4 Repository | Pinned Commit | Live-Verified Files | Cited in `PNP/` Headers | Omitted in `PNP/` Headers |
|---|---|---:|---:|---:|
| [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean) | `d2418389` | 57 | 32/64 | 32/64 |
| [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) | `c28811be` | 68 | 40/64 | 24/64 |
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier) | `4e847cf0` | 45 | 23/64 | 41/64 |
| [`nikhgarg/EconCSLib`](https://github.com/nikhgarg/EconCSLib) | `194edcc9` | 8 | 6/64 | 58/64 |
| [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti) | `f98bd9c3` | 8 | 2/64 | 62/64 |
| [`leanprover/cslib`](https://github.com/leanprover/cslib) | `573984db` | 1 | 0/64 | 64/64 |
| [`gbid/power-down-scheduling`](https://github.com/gbid/power-down-scheduling) | `47eaa746` | 3 | 4/64 | 60/64 |
| [`gbid/structured-sampling`](https://github.com/gbid/structured-sampling) | `7a5cc335` | 10 | 0/64 | 64/64 |
| [`joangorting/ainders-l2-makespan-barrier`](https://github.com/joangorting/ainders-l2-makespan-barrier) | `ffcf6a8e` | 1 | 4/64 | 60/64 |
| [`jtraverso/nash-williams-trees`](https://github.com/jtraverso/nash-williams-trees) | `101e48847a` | 3 | 0/64 | 64/64 |
| [`serhatemrecoban/LeanInfoTheory`](https://github.com/serhatemrecoban/LeanInfoTheory) | `45100276bd` | 5 | 0/64 | 64/64 |
| [`zianyan233/circle-facility-location`](https://github.com/zianyan233/circle-facility-location) | `fe8bfe6d` | 1 | 3/64 | 61/64 |
| [`zianyan233/euclidean-lp-facility-location`](https://github.com/zianyan233/euclidean-lp-facility-location) | `88f9f0e3` | 1 | 3/64 | 61/64 |
| [`zianyan233/online-parallel-scheduling`](https://github.com/zianyan233/online-parallel-scheduling) | `d3333ba9` | 1 | 0/64 | 64/64 |
| [`zianyan233/pairwise-independent-prophet`](https://github.com/zianyan233/pairwise-independent-prophet) | `83f2e77b` | 1 | 1/64 | 63/64 |
| [`zianyan233/prophet-conservative-prediction`](https://github.com/zianyan233/prophet-conservative-prediction) | `68cc46fc` | 1 | 1/64 | 63/64 |
| [`zianyan233/pandora-disappearing-boxes`](https://github.com/zianyan233/pandora-disappearing-boxes) | `27ff1c3d2a` | 1 | 0/64 | 64/64 |
| [`zianyan233/truthful-calibration-threshold`](https://github.com/zianyan233/truthful-calibration-threshold) | `eed81c6668` | 2 | 0/64 | 64/64 |
| [`zianyan233/deterministic-buyback-prophet`](https://github.com/zianyan233/deterministic-buyback-prophet) | `3133b48be3` | 1 | 0/64 | 64/64 |
| [`mathdiscoveries/chow-robbins-coin-game`](https://github.com/mathdiscoveries/chow-robbins-coin-game) | `ac287f0e` | 1 | 1/64 | 63/64 |
| [`mahdi-jfri/MinCostFlowAlmostLinear`](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear) | `f9954ce0` | 1 | 0/64 | 64/64 |
| [`mahdi-jfri/WordRam`](https://github.com/mahdi-jfri/WordRam) | `9807ba83` | 1 | 2/64 | 62/64 |
| [`stegra05/TfnpLean`](https://github.com/stegra05/TfnpLean) | `52f9bdd0` | 1 | 0/64 | 64/64 |
| [`Tongji708A/verified-pianopir`](https://github.com/Tongji708A/verified-pianopir) | `280c965e` | 1 | 0/64 | 64/64 |
| [`jiangf13/PandoraFormal`](https://github.com/jiangf13/PandoraFormal) | `369f7605` | 1 | 0/64 | 64/64 |
| [`burgerge/two-processor-session-scheduling`](https://github.com/burgerge/two-processor-session-scheduling) | `28ee5e0d` | 1 | 0/64 | 64/64 |
| [`0thernes/ultrametrica`](https://github.com/0thernes/ultrametrica) | `d8ebe5ee` | 1 | 0/64 | 64/64 |
| [`QNFO/ultrametric-lean`](https://github.com/QNFO/ultrametric-lean) | `6e673596` | 1 | 0/64 | 64/64 |
| [`pandora-open-core/pudding`](https://github.com/pandora-open-core/pudding) | `c420b38e` | 1 | 0/64 | 64/64 |
| [`solresol/phd-thesis-lean`](https://github.com/solresol/phd-thesis-lean) | `1a720d1f` | 1 | 0/64 | 64/64 |

*(Note: Later `cslib-frontier` commit `e688b504` adds only unrelated `Crypto`/`MillerRabin` modules beyond the pinned `4e847cf0` baseline audited here.)*

### Domain Overlap & Header-Omission Highlights

- **12 Modules With Zero External Lean 4 Header Citations (`0/30` repos):** `NonObligatoryPandoraPTASAndNPHardnessTheorem`, `KWWCappedSurrogateAndDutchSearchCore`, all 4 modules of `StochProbing` (`DeanGoemansVondrakStochasticKnapsackCore`, `GuptaNagarajanOuterInnerProbingCRSCore`, `AsadpourNazerzadehSubmodularMatroidGapTheorem`, `PrefixClosedSubmodularProbingAdaptivityAtlas`), `SantaClausConfigLPAndBasicGapCore`, `Arya04KMedianPSwapLocalityGapCore`, `LiSvensson16PseudoApproxKMedianCore`, `MoseleyWang17DualRevenueAvgLinkCore`, `AilonCharikar11HierPivotLpUltrametricCore`, and `GRS11SublinearStarMomentBoundsCore`.

- **Strongest External Lean 4 Overlaps (Including All `22` Files in `6` Newly Credited Repos & All `66` Net-New Overlapping Files in Cited Repos):**

  - `CorrClust` vs. `google-deepmind/formal-papers@c28811be`: `PaperLib/Optimization/Combinatorial/CorrelationClustering/{Basic,Preclustering,Rounding,Pillars}.lean` (`4,827` L total, `0` `sorry`/`axiom`) mechanizes the stronger Cluster-LP + `2`-approximation rounding (`3/4` `CorrClust` modules already credit these paths); `GraphClusteringHardness.lean` (`1,283` L) and `Statistics/Clustering/CompetitiveRatio.lean` (`988` L) mechanize related graph-clustering hardness and competitive ratio bounds.

  - `PeerElicit` vs. `formal-papers`, `LeanInfoTheory`, `cslib-frontier`, `atlas-lean`, `EconCSLib`, `zianyan233/truthful-calibration-threshold`: `formal-papers` (`10` newly added files) mechanizes `FDivergence/MutualInformation.lean` (`1,133` L: `fMutualInfo` and $f$-MI DPI), `SavageBregmanBridge.lean`, `Bregman/ScoringRule.lean`, `Elicitability/Basic.lean`, `BrierScore.lean`, `ProperScore/AutoCalibration.lean`, `ProperScoring.lean`, `ProperScoring/Basic.lean`, `ChainDpiFano.lean`, and `OnlineRegret/SwapRegret.lean` alongside `Elicitability/{Defs,Measure}.lean`. `serhatemrecoban/LeanInfoTheory@45100276bd` (`5` files: `Shannon/SemanticBridge/{DataProcessing,Sufficiency,KL,ConditionalKL,Pinsker}.lean`) independently proves KL DPI and Markov sufficiency. `cslib-frontier` adds `OnlineLearning/SwapRegret.lean`, `Strategic/SwapRegretDynamics.lean`, `Probability/MutualInformation{,/DataProcessing,/KLBridge}.lean`, and `Entropy/Submodularity.lean` alongside `PeerPrediction.lean` and `SequentialPeerPrediction.lean`. `atlas-lean` adds `MutualInformation.lean`, `MutualInformationDPI.lean`, `BrierLoss.lean`, and `ClassificationCalibration.lean` alongside `CorrelatedAgreement.lean`, `BayesianTruthSerum.lean`, `PeerPrediction/{CommonPrior,Mechanism}.lean`, `Calibration.lean`, `DeterministicCalibration.lean`, and `BestResponseCalibrationWanted.lean`. `EconCSLib` adds `PKG25NoFreeLunch/{PartitionCalibration,GeneralPartitionCalibration}.lean`, and `zianyan233/truthful-calibration-threshold@eed81c6668` (`2` files: `TruthfulCalibrationThreshold.lean`, `EndToEnd.lean`) establishes exact sequential calibration-truthfulness thresholds.

  - `StochProbing`, `PandoraBox`, & `PriceOfInfo`: `formal-papers` adds `MatroidPipageRounding.lean` (`1,071` L), `PiecewiseContinuousGreedy.lean`, `CorrelationGap/Duality.lean`, `AdaptiveSubmodular/{Policy,Truncation}.lean`, `SnellProphet/{ExtremalStoppingRules,ProphetInequalityWald}.lean`, and `SecretaryProblem.lean` alongside `ReservationThreshold.lean`, `ProphetInequality.lean`, and `ProphetCascade.lean`. `cslib-frontier` adds `Submodular/{KnapsackGreedy,ApproxMatroidGreedy,Queyranne}.lean`, `GreedyKnapsack.lean`, `MultiProphet.lean`, `ProphetIID.lean`, `ProphetSecretary.lean`, `FullInfoSecretary.lean`, and `TransversalSecretary.lean` alongside `ContinuousGreedy.lean`, `DoubleGreedy.lean`, `PipageRounding.lean`, `Prophet.lean`, `MatroidProphet.lean`, and `MatroidSecretary.lean`. `atlas-lean` adds `CombinatorialAuctionSubmodularity.lean`, `SymmetricSubmodular.lean`, `SingleThresholdProphet.lean`, and `SecretaryOptimality.lean` alongside `GittinsIndex.lean` (`1,950` L), `IidThresholdProphet.lean`, `SequentialPostedPriceProphet.lean`, `MatroidSecretary.lean`, and `DecisionTreeWanted.lean`. `zianyan233` adds `pandora-disappearing-boxes@27ff1c3d2a` (`PandoraDisappearingBoxes.lean`) and `deterministic-buyback-prophet@3133b48be3` (`DeterministicBuybackProphet.lean`) alongside `pairwise-independent-prophet` and `prophet-conservative-prediction`. `TauCeti` adds `MaxWeightBase.lean` and `CutSubmodular.lean` alongside `OptimalStopping/{Optimality,SnellEnvelope}.lean`, `SubmodularGreedy.lean`, and `Knapsack.lean`.

  - `IterativeRounding`, `SantaClaus`, `SpeedScaling`, `MaxWeightBackpressure`, & `ConstrainedMNL`: `jtraverso/nash-williams-trees@101e48847a` (`3` files: `NashWilliams.lean`, `NashWilliamsAux.lean`, `Solution.lean`) proves Nash--Williams--Tutte tree packing and arboricity; `formal-papers` adds `DirectedSteinerTree.lean`, `MetricSteinerTree.lean`, `MakespanComplexity.lean`, `UnrelatedMachineRounding/Rounding.lean` (`342` L), `AssortmentOptimization.lean`, `NestedAssortmentLP.lean`, `DiscreteChoice/Logit.lean`, `PoissonNetworkFluid.lean`, `ParallelLowerBound.lean`, `StateDependentFoster.lean`, and `QueueDrift.lean` alongside `LaminarRounding.lean`, `CutUncrossing.lean`, `RobustNetworkApprox.lean`, `AharoniHaxellMatching.lean`, `ParallelQueue.lean`, `FosterDrift.lean`, `FosterLyapunovDrift.lean`, `HajekDrift.lean`, and `MultinomialLogit.lean`. `atlas-lean` adds `TerminalSteinerMST.lean`, `ListScheduling.lean`, `TruthfulScheduling.lean`, and `TruthfulSchedulingLowerBound.lean` alongside `UnrelatedMachinesRounding.lean` (`188` L) and `FosterRecurrence.lean`. `cslib-frontier` adds `SteinerTree/Zelikovsky.lean` alongside `SteinerTree/KMB.lean`, `Scheduling/{LPT,IdenticalMachines,Precedence}.lean`, and `LyapunovCertificate.lean`, while `TauCeti` adds `KKTMultiplier.lean` (`SpeedScaling`/`ConstrainedMNL`).

  - `CompressedIndexing` & `SublinearGraph`: `gbid/structured-sampling@7a5cc335` (`10` files, `1,224` L: `AlignedSampling/{Upper,Lower,Tree,Sparse,Marker,Trace,Model,Retry}.lean`, `AlignedSampling.lean`, `Audit.lean`) proves adaptive prefix-query optimality for grammar-conditioned sampling; `cslib-frontier` adds `DataStructure/PrefixSums/CellProbe/InformationTransfer.lean` (`1,256` L), `Computability/CellProbe/InformationTransfer.lean` (`725` L), and `Computability/Circuit/{SlpCost,SlpStep}.lean` alongside `FredmanSaksRandomized.lean` (`2,422` L), `CellProbe/{Randomized,Chronogram}.lean`, `LempelZiv/*`, `Computability/Circuit/StraightLine.lean`, and `ExactTriangle/*`; `formal-papers` mechanizes `CellProbe.lean`, `StaticCellProbe.lean`, `LempelZiv78{,Asymptotics}.lean`, `FeigeSmallDeviation.lean`, `SparseTriangleCounting.lean`, and `TriangleCounting.lean`; `atlas-lean` mechanizes `LZ78{,PhraseCount}.lean`, `RecompressionSoundness.lean`, `StraightLine.lean`, and `CellProbe.lean`; `Tongji708A/verified-pianopir` verifies `sqrt(N)` server work.

  - `MetricKMedian`, `OnlineFL`, `HierClustering`, `UltrametricFit`: `formal-papers` mechanizes multi-tape TM `NP`-completeness (`KMedian/Completeness.lean`, `FacilityLocationHardness.lean`), `SingleLinkage.lean` (`1,015` L), `CompleteLinkage.lean` (`728` L), `PartitionObjectives.lean` (`1,409` L), and `TreeMetric/{Basic,Buneman,SteinerRemoval,Surgery}.lean`; `atlas-lean` mechanizes `FacilityLocationLP.lean` and `NeighborJoining{,BME,Robustness}.lean`; `zianyan233` (`circle-facility-location`, `euclidean-lp-facility-location`) covers strategyproof facility-location mechanism design rather than online competitive ratios.

  - **Terminological False Friends Explicitly Excluded From Overlap:** `jiangf13/PandoraFormal` (group-orbit decomposition), `pandora-open-core/pudding` (Langevin / amortised Sinkhorn), `0thernes/ultrametrica` (p-adic / BTZ holography), `QNFO/ultrametric-lean` (p-adic valuations), `gbid/power-down-scheduling` (discrete binary on/off sleep states vs. continuous convex speed scaling), `joangorting/ainders-l2-makespan-barrier` (L_2-norm parallel makespan vs. Santa Claus ConfigLP), and `solresol/phd-thesis-lean` (CSP `AllDifferent` rank propagation & p-adic regression).


---

## 8. Section-by-Section Claim-to-Declaration Mapping (`main.tex` -> `PNP/*.lean`)


### §3.1 PandoraBox

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Weitzman '79 reservation price sigma_i existence & uniqueness | `WeitzmanPandoraReservationIndexCore` | `weitzman_reservation_price_exists_unique` | L320 | `propext`, `Classical.choice`, `Quot.sound` |
| Fair-cap amortization & global optimality of descending-sigma_i rule | `WeitzmanPandoraReservationIndexCore` | `weitzman_policy_optimal` | L1450 | `propext`, `Classical.choice`, `Quot.sound` |
| Exhaustive 244-tree witness (Weitzman 21/4 > out-of-order 39/8) | `WeitzmanPandoraReservationIndexCore` | `witness_weitzman_244_trees_exact` | L1654 | `propext`, `Classical.choice`, `Quot.sound` |
| Doval '18 two-threshold trichotomy (sigma_i^L < E[V_i] < sigma_i^U) | `DovalNonObligatoryPandoraTwoThresholdCore` | `doval_single_box_two_threshold_trichotomy` | L213 | `propext`, `Classical.choice`, `Quot.sound` |
| 2-box Weitzman reversal (811/50 > 16 > 76/5) & 3-box fixed-order impossibility | `DovalNonObligatoryPandoraTwoThresholdCore` | `witness_doval_2box_weitzman_reversal` | L996 | `propext`, `Classical.choice`, `Quot.sound` |
| BC '23 two-order structure & unique backup box optimality | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `bc23_two_order_and_unique_backup` | L487 | `propext`, `Classical.choice`, `Quot.sound` |
| Tight 4/5 committing ratio (BC '23) & (1 - 1/e) (BK '19) + FLL '23 (1-eps) PTAS & NP reduction | `NonObligatoryPandoraPTASAndNPHardnessTheorem` | `fll23_ptas_approximation_guarantee` | L1363 | `propext`, `Classical.choice`, `Quot.sound` |
| Hyafil-Rivest '76 DecisionTree NP-completeness (discharging DecisionTreeWanted) | `CorrelatedPandoraSetCoverHardnessAtlas` | `hyafil_rivest76_3sat_to_decision_tree_iff` | L1128 | `propext`, `Classical.choice`, `Quot.sound` |
| CGTTZ '20 (1 - eps) ln N Set-Cover hardness & 6-scenario failure (15/2 > 89/12) | `CorrelatedPandoraSetCoverHardnessAtlas` | `cgttz20_correlated_pandora_ln_n_np_hard` | L1436 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional PandoraBox master atlas (replaces excluded capstone) | `CorrelatedPandoraSetCoverHardnessAtlas` | `pandora_box_optimal_search_master_atlas` | L1548 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.2 PriceOfInfo

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Singla '18 frugal marginal-index reduction (PoI <= alpha) & matroid PoI = 1 | `SinglaPriceOfInformationFrugalCore` | `singla18_matroid_poi_eq_one` | L1039 | `propext`, `Classical.choice`, `Quot.sound` |
| k-Matroid intersection PoI <= k & P_4 2-matroid 23/22 > 1 strict witness | `SinglaPriceOfInformationFrugalCore` | `p4_two_matroid_poi_23_22_witness` | L1542 | `propext`, `Classical.choice`, `Quot.sound` |
| KWW '16 Bernoulli cap decomposition & descending-price Dutch search optimality | `KWWCappedSurrogateAndDutchSearchCore` | `kww_dutch_search_exact_optimality` | L1450 | `propext`, `Classical.choice`, `Quot.sound` |
| 2-box non-exposed Dutch search (4) vs. exposed policy (3) witness | `KWWCappedSurrogateAndDutchSearchCore` | `kww_two_box_dutch_vs_exposed_witness` | L1511 | `propext`, `Classical.choice`, `Quot.sound` |
| GJSS '19 undiscounted terminating Markovian PoI = 1 (matroid) & <= k (k-system) | `MarkovianAndOnlinePandoraPoITheorem` | `gjss19_markov_matroid_poi_eq_one` | L1485 | `propext`, `Classical.choice`, `Quot.sound` |
| EHLM '19 online Pandora-bandits cumulative UCB regret bound | `MarkovianAndOnlinePandoraPoITheorem` | `ehlm19_cumulative_bandit_regret_bound` | L1999 | `propext`, `Classical.choice`, `Quot.sound` |
| BFLL '20/'23 out-tree monotone Weitzman optimality & sigma_{01}=6 contraction witness | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfll_outtree_monotone_weitzman_optimality` | L267 | `propext`, `Classical.choice`, `Quot.sound` |
| Shared-sink OR-DAG super-node failure & nonlinear (1 + 3*gamma)/4 APX-hardness | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `bfll_or_dag_pandora_apx_np_hard` | L1316 | `propext`, `Classical.choice`, `Quot.sound` |
| Cross-module PoI, Submodular-CRS, and complexity-barrier bridge | `PrecedencePandoraTreeVsDAGHardnessAtlas` | `poi_vs_submodular_crs_matroid_bridge` | L1456 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.3 StochProbing

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| DGV '08 raw-LP truncation guard (100 >> 4) & <= 4 adaptivity gap | `DeanGoemansVondrakStochasticKnapsackCore` | `StochKnapsack.dgv08_stochastic_knapsack_adaptivity_gap_le_four` | L1330 | `propext`, `Classical.choice`, `Quot.sound` |
| DGV '08 concrete adaptive-over-non-adaptive witness (71/64 > 1) | `DeanGoemansVondrakStochasticKnapsackCore` | `dgv08_71_64_adaptivity_gap_witness` | L1640 | `propext`, `Classical.choice`, `Quot.sound` |
| GN '13 monotone ordered (b, 1 - k b / 2)-CRS & 2(k_out+k_in) / 4(k_out+k_in) probing gaps | `GuptaNagarajanOuterInnerProbingCRSCore` | `gn13_probing_adaptivity_gap_four_k` | L2144 | `propext`, `Classical.choice`, `Quot.sound` |
| AN '16 tight e/(e-1) matroid submodular probing adaptivity gap & 29/24 witness | `AsadpourNazerzadehSubmodularMatroidGapTheorem` | `an16_submodular_matroid_adaptivity_gap` | L1121 | `propext`, `Classical.choice`, `Quot.sound` |
| BSZ '19 / GNS '17 prefix-closed multi-value submodular gap <= 2 vs. additive = 1 | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `bsz19_gns17_prefix_closed_adaptivity_gap_le_two` | L506 | `propext`, `Classical.choice`, `Quot.sound` |
| BSZ '19 matching 2 - 2^{-d} DAG lower bound & 9/7 finite witness | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `bsz19_tight_two_lower_bound` | L943 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional StochProbing adaptivity atlas (replaces excluded capstone) | `PrefixClosedSubmodularProbingAdaptivityAtlas` | `stochastic_probing_adaptivity_atlas` | L1128 | `propext`, `Classical.choice`, `Quot.sound` |

### §3.4 PeerElicit

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| SAFP '16 multi-task Correlated Agreement & 3x3 exhaustive 729-pair witness | `MultiTaskCorrelatedAgreementCore` | `safp16_informed_truthfulness` | L351 | `propext`, `Classical.choice`, `Quot.sound` |
| Dasgupta-Ghosh '13 endogenous-effort strong truthfulness & C3-FM1 collapse (3/5 < 1) | `MultiTaskCorrelatedAgreementCore` | `dg13_endogenous_effort_strong_truthfulness` | L604 | `propext`, `Classical.choice`, `Quot.sound` |
| Fissler-Ziegel '16 joint (VaR_alpha, ES_alpha) strict consistency & Osband ES refutation | `ElicitationComplexityHierarchyCore` | `fisslerZiegel16_joint_strict_consistency` | L482 | `propext`, `Classical.choice`, `Quot.sound` |
| LPS '08 4-cell pinwheel non-power-diagram & FK '21 elic(max_i E[X_i]) = d | `ElicitationComplexityHierarchyCore` | `fk21_maxMean_elic_eq_d` | L1183 | `propext`, `Classical.choice`, `Quot.sound` |
| KPLST '23 U-calibration discharge (exact BestResponseCalibrationWanted theorem) | `ElicitationComplexityHierarchyCore` | `swapRegret_bestResponse_le_two_mul_calibrationError` | L1350 | `propext`, `Classical.choice`, `Quot.sound` |
| Kong-Schoenebeck '19 f-MI DPI & Kong '20/'24 T=2\|S\| DMI dominant truthfulness | `MutualInfoAndDMIPeerPredCore` | `kong20_dmi_dominant_truthfulness` | L859 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional PeerElicit barrier atlas | `PeerPredictionElicitationBarrierAtlas` | `peer_prediction_elicitation_barrier_atlas` | L296 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.1 IterativeRounding

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Tight-cut uncrossing & laminar tight basis cardinality \|supp(x*)\| = \|L\| <= 2n - 1 | `JainSkewSupermodularUncrossingCore` | `exists_laminar_tight_basis` | L890 | `propext`, `Classical.choice`, `Quot.sound` |
| Jain '01 laminar token counting: exists edge with x*_e >= 1/2 (C_5 8/5 & K_5 1/3 witnesses) | `JainSkewSupermodularUncrossingCore` | `jain01_fractional_bfs_exists_ge_half` | L1610 | `propext`, `Classical.choice`, `Quot.sound` |
| Jain '01 SNDP pairwise 2-approx & Khuller-Vishkin '94 tree-carving / bidirected 2-approx | `IterativeRoundingSndpAndKEcssCore` | `jain01_sndp_pairwise_two_approx` | L432 | `propext`, `Classical.choice`, `Quot.sound` |
| GGTW '09 unweighted k-ECSS (1 + 2/k) & weighted 5-ECSS counterexample | `IterativeRoundingSndpAndKEcssCore` | `ggtw09_unweighted_k_ecss_one_plus_two_div_k` | L757 | `propext`, `Classical.choice`, `Quot.sound` |
| GeneralizedSteinerNetworkWanted & MinimumKEdgeConnectedSubgraphWanted reductions | `IterativeRoundingSndpAndKEcssCore` | `satisfiable3SAT_iff_minKEdgeConnFeasible` | L3310 | `propext`, `Classical.choice`, `Quot.sound` |
| Singh-Lau '15 (OPT_LP, B + 1) MBDST iterative relaxation & Net+Outer 75-tree witness (LP=5, OPT=10) | `SinghLauBoundedDegreeTreeCore` | `singhLau15_iterative_relaxation_opt_B_plus_one` | L1134 | `propext`, `Classical.choice`, `Quot.sound` |
| LNSS '09 (2, 2B + 3) degree-bounded SNDP & DCST Fixed-K / general WantedExt reductions | `SinghLauBoundedDegreeTreeCore` | `lnss09_degree_bounded_sndp_two_twoB_plus_three` | L2314 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional IterativeRounding atlas | `IterativeRoundingAndDegreeTreeAtlas` | `iterative_rounding_and_degree_tree_unconditional_core` | L423 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.2 SantaClaus

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Bansal-Sviridenko '06 exact m-factor Basic-LP vs. Config-LP gap & cluster rounding | `SantaClausConfigLPAndBasicGapCore` | `bs06_exact_m_separation` | L599 | `propext`, `Classical.choice`, `Quot.sound` |
| HSS '11 constructive Lovasz Local Lemma asymmetric resampling rounding | `SantaClausConfigLPAndBasicGapCore` | `hss11_constructive_constant_rounding` | L1038 | `propext`, `Classical.choice`, `Quot.sound` |
| AFS '12 1/4 Config-LP blocking contradiction (explicit nonConstructiveConfigLPEstimation tag) | `HypergraphAlternatingTreeSantaClausCore` | `afs12_augmenting_edge_exists_at_quarter` | L581 | `propext`, `Classical.choice`, `Quot.sound` |
| PS '16 exponential depth, AKS '17 lazy layer collapse, & DRZ '20 matroid embedding | `HypergraphAlternatingTreeSantaClausCore` | `aks17_lazy_collapse_steps_bound` | L763 | `propext`, `Classical.choice`, `Quot.sound` |
| Restricted assignment 2 - 1/m Basic-LP gap & Svensson '12 (33/17) / JR '17 (11/6) Config-LP blocking | `RestrictedAssignmentConfigLPSubTwoCore` | `restrictedGap_exact_separation` | L510 | `propext`, `Classical.choice`, `Quot.sound` |
| EKS '14 Graph Balancing 3/2 gap & constructive star-LP 7/4 rounding | `GraphBalancingAndSchedulingHardnessAtlas` | `eks14_starLP_seven_fourths_rounding` | L469 | `propext`, `Classical.choice`, `Quot.sound` |
| Discharges of SantaClausWanted, UnrelatedMachinesMakespanTwoWanted, & GraphBalancingMakespanTwoWanted | `GraphBalancingAndSchedulingHardnessAtlas` | `eks14_amo11_graph_balancing_makespan_two_np_complete_reduction` | L2597 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional SantaClaus synthesis atlas | `GraphBalancingAndSchedulingHardnessAtlas` | `santaclaus_configlp_and_scheduling_atlas` | L2694 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.3 SpeedScaling

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| YDS '95 Fenchel/KKT zero duality gap, critical-interval contraction, & AVR 2^{alpha-1} alpha^alpha | `YDSCriticalIntervalSpeedScalingCore` | `yds_exists_optimal_schedule` | L1376 | `propext`, `Classical.choice`, `Quot.sound` |
| AMS '14 parallel-processor migratory (9/2) vs. non-migratory (5) separation | `YDSCriticalIntervalSpeedScalingCore` | `ams14_migratory_vs_nonmigratory_gap` | L2969 | `propext`, `Classical.choice`, `Quot.sound` |
| BKP '07 OA tight alpha^alpha ratio & discrete maximal BKP competitive ratio | `BKPOptimalAvailableAndThermalDualityCore` | `bkp_online_competitive_ratio_bound` | L2313 | `propext`, `Classical.choice`, `Quot.sound` |
| Newtonian cooling Duhamel thermal duality & Pareto energy vs. temperature separation (49/2 < 25, 343/16 > 21) | `BKPOptimalAvailableAndThermalDualityCore` | `energy_vs_temperature_pareto_separation` | L2724 | `propext`, `Classical.choice`, `Quot.sound` |
| BPS '10 / BCP '13 layer-cake potential 2-approx fractional & (3 + eps) integral HDF | `EnergyPlusFlowTimeAmortizedCore` | `bcp13_integral_hdf_three_plus_eps` | L1058 | `propext`, `Classical.choice`, `Quot.sound` |
| ALW '10 optimality-fairness-robustness trilemma & fixed-speed Omega(sqrt(w)) blowup (401/40) | `EnergyPlusFlowTimeAmortizedCore` | `alw10_optimality_fairness_trilemma` | L1437 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional SpeedScaling triad atlas | `DynamicSpeedScalingAndEnergyDelayAtlas` | `dynamic_speed_scaling_and_energy_delay_unconditional_atlas` | L433 | `propext`, `Classical.choice`, `Quot.sound` |

### §4.4 MaxWeightBackpressure

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Birkhoff-von Neumann capacity polytope & MMAW '99 100% MWM quadratic Lyapunov drift | `CrossbarMWMThroughputVsMaximalCore` | `mmaw99_mwm_quadratic_lyapunov_drift` | L302 | `propext`, `Classical.choice`, `Quot.sound` |
| KHM '87 HoL FIFO 3/4 throughput & explicit 3x3 subcritical (rho <= 4/5) maximal starvation | `CrossbarMWMThroughputVsMaximalCore` | `starve3x3_fluid_drift_two_fifteenths` | L560 | `propext`, `Classical.choice`, `Quot.sound` |
| Tassiulas-Ephremides '92 multicommodity Backpressure drift & 2-hop witness (-5 vs. +3) | `BackpressureMaxWeightLyapunovCore` | `tassiulas_ephremides_92_backpressure_quadratic_drift` | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| Exact discharge of FosterRecurrenceWanted (`foster_recurrent`) & quadratic Lyapunov bridge | `BackpressureMaxWeightLyapunovCore` | `foster_recurrent` | L1150 | `propext`, `Classical.choice`, `Quot.sound` |
| Dai '95 fluid stability -> multiplicative Foster drift & Lu-Kumar / Bramson subcritical explosions | `FluidStabilityAndReentrantInstabilityTheorem` | `bramson94_fifo_17step_explosion` | L557 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional MaxWeightBackpressure atlas | `MaxWeightBackpressureAndFluidStabilityAtlas` | `maxweight_backpressure_and_fluid_stability_unconditional_core` | L262 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.1 OnlineFL

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Meyerson '01 adversarial O(log n) & random-order 8-competitive online FL (< 5/4 vs. 51/2) | `MeyersonOnlineFacilityLocationCore` | `meyerson01_random_order_eight_competitive` | L1918 | `propext`, `Classical.choice`, `Quot.sound` |
| ABUVH '04 deterministic hierarchical-partition & Fotakis '07 non-uniform primal-dual (4 H_n + 2) | `FotakisOnlineFacilityPrimalDualCore` | `fotakis07_nonuniform_primal_dual_competitive` | L2345 | `propext`, `Classical.choice`, `Quot.sound` |
| Fotakis '08 T_{m,h} HST DP (= 27) & Omega(log n / log log n) Yao minimax lower bound | `OnlineFacilityHSTLowerBoundAndIncrementalTheorem` | `fotakis08_t32_exact_dp_27` | L1214 | `propext`, `Classical.choice`, `Quot.sound` |
| Fotakis '06 O(1)-competitive incremental facility merging (5*OPT / 6*OPT) | `OnlineFacilityHSTLowerBoundAndIncrementalTheorem` | `fotakis06_add_merge_five_competitive` | L1709 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional OnlineFL atlas | `OnlineFacilityLocationTightThresholdAtlas` | `online_facility_location_unconditional_atlas` | L304 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.2 MetricKMedian

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Kariv-Hakimi '79 exact tree DP vs. CFN '77 greedy unboundedness & CGTS '02 20/3 LP rounding | `JainVazirani01KMedianBiPointCore` | `kariv_hakimi_79_tree_dp_exact` | L1279 | `propext`, `Classical.choice`, `Quot.sound` |
| JV '01 / JMS '02 (1, alpha)-LMP bi-point 6/4-approx & {1,3} Set-Cover 1+2/e enclosure (1.735758882..1.735758883) | `JainVazirani01KMedianBiPointCore` | `jms02_set_cover_bipartite_kmedian_threshold` | L2985 | `propext`, `Classical.choice`, `Quot.sound` |
| Arya et al. '04 p-swap (3 + 2/p) bound, R^1 L_1 D=2 vs. D=3 (-2), & Floyd-Warshall bipartite 3x gap | `Arya04KMedianPSwapLocalityGapCore` | `arya04_pswap_three_plus_two_div_p` | L291 | `propext`, `Classical.choice`, `Quot.sound` |
| Charikar-Li '12 13/4, Li-Svensson '16 (1+sqrt(3)+eps), & BPRST '17 (2.675+eps) (oracle-parameterized) | `LiSvensson16PseudoApproxKMedianCore` | `liSvensson16_one_plus_sqrt3_plus_eps_theorem` | L695 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional MetricKMedian atlas (KFacilityLocationWanted explicitly NOT discharged) | `MetricKMedianBiPointAndSwapTheorem` | `metric_kmedian_bipoint_and_swap_unconditional_atlas` | L311 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.3 HierClustering

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Dasgupta '16 binary refinement monotonicity, (n^3 - n)/3 clique invariance, & NP-completeness discharge | `Dasgupta16HierCostAndNPHardnessCore` | `dasgupta16_3sat_np_complete_discharge` | L2496 | `propext`, `Classical.choice`, `Quot.sound` |
| Moseley-Wang '17/'23 random perm 1/3, average-linkage 1/3 (0.3419 tight), & bisecting 2-means collapse | `MoseleyWang17DualRevenueAvgLinkCore` | `mw17_average_linkage_one_third` | L1200 | `propext`, `Classical.choice`, `Quot.sound` |
| Chatziafratis-Charikar '17 (27/4)alpha lossless sparsest-cut reduction & conditional SSEH hardness | `CC17SparsestCutAndSSEHardnessCore` | `cc17_sparsest_cut_lossless_approx` | L554 | `propext`, `Classical.choice`, `Quot.sound` |
| CKMM '19 affine admissible objectives, 2/3 dissimilarity avg-link (0.6800 tight), & CCN '19 SDP > 1/3 | `CKMM19AdmissibleUltrametricDissimAtlas` | `ccn19_sdp_strictly_beats_one_third_sim` | L2243 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional HierClustering atlas | `CKMM19AdmissibleUltrametricDissimAtlas` | `hierarchical_clustering_objective_atlas` | L2529 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.4 UltrametricFit

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| FKW '95 subdominant ultrametric half-shift l_infty optimality & 4-pt l_1 vs. l_infty separation | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `fkw95_halfShift_optimal` | L316 | `propext`, `Classical.choice`, `Quot.sound` |
| KM '86 HierarchicalTreeClusteringWanted & WCT '99 MinimumUltrametricTreeWanted NP-completeness discharges | `FKW95KM86WCT99LInfVsL1UltrametricCore` | `reduce3SATToMUT_iff` | L3465 | `propext`, `Classical.choice`, `Quot.sound` |
| ABFPT '98 additive tree l_infty 3-approx clamp, non-metric counterexample, & 7/6 > 9/8 APX-hardness | `ABFPT98AdditiveTreeLInf3ApproxAPXCore` | `abfpt98Fit_three_approx` | L305 | `propext`, `Classical.choice`, `Quot.sound` |
| Ailon-Charikar '11 (M + 2)/(M + 3/2) HierPivot & O((log n log log n)^{1/p}) l_p fitting | `AilonCharikar11HierPivotLpUltrametricCore` | `ac11_lp_ultrametric_approx` | L3332 | `propext`, `Classical.choice`, `Quot.sound` |
| CDKPT '24 deterministic average-pivot & 2x laminar l_1 reduction beating AC '11 asymptotically | `CDKPT24ConstantFactorL1TreeFitAtlas` | `cdkpt24_l1_tree_to_ultrametric_reduction` | L242 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional UltrametricFit atlas (replaces excluded capstone) | `CDKPT24ConstantFactorL1TreeFitAtlas` | `ultrametric_and_tree_metric_fitting_atlas` | L1044 | `propext`, `Classical.choice`, `Quot.sound` |

### §5.5 CorrClust

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| BBC '04 conservation law, 21-vtx pinwheel 3-SAT reduction (CorrelationClusteringWanted), & Max-Agree PTAS | `BBC04CorrelationClustNPAndPTASCore` | `satDec_polyManyOneRed_correlationClustering` | L2392 | `propext`, `Classical.choice`, `Quot.sound` |
| ACN '08 KwikCluster 3-approx (3 - 6/n tight), LP-pivot 2.5, & K_{1,n-1} 2 - 2/(n-1) vs. Cluster-LP exactness | `ACN08KwikClusterAndTriangleLPGapCore` | `acn08_lp_pivot_five_halves_approx` | L2120 | `propext`, `Classical.choice`, `Quot.sound` |
| CMSY '15 pure-integer IPoly4 margin engine, < 2.06 complete, & 3-approx complete k-partite rounding | `CMSY15PiecewiseLPRounding206Core` | `cmsy15_lp_pivot_206_approx` | L2234 | `propext`, `Classical.choice`, `Quot.sound` |
| CGW '05 deterministic 4-approx ball-growing, APX-hardness, & DEFI '06 CorrClust <-> Multicut equivalence | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `defi06_bidirectional_corrClust_multicut_equivalence` | L2012 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional CorrClust atlas (replaces excluded capstone) | `CGW05DEFI06GeneralCorrClustMulticutAtlas` | `corr_clust_multicut_atlas` | L2054 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.1 ConstrainedMNL

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Sumida et al. '21 Charnes-Cooper TU-LP 0-gap integrality | `MNLTotallyUnimodularLPAndKnapsackHardnessCore` | `sumida21_cc_basic_solution_is_binary` | L320 | `propext`, `Classical.choice`, `Quot.sound` |
| DGZ '22 single-knapsack 2-Partition NP-hardness, 5/6 LP gap, & computable FPTAS | `MNLTotallyUnimodularLPAndKnapsackHardnessCore` | `dgz22_knapsack_mnl_fptas` | L1241 | `propext`, `Classical.choice`, `Quot.sound` |
| RSS '10 revenue-ordered failure (40/7 > 58/11), O(N^2) swap trajectory, & Saure-Zeevi '13 dominance | `MNLHyperplaneSwapAndCardFailureCore` | `rss10_static_card_mnl_exact_trajectory` | L871 | `propext`, `Classical.choice`, `Quot.sound` |
| AAGZ '19 MNL-Bandit Otilde(sqrt(NT)) upper bound vs. Chen-Wang '18 Omega(sqrt(NT)) tight lower bound | `MNLBanditEpochUCBAndMinimaxLowerCore` | `chen_wang18_mnl_bandit_k_independent_lb` | L1028 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional ConstrainedMNL atlas | `ConstrainedMNLChoiceAndBanditSynthesisAtlas` | `constrained_mnl_choice_and_bandit_atlas` | L312 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.2 SublinearGraph

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| Feige '06 degree-only (2 + eps) & sharp 2 - o(1) LB vs. Goldreich-Ron '08 (1 + eps) & Omega(sqrt(n/d)) LB | `Feige06GR08SublinearDegreeChasmCore` | `feige06_two_minus_o1_degree_only_lower_bound` | L1216 | `propext`, `Classical.choice`, `Quot.sound` |
| GRS '11 degree-only star LB vs. ABGPRY '18 exact s-star moment-variance inequality & edge-query LB | `GRS11SublinearStarMomentBoundsCore` | `abgpry18_exact_moment_variance_inequality` | L737 | `propext`, `Classical.choice`, `Quot.sound` |
| ELRS '17 / ERS '20 oriented k-clique second-moment bound & 3-regular Omega(m) / pair-query separation | `ELRS17ERS20SublinearCliqueCountCore` | `ers20_oriented_estimator_second_moment_bound` | L719 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional SublinearGraph atlas | `SublinearGraphMomentAndCliqueTheorem` | `sublinear_graph_moment_and_clique_theorem` | L355 | `propext`, `Classical.choice`, `Quot.sound` |

### §6.3 CompressedIndexing

| Technical Claim / Result | Module (`PNP/`) | Declaration | Line (`sL`) | Native `Lean.collectAxioms` |
|---|---|---|---|---|
| BLRSSW '15 heavy-path O(log N) access & GJL '21 telescoping switch-budget SLP theorem (under partition/switch hypotheses) | `GJL21BalancedSLPAndBLRSSW15HeavyPathCore` | `gjl21_telescoping_dag_balance_theorem` | L2114 | `propext`, `Classical.choice`, `Quot.sound` |
| HLR '16 / BHHILR '21 LZ78 Theta((n/log n)^{2/3}) (+ unary guard), BISECTION sqrt, & RePair log/loglog LB | `BHHILR21GrammarApproxLowerBoundCore` | `hlr16_lz78_two_thirds_lower_bound` | L1064 | `propext`, `Classical.choice`, `Quot.sound` |
| Verbin-Yu '13 LSD Omega((log N)/(log log N)) word-RAM bound & unconditional SLP lower bound + n <= w escape | `VY13CompressedRandomAccessCellProbeTheorem` | `vy13_word_size_guard_dichotomy` | L2591 | `propext`, `Classical.choice`, `Quot.sound` |
| Patrascu-Viola '10 non-systematic rank LB (t=1 r=Omega(n/w), multi-probe) vs. Patrascu '08 UB & Golynski '07 | `CompressedIndexingAndSuccinctRankLBAtlas` | `golynski07_word_packed_systematic_rank_lb` | L1883 | `propext`, `Classical.choice`, `Quot.sound` |
| Unconditional CompressedIndexing atlas | `CompressedIndexingAndSuccinctRankLBAtlas` | `compressed_indexing_and_succinct_rank_unconditional_atlas` | L2492 | `propext`, `Classical.choice`, `Quot.sound` |
