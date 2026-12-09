# Artifact Map for `proof-algebraic-quantum-and-meta-complexity-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

- **Public Repository & Pinned Commit:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) at commit `63413f864f0e13c82eec33e65daa6f9498c6df86` (`0/70` source drift vs. the working source tree; `70/70` Lake `.trace` `.olean` binary-hash matches via `Lake.computeBinFileHash`: `69/70` non-synthetic build traces matching both `Lake.computeTextFileHash` and `Lake.computeBinFileHash`, plus `1/70` cache-replay synthetic trace on `RegularResNonClosureAndAutomHardnessTheorem` matching binary hash `83165a9af1f1a70a`).
- **Scope:** `16` clusters (`70` compiled Lean 4.34.0 modules across `4` tracks): `143,612` POSIX `wc -l` lines (`143,612` physical lines; all `70` files end with a trailing newline), `125,694` logical lines outside comments (`LLoC`), `22,880` raw `moduleData.constNames` (`22,869` cluster-owned declarations under per-module standalone `env.getModuleIdxFor?`, deducting `11` cross-module compiler-generated equational lemmas; `22,866` under simultaneous 70-module merged-environment loading, where `3` additional realized Mathlib equational lemmas are attributed to out-of-scope sibling dependencies), `8,505` user-written declarations, `14,508` exported owned declarations, `5,068` zero-axiom `#[]` (`22.16%`), `14,193` choice-free (`62.06%`), `8,676` uses-choice (`37.94%`), `22,542` computable (`98.57%`; `28/70` modules `100%` computable), `327` `noncomputable` (`267` exported + `60` private across `42/70` modules), `34/70` (`48.57%`) zero direct `import Mathlib.*` modules, `0` `sorry`s, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, and `452,815,280` bytes (`431.84` MiB) precompiled `.olean` artifacts.
- **Audit Convention:** All counts, line anchors (`L<n>`), kinds, and axiom sets in §§1--5 and §8 were computed natively inside Lean 4.34.0 `CoreM` (`Lean.collectAxioms`, `!Lean.isNoncomputable`, `env.getModuleIdxFor?`, and `findDeclarationRanges?`, using `selectionRange.pos.line`, the exact 1-based line of each declaration's name in the pinned source file). Every cited claim in `main.tex` and §8 (`379` audited declarations) is owned, exported, free of all §4 flagged constants in its full transitive dependency closure, and not a `type_of%` wrapper.

---

## 1. Cluster and Track Native Lean `CoreM` Summary

| Track / Cluster | Files | `wc -l` | `LLoC` | `Owned` | `Raw` | `Usr` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `thm` | `def` | `ZM` | `.olean` (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `BussYolcuRes` | 4 | 9,526 | 8,451 | 1,946 | 1,946 | 640 | 1,099 | 575 | 1,636 | 310 | 1,944 | 2 (2/0) | 1,229 | 658 | 4/4 | 40.47 |
| `BN16Supcrit` | 4 | 5,031 | 4,439 | 750 | 750 | 209 | 367 | 145 | 360 | 390 | 746 | 4 (1/3) | 567 | 166 | 1/4 | 12.80 |
| `FourierSoSPCR` | 5 | 13,196 | 11,826 | 1,615 | 1,615 | 445 | 808 | 164 | 467 | 1,148 | 1,563 | 52 (33/19) | 1,253 | 339 | 5/5 | 37.90 |
| `FMSV20MaxRes` | 4 | 12,572 | 11,004 | 2,782 | 2,791 | 861 | 1,522 | 612 | 2,526 | 256 | 2,781 | 1 (1/0) | 1,995 | 702 | 4/4 | 37.78 |
| **Track 1 --- Proof Complexity: Effective Regular Resolution, Supercritical Space, Fourier SoS/PCR, and MaxRes/SubCubeSums** | **17** | **40,325** | **35,720** | **7,093** | **7,102** | **2,155** | **3,796** | **1,496** | **4,989** | **2,104** | **7,034** | **59 (37/22)** | **5,044** | **1,865** | **14/17** | **128.96** |
| `Raz10Redirect` | 6 | 15,611 | 14,096 | 2,624 | 2,624 | 437 | 811 | 590 | 1,781 | 843 | 2,581 | 43 (25/18) | 1,934 | 654 | 3/6 | 57.60 |
| `Depth3Recon` | 4 | 8,853 | 7,551 | 567 | 567 | 287 | 473 | 15 | 180 | 387 | 547 | 20 (20/0) | 414 | 143 | 1/4 | 21.16 |
| `GCTBIP19` | 5 | 5,751 | 4,870 | 1,130 | 1,131 | 473 | 774 | 168 | 672 | 458 | 1,112 | 18 (14/4) | 870 | 251 | 4/5 | 19.44 |
| `CKRST20AlgNat` | 4 | 5,405 | 4,566 | 486 | 487 | 237 | 426 | 81 | 152 | 334 | 458 | 28 (28/0) | 350 | 133 | 1/4 | 10.58 |
| **Track 2 --- Algebraic Complexity: Elusive Mappings, Depth-3 Reconstruction, GCT Barriers, and Algebraic Natural Proofs** | **19** | **35,620** | **31,083** | **4,807** | **4,809** | **1,434** | **2,484** | **854** | **2,785** | **2,022** | **4,698** | **109 (87/22)** | **3,568** | **1,181** | **9/19** | **108.78** |
| `QAC0Ancilla` | 4 | 10,523 | 9,299 | 1,167 | 1,167 | 594 | 950 | 127 | 340 | 827 | 1,150 | 17 (15/2) | 804 | 328 | 1/4 | 23.58 |
| `Sherstov13Robust` | 4 | 5,330 | 4,690 | 525 | 525 | 197 | 469 | 4 | 170 | 355 | 499 | 26 (25/1) | 481 | 41 | 1/4 | 11.03 |
| `ABKRT21ApproxDeg` | 4 | 7,157 | 6,150 | 605 | 605 | 378 | 524 | 107 | 216 | 389 | 585 | 20 (20/0) | 456 | 140 | 1/4 | 13.75 |
| `OneWayQFA` | 5 | 11,349 | 10,256 | 1,363 | 1,363 | 612 | 987 | 192 | 458 | 905 | 1,330 | 33 (25/8) | 931 | 385 | 1/5 | 38.98 |
| **Track 3 --- Quantum Constant-Depth Circuits, Noise-Robust Approximate Degree, Spectral Sensitivity, and 1QFA** | **17** | **34,359** | **30,395** | **3,660** | **3,660** | **1,781** | **2,930** | **430** | **1,184** | **2,476** | **3,564** | **96 (85/11)** | **2,672** | **894** | **4/17** | **87.33** |
| `CJSW24Refuters` | 4 | 10,727 | 9,336 | 2,366 | 2,366 | 1,013 | 1,852 | 719 | 1,712 | 654 | 2,359 | 7 (5/2) | 1,784 | 545 | 1/4 | 30.58 |
| `RS21KTMeta` | 4 | 5,576 | 4,432 | 774 | 774 | 501 | 755 | 267 | 510 | 264 | 766 | 8 (8/0) | 507 | 231 | 1/4 | 9.53 |
| `HZ18RLHSG` | 4 | 4,561 | 3,674 | 693 | 693 | 210 | 667 | 52 | 469 | 224 | 693 | 0 (0/0) | 587 | 97 | 1/4 | 13.59 |
| `CLSPPADPLS` | 5 | 12,444 | 11,054 | 3,476 | 3,476 | 1,411 | 2,024 | 1,250 | 2,544 | 932 | 3,428 | 48 (45/3) | 2,285 | 1,011 | 4/5 | 53.06 |
| **Track 4 --- Constructive Separations, KT Meta-Complexity, Small-Success RL Hitting Sets, and CLS = PPAD ∩ PLS** | **17** | **33,308** | **28,496** | **7,309** | **7,309** | **3,135** | **5,298** | **2,288** | **5,235** | **2,074** | **7,246** | **63 (58/5)** | **5,163** | **1,884** | **7/17** | **106.77** |
| **Total (16 clusters / 70 modules)** | **70** | **143,612** | **125,694** | **22,869** | **22,880** | **8,505** | **14,508** | **5,068** | **14,193** | **8,676** | **22,542** | **327 (267/60)** | **16,447** | **5,824** | **34/70** | **431.84** |

Raw counts exceed per-module owned counts by `11`: `MaxSATResolutionCore` re-exports nine `DAGResolutionWidthSize` compiler-generated equational lemmas (`countEq.eq_1`, `countEq.eq_2`, `countEq.congr_simp`, `countEq.eq_def`, `dedupLits.eq_1`, `dedupLits.eq_2`, `dedupLits.eq_def`, `memBool.eq_1`, `negLit.eq_1`); `BurgisserIkenmeyerFundInvCore` re-exports `finProdFinEquiv.eq_1`; and `KRST22RSDesignVNPSuccinctKIGenerator` re-exports `IdealProofSystem.AlgCircuit.size.eq_1`. (Loading all `70` modules simultaneously into one merged Lean `Environment` attributes three further realized Mathlib equational lemmas---`Matrix.toBlocks₁₁.eq_1` and `Matrix.toBlocks₂₂.eq_1` in `OneWayQuantumAutomataCore` and `finCongr.eq_1` in `CountingAndParityConstructiveSepTheorem`---to out-of-scope dependencies of sibling modules, yielding `22,866` merged-environment owned declarations.) Every file ends with a trailing newline (`143,612` POSIX `wc -l` lines = `143,612` physical lines).

## 2. Complete 70-Module Native Lean `CoreM` Audit Table

| No. | Cluster | Module (`PNP/`) | `wc -l` | `LLoC` | `Owned` | `Raw` | `Usr` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `thm` | `def` | Mathlib imports | `.olean` bytes | Excl. |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| 1 | `BussYolcuRes` | `BHJ08SeriesParallelRegWRTIVariableExtCore` | 3,493 | 3,107 | 1,077 | 1,077 | 453 | 758 | 478 | 1,005 | 72 | 1,077 | 0 (0/0) | 581 | 449 | 0 | 13,118,800 | 0 |
| 2 | `BussYolcuRes` | `BussYolcuRegularResEffSimCore` | 2,224 | 1,982 | 410 | 410 | 100 | 149 | 45 | 358 | 52 | 410 | 0 (0/0) | 262 | 136 | 0 | 5,624,224 | 0 |
| 3 | `BussYolcuRes` | `RegularResNonClosureAndAutomHardnessTheorem` | 3,429 | 3,120 | 451 | 451 | 79 | 184 | 52 | 273 | 178 | 449 | 2 (2/0) | 378 | 73 | 0 | 23,305,880 | 0 |
| 4 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | 380 | 242 | 8 | 8 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | 8 | 0 | 0 | 388,280 | 8 |
| 5 | `BN16Supcrit` | `BoundaryExpanderPeelingAndClosureCore` | 1,012 | 886 | 94 | 94 | 28 | 68 | 1 | 24 | 70 | 94 | 0 (0/0) | 85 | 9 | 2 | 2,524,968 | 0 |
| 6 | `BN16Supcrit` | `RecycledXORCondensationCore` | 3,497 | 3,208 | 613 | 613 | 161 | 269 | 142 | 320 | 293 | 610 | 3 (0/3) | 442 | 154 | 1 | 9,546,808 | 0 |
| 7 | `BN16Supcrit` | `SupercriticalResSpaceWidthCore` | 365 | 275 | 33 | 33 | 10 | 20 | 2 | 16 | 17 | 32 | 1 (1/0) | 30 | 3 | 1 | 1,165,224 | 0 |
| 8 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | 157 | 70 | 10 | 10 | 10 | 10 | 0 | 0 | 10 | 10 | 0 (0/0) | 10 | 0 | 0 | 189,920 | 10 |
| 9 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | 3,492 | 3,020 | 515 | 515 | 274 | 387 | 59 | 152 | 363 | 492 | 23 (21/2) | 362 | 136 | 0 | 8,818,448 | 0 |
| 10 | `FourierSoSPCR` | `FourierBasisReverseSwitchCore` | 2,481 | 2,334 | 233 | 233 | 12 | 89 | 18 | 29 | 204 | 231 | 2 (0/2) | 205 | 28 | 0 | 9,417,296 | 0 |
| 11 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | 3,499 | 3,222 | 361 | 361 | 71 | 165 | 25 | 115 | 246 | 349 | 12 (7/5) | 297 | 61 | 0 | 11,299,656 | 0 |
| 12 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | 3,316 | 2,982 | 499 | 499 | 83 | 160 | 62 | 169 | 330 | 484 | 15 (5/10) | 382 | 114 | 0 | 9,860,688 | 0 |
| 13 | `FourierSoSPCR` | `FourierSoSPCRSeparationAtlas` | 408 | 268 | 7 | 7 | 5 | 7 | 0 | 2 | 5 | 7 | 0 (0/0) | 7 | 0 | 0 | 340,144 | 2 |
| 14 | `FMSV20MaxRes` | `MaxSATResolutionCore` | 3,243 | 2,805 | 904 | 913 | 249 | 434 | 157 | 862 | 42 | 904 | 0 (0/0) | 674 | 209 | 0 | 12,382,664 | 0 |
| 15 | `FMSV20MaxRes` | `MaxResWeakeningAndCompleteness` | 2,393 | 2,076 | 640 | 640 | 234 | 339 | 159 | 582 | 58 | 639 | 1 (1/0) | 399 | 197 | 0 | 6,960,864 | 0 |
| 16 | `FMSV20MaxRes` | `SubCubeSumsProofSystem` | 3,486 | 3,052 | 771 | 771 | 226 | 423 | 143 | 672 | 99 | 771 | 0 (0/0) | 592 | 167 | 0 | 10,986,144 | 0 |
| 17 | `FMSV20MaxRes` | `TseitinSubCubeSumsLowerBound` | 3,450 | 3,071 | 467 | 467 | 152 | 326 | 153 | 410 | 57 | 467 | 0 (0/0) | 330 | 129 | 0 | 9,289,808 | 2 |
| 18 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | 3,500 | 3,064 | 894 | 894 | 222 | 334 | 282 | 621 | 273 | 878 | 16 (4/12) | 601 | 269 | 4 | 14,800,288 | 0 |
| 19 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | 3,477 | 3,201 | 653 | 653 | 95 | 194 | 120 | 438 | 215 | 641 | 12 (9/3) | 497 | 150 | 1 | 15,428,624 | 0 |
| 20 | `Raz10Redirect` | `Raz10UniversalDepth4Parametrization` | 2,351 | 2,196 | 386 | 386 | 22 | 80 | 54 | 280 | 106 | 384 | 2 (1/1) | 311 | 75 | 0 | 11,711,760 | 0 |
| 21 | `Raz10Redirect` | `Raz10BaurStrassenUArith` | 2,693 | 2,519 | 376 | 376 | 24 | 61 | 85 | 290 | 86 | 374 | 2 (1/1) | 273 | 97 | 0 | 9,240,944 | 0 |
| 22 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | 3,241 | 2,945 | 309 | 309 | 68 | 136 | 49 | 152 | 157 | 298 | 11 (10/1) | 246 | 63 | 1 | 8,696,680 | 0 |
| 23 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | 349 | 171 | 6 | 6 | 6 | 6 | 0 | 0 | 6 | 6 | 0 (0/0) | 6 | 0 | 0 | 520,264 | 6 |
| 24 | `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | 3,417 | 3,022 | 206 | 206 | 110 | 182 | 3 | 93 | 113 | 202 | 4 (4/0) | 155 | 48 | 21 | 8,218,696 | 0 |
| 25 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | 2,409 | 2,085 | 196 | 196 | 97 | 167 | 2 | 20 | 176 | 190 | 6 (6/0) | 130 | 59 | 20 | 6,726,320 | 0 |
| 26 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | 2,516 | 2,111 | 152 | 152 | 69 | 111 | 10 | 62 | 90 | 142 | 10 (10/0) | 119 | 33 | 22 | 6,703,600 | 0 |
| 27 | `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | 511 | 333 | 13 | 13 | 11 | 13 | 0 | 5 | 8 | 13 | 0 (0/0) | 10 | 3 | 0 | 543,640 | 3 |
| 28 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | 2,850 | 2,632 | 489 | 490 | 217 | 350 | 32 | 134 | 355 | 471 | 18 (14/4) | 393 | 93 | 16 | 11,812,168 | 0 |
| 29 | `GCTBIP19` | `BurgisserIkenmeyerHookWitnesses` | 794 | 747 | 208 | 208 | 36 | 58 | 42 | 155 | 53 | 208 | 0 (0/0) | 165 | 43 | 0 | 4,142,976 | 0 |
| 30 | `GCTBIP19` | `IkenmeyerPanovaRectKroneckerCore` | 1,453 | 1,109 | 334 | 334 | 150 | 267 | 76 | 305 | 29 | 334 | 0 (0/0) | 249 | 82 | 0 | 3,514,976 | 0 |
| 31 | `GCTBIP19` | `BIP19NoOccurrenceObstructionsTheorem` | 429 | 255 | 95 | 95 | 66 | 95 | 18 | 78 | 17 | 95 | 0 (0/0) | 59 | 33 | 0 | 774,952 | 0 |
| 32 | `GCTBIP19` | `GCTOccurrenceBarrierAndVPVNPAtlas` | 225 | 127 | 4 | 4 | 4 | 4 | 0 | 0 | 4 | 4 | 0 (0/0) | 4 | 0 | 0 | 140,616 | 2 |
| 33 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | 1,405 | 1,171 | 150 | 150 | 75 | 125 | 44 | 65 | 85 | 141 | 9 (9/0) | 101 | 49 | 6 | 3,208,800 | 0 |
| 34 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | 1,436 | 1,243 | 105 | 105 | 54 | 103 | 0 | 12 | 93 | 99 | 6 (6/0) | 81 | 21 | 6 | 2,788,632 | 0 |
| 35 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | 2,024 | 1,777 | 210 | 211 | 95 | 177 | 37 | 69 | 141 | 198 | 12 (12/0) | 149 | 61 | 6 | 4,454,472 | 0 |
| 36 | `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | 540 | 375 | 21 | 21 | 13 | 21 | 0 | 6 | 15 | 20 | 1 (1/0) | 19 | 2 | 0 | 638,392 | 2 |
| 37 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | 3,243 | 2,898 | 413 | 413 | 238 | 313 | 7 | 63 | 350 | 406 | 7 (7/0) | 259 | 142 | 10 | 6,257,304 | 0 |
| 38 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | 3,397 | 3,113 | 303 | 303 | 103 | 224 | 7 | 97 | 206 | 298 | 5 (3/2) | 241 | 58 | 11 | 8,877,272 | 0 |
| 39 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | 3,420 | 3,028 | 444 | 444 | 247 | 406 | 113 | 179 | 265 | 439 | 5 (5/0) | 297 | 128 | 10 | 9,321,440 | 0 |
| 40 | `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | 463 | 260 | 7 | 7 | 6 | 7 | 0 | 1 | 6 | 7 | 0 (0/0) | 7 | 0 | 0 | 265,816 | 2 |
| 41 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | 1,108 | 973 | 140 | 140 | 38 | 124 | 2 | 60 | 80 | 135 | 5 (5/0) | 130 | 10 | 11 | 2,911,568 | 0 |
| 42 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | 1,146 | 1,001 | 129 | 129 | 49 | 120 | 1 | 38 | 91 | 123 | 6 (6/0) | 120 | 9 | 16 | 2,326,760 | 0 |
| 43 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | 2,816 | 2,581 | 213 | 213 | 68 | 182 | 1 | 72 | 141 | 198 | 15 (14/1) | 194 | 19 | 22 | 6,022,592 | 0 |
| 44 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | 260 | 135 | 43 | 43 | 42 | 43 | 0 | 0 | 43 | 43 | 0 (0/0) | 37 | 3 | 0 | 305,008 | 4 |
| 45 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | 2,922 | 2,586 | 188 | 188 | 148 | 184 | 3 | 34 | 154 | 174 | 14 (14/0) | 137 | 51 | 9 | 4,803,104 | 0 |
| 46 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | 1,434 | 1,198 | 129 | 129 | 73 | 115 | 1 | 39 | 90 | 123 | 6 (6/0) | 108 | 21 | 7 | 3,204,880 | 0 |
| 47 | `ABKRT21ApproxDeg` | `ABKRT21ApproxDegQuarticAndReadOnceCore` | 2,384 | 2,115 | 222 | 222 | 102 | 166 | 84 | 122 | 100 | 222 | 0 (0/0) | 157 | 59 | 7 | 5,752,464 | 0 |
| 48 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | 417 | 251 | 66 | 66 | 55 | 59 | 19 | 21 | 45 | 66 | 0 (0/0) | 54 | 9 | 0 | 654,344 | 4 |
| 49 | `OneWayQFA` | `OneWayQuantumAutomataCore` | 3,500 | 3,126 | 488 | 488 | 324 | 455 | 23 | 70 | 418 | 476 | 12 (12/0) | 281 | 187 | 30 | 12,706,680 | 0 |
| 50 | `OneWayQFA` | `MO1QFAGroupAndSuccinctnessCore` | 2,433 | 2,234 | 175 | 175 | 78 | 167 | 14 | 54 | 121 | 172 | 3 (3/0) | 155 | 20 | 4 | 6,630,632 | 0 |
| 51 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | 2,881 | 2,663 | 310 | 310 | 96 | 207 | 70 | 150 | 160 | 301 | 9 (7/2) | 231 | 79 | 19 | 13,131,016 | 0 |
| 52 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | 2,118 | 1,956 | 378 | 378 | 102 | 146 | 85 | 184 | 194 | 369 | 9 (3/6) | 255 | 96 | 13 | 8,175,504 | 0 |
| 53 | `OneWayQFA` | `OneWayQuantumFiniteAutomataAtlas` | 417 | 277 | 12 | 12 | 12 | 12 | 0 | 0 | 12 | 12 | 0 (0/0) | 9 | 3 | 0 | 230,728 | 2 |
| 54 | `CJSW24Refuters` | `ConstantSizeListRefuterCore` | 3,499 | 2,955 | 1,129 | 1,129 | 601 | 934 | 487 | 935 | 194 | 1,129 | 0 (0/0) | 795 | 300 | 11 | 11,037,928 | 0 |
| 55 | `CJSW24Refuters` | `QuantifierClosedAndPHConstructiveSepCore` | 3,464 | 3,081 | 535 | 535 | 227 | 474 | 124 | 425 | 110 | 535 | 0 (0/0) | 402 | 130 | 7 | 7,044,544 | 0 |
| 56 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | 3,498 | 3,150 | 695 | 695 | 178 | 437 | 108 | 352 | 343 | 688 | 7 (5/2) | 580 | 115 | 7 | 13,687,264 | 1 |
| 57 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | 266 | 150 | 7 | 7 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 296,432 | 7 |
| 58 | `RS21KTMeta` | `ParallelCryptoAndKTComplexityCore` | 1,762 | 1,404 | 333 | 333 | 199 | 327 | 131 | 254 | 79 | 332 | 1 (1/0) | 220 | 98 | 12 | 3,702,448 | 0 |
| 59 | `RS21KTMeta` | `KTParallelOneWayFunctionTheorem` | 1,755 | 1,446 | 140 | 140 | 104 | 140 | 67 | 88 | 52 | 137 | 3 (3/0) | 85 | 49 | 5 | 2,806,136 | 0 |
| 60 | `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | 1,755 | 1,403 | 237 | 237 | 135 | 224 | 69 | 168 | 69 | 233 | 4 (4/0) | 144 | 81 | 7 | 3,016,168 | 0 |
| 61 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | 304 | 179 | 64 | 64 | 63 | 64 | 0 | 0 | 64 | 64 | 0 (0/0) | 58 | 3 | 0 | 470,368 | 4 |
| 62 | `HZ18RLHSG` | `HZ18ROBPProgressSetCore` | 1,108 | 893 | 180 | 180 | 63 | 180 | 9 | 127 | 53 | 180 | 0 (0/0) | 167 | 13 | 16 | 2,712,520 | 0 |
| 63 | `HZ18RLHSG` | `HZ18HitterComposedHSGTheorem` | 1,599 | 1,341 | 260 | 260 | 70 | 234 | 36 | 173 | 87 | 260 | 0 (0/0) | 202 | 52 | 17 | 7,353,824 | 0 |
| 64 | `HZ18RLHSG` | `HZ18SmallSuccessRLSpaceCore` | 1,506 | 1,229 | 239 | 239 | 72 | 239 | 7 | 160 | 79 | 239 | 0 (0/0) | 205 | 31 | 20 | 3,823,648 | 0 |
| 65 | `HZ18RLHSG` | `SmallSuccessRLHittingSetAtlas` | 348 | 211 | 14 | 14 | 5 | 14 | 0 | 9 | 5 | 14 | 0 (0/0) | 13 | 1 | 0 | 357,840 | 2 |
| 66 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | 3,465 | 3,142 | 2,075 | 2,075 | 876 | 1,036 | 889 | 1,638 | 437 | 2,059 | 16 (15/1) | 1,298 | 629 | 18 | 33,424,336 | 0 |
| 67 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | 3,453 | 3,061 | 707 | 707 | 244 | 496 | 59 | 316 | 391 | 676 | 31 (30/1) | 517 | 175 | 0 | 11,435,432 | 0 |
| 68 | `CLSPPADPLS` | `RevResAndEOPLDualityCore` | 2,612 | 2,331 | 477 | 477 | 206 | 332 | 239 | 430 | 47 | 477 | 0 (0/0) | 319 | 144 | 0 | 5,873,872 | 0 |
| 69 | `CLSPPADPLS` | `CLSEqualsPPADInterPLSTheorem` | 2,517 | 2,250 | 212 | 212 | 80 | 155 | 63 | 160 | 52 | 211 | 1 (0/1) | 146 | 63 | 0 | 4,747,880 | 0 |
| 70 | `CLSPPADPLS` | `TFNPIntersectionsRevResAndCLSAtlas` | 397 | 270 | 5 | 5 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 160,912 | 2 |
|  | **Total** | **70 modules** | **143,612** | **125,694** | **22,869** | **22,880** | **8,505** | **14,508** | **5,068** | **14,193** | **8,676** | **22,542** | **327 (267/60)** | **16,447** | **5,824** | **34/70 zero (396)** | **452,815,280** | **63** |

Source-level scans over the comment-stripped text of all 70 files find `0` occurrences of `sorry`, `admit`, `native_decide`, `maxHeartbeats`, `maxRecDepth`, `axiom`, `unsafe`, `opaque`, `implemented_by`, or `extern`.

### 2.1 Direct `PNP` Imports Outside the 70 Modules

The 70 modules directly import `90` other modules of the same repository (documented in earlier companion papers or elsewhere in the repository). Theorems below that depend on them inherit their definitions and results.

| Cluster | Module (`PNP/`) | Direct `PNP` imports outside the 70 modules |
|---|---|---|
| `BussYolcuRes` | `BHJ08SeriesParallelRegWRTIVariableExtCore` | `RegularVsDAGResolution`, `OntoAndBijectivePHPCore` |
| `BussYolcuRes` | `BussYolcuRegularResEffSimCore` | `RegularResAndROBP` |
| `BussYolcuRes` | `RegularResNonClosureAndAutomHardnessTheorem` | `RegularResAndROBP`, `RegularVsDAGResolution`, `DAGResolutionWordCore`, `DAGResolutionVerifier`, `EffectivePSimulationCore`, `ResolutionAutomatabilityHardness` |
| `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `EffectivePSimulationCore`, `ResolutionAutomatabilityHardness`, `OrderingPrincipleSeparation`, `OntoAndBijectivePHPCore`, `UniformRefutersUnconditionalIS12Atlas`, `GrandBarrierSynthesis` |
| `BN16Supcrit` | `BoundaryExpanderPeelingAndClosureCore` | `SparseExpanderClosureAndFilterCore` |
| `BN16Supcrit` | `RecycledXORCondensationCore` | `ResolutionBlackboardSpaceCore` |
| `BN16Supcrit` | `SupercriticalResSpaceWidthCore` | `BSNOptimalNOverLogNSeparation` |
| `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `SupercriticalTradeoffsAtlas`, `NarrowVsSpaciousResolutionAtlas`, `ResolutionTimeSpaceTradeoffAtlas`, `UniformRefutersUnconditionalIS12Atlas`, `GrandBarrierSynthesis` |
| `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `GrigorievPositivstellensatzAndCharSep`, `BerkholzPCSoSSASeparationCore`, `PCXORSubstitutionCore` |
| `FourierSoSPCR` | `FourierBasisReverseSwitchCore` | `AlgebraicProofSimulations`, `PCRMultilinearizationCore` |
| `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `GrigorievPositivstellensatzAndCharSep` |
| `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `SparseExpanderClosureAndFilterCore`, `OntoAndBijectivePHPCore`, `ABSRWBoundaryExpansion`, `PCRSizeDegreeTradeoff`, `FLMNVPCRVsPCSeparation` |
| `FourierSoSPCR` | `FourierSoSPCRSeparationAtlas` | `GrigorievTseitinFourierCosetCore`, `GrigorievPositivstellensatzAndCharSep`, `SumOfSquaresCoreAndDuality`, `BerkholzPCSoSSASeparationCore`, `FLMNVPCRVsPCSeparation`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `FMSV20MaxRes` | `MaxSATResolutionCore` | `DAGResolutionWidthSize` |
| `FMSV20MaxRes` | `MaxResWeakeningAndCompleteness` | *(none --- zero out-of-scope `PNP` imports)* |
| `FMSV20MaxRes` | `SubCubeSumsProofSystem` | `SheraliAdamsCore`, `TreeCPCommunicationCore` |
| `FMSV20MaxRes` | `TseitinSubCubeSumsLowerBound` | `BSWWidthSizeAndExpanderRes`, `UniformRefutersUnconditionalIS12Atlas`, `GrandBarrierSynthesis` |
| `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `RazElusiveToCircuitLowerBounds` |
| `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | *(none --- zero out-of-scope `PNP` imports)* |
| `Raz10Redirect` | `Raz10UniversalDepth4Parametrization` | `Valiant76UniversalCircuitTheorem` |
| `Raz10Redirect` | `Raz10BaurStrassenUArith` | `VSBRDepthReductionCore`, `IdealProofSystemAndValiant` |
| `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `IdealProofSystemAndValiant` |
| `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `AlgebraicChasmAndVPBarrierAtlas`, `AlgebrizationBarrier`, `ElusiveFunctionsArithmeticAtlas`, `GrandBarrierSynthesis`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `RazElusiveToCircuitLowerBounds` |
| `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | `DS07LinearTwoQueryLDCCore`, `SS11PolynomialTimePITAndSharpnessTheorem` |
| `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `SS11PolynomialTimePITAndSharpnessTheorem` |
| `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `SS11PolynomialTimePITAndSharpnessTheorem` |
| `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | `BlackboxDepth3PITSS12Atlas`, `AlgebraicChasmAndVPBarrierAtlas`, `RazborovUnprovabilityBarrier` |
| `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `HK71BilinearTensorRankCore`, `KoszulFlatteningTensorCore`, `LandsbergOttavianiMatMulBorderLB` |
| `GCTBIP19` | `BurgisserIkenmeyerHookWitnesses` | *(none --- zero out-of-scope `PNP` imports)* |
| `GCTBIP19` | `IkenmeyerPanovaRectKroneckerCore` | `SpechtSymmetryAdaptedSoSCore` |
| `GCTBIP19` | `BIP19NoOccurrenceObstructionsTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `GCTBIP19` | `GCTOccurrenceBarrierAndVPVNPAtlas` | `SpechtSymmetryAdaptedSoSCore`, `GIMOWWMulmuleyNNLAndNullConeBarrier`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `AlgebraicNaturalProofsCore`, `AlgebraicNaturalProofsBarrier` |
| `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `AlgebraicNaturalProofsCore`, `AlgebraicNaturalProofsBarrier` |
| `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `IdealProofSystemCore`, `IdealProofSystemAndValiant`, `HardnessVsRandomnessNW`, `AlgebraicNisanWigdersonHSG`, `AlgebraicNaturalProofsCore` |
| `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `AlgebraicNaturalProofsCore`, `AlgebraicNaturalProofsBarrier`, `AlgebraicNisanWigdersonHSG`, `VSBRDepthReductionCore`, `IdealProofSystemAndValiant`, `GIMOWWMulmuleyNNLAndNullConeBarrier`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `SherstovApproxDegreeDualCore` |
| `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `SherstovApproxDegreeDualCore` |
| `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | `QuantumMagicHierarchyAndPRALBarrierCore`, `ABNNLTSAndCCNNTGateLowerBoundCore`, `QuantumNaturalProofsAndNLTSAtlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `Sherstov13Robust` | `RobustParityMaclaurinCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `BunThalerDualCompositionCore` |
| `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `BunThalerDualCompositionCore` |
| `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `BunThalerDualCompositionCore`, `PatternMatrixMethodSherstovAtlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `BunThalerDualCompositionCore` |
| `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `BBCMWBlockSensitivityDegreeCore` |
| `ABKRT21ApproxDeg` | `ABKRT21ApproxDegQuarticAndReadOnceCore` | `BBCMWQuantumVsDetQueryTheorem` |
| `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `BunThalerDualCompositionCore`, `QuantumPolyMethodBBCMW01Atlas`, `QuantumSpanProgramAtlasAndBarriers`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `OneWayQFA` | `OneWayQuantumAutomataCore` | `Rabin63IsolatedCutPointCore`, `Rabin63ProbAutomataCore` |
| `OneWayQFA` | `MO1QFAGroupAndSuccinctnessCore` | `Rabin63NonRegularAndStabilityTheorem`, `Rabin63ProbAutomataCore`, `SeparatingWordsPeriodsAndGroupAutomataCore` |
| `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `OneWayQFA` | `OneWayQuantumFiniteAutomataAtlas` | `AlgebrizationBarrier`, `GrandBarrierSynthesis`, `PichVTC0AndVNC1Unprovability`, `QuantumOneWayCommGKKRW08Atlas`, `QuantumPolyMethodBBCMW01Atlas`, `Rabin63NonRegularAndStabilityTheorem`, `SeparatingWordsPeriodsAndGroupAutomataCore` |
| `CJSW24Refuters` | `ConstantSizeListRefuterCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `CJSW24Refuters` | `QuantifierClosedAndPHConstructiveSepCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `UniformSATRefuter`, `ClockedGSTRefuter`, `UniformRefutersUnconditionalIS12Atlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `RS21KTMeta` | `ParallelCryptoAndKTComplexityCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `RS21KTMeta` | `KTParallelOneWayFunctionTheorem` | *(none --- zero out-of-scope `PNP` imports)* |
| `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | `AHK17OracleCircuitAndMCSPCore` |
| `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `ParallelKtAndWeakProofBarrier`, `AHK17OracleCircuitAndMCSPCore`, `UniversalMachineNKt`, `HiraharaNonBlackBoxGapKt`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `HZ18RLHSG` | `HZ18ROBPProgressSetCore` | `NisanZuckermanExtractorCore`, `NisanZuckermanBlockSourcePRG` |
| `HZ18RLHSG` | `HZ18HitterComposedHSGTheorem` | `NisanZuckermanExtractorCore`, `NisanZuckermanBlockSourcePRG`, `NisanZuckermanRLVsSpacePRG`, `AKS87ExpanderWalkHittingCore` |
| `HZ18RLHSG` | `HZ18SmallSuccessRLSpaceCore` | `NisanZuckermanExtractorCore`, `NisanZuckermanBlockSourcePRG`, `NisanZuckermanRLVsSpacePRG`, `WeightedPRGPseudodistCore`, `Hoza21SubSaksZhouAndPyneVadhan`, `Borodin77DepthSpaceCore`, `Borodin77SavitchMatrixSquareCore`, `Borodin77SpaceDepthEquivTheorem` |
| `HZ18RLHSG` | `SmallSuccessRLHittingSetAtlas` | `NisanZuckermanBlockSourcePRG`, `NisanZuckermanRLVsSpacePRG`, `AKS87ExpanderWalkHittingCore`, `Hoza21SubSaksZhouAndPyneVadhan`, `WeightedPRGSpaceDerandAtlas`, `Borodin77SavitchMatrixSquareCore`, `Borodin77SpaceDepthEquivTheorem`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | *(none --- zero out-of-scope `PNP` imports)* |
| `CLSPPADPLS` | `RevResAndEOPLDualityCore` | `QueryTFNPAndProofDualityCore`, `BCEIPBlackBoxTFNPSeparations` |
| `CLSPPADPLS` | `CLSEqualsPPADInterPLSTheorem` | `QueryTFNPAndProofDualityCore`, `TFNPSubclassesCore`, `TFNPBoundedArithLattice`, `BCEIPBlackBoxTFNPSeparations` |
| `CLSPPADPLS` | `TFNPIntersectionsRevResAndCLSAtlas` | `T12PLSCore`, `TFNPSubclassesCore`, `TFNPBoundedArithLattice`, `BCEIPBlackBoxTFNPSeparations`, `QueryTFNPAndProofDualityCore`, `CakeCuttingCommAndMonotonePPAD`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability` |

## 3. Complete Inventory of All 327 `noncomputable` Declarations (267 Exported, 60 Private)

| No. | Cluster | Module (`PNP/`) | Declaration | Kind | Visibility | Line | Audited Axioms |
|---:|---|---|---|---|---|---:|---|
| 1 | `BussYolcuRes` | `RegularResNonClosureAndAutomHardnessTheorem` | `regularResSystem` | def | exported | L1837 | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `BussYolcuRes` | `RegularResNonClosureAndAutomHardnessTheorem` | `regularResVerifier` | def | exported | L1858 | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `BN16Supcrit` | `RecycledXORCondensationCore` | `closureOf` | def | private | L2230 | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `BN16Supcrit` | `RecycledXORCondensationCore` | `simFalsifiableBool` | def | private | L2247 | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `BN16Supcrit` | `RecycledXORCondensationCore` | `invClauses` | def | private | L2378 | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `BN16Supcrit` | `SupercriticalResSpaceWidthCore` | `paddedPeb` | def | exported | L86 | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.supp` | def | exported | L343 | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.msize` | def | exported | L347 | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.deg` | def | exported | L351 | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.mvToFourierML` | def | exported | L627 | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.fourierMLToMv` | def | exported | L639 | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierMLPoly.mlClause` | def | exported | L977 | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierSoSProof.deg` | def | exported | L1365 | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierSoSProof.redDeg` | def | exported | L1372 | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierSoSProof.size` | def | exported | L1379 | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierSoSProof.qSize` | def | exported | L1384 | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierSoSProof.qDeg` | def | exported | L1390 | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `sosQuadRepTerms` | def | exported | L1399 | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierPCRMLProof.deg` | def | exported | L1895 | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierPCRMLProof.size` | def | exported | L1900 | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `pcrLazyLinesAux` | def | exported | L1908 | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `pcrQuadRepTerms` | def | exported | L1929 | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierPCRMLProof.qSize` | def | exported | L1936 | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `FourierPCRMLProof.qDeg` | def | exported | L1941 | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `shiftHead` | def | private | L2234 | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `appendMulVars` | def | private | L2262 | none (`#[]`) |
| 27 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `twoVarXorCancelProof` | def | exported | L2970 | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `realSoSSize` | def | exported | L3055 | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `FourierSoSPCR` | `FourierBasisQuadRepProofCore` | `boolToFourierML` | def | exported | L3128 | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `FourierSoSPCR` | `FourierBasisReverseSwitchCore` | `pcEmitPolyMul` | def | private | L689 | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `FourierSoSPCR` | `FourierBasisReverseSwitchCore` | `pcEmitSumPolyMul` | def | private | L749 | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `eSign` | def | exported | L1327 | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `ePlus` | def | exported | L1331 | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `eMinus` | def | exported | L1335 | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `algLiftLin` | def | exported | L1731 | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `algLiftAlg` | def | exported | L1778 | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `gadgetML` | def | exported | L1806 | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `liftPolyML` | def | exported | L1896 | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `restrictBlkAlg` | def | private | L2248 | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `eqFatSet` | def | private | L2258 | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `sqFatPairs` | def | private | L2262 | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `fatCount` | def | private | L2266 | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `FourierSoSPCR` | `SokolovGadgetSymmetrySoSLB` | `activeFatCount` | def | private | L2343 | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `BoolMLPoly.supp` | def | exported | L447 | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `BoolMLPoly.deg` | def | exported | L454 | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `boolMLAlgHom` | def | private | L518 | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `mvToBoolML` | def | exported | L593 | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `rKey` | def | private | L741 | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `remIdeal` | def | private | L812 | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `edgesOf` | def | private | L955 | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `totAx` | def | private | L959 | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `graphIdealGens` | def | private | L963 | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `graphIdeal` | def | private | L969 | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `mn15R` | def | private | L1222 | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `allAtIn` | def | private | L1696 | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `explicitBoundaryGraph` | def | exported | L2123 | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `xorSplitML` | def | exported | L2355 | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `FourierSoSPCR` | `SokolovSplitExpanderAndMN15Core` | `totalityPairMults` | def | private | L2602 | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `FMSV20MaxRes` | `MaxResWeakeningAndCompleteness` | `bpeb` | def | exported | L1159 | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `UArithCircuit.toMvPolyVec` | def | exported | L575 | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `UArithCircuit.toMvPolyWire` | def | exported | L580 | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `uEvalList` | def | exported | L1066 | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `nhRepComp` | def | private | L1253 | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `nhInnerSum` | def | private | L1625 | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `finsCons` | def | exported | L2251 | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `finsTail` | def | private | L2260 | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `homogMonomFinset` | def | private | L2272 | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `monomToVars` | def | private | L2352 | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `msOf` | def | private | L2600 | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `d4AddMonomList` | def | private | L2623 | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `d4AddSum2` | def | private | L2671 | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `d4AddPair` | def | private | L2715 | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `d4AddPairsList` | def | private | L2781 | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `uEvalMasked` | def | private | L2962 | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `Raz10Redirect` | `Raz10CutObstructionAndNormalForms` | `uEvalWithY` | def | private | L2966 | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `expToMonom` | def | exported | L877 | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `homogMonomAt` | def | exported | L976 | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `coeffIsoSingle` | def | exported | L1007 | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `polyFromCoeffs` | def | exported | L1012 | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `coeffIsoVec` | def | exported | L1085 | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `vecFromCoeffs` | def | exported | L1092 | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `coeffIsoTuple` | def | exported | L1138 | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `tupleFromCoeffs` | def | exported | L1144 | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `gammaGraph` | def | exported | L1270 | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `finsuppBoxes` | def | private | L1640 | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `finAppendFinsupp` | def | private | L1729 | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `Raz10Redirect` | `Raz10UniversalCircuitParametrization` | `gammaPhiZ` | def | private | L1799 | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `Raz10Redirect` | `Raz10UniversalDepth4Parametrization` | `gammaDepth4` | def | exported | L153 | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `Raz10Redirect` | `Raz10UniversalDepth4Parametrization` | `gammaD4PhiZ` | def | private | L565 | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `Raz10Redirect` | `Raz10BaurStrassenUArith` | `uWirePoly` | def | exported | L389 | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `Raz10Redirect` | `Raz10BaurStrassenUArith` | `accPoly` | def | private | L401 | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razModMap` | def | exported | L77 | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razModProd` | def | exported | L399 | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `starsAndBarsBox` | def | private | L987 | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `coeffLiftTuple` | def | exported | L2102 | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `coeffLiftSelector` | def | exported | L2112 | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `coeffLiftSingle` | def | exported | L2122 | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `mapPolyMap` | def | exported | L2334 | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razModMapForLift` | def | exported | L2939 | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razExplicitTuple` | def | exported | L2971 | `propext`, `Classical.choice`, `Quot.sound` |
| 101 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razExplicitPoly` | def | exported | L2977 | `propext`, `Classical.choice`, `Quot.sound` |
| 102 | `Raz10Redirect` | `Raz10ElusiveCoeffLiftAndDepthLB` | `razExplicitPolyDirect` | def | exported | L2984 | `propext`, `Classical.choice`, `Quot.sound` |
| 103 | `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | `varSupport` | def | exported | L97 | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | `evalGate0` | def | exported | L591 | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | `evalGate1` | def | exported | L598 | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `Depth3Recon` | `Shpilka09Depth3TwoGateReconstructCore` | `evalPoly` | def | exported | L605 | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `evalGenGate` | def | exported | L105 | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `evalGenPoly` | def | exported | L114 | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `genRank` | def | exported | L138 | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `projMult` | def | exported | L147 | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `deltaMeasure` | def | exported | L162 | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `Depth3Recon` | `KarninShpilka09BoundedDepth3ReconstructCore` | `negGenGate` | def | exported | L1280 | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `homogPoly` | def | exported | L122 | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `dehomogHom` | def | exported | L130 | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `polarPoly` | def | exported | L331 | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `polarCoeff` | def | exported | L338 | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `swapXY` | def | exported | L343 | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `youngProdScaled` | def | exported | L350 | `propext`, `Classical.choice`, `Quot.sound` |
| 119 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `evalLinearCombXY` | def | exported | L357 | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `linFormX` | def | exported | L364 | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `linFormY` | def | exported | L369 | `propext`, `Classical.choice`, `Quot.sound` |
| 122 | `Depth3Recon` | `Sinha16RealDepth3BrillReconstructTheorem` | `projGate` | def | exported | L865 | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `chromaticIndex` | def | exported | L172 | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `sliceEquiv` | def | exported | L265 | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `sliceElem` | def | exported | L273 | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `sliceMatrix` | def | exported | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `sliceDet` | def | exported | L290 | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `evalDesign` | def | exported | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `abstractSliceDet` | def | exported | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `evalThreePartitions` | def | exported | L425 | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `evalBasis` | def | exported | L612 | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `obstructionPoly` | def | exported | L617 | `propext`, `Classical.choice`, `Quot.sound` |
| 133 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `coordSliceSigmaEquiv` | def | private | L664 | `propext`, `Classical.choice`, `Quot.sound` |
| 134 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `bi13Mat` | def | exported | L1493 | `propext`, `Classical.choice`, `Quot.sound` |
| 135 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `bi13TargetMonom` | def | exported | L1500 | `propext`, `Classical.choice`, `Quot.sound` |
| 136 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `bi13SwapTriple` | def | private | L1595 | `propext` |
| 137 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `bi13Involution` | def | private | L1624 | `propext`, `Classical.choice`, `Quot.sound` |
| 138 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `bi13MinorMat` | def | private | L1631 | `propext`, `Classical.choice`, `Quot.sound` |
| 139 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `sylvesterMat` | def | exported | L2193 | `propext`, `Classical.choice`, `Quot.sound` |
| 140 | `GCTBIP19` | `BurgisserIkenmeyerFundInvCore` | `hookRow0Poly` | def | exported | L2444 | `propext`, `Classical.choice`, `Quot.sound` |
| 141 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `expSumEvalPoly` | def | exported | L153 | `propext`, `Classical.choice`, `Quot.sound` |
| 142 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `instFintypeBoundedGateCode` | def | exported | L316 | `propext`, `Classical.choice`, `Quot.sound` |
| 143 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `algCircuitClassFinset` | def | exported | L430 | `propext`, `Classical.choice`, `Quot.sound` |
| 144 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `expSumClassFinset` | def | exported | L498 | `propext`, `Classical.choice`, `Quot.sound` |
| 145 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `evalCoord` | def | exported | L614 | `propext`, `Classical.choice`, `Quot.sound` |
| 146 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `orPolyFF` | def | exported | L647 | `propext`, `Classical.choice`, `Quot.sound` |
| 147 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `linearFormFF` | def | exported | L684 | `propext`, `Classical.choice`, `Quot.sound` |
| 148 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `ckrstFFEqPoly` | def | exported | L691 | `propext`, `Classical.choice`, `Quot.sound` |
| 149 | `CKRST20AlgNat` | `CKRST20FiniteFieldHittingSetEquationCore` | `hittingEvalLinearMap` | def | exported | L1101 | `propext`, `Classical.choice`, `Quot.sound` |
| 150 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `unitCoeffInt` | def | exported | L257 | `propext`, `Classical.choice`, `Quot.sound` |
| 151 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `orPolyRat` | def | exported | L365 | `propext`, `Classical.choice`, `Quot.sound` |
| 152 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `proxyLinearForm` | def | exported | L413 | `propext`, `Classical.choice`, `Quot.sound` |
| 153 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `qModFactor` | def | exported | L418 | `propext`, `Classical.choice`, `Quot.sound` |
| 154 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `ckrstCRTEqPoly` | def | exported | L455 | `propext`, `Classical.choice`, `Quot.sound` |
| 155 | `CKRST20AlgNat` | `CKRST20BoundedCoeffCRTEquationCore` | `ckrstCRTEqCirc` | def | exported | L556 | `propext`, `Classical.choice`, `Quot.sound` |
| 156 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `lagrangeIndicator` | def | exported | L328 | `propext`, `Classical.choice`, `Quot.sound` |
| 157 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `lagrangeModIndicator` | def | exported | L334 | `propext`, `Classical.choice`, `Quot.sound` |
| 158 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `lagrangeDegLeIndicator` | def | exported | L340 | `propext`, `Classical.choice`, `Quot.sound` |
| 159 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `selPolyEval` | def | exported | L409 | `propext`, `Classical.choice`, `Quot.sound` |
| 160 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `hornerAlgExpr` | def | exported | L432 | `propext`, `Classical.choice`, `Quot.sound` |
| 161 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `rsPolyOfBits` | def | exported | L497 | `propext`, `Classical.choice`, `Quot.sound` |
| 162 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `rsGraphPoint` | def | exported | L553 | `propext`, `Classical.choice`, `Quot.sound` |
| 163 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `rsDesignSet` | def | exported | L582 | `propext`, `Classical.choice`, `Quot.sound` |
| 164 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `rsDesignSel` | def | exported | L803 | `propext`, `Classical.choice`, `Quot.sound` |
| 165 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `permPadded` | def | exported | L831 | `propext`, `Classical.choice`, `Quot.sound` |
| 166 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `vnpSuccinctKITruncPoly` | def | exported | L1028 | `propext`, `Classical.choice`, `Quot.sound` |
| 167 | `CKRST20AlgNat` | `KRST22RSDesignVNPSuccinctKIGenerator` | `rsMonomialDesign` | def | exported | L1080 | `propext`, `Classical.choice`, `Quot.sound` |
| 168 | `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `vnpSuccinctKIAlgebraicPRG` | def | exported | L232 | `propext`, `Classical.choice`, `Quot.sound` |
| 169 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `qNormSq` | def | exported | L66 | `propext`, `Classical.choice`, `Quot.sound` |
| 170 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `gateH` | def | exported | L139 | `propext`, `Classical.choice`, `Quot.sound` |
| 171 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `fidelity` | def | exported | L981 | `propext`, `Classical.choice`, `Quot.sound` |
| 172 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `phaseDepFidelity` | def | exported | L985 | `propext`, `Classical.choice`, `Quot.sound` |
| 173 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `catState` | def | exported | L1297 | `propext`, `Classical.choice`, `Quot.sound` |
| 174 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `orAncTargCircuit` | def | exported | L2186 | `propext`, `Classical.choice`, `Quot.sound` |
| 175 | `QAC0Ancilla` | `QAC0CircuitParityAndNekomataCore` | `nekomataParityCircuit` | def | exported | L2620 | `propext`, `Classical.choice`, `Quot.sound` |
| 176 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | `fsAngle` | def | exported | L821 | `propext`, `Classical.choice`, `Quot.sound` |
| 177 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | `stepSum` | def | private | L1651 | `propext`, `Classical.choice`, `Quot.sound` |
| 178 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | `stepInd` | def | private | L1656 | `propext`, `Classical.choice`, `Quot.sound` |
| 179 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | `targetZeroProb` | def | exported | L2322 | `propext`, `Classical.choice`, `Quot.sound` |
| 180 | `QAC0Ancilla` | `QAC0RosenthalDepthAndGateBoundsTheorem` | `targetOneProb` | def | exported | L2326 | `propext`, `Classical.choice`, `Quot.sound` |
| 181 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `chebPoly` | def | exported | L1311 | `propext`, `Classical.choice`, `Quot.sound` |
| 182 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `fourierWeightGt` | def | exported | L2092 | `propext`, `Classical.choice`, `Quot.sound` |
| 183 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `fourierWeightGe` | def | exported | L2096 | `propext`, `Classical.choice`, `Quot.sound` |
| 184 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `decomposeBitChannel` | def | exported | L2879 | `propext`, `Classical.choice`, `Quot.sound` |
| 185 | `QAC0Ancilla` | `ADOYPauliDegreeAndAncillaLowerBoundCore` | `condProb` | def | exported | L2897 | `propext`, `Classical.choice`, `Quot.sound` |
| 186 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | `maclaurinParityCoeff` | def | exported | L51 | `propext`, `Classical.choice`, `Quot.sound` |
| 187 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | `realSgn` | def | exported | L468 | `propext`, `Classical.choice`, `Quot.sound` |
| 188 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | `maclaurinTerm` | def | exported | L548 | `propext`, `Classical.choice`, `Quot.sound` |
| 189 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | `xiPoly` | def | exported | L663 | `propext`, `Classical.choice`, `Quot.sound` |
| 190 | `Sherstov13Robust` | `RobustParityMaclaurinCore` | `robustParityTruncPoly` | def | exported | L722 | `propext`, `Classical.choice`, `Quot.sound` |
| 191 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `polyL1Norm` | def | exported | L60 | `propext`, `Classical.choice`, `Quot.sound` |
| 192 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `chebGridNode` | def | exported | L198 | `propext`, `Classical.choice`, `Quot.sound` |
| 193 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `lagrangeDeltaPoly` | def | exported | L233 | `propext`, `Classical.choice`, `Quot.sound` |
| 194 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `mlExt` | def | exported | L777 | `propext`, `Classical.choice`, `Quot.sound` |
| 195 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `prodBernoulliWeight` | def | exported | L893 | `propext`, `Classical.choice`, `Quot.sound` |
| 196 | `Sherstov13Robust` | `MarkovBoundedPolyHomogeneousCore` | `homogPart` | def | exported | L973 | `propext`, `Classical.choice`, `Quot.sound` |
| 197 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `l1FourierNorm` | def | exported | L96 | `propext`, `Classical.choice`, `Quot.sound` |
| 198 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `finsetEquivCard` | def | private | L104 | `propext`, `Classical.choice`, `Quot.sound` |
| 199 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `symmFourierCoeff` | def | exported | L210 | `propext`, `Classical.choice`, `Quot.sound` |
| 200 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `boolAOp` | def | exported | L251 | `propext`, `Classical.choice`, `Quot.sound` |
| 201 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `sgnVec` | def | exported | L792 | `propext`, `Classical.choice`, `Quot.sound` |
| 202 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `realAOp` | def | exported | L822 | `propext`, `Classical.choice`, `Quot.sound` |
| 203 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `realACoeff` | def | exported | L901 | `propext`, `Classical.choice`, `Quot.sound` |
| 204 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `fejerPoly` | def | exported | L1483 | `propext`, `Classical.choice`, `Quot.sound` |
| 205 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `fejerStepCore` | def | exported | L1599 | `propext`, `Classical.choice`, `Quot.sound` |
| 206 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `formalIntegral` | def | exported | L1763 | `propext`, `Classical.choice`, `Quot.sound` |
| 207 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `fejerStepIntegral` | def | exported | L1819 | `propext`, `Classical.choice`, `Quot.sound` |
| 208 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `stepCompressParam` | def | exported | L1902 | `propext`, `Classical.choice`, `Quot.sound` |
| 209 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `stepCompressPoly` | def | exported | L1907 | `propext`, `Classical.choice`, `Quot.sound` |
| 210 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `polyAt` | def | exported | L2054 | `propext`, `Classical.choice`, `Quot.sound` |
| 211 | `Sherstov13Robust` | `CoordinatedErrorCancellationCore` | `cubicAmpPoly` | def | exported | L2454 | `propext`, `Classical.choice`, `Quot.sound` |
| 212 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `vecNorm` | def | exported | L71 | `propext`, `Classical.choice`, `Quot.sound` |
| 213 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `matOpNorm` | def | exported | L159 | `propext`, `Classical.choice`, `Quot.sound` |
| 214 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `spectralSens` | def | exported | L771 | `propext`, `Classical.choice`, `Quot.sound` |
| 215 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `koutsoupias` | def | exported | L906 | `propext`, `Classical.choice`, `Quot.sound` |
| 216 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `maxDiffNorm` | def | exported | L911 | `propext`, `Classical.choice`, `Quot.sound` |
| 217 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `adv1` | def | exported | L928 | `propext`, `Classical.choice`, `Quot.sound` |
| 218 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `sa1` | def | exported | L933 | `propext`, `Classical.choice`, `Quot.sound` |
| 219 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `adv1PM` | def | exported | L936 | `propext`, `Classical.choice`, `Quot.sound` |
| 220 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `swa1Obj` | def | exported | L954 | `propext`, `Classical.choice`, `Quot.sound` |
| 221 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `swa1` | def | exported | L960 | `propext`, `Classical.choice`, `Quot.sound` |
| 222 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `mm1Obj` | def | exported | L969 | `propext`, `Classical.choice`, `Quot.sound` |
| 223 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `mm1` | def | exported | L973 | `propext`, `Classical.choice`, `Quot.sound` |
| 224 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `gsa1` | def | exported | L985 | `propext`, `Classical.choice`, `Quot.sound` |
| 225 | `ABKRT21ApproxDeg` | `SpectralSensitivityAdv1EquivCore` | `gsa1Dual` | def | exported | L997 | `propext`, `Classical.choice`, `Quot.sound` |
| 226 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `boundedApproxDeg` | def | exported | L216 | `propext`, `Classical.choice`, `Quot.sound` |
| 227 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `hadamardMat` | def | exported | L414 | `propext`, `Classical.choice`, `Quot.sound` |
| 228 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `hadamardDiag` | def | exported | L537 | `propext`, `Classical.choice`, `Quot.sound` |
| 229 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `diffCommMat` | def | exported | L667 | `propext`, `Classical.choice`, `Quot.sound` |
| 230 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `colMaxNorm` | def | exported | L818 | `propext`, `Classical.choice`, `Quot.sound` |
| 231 | `ABKRT21ApproxDeg` | `HadamardSchurGamma2ApproxDegCore` | `gamma2Norm` | def | exported | L859 | `propext`, `Classical.choice`, `Quot.sound` |
| 232 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `realBucket` | def | exported | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| 233 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `ofStochastic` | def | exported | L797 | `propext`, `Classical.choice`, `Quot.sound` |
| 234 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `reindexUnitary` | def | exported | L1301 | `propext`, `Classical.choice`, `Quot.sound` |
| 235 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `reindexCPTP` | def | exported | L1325 | `propext`, `Classical.choice`, `Quot.sound` |
| 236 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `reindexDynamics` | def | exported | L1395 | `propext`, `Classical.choice`, `Quot.sound` |
| 237 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `reindexOneWayQFA` | def | exported | L1407 | `propext`, `Classical.choice`, `Quot.sound` |
| 238 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `givensPair` | def | exported | L1576 | `propext`, `Classical.choice`, `Quot.sound` |
| 239 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `cutPointMixer` | def | exported | L1638 | `propext`, `Classical.choice`, `Quot.sound` |
| 240 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `mmCollapseKraus` | def | exported | L2317 | `propext`, `Classical.choice`, `Quot.sound` |
| 241 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `mm1qfa_embed_mixed1qfa` | def | exported | L2446 | `propext`, `Classical.choice`, `Quot.sound` |
| 242 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `pfa_embed_mixed1qfa` | def | exported | L2514 | `propext`, `Classical.choice`, `Quot.sound` |
| 243 | `OneWayQFA` | `OneWayQuantumAutomataCore` | `dfa_to_mixed1qfa` | def | exported | L2560 | `propext`, `Classical.choice`, `Quot.sound` |
| 244 | `OneWayQFA` | `MO1QFAGroupAndSuccinctnessCore` | `householderPrepare` | def | exported | L445 | `propext`, `Classical.choice`, `Quot.sound` |
| 245 | `OneWayQFA` | `MO1QFAGroupAndSuccinctnessCore` | `rotUnitary` | def | exported | L518 | `propext`, `Classical.choice`, `Quot.sound` |
| 246 | `OneWayQFA` | `MO1QFAGroupAndSuccinctnessCore` | `modpAmplifyExp` | def | exported | L762 | `propext`, `Classical.choice`, `Quot.sound` |
| 247 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `negControlTwoStateMM` | def | exported | L75 | `propext`, `Classical.choice`, `Quot.sound` |
| 248 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `mmSymOp` | def | private | L328 | `propext`, `Classical.choice`, `Quot.sound` |
| 249 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `fnStateOp` | def | exported | L336 | `propext`, `Classical.choice`, `Quot.sound` |
| 250 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `wordMapOfFn` | def | exported | L344 | `propext`, `Classical.choice`, `Quot.sound` |
| 251 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `permOfInjOn` | def | exported | L1155 | `propext`, `Classical.choice`, `Quot.sound` |
| 252 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `realOrthogonalToUnitary` | def | private | L1598 | `propext`, `Classical.choice`, `Quot.sound` |
| 253 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `aStarBStarInitU` | def | exported | L1661 | `propext`, `Classical.choice`, `Quot.sound` |
| 254 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `aStarBStarUnitaryA` | def | exported | L1681 | `propext`, `Classical.choice`, `Quot.sound` |
| 255 | `OneWayQFA` | `MM1QFAClosureAndForbiddenTheorem` | `aStarBStarMM` | def | exported | L1704 | `propext`, `Classical.choice`, `Quot.sound` |
| 256 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `posAmp_reindex` | def | exported | L298 | `propext`, `Classical.choice`, `Quot.sound` |
| 257 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `endDecisive_reindex` | def | exported | L334 | `propext`, `Classical.choice`, `Quot.sound` |
| 258 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `householderRefl` | def | exported | L352 | `propext`, `Classical.choice`, `Quot.sound` |
| 259 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `killUnitVec` | def | private | L561 | `propext`, `Classical.choice`, `Quot.sound` |
| 260 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `killU` | def | private | L564 | `propext`, `Classical.choice`, `Quot.sound` |
| 261 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `runStepU` | def | private | L573 | `propext`, `Classical.choice`, `Quot.sound` |
| 262 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `wordStepU` | def | private | L576 | `propext`, `Classical.choice`, `Quot.sound` |
| 263 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `killNon` | def | private | L581 | `propext`, `Classical.choice`, `Quot.sound` |
| 264 | `OneWayQFA` | `MM1QFAPiecewiseTestableTheorem` | `stepNon` | def | private | L592 | `propext`, `Classical.choice`, `Quot.sound` |
| 265 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `inlineOracleWithEnv` | def | exported | L158 | `propext`, `Classical.choice`, `Quot.sound` |
| 266 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `allDecidedWithEnv` | def | exported | L240 | `propext`, `Classical.choice`, `Quot.sound` |
| 267 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `countThresh` | def | exported | L2504 | `propext`, `Classical.choice`, `Quot.sound` |
| 268 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `ppDiv3Prog` | def | private | L2514 | `propext`, `Classical.choice`, `Quot.sound` |
| 269 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `ppXorProg` | def | private | L2515 | `propext`, `Classical.choice`, `Quot.sound` |
| 270 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `ppSearchProg` | def | exported | L2526 | `propext`, `Classical.choice`, `Quot.sound` |
| 271 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `ppBinarySearchCount` | def | exported | L2540 | `propext`, `Classical.choice`, `Quot.sound` |
| 272 | `RS21KTMeta` | `ParallelCryptoAndKTComplexityCore` | `ktVal` | def | exported | L1661 | `propext`, `Classical.choice`, `Quot.sound` |
| 273 | `RS21KTMeta` | `KTParallelOneWayFunctionTheorem` | `pushforwardProb` | def | exported | L72 | `propext`, `Classical.choice`, `Quot.sound` |
| 274 | `RS21KTMeta` | `KTParallelOneWayFunctionTheorem` | `shannonEntropy` | def | exported | L124 | `propext`, `Classical.choice`, `Quot.sound` |
| 275 | `RS21KTMeta` | `KTParallelOneWayFunctionTheorem` | `ktWeakOWF` | def | exported | L588 | `propext`, `Classical.choice`, `Quot.sound` |
| 276 | `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | `itrOracle` | def | exported | L315 | `propext`, `Classical.choice`, `Quot.sound` |
| 277 | `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | `itrMCSP` | def | exported | L321 | `propext`, `Classical.choice`, `Quot.sound` |
| 278 | `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | `ktStageOracle` | def | exported | L743 | `propext`, `Classical.choice`, `Quot.sound` |
| 279 | `RS21KTMeta` | `MetaComplexityRelativizationOracleCore` | `ktFixedPointOracle` | def | exported | L810 | `propext`, `Classical.choice`, `Quot.sound` |
| 280 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `l2Norm` | def | exported | L239 | `propext`, `Classical.choice`, `Quot.sound` |
| 281 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `l2Dist` | def | exported | L241 | `propext`, `Classical.choice`, `Quot.sound` |
| 282 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `ArithExpr.eval` | def | exported | L314 | `propext`, `Classical.choice`, `Quot.sound` |
| 283 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `ArithCircuit.eval` | def | exported | L338 | `propext`, `Classical.choice`, `Quot.sound` |
| 284 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `box2DDomain` | def | exported | L378 | `propext`, `Classical.choice`, `Quot.sound` |
| 285 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `dirFx` | def | exported | L773 | `propext`, `Classical.choice`, `Quot.sound` |
| 286 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `dirFy` | def | exported | L775 | `propext`, `Classical.choice`, `Quot.sound` |
| 287 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `GridSpec.cell` | def | exported | L789 | `propext`, `Classical.choice`, `Quot.sound` |
| 288 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `clampCellIdx` | def | exported | L810 | `propext`, `Classical.choice`, `Quot.sound` |
| 289 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `GridSpec.eval` | def | exported | L827 | `propext`, `Classical.choice`, `Quot.sound` |
| 290 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `GridSpec.grad` | def | exported | L831 | `propext`, `Classical.choice`, `Quot.sound` |
| 291 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `CornerScheme.toCornerData` | def | exported | L1323 | `propext`, `Classical.choice`, `Quot.sound` |
| 292 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `regimeVal` | def | exported | L1614 | `propext`, `Classical.choice`, `Quot.sound` |
| 293 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `SymSquare.eval` | def | exported | L1729 | `propext`, `Classical.choice`, `Quot.sound` |
| 294 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `fghsGrid` | def | private | L3052 | `propext`, `Classical.choice`, `Quot.sound` |
| 295 | `CLSPPADPLS` | `FGHSBicubic2DKKTHardnessCore` | `fghsKKTInstance` | def | exported | L3415 | `propext`, `Classical.choice`, `Quot.sound` |
| 296 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `projBox` | def | exported | L69 | `propext`, `Classical.choice`, `Quot.sound` |
| 297 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `projUnitBox` | def | exported | L73 | `propext`, `Classical.choice`, `Quot.sound` |
| 298 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `fghsGDInstance` | def | exported | L517 | `propext`, `Classical.choice`, `Quot.sound` |
| 299 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `gdLocalSearchToContinuousLocalOpt` | def | exported | L625 | `propext`, `Classical.choice`, `Quot.sound` |
| 300 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `contractionMapToContinuousLocalOpt` | def | exported | L714 | `propext`, `Classical.choice`, `Quot.sound` |
| 301 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `unitBoxDomain` | def | exported | L824 | `propext`, `Classical.choice`, `Quot.sound` |
| 302 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `symmLCPToGDLocalSearch` | def | exported | L954 | `propext`, `Classical.choice`, `Quot.sound` |
| 303 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `iterGridDenom` | def | exported | L1205 | `propext`, `Classical.choice`, `Quot.sound` |
| 304 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `iterBucketCap` | def | exported | L1213 | `propext`, `Classical.choice`, `Quot.sound` |
| 305 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `iterGridPt` | def | exported | L1217 | `propext`, `Classical.choice`, `Quot.sound` |
| 306 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `iterSnap` | def | exported | L1228 | `propext`, `Classical.choice`, `Quot.sound` |
| 307 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `iterBucket` | def | exported | L1291 | `propext`, `Classical.choice`, `Quot.sound` |
| 308 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `continuousLocalOptToIter` | def | exported | L1402 | `propext`, `Classical.choice`, `Quot.sound` |
| 309 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerR` | def | exported | L1816 | `propext`, `Classical.choice`, `Quot.sound` |
| 310 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerZ` | def | exported | L1824 | `propext`, `Classical.choice`, `Quot.sound` |
| 311 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `dist01` | def | exported | L1828 | `propext`, `Classical.choice`, `Quot.sound` |
| 312 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `collarDist` | def | exported | L1878 | `propext`, `Classical.choice`, `Quot.sound` |
| 313 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `collarLam` | def | exported | L1882 | `propext`, `Classical.choice`, `Quot.sound` |
| 314 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerGTilde` | def | exported | L1946 | `propext`, `Classical.choice`, `Quot.sound` |
| 315 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerDisp` | def | exported | L1955 | `propext`, `Classical.choice`, `Quot.sound` |
| 316 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerColorAux` | def | private | L1959 | `propext`, `Classical.choice`, `Quot.sound` |
| 317 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerColor` | def | exported | L1990 | `propext`, `Classical.choice`, `Quot.sound` |
| 318 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `simplexColors` | def | exported | L2715 | `propext`, `Classical.choice`, `Quot.sound` |
| 319 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerRawDoorDir` | def | exported | L3079 | `propext`, `Classical.choice`, `Quot.sound` |
| 320 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerDoorDir` | def | exported | L3085 | `propext`, `Classical.choice`, `Quot.sound` |
| 321 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerFindDoor` | def | exported | L3217 | `propext`, `Classical.choice`, `Quot.sound` |
| 322 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerSucc` | def | exported | L3245 | `propext`, `Classical.choice`, `Quot.sound` |
| 323 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerPred` | def | exported | L3256 | `propext`, `Classical.choice`, `Quot.sound` |
| 324 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `spernerEoL` | def | exported | L3276 | `propext`, `Classical.choice`, `Quot.sound` |
| 325 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `continuousLocalOptToEoLSize` | def | exported | L3430 | `propext`, `Classical.choice`, `Quot.sound` |
| 326 | `CLSPPADPLS` | `ProjectedGDAndContinuousLocalOptCore` | `continuousLocalOptToEoL` | def | exported | L3434 | `propext`, `Classical.choice`, `Quot.sound` |
| 327 | `CLSPPADPLS` | `CLSEqualsPPADInterPLSTheorem` | `restrictAt` | def | private | L455 | `propext`, `Classical.choice`, `Quot.sound` |

## 4. Excluded Declarations (38 Flagged + 25 Flag-Free `type_of%` Wrappers = 63)

A declaration is *flagged* when the transitive closure of the constants in its type and proof term (followed through every non-Mathlib, non-core dependency) reaches one of the nine constants below. A declaration is a *`type_of%` wrapper* when its statement (or the `structure` type it inhabits) restates other declarations by reference (`type_of% foo`) instead of stating a proposition directly (`452` source lines containing `type_of%`, totaling `477` token occurrences across `46` declarations in `9` modules, including `26` lines / `39` occurrences in `SupercriticalResSpaceWidthAtlas` and `20` lines / `32` occurrences in `TseitinSubCubeSumsLowerBound`; `21` of these `46` declarations are also flagged and `25` are flag-free wrappers). Neither kind is cited as a result in `main.tex` or in §8.

| Flagged constant | Role |
|---|---|
| `FFL.Entailment.Consistent` | consistency predicate of the `Foundation` library (appears as the hypothesis `[Consistent Peano]` or inside imported barrier syntheses) |
| `FFL.FirstOrder.Arithmetic.Peano` | first-order Peano arithmetic of the `Foundation` library |
| `PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis` | structure-valued hypothesis of an earlier repository module |
| `PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem` | structure-valued hypothesis of an earlier repository module |
| `PNP.ConstructiveKarpLipton.InPPoly`, `PNP.KannanTheorem.InPolySigma2`, `PNP.KannanTheorem.InPolySigma3` | early unclocked complexity predicates of the repository |
| `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` | repository-wide synthesis theorems |

| No. | Cluster | Module (`PNP/`) | Excluded Declaration | Line | Scope | `type_of%` | Flagged constants in type | Flagged constants in proof term (1 hop) | Reached transitively only | First dependencies (1 hop) |
|---:|---|---|---|---:|---|---|---|---|---|---|
| 1 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `bussYolcu_effective_res_sim_core` | L88 | wrapper only | yes | none | none | none | none |
| 2 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `bussYolcu_effective_psimulation_bridge` | L123 | wrapper only | yes | none | none | none | none |
| 3 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `regularRes_nonClosure_and_automHardness_bridge` | L170 | wrapper only | yes | none | none | none | none |
| 4 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `bhj08_seriesParallel_regWRTI_and_rtlw_core` | L257 | wrapper only | yes | none | none | none | none |
| 5 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `bhj08_and_bijective_php_comparison_bridge` | L314 | wrapper only | yes | none | none | none | none |
| 6 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `four_barriers_peano_free_bridge` | L343 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` ... |
| 7 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `shortLemma_php_and_effective_resSim_peano_free_atlas` | L354 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `ShortLemmaPHPAndEffectiveResSimAtlas.four_barriers_peano_free_bridge` |
| 8 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `shortLemma_php_and_effective_resSim_grand_capstone` | L371 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3` ... |
| 9 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `boundary_expander_pillar` | L60 | wrapper only | yes | none | none | none | none |
| 10 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `recycled_xorification_pillar` | L68 | wrapper only | yes | none | none | none | none |
| 11 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `condensation_pillar` | L78 | wrapper only | yes | none | none | none | none |
| 12 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `supercritical_space_width_pillar` | L87 | wrapper only | yes | none | none | none | none |
| 13 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `supercritical_tradeoffs_bridge` | L99 | wrapper only | yes | none | none | none | none |
| 14 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `narrow_vs_spacious_bridge` | L110 | wrapper only | yes | none | none | none | none |
| 15 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `time_space_bridge` | L118 | wrapper only | yes | none | none | none | none |
| 16 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `four_barriers_peano_free_bridge` | L129 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | none | `Consistent`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` |
| 17 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `supercritical_res_space_width_atlas` | L135 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `SupercriticalResSpaceWidthAtlas.four_barriers_peano_free_bridge` |
| 18 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `supercritical_res_space_width_capstone` | L148 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3` ... |
| 19 | `FourierSoSPCR` | `FourierSoSPCRSeparationAtlas` | `fourier_sos_pcr_separation_master_atlas` | L289 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 20 | `FourierSoSPCR` | `FourierSoSPCRSeparationAtlas` | `fourier_sos_pcr_grand_barrier_capstone` | L378 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.counterexampleWordwiseEqBstar` ... |
| 21 | `FMSV20MaxRes` | `TseitinSubCubeSumsLowerBound` | `fmsv20_maxRes_subCubeSums_peano_free_atlas` | L3398 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` |
| 22 | `FMSV20MaxRes` | `TseitinSubCubeSumsLowerBound` | `fmsv20_maxRes_subCubeSums_grand_capstone` | L3441 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3` ... |
| 23 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_cut_obstruction_and_normal_forms_atlas` | L131 | wrapper only | yes | none | none | none | none |
| 24 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_universal_parametrization_atlas` | L175 | wrapper only | yes | none | none | none | none |
| 25 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_coeff_lift_and_depth_lb_atlas` | L222 | wrapper only | yes | none | none | none | none |
| 26 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_elusive_vp_and_four_barriers_bridge` | L292 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `ConstructiveKarpLipton.InPPoly`, `AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, `ConstructiveKarpLipton.diagonalHardLang_not_inPPoly` |
| 27 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_cut_hypothesis_discharge_peano_free_atlas` | L324 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `ConstructiveKarpLipton.InPPoly`, `Raz10CutHypothesisDischargeAtlas.raz10_elusive_vp_and_four_barriers_bridge` |
| 28 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_cut_hypothesis_discharge_grand_capstone` | L342 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `ConstructiveKarpLipton.InPPoly`, `OracleCounterexample.counterexampleOracle` ... |
| 29 | `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | `depth3_reconstruction_chasm_and_barriers_bridge` | L349 | transitive | no | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`, `RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis` |
| 30 | `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | `blackbox_depth3_circuit_reconstruction_atlas` | L416 | transitive | no | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `Depth3ReconstructionAtlas.depth3_reconstruction_chasm_and_barriers_bridge`, `RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis` |
| 31 | `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | `blackbox_depth3_reconstruction_and_grand_barriers_capstone` | L473 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis`, `RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis` ... |
| 32 | `GCTBIP19` | `GCTOccurrenceBarrierAndVPVNPAtlas` | `gct_and_boolean_barriers_atlas` | L166 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np` |
| 33 | `GCTBIP19` | `GCTOccurrenceBarrierAndVPVNPAtlas` | `gct_and_grand_barrier_synthesis_capstone` | L203 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis` ... |
| 34 | `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `algebraic_natural_proofs_and_barriers_atlas` | L433 | transitive | no | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis`, `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np` |
| 35 | `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `algebraic_natural_proofs_grand_barrier_capstone` | L510 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis` ... |
| 36 | `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | `qac0_four_barriers_peano_free_bridge` | L365 | direct | no | `Peano` | `Peano` | `Consistent` | `FFL.FirstOrder.Arithmetic.Peano`, `NaturalProofsBarrier.switchedNonCollapsePiSentence`, `FFL.FirstOrder.Theory.consistent`, `FFL.FirstOrder.Theory.Δ₁.instUnion` ... |
| 37 | `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | `qac0_parity_ancilla_grand_barrier_capstone` | L415 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `NaturalProofsBarrier.switchedNonCollapsePiSentence`, `OracleCounterexample.counterexampleWordwiseEqBstar` ... |
| 38 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `RobustApproxDegreeCompositionPackage` | L86 | wrapper only | yes | none | none | none | none |
| 39 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `robust_approx_degree_composition_grand_atlas` | L153 | wrapper only | yes (Package) | none | none | none | none |
| 40 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `robust_approx_degree_published_bridges` | L220 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `ConstructiveKarpLipton.InPPoly`, `PatternMatrixMethodSherstovAtlas.sherstov_published_bridges`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 41 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `robust_approx_degree_peano_capstone` | L251 | direct | yes | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1` ... |
| 42 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `ABKRT21ApproxDegResidualPackage` | L109 | wrapper only | yes | none | none | none | none |
| 43 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_residual_grand_atlas` | L172 | wrapper only | yes (Package) | none | none | none | none |
| 44 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_published_bridges` | L360 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `ConstructiveKarpLipton.InPPoly`, `RobustApproxDegreeCompositionAtlas.robust_approx_degree_published_bridges`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 45 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_peano_capstone` | L408 | direct | yes | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1` ... |
| 46 | `OneWayQFA` | `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_peano_free_barriers_synthesis` | L277 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 47 | `OneWayQFA` | `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_grand_barrier_capstone` | L384 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1` ... |
| 48 | `CJSW24Refuters` | `CountingAndParityConstructiveSepTheorem` | `cjsw24_thm12_separations_are_constructive` | L3477 | wrapper only | yes | none | none | none | none |
| 49 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `cjsw24_list_refuter_and_algorithm2_atlas` | L76 | wrapper only | yes | none | none | none | none |
| 50 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `cjsw24_quantifier_closed_and_ph_atlas` | L113 | wrapper only | yes | none | none | none | none |
| 51 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `cjsw24_counting_and_parity_atlas` | L147 | wrapper only | yes | none | none | none | none |
| 52 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `live_gst_refuter_and_is12_anchors_bridge` | L194 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `ClockedGSTRefuter.not_inP_satWord_iff_clocked_single_gst_refuter` ... |
| 53 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `constructive_separations_four_barriers_peano_free_fence` | L218 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | `Consistent` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` ... |
| 54 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `constructive_separations_and_refuter_barriers_peano_free_atlas` | L237 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free` | `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2`, `ConstructiveSeparationsAndRefuterBarriersAtlas.live_gst_refuter_and_is12_anchors_bridge` ... |
| 55 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `constructive_separations_and_refuter_barriers_grand_capstone` | L256 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3` | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `InPolySigma2`, `InPolySigma3` | `unconditional_constructive_separations_choice_free` | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3` ... |
| 56 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `RenSanthanamMetaComplexityPackage` | L102 | wrapper only | yes | none | none | none | none |
| 57 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_meta_complexity_grand_atlas` | L169 | wrapper only | yes (Package) | none | none | none | none |
| 58 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_published_bridges` | L268 | transitive | yes | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 59 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_meta_complexity_peano_capstone` | L295 | direct | yes | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1` ... |
| 60 | `HZ18RLHSG` | `SmallSuccessRLHittingSetAtlas` | `hz18_small_success_rl_unconditional_barriers_atlas` | L272 | direct | no | none | `ConstructiveKarpLipton.InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | `Consistent` | `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`, `ConstructiveKarpLipton.InPPoly`, `KannanTheorem.InPolySigma3`, `KannanTheorem.InPolySigma2` ... |
| 61 | `HZ18RLHSG` | `SmallSuccessRLHittingSetAtlas` | `hz18_small_success_rl_peano_grand_barrier_capstone` | L322 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `OracleCounterexample.counterexampleOracle` ... |
| 62 | `CLSPPADPLS` | `TFNPIntersectionsRevResAndCLSAtlas` | `unconditional_tfnp_and_barriers_atlas` | L270 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 63 | `CLSPPADPLS` | `TFNPIntersectionsRevResAndCLSAtlas` | `GrandBarrierSynthesis` | L341 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano` | none | `FFL.Entailment.Consistent`, `FFL.FirstOrder.Arithmetic.Peano`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.counterexampleWordwiseEqBstar` ... |

## 5. `Peano` Ledger (17 Direct, 2 Transitive-Only, 19 Total)

Across the 70 modules, `19` declarations reach `FFL.FirstOrder.Arithmetic.Peano`: `17` mention it in their type and `2` reach it only through imported repository theorems. All `19` are among the §4 exclusions across `17` modules; the other `53` modules contain no excluded declaration.

| No. | Cluster | Module (`PNP/`) | Declaration | Line | `Peano` scope |
|---:|---|---|---|---:|---|
| 1 | `BussYolcuRes` | `ShortLemmaPHPAndEffectiveResSimAtlas` | `shortLemma_php_and_effective_resSim_grand_capstone` | L371 | in type |
| 2 | `BN16Supcrit` | `SupercriticalResSpaceWidthAtlas` | `supercritical_res_space_width_capstone` | L148 | in type |
| 3 | `FourierSoSPCR` | `FourierSoSPCRSeparationAtlas` | `fourier_sos_pcr_grand_barrier_capstone` | L378 | in type |
| 4 | `FMSV20MaxRes` | `TseitinSubCubeSumsLowerBound` | `fmsv20_maxRes_subCubeSums_grand_capstone` | L3441 | in type |
| 5 | `Raz10Redirect` | `Raz10CutHypothesisDischargeAtlas` | `raz10_cut_hypothesis_discharge_grand_capstone` | L342 | in type |
| 6 | `Depth3Recon` | `BlackboxDepth3CircuitReconstructionAtlas` | `blackbox_depth3_reconstruction_and_grand_barriers_capstone` | L473 | in type |
| 7 | `GCTBIP19` | `GCTOccurrenceBarrierAndVPVNPAtlas` | `gct_and_grand_barrier_synthesis_capstone` | L203 | in type |
| 8 | `CKRST20AlgNat` | `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `algebraic_natural_proofs_grand_barrier_capstone` | L510 | in type |
| 9 | `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | `qac0_four_barriers_peano_free_bridge` | L365 | in type |
| 10 | `QAC0Ancilla` | `QAC0ParityAncillaLowerBoundAtlas` | `qac0_parity_ancilla_grand_barrier_capstone` | L415 | in type |
| 11 | `Sherstov13Robust` | `RobustApproxDegreeCompositionAtlas` | `robust_approx_degree_peano_capstone` | L251 | in type |
| 12 | `ABKRT21ApproxDeg` | `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_peano_capstone` | L408 | in type |
| 13 | `OneWayQFA` | `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_grand_barrier_capstone` | L384 | in type |
| 14 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `live_gst_refuter_and_is12_anchors_bridge` | L194 | transitive only |
| 15 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `constructive_separations_and_refuter_barriers_peano_free_atlas` | L237 | transitive only |
| 16 | `CJSW24Refuters` | `ConstructiveSeparationsAndRefuterBarriersAtlas` | `constructive_separations_and_refuter_barriers_grand_capstone` | L256 | in type |
| 17 | `RS21KTMeta` | `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_meta_complexity_peano_capstone` | L295 | in type |
| 18 | `HZ18RLHSG` | `SmallSuccessRLHittingSetAtlas` | `hz18_small_success_rl_peano_grand_barrier_capstone` | L322 | in type |
| 19 | `CLSPPADPLS` | `TFNPIntersectionsRevResAndCLSAtlas` | `GrandBarrierSynthesis` | L341 | in type |

---

## 6. External `WantedExt` Specification Alignment (`facebookresearch/atlas-lean@85cea4446146bc0859d9823325e2250a734b1ec1`)

Live verification against [`https://github.com/facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean) at pinned commit `85cea4446146bc0859d9823325e2250a734b1ec1` inspects **`2` directly targeted open `WantedExt` specification files** and **`7` adjacent `WantedExt` specifications** (`0` `sorry`, `0` custom axioms across all `69` verified `atlas-lean` files).

| Cluster | External `WantedExt` File (`85cea44461`) | Lines | Target (`def_wanted` / `theorem_wanted`) | Fidelity Classification | Our Declaration(s) (`Module:Line`) |
|---|---|---:|---|---|---|
| `OneWayQFA` | `WantedExt/TheoryOfComputation/OneWayQuantumFiniteAutomataWanted.lean` | 123 | `acceptance_probability` (L114) | **Local mirror of exact mathematical statement** (local `PNP` types `OneWayQFA`, `Dynamics`, `CPTPMap`, `Prob`, `Set (List alpha)`; implicit binder order `{Q alpha}` vs. `{alpha Q}`; does not import `PhyslibExt.QuantumInfo.Channels`; upstream stub remains open) | `OneWayQuantumAutomataCore`: `acceptance_probability` (L1263) |
| `CJSW24Refuters` | `WantedExt/TheoryOfComputation/ConstructiveSeparationWanted.lean` | 107 | `separations_are_constructive` (L92) | **Local `OracleProg` model with conditional `NP`/`ParityP` subcases** (proves conditional implications from `D not-subset C` over local `OracleProg` machines instead of `Cslib.Complexity`; carries explicit `InBPP subset InNP` premise on `NP vs BPP` and `InNP subset InParityP` or `InSigmaK 2 subset InParityP` on `ParityP`; bundled `type_of%` wrapper at L3477 is excluded) | `QuantifierClosedAndPHConstructiveSepCore`: `cjsw24_thm53_quantifier_closed_constructive_sep` (L511), `cjsw24_cor54_constructive_sep` (L3100); `CountingAndParityConstructiveSepTheorem`: `cjsw24_thm55_dsr_constructive_sep` (L998), `cjsw24_cor56_ph_constructive_sep` (L1385), `cjsw24_thm57_pp_constructive_sep` (L3031), `cjsw24_thm58_parityP_constructive_sep` (L3444) |
| `BN16Supcrit` | `WantedExt/Logic/SupercriticalTradeoffsWanted.lean` | 151 | `decisionTreeRefutation` (L147) | **Adjacent specification** (Razborov size-depth decision-tree supercriticality; distinct from Berkholz--Nordstrom clause-space-width in `BN16Supcrit`) | *(distinct theorem family)* |
| `FourierSoSPCR` | `WantedExt/Logic/SumsOfSquaresProofSystemWanted.lean` | 191 | `sosCertificateModel_holds` (L189) | **Adjacent specification** (multiplier-bounded `SoS` bit-complexity model; distinct from Sokolov Boolean/Fourier switching) | *(distinct theorem family)* |
| `FourierSoSPCR` | `WantedExt/TheoryOfComputation/PolynomialCalculusCircuitLowerBoundsWanted.lean` | 219 | `pcr_algebraic_circuit_lower_bounds` (L211) | **Adjacent specification** (meta-mathematical unprovability of circuit bounds in `PCR`) | *(distinct theorem family)* |
| `GCTBIP19` | `WantedExt/TheoryOfComputation/KroneckerCoefficientsWanted.lean` | 122 | `kronecker_coefficients` (L102) | **Adjacent specification** (Schur--Weyl Kronecker intertwiner identity; frozen `IkenmeyerPanovaRectKroneckerCore` docstring misnames file `KroneckerCoefficient.lean`) | *(distinct theorem family)* |
| `QAC0Ancilla` | `WantedExt/TheoryOfComputation/ShallowCircuitConcentrationWanted.lean` | 76 | `shallow_circuit_two_set_bound` (L66) | **Adjacent specification** (Anshu--Breuckmann--Nirkhe shallow-circuit two-set concentration) | *(distinct theorem family)* |
| `RS21KTMeta` | `WantedExt/Complexity/KeyTheorems/AlgebrizationWanted.lean` | 189 | `aaronson_wigderson_algebrization` (L183) | **Adjacent specification** (Aaronson--Wigderson algebrization barrier) | *(distinct theorem family)* |
| `CLSPPADPLS` | `WantedExt/TheoryOfComputation/WellBehavedArithmeticCircuitsWanted.lean` | 350 | `wellBehavedCircuitAlgorithms` (L348) | **Adjacent specification** (FGHS well-behaved arithmetic-circuit evaluation contracts; parallel to discrete `PreprocEoLInstance`/`fghsKKTInstance`) | *(distinct theorem family)* |

---

## 7. Live-Verified External Lean 4 Prior Art (53 Repositories, 543 Unique HTTP-200 Files) & Source-Header Credit Omissions

Every external file counted below was fetched live (`HTTP 200 OK`) via `raw.githubusercontent.com` at its pinned 40-character commit (`543` unique `.lean` files across `53` directly audited public Lean 4 GitHub repositories; `526/543` files contain `0` `sorry`, `15/543` are intentional challenge/comparator stubs whose companion proof modules have `0` `sorry`, `2/543` carry `1` `sorry` proof gap each [`TCSlib/BooleanAnalysis/LMN/Depth3Switching.lean` in `Shilun-Allan-Li/tcslib` and `theory/Theory/ProofComplexity/AC0pFrege.lean` in `astrogirlnim/SATurday`], and `0/543` files contain custom `axiom` declarations).

**Zero Lean 4 or cross-prover precedence claims are made anywhere.** Across our `70` frozen source modules at `joshlf/pnp@63413f86`, `62/70` (`88.57%`) contain zero external `https://github.com/...` URLs anywhere; only `8` modules (`BurgisserIkenmeyerFundInvCore`, `CKRST20FiniteFieldHittingSetEquationCore`, `CKRST20BoundedCoeffCRTEquationCore`, `KRST22RSDesignVNPSuccinctKIGenerator`, `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem`, `SmallSuccessRLHittingSetAtlas`, `FGHSBicubic2DKKTHardnessCore`, `ProjectedGDAndContinuousLocalOptCore`) cite external GitHub URLs in their headers.

### 7.1 Pinned External Lean 4 Repositories (53 Repositories, 543 Files)

| Repository | Pinned Commit (40-char) | Verified `.lean` Files | Total Lines | `sorry` Files | `axiom` Files | Clusters & Verified Scope Summary |
|---|---|---:|---:|---:|---:|---|
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier) | `b4ce2acf711068d200054324aaffb7a9ec2a574e` | 115 | 76,130 | 0 | 0 | Clusters: `BussYolcuRes`, `BN16Supcrit`, `FourierSoSPCR`, `FMSV20MaxRes`, `Raz10Redirect`, `Depth3Recon`, `GCTBIP19`, `CKRST20AlgNat`, `QAC0Ancilla`, `Sherstov13Robust`, `ABKRT21ApproxDeg`, `CJSW24Refuters`, `RS21KTMeta`, `HZ18RLHSG`, `CLSPPADPLS`. Same-subtheorem ABKRT21 D <= 20736 Q^4 and Huang deg <= s^2; PFGT20 depth-2 QAC0 clean parity impossibility; 3-XOR SoS vs PC(F_2) and GKT25 PCR space; AD08 w <= s+k-3 and B/W pyramid pebbling; Baur-Strassen, algebraic natural proofs, and KI Perm-to-HSG; 4n-9d Word-RAM refuters; Liu-Pass OWF <-> K^t and CondEPPRG; Saks-Zhou/Nisan/INW; EOPL = PLS inter PPAD and SOPL = PLS inter PPADS. |
| [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean) | `85cea4446146bc0859d9823325e2250a734b1ec1` | 69 | 19,502 | 0 | 0 | Clusters: `BussYolcuRes`, `BN16Supcrit`, `FourierSoSPCR`, `Raz10Redirect`, `GCTBIP19`, `CKRST20AlgNat`, `QAC0Ancilla`, `Sherstov13Robust`, `ABKRT21ApproxDeg`, `OneWayQFA`, `CJSW24Refuters`, `RS21KTMeta`, `HZ18RLHSG`, `CLSPPADPLS`. Open WantedExt specifications (OneWayQuantumFiniteAutomataWanted, ConstructiveSeparationWanted, plus 7 adjacent specs) alongside 0-sorry CSLibExt modules for resolution space/width/pebbling, PC/SoS/SA/NS, algebraic circuits, quantum gates, ConstructiveSeparation, and parity games. |
| [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) | `92f7e90c6cc043b89f95d6aca88b24d01484c288` | 48 | 47,315 | 0 | 0 | Clusters: `BussYolcuRes`, `FourierSoSPCR`, `Raz10Redirect`, `GCTBIP19`, `QAC0Ancilla`, `ABKRT21ApproxDeg`, `OneWayQFA`, `RS21KTMeta`, `HZ18RLHSG`, `CLSPPADPLS`. SoS size-degree trade-offs, Grigoriev XOR expander LB, and sparse Fourier SoS; Specht Kronecker, rectangular Kronecker, two-row, and plethysm modules; Baur-Strassen gradient; quantum/classical adversary SDP duality and query composition; subregular DFA separations; Selman OWF transfer; ROBP definitions; UniqueEOPL and parity-game determinacy. |
| [`openai/math`](https://github.com/openai/math) | `231fff3d84657fd4e36282e32c099d048bbe6b68` | 38 | 4,113 | 9 | 0 | Clusters: `Raz10Redirect`, `Depth3Recon`, `GCTBIP19`, `QAC0Ancilla`, `Sherstov13Robust`. 0-sorry solutions for Foulkes-Howe plethysm, Gotsman-Linial sensitivity, BorderVNP/VPVNP modules, and depth-3 Boolean circuit bounds, plus 9 1-sorry ComparatorChallenges specification files. |
| [`quantum-atlas-ai/qatlib`](https://github.com/quantum-atlas-ai/qatlib) | `9c0730167f78af58eb8a7160407c5846046e678e` | 30 | 3,728 | 0 | 0 | Clusters: `Depth3Recon`, `GCTBIP19`, `QAC0Ancilla`, `ABKRT21ApproxDeg`. ABKRT Theorems 1-3 and Lemmas 9, 13-14, 26 (including QuarticComparison D <= Q^4), Ito-Jeffery approximate span programs, quantum depth-3 DNF learning, Kronecker trace/QMA bounds, and Bell-Pauli readout. |
| [`leanprover/cslib`](https://github.com/leanprover/cslib) | `dbd650f23646d1be49110c87a54e1f882eefb1c7` | 18 | 2,937 | 0 | 0 | Clusters: `OneWayQFA`. Deterministic and two-way finite automata and De Morgan Boolean circuit counting/synthesis libraries. |
| [`wcook04/quartic-query-lean`](https://github.com/wcook04/quartic-query-lean) | `c7af563ae53727579d0a36a52d36ffae1438040e` | 12 | 2,825 | 1 | 0 | Clusters: `ABKRT21ApproxDeg`. Unconditional D <= 20736 Q^4 (ABKRT Theorem A.1), universal exponent alpha_tot = 4, and cubic refutation (0 sorry in 11 proof files; 4 challenge-stub sorry in Challenge.lean). |
| [`Aargau/four-ap-tensors`](https://github.com/Aargau/four-ap-tensors) | `a031ee546728c80edc53c849aa59385826ad649d` | 10 | 10,086 | 0 | 0 | Clusters: `GCTBIP19`. Order-4 arithmetic-progression tensors, Behrend hypergraph subrank, and linear rank surcharge bounds. |
| [`astrogirlnim/SATurday`](https://github.com/astrogirlnim/SATurday) | `32fbd91abd9b49772c872fc20d4f6e1accae535f` | 10 | 3,686 | 1 | 0 | Clusters: `BussYolcuRes`, `FourierSoSPCR`. Polynomial calculus, Alekhnovich-Razborov and Hilbert/Res(lin) Tseitin bounds (0 sorry in 9 files; 1 sorry proof gap in AC0pFrege.lean). |
| [`Attia-Ahmed/resxor-degree-size`](https://github.com/Attia-Ahmed/resxor-degree-size) | `108c04ea7b08d37238e356bbbbeb05ec39836fed` | 10 | 1,804 | 1 | 0 | Clusters: `FourierSoSPCR`. Degree-size relations for Res(XOR) / degree-1 polynomial calculus over F_2 (0 sorry in 9 proof files; 8 challenge-stub sorry in ResXor/Challenge.lean). |
| [`lluiseriksson/frontier-knowledge-hub`](https://github.com/lluiseriksson/frontier-knowledge-hub) | `53b041cd9bcaacaa250054fe81d5b1594d5137d6` | 10 | 1,119 | 0 | 0 | Clusters: `BN16Supcrit`, `FMSV20MaxRes`, `GCTBIP19`, `QAC0Ancilla`. Finite arithmetic certificates including 83-line Nat threshold checks for labelled pebbling ratios (negative control for CNF pebbling), subcube partitions, and small Kronecker/staircase identities. |
| [`raresbuhai/sos-lean`](https://github.com/raresbuhai/sos-lean) | `55c6ed75d2f2503685acfc33d697a55d45b01e5b` | 10 | 10,868 | 1 | 0 | Clusters: `FourierSoSPCR`, `QAC0Ancilla`, `Sherstov13Robust`. Sum-of-squares hypercube reductions, Krivine, Goemans-Williamson, Chebyshev/Bernstein/Maclaurin/Rosenthal toolkit (0 sorry in 9 library files; 361 challenge-stub sorry in Challenge/SoSChallenge.lean). |
| [`aeyakovenko/3sat`](https://github.com/aeyakovenko/3sat) | `33e94a056031fc22967346cd5bc6ea477d7ba07d` | 9 | 12,351 | 0 | 0 | Clusters: `BussYolcuRes`, `BN16Supcrit`, `FourierSoSPCR`, `CKRST20AlgNat`. Pigeonhole and expander Tseitin resolution bounds, IPS/PC size-degree bounds, black pebbling recurrences, and natural-proof/algebrization barriers. |
| [`LeanPool/lean-pool`](https://github.com/LeanPool/lean-pool) | `00806e53a6b7dfa206d71c36e1f75514a84b49b0` | 8 | 601 | 0 | 0 | Clusters: `BN16Supcrit`, `FourierSoSPCR`, `ABKRT21ApproxDeg`. Aggregated modules for hypercube pebbling, Tseitin PCR space, sum-of-squares, and block/spectral sensitivity. |
| [`troyjlee/quantum-query-complexity`](https://github.com/troyjlee/quantum-query-complexity) | `194b3f5a8c45eb43015ef85f451d37b61cac4e84` | 8 | 1,763 | 0 | 0 | Clusters: `Sherstov13Robust`, `ABKRT21ApproxDeg`. Markov polynomial derivative bounds, quantum polynomial/XOR-polynomial method, strong Adv+- SDP duality, and multiplicative adversary composition. |
| [`david44hello/paper_proof-hierarchy-separations`](https://github.com/david44hello/paper_proof-hierarchy-separations) | `8b3a8976e7511d435bbc42a2f3970721d2f69fa6` | 7 | 7,672 | 0 | 0 | Clusters: `FourierSoSPCR`. Linear SoS degree and exponential PCR/resolution Tseitin lower bounds, cutting planes, and functional pigeonhole separations. |
| [`rajathgadagkar/complexity-theory-lean`](https://github.com/rajathgadagkar/complexity-theory-lean) | `21d975f6d236a227b24030ecb69db559d649429a` | 7 | 1,618 | 0 | 0 | Clusters: `BussYolcuRes`, `FourierSoSPCR`, `Raz10Redirect`, `ABKRT21ApproxDeg`, `CLSPPADPLS`. Cook-Reckhow proof systems, resolution feasible interpolation, PC degree bounds, Baur-Strassen, Nisan-Szegedy degree/block-sensitivity, and 2D Sperner PPAD. |
| [`cubicexpression/gap-mcsp-beyond-2n`](https://github.com/cubicexpression/gap-mcsp-beyond-2n) | `47f5da42d6b698201ffdb2227611986ec1cb7fb7` | 6 | 1,036 | 0 | 0 | Clusters: `RS21KTMeta`. Bounded-read formula shrinkage and candidate barrier audits for Gap-MCSP. |
| [`ObuchiYuki/ordering-principle-pcr-space`](https://github.com/ObuchiYuki/ordering-principle-pcr-space) | `ad17318a7e04d6b3591a48156a18bc6caaddfb16` | 6 | 718 | 1 | 0 | Clusters: `FourierSoSPCR`. Omega(sqrt n) term and monomial space lower bounds in PCR for ordering-principle formulas (0 sorry in 5 proof files; 16 challenge-stub sorry in lean/Challenge.lean). |
| [`ObuchiYuki/syntactic-parity-bp-lower-bounds`](https://github.com/ObuchiYuki/syntactic-parity-bp-lower-bounds) | `38410fa44ad57923195b82c3d05d3ef07fb2ce9d` | 6 | 1,167 | 0 | 0 | Clusters: `HZ18RLHSG`. Lower bounds for syntactic read-once and (1,+k) parity branching programs. |
| [`ObuchiYuki/tseitin-pcr-linear-space`](https://github.com/ObuchiYuki/tseitin-pcr-linear-space) | `da5b2f63754429def3a083642b3d99f80b6da724` | 6 | 1,946 | 1 | 0 | Clusters: `FourierSoSPCR`. Omega(n) monomial space lower bounds in PCR for Tseitin formulas on 3-edge-connected expanders (0 sorry in 5 proof files; 8 challenge-stub sorry in Challenge.lean). |
| [`Prathik578/spectral-tseitin-lifting-lean4`](https://github.com/Prathik578/spectral-tseitin-lifting-lean4) | `5c04df1c1a1a9fce36b2b028b4efadd8529c58cf` | 6 | 1,759 | 0 | 0 | Clusters: `FourierSoSPCR`. Alekhnovich-Razborov algebraic immunity, Ben-Sasson-Wigderson width-size trade-offs, and lifted Tseitin formulas. |
| [`stegra05/TfnpLean`](https://github.com/stegra05/TfnpLean) | `0bf68f55fbfe7660607162890baa6b06abd5f419` | 6 | 1,144 | 0 | 0 | Clusters: `CLSPPADPLS`. PPAD encodings, Pure-Circuit reductions, EndOfLine-to-grid-lines, and Strong Sperner. |
| [`thomasahle/matrix-multiplication`](https://github.com/thomasahle/matrix-multiplication) | `d3fece88a24d632dc4dd5f1c53102e68cac4e381` | 6 | 1,854 | 0 | 0 | Clusters: `GCTBIP19`. Koszul border-rank bounds, Strassen commutation equations, generalized Coppersmith-Winograd tensors, and Duan-Wu-Zhou exponent bounds. |
| [`Timeroot/no_randomized_composition`](https://github.com/Timeroot/no_randomized_composition) | `ebcbcc42608a9a40e9ab7e036b464dc0a48b02f6` | 6 | 756 | 1 | 0 | Clusters: `ABKRT21ApproxDeg`. Total-function counterexample to naive randomized query composition (0 sorry in 5 Main/* proof files; 1 challenge-stub sorry in Comparator.lean). |
| [`david44hello/paper_lasserre-barriers-binary-polytopes`](https://github.com/david44hello/paper_lasserre-barriers-binary-polytopes) | `186d4223c84e6dca8168ba39b4a0fdedc74eb69d` | 5 | 9,843 | 0 | 0 | Clusters: `FourierSoSPCR`. Lasserre and SoS rank barriers on binary polytopes via Krawtchouk polynomials and Hadamard matrices. |
| [`google-deepmind/formal-quantum-computation`](https://github.com/google-deepmind/formal-quantum-computation) | `489edc7039aa4cdded53724b39ea90e33d2c88b4` | 5 | 1,672 | 0 | 0 | Clusters: `QAC0Ancilla`. Quantum Hoare Logic clean-ancilla subroutines, Jones 4-T Toffoli gadgets, and power-law resource bounds. |
| [`mcmorrod-web/lean-complexity-theory`](https://github.com/mcmorrod-web/lean-complexity-theory) | `e81891ca3feaf1ecbf0eb3a2a2be8db9582f2aa2` | 5 | 13,120 | 0 | 0 | Clusters: `FourierSoSPCR`, `CKRST20AlgNat`. Polynomial calculus degree/coloring lower bounds, PCR size-degree trade-offs, algebrization, and natural proofs. |
| [`mrlzla/p-vs-np`](https://github.com/mrlzla/p-vs-np) | `aa739ea990ff5506671a3110ab4ac7face434462` | 5 | 7,056 | 0 | 0 | Clusters: `RS21KTMeta`. Algebraic-degree, reachable-semantic, and graph-separator barrier analyses for Boolean circuits. |
| [`nameonething/mcsp-circuit-bounds-lean`](https://github.com/nameonething/mcsp-circuit-bounds-lean) | `586edf329449f95ed6a3b145d081f27a05d0ef6b` | 5 | 4,529 | 0 | 0 | Clusters: `RS21KTMeta`. B_2 circuit models, Levin hardness reductions, and local-reduction barriers for MCSP. |
| [`Quantyra/certified-affine-extraction`](https://github.com/Quantyra/certified-affine-extraction) | `5b7aecefd477acd2e2e87cb177a0f1c5e3348aa4` | 5 | 1,649 | 0 | 0 | Clusters: `Depth3Recon`. Certified canonical affine support extraction on cycle and simple-graph Tseitin CNFs. |
| [`david44hello/paper_proof-complexity-lower-bounds`](https://github.com/david44hello/paper_proof-complexity-lower-bounds) | `9070d02d7ce3473699424a5ba6c29e53c2874334` | 4 | 5,649 | 0 | 0 | Clusters: `FourierSoSPCR`. Degree-2 commutative-to-noncommutative SoS lifts and odd-clique SoS lower bounds. |
| [`Aargau/petersen-asymptotic-rank`](https://github.com/Aargau/petersen-asymptotic-rank) | `d532187323bdef4e75af0778c5a5aa50dbc97e3c` | 3 | 2,493 | 0 | 0 | Clusters: `GCTBIP19`. Asymptotic rank bounds for Petersen-graph tensors via CAT(0) geometry. |
| [`emberian/pvp`](https://github.com/emberian/pvp) | `3162c1ab781eb53e6d00eb95786b150bd5c48957` | 3 | 9,161 | 0 | 0 | Clusters: `QAC0Ancilla`. Quantum natural promise properties and heavy-tail Toffoli/Clifford circuit compilation. |
| [`nickroci/owf-research`](https://github.com/nickroci/owf-research) | `2995cd300b1122370e8f1ad42d338c4242a09351` | 3 | 370 | 0 | 0 | Clusters: `RS21KTMeta`. Equivalence between average-case OWF inversion unprovability and infinitely-often OWFs via KPT witnessing. |
| [`nickroci/timed-kt`](https://github.com/nickroci/timed-kt) | `8ce35a578dc7c988e7517ebe0e86ada807ece67f` | 3 | 908 | 0 | 0 | Clusters: `RS21KTMeta`. Levin time-bounded Kt and conditional Kt_cond on universal composing machines. |
| [`pilipusi/tseitin-xor-width`](https://github.com/pilipusi/tseitin-xor-width) | `8a7be8a26b4e6d93f8369a4601cd785a709233ad` | 3 | 2,771 | 0 | 0 | Clusters: `BussYolcuRes`. Concrete dodecahedral graph witness for Tseitin XOR resolution width lower bounds. |
| [`Quantyra/formal-resolution-lower-bounds`](https://github.com/Quantyra/formal-resolution-lower-bounds) | `906c07b477f8e11d2c15944033df14e0d7c1831a` | 3 | 1,716 | 0 | 0 | Clusters: `BussYolcuRes`. DAG resolution Ben-Sasson-Wigderson size-width trade-off and complete-graph Tseitin width lower bounds (the 3 audited core files have 0 custom axioms). |
| [`Shilun-Allan-Li/tcslib`](https://github.com/Shilun-Allan-Li/tcslib) | `bd4707b52833a95f69aee974661742a69bd8da05` | 3 | 2,686 | 1 | 0 | Clusters: `Depth3Recon`, `CKRST20AlgNat`. Razborov-Smolensky AC0[p] circuit degree bounds (0 sorry) and depth-3 LMN switching/compression (1 sorry proof gap in Depth3Switching.lean). |
| [`wuqingnoeyu-alt/ef-simulates-hitting-xor`](https://github.com/wuqingnoeyu-alt/ef-simulates-hitting-xor) | `a04b9c7020fef7a5d887a0b5f5962288846bde36` | 3 | 1,203 | 0 | 0 | Clusters: `CKRST20AlgNat`. Extended Frege simulation of hitting-XOR refutations via sparse polynomial certificates. |
| [`brian-egra/res-xor-rvw-mod3-tseitin-lean4`](https://github.com/brian-egra/res-xor-rvw-mod3-tseitin-lean4) | `3a10ee66c45aed1efd935c858867017421404cd3` | 2 | 9,820 | 0 | 0 | Clusters: `BussYolcuRes`. Exponential lower bounds for DAG Res(XOR) on mod-3 Tseitin formulas. |
| [`marten2/shallow-circuits-additional-material`](https://github.com/marten2/shallow-circuits-additional-material) | `274a664c0f000a395abee602495b8a4b5746c11f` | 2 | 113 | 0 | 0 | Clusters: `QAC0Ancilla`. Arithmetic pass and support bounds for shallow circuit depth reduction. |
| [`rhodges-math/orbit-complexity`](https://github.com/rhodges-math/orbit-complexity) | `13a95f9c4090ae58454b5b7a18946024ce018318` | 2 | 135 | 0 | 0 | Clusters: `GCTBIP19`. Algebraic group orbit-complexity definitions and main statement modules. |
| [`rhodges-math/schubert-sandwich`](https://github.com/rhodges-math/schubert-sandwich) | `365c014a821e9cc87de1a1e903c21a1acf1c466e` | 2 | 90 | 0 | 0 | Clusters: `GCTBIP19`. Conditional counting theorems for Schubert varieties. |
| [`spectra-research/asymptotic-rank-omega-sqrt3`](https://github.com/spectra-research/asymptotic-rank-omega-sqrt3) | `5e759064d5d4119f64b7aff0d316fea07ea053a2` | 2 | 176 | 0 | 0 | Clusters: `GCTBIP19`. Asymptotic tensor rank format bounds in terms of the matrix-multiplication exponent. |
| [`fslivovsky/qu-check`](https://github.com/fslivovsky/qu-check) | `a407c6ed00f053e1d2ecb70c05da48ad7cdee08a` | 1 | 663 | 0 | 0 | Clusters: `BussYolcuRes`. Soundness of Q-resolution quantifier-prefix reduction and proof checking. |
| [`kolinhuang0427/open-math-results`](https://github.com/kolinhuang0427/open-math-results) | `a0b688baf7a7956c2d28724b0eb70b012bfad6a8` | 1 | 1,015 | 0 | 0 | Clusters: `BN16Supcrit`. Nordstrom-Razborov Conjecture 1 for minimally unsatisfiable k-DNFs. |
| [`lluiseriksson/ac0-not-in-bqac0-qpoly-certificates`](https://github.com/lluiseriksson/ac0-not-in-bqac0-qpoly-certificates) | `ec6fbd26777e76e91578d78077e735ba743e4000` | 1 | 209 | 0 | 0 | Clusters: `QAC0Ancilla`. Finite arithmetic kernel certificates for single-layer L1 weights and Chebyshev decay margins. |
| [`lluiseriksson/ancilla-collapse-entropic-bakry-emery`](https://github.com/lluiseriksson/ancilla-collapse-entropic-bakry-emery) | `d98d9d63d38b9e0e21b62222756e8530afd07362` | 1 | 545 | 0 | 0 | Clusters: `QAC0Ancilla`. Polynomial and logarithmic-mean arithmetic inequalities motivated by entropic ancilla bounds. |
| [`lluiseriksson/border-vp-vnp-residue-certificates`](https://github.com/lluiseriksson/border-vp-vnp-residue-certificates) | `d1205dfa2a72de6675a811734e5c5cc3143dc44f` | 1 | 355 | 0 | 0 | Clusters: `CKRST20AlgNat`. Elementary modular-residue identities motivated by border VP vs. VNP. |
| [`lluiseriksson/jordan-spin-factor-and-lie-border-rank`](https://github.com/lluiseriksson/jordan-spin-factor-and-lie-border-rank) | `d2022091dc1ff2294fc2cd86dd1f7897303f33cc` | 1 | 400 | 0 | 0 | Clusters: `GCTBIP19`. Explicit small-matrix Koszul border-rank certificates for Jordan spin factors. |
| [`lluiseriksson/qac0-toffoli-chebyshev-sharp-bounds`](https://github.com/lluiseriksson/qac0-toffoli-chebyshev-sharp-bounds) | `69752c03d78cf444a232ad54b49b6148b151e312` | 1 | 650 | 0 | 0 | Clusters: `QAC0Ancilla`. Integer-scaled L1-weight and Cauchy-Schwarz inequalities for Toffoli gates. |
| [`lluiseriksson/torus-acc0-approximation-certificates`](https://github.com/lluiseriksson/torus-acc0-approximation-certificates) | `a1f4ac1559bd40e99dbe64315e272a1dab45e606` | 1 | 430 | 0 | 0 | Clusters: `QAC0Ancilla`. Torus triangle inequalities and parity character identities for ACC0 approximation. |

### 7.2 Cluster-by-Cluster Overlap Classification & Cross-Prover Context

- **Same-subtheorem (`1`):** `ABKRT21ApproxDeg` (`cslib-frontier` `QueryComplexity/Quantum/Adversary.lean`, `quantum-atlas-ai/qatlib` `QuarticComparison.lean`, and `wcook04/quartic-query-lean` independently prove ABKRT Theorem 2 `D <= O(Q^4)` and Huang's `deg <= s^2`; `troyjlee/quantum-query-complexity` and `google-deepmind/formal-papers` prove `Adv+-` SDP duality and composition; our distinct additions are the 9-way Theorem 28 `lambda = Adv_1` equivalence, Hadamard-Schur `gamma_2` `lambda <= 3 * approxDeg_1/3`, `D <= 720 * Q_2^4`, and Theorem 6 read-once `approxDeg_1/3 >= sqrt(n)/3`).
- **Partial (`11`):** `BN16Supcrit`, `FourierSoSPCR`, `Raz10Redirect`, `GCTBIP19`, `CKRST20AlgNat`, `QAC0Ancilla`, `Sherstov13Robust`, `CJSW24Refuters`, `RS21KTMeta`, `HZ18RLHSG`, `CLSPPADPLS`.
- **Open-specification local mirror (`1`):** `OneWayQFA` (mirrors open `OneWayQuantumFiniteAutomataWanted.lean` over local `PNP` types and proves the strict 1QFA hierarchy, `MOD_p` exponential succinctness, and piecewise-testable `MM-1QFA` inclusion).
- **Adjacent (`3`):** `BussYolcuRes`, `FMSV20MaxRes`, `Depth3Recon`.
- **Cross-Prover Context (Isabelle/HOL Archive of Formal Proofs):** Seven live-verified AFP entries (`HTTP 200 OK`) covering related foundational subcomponents are cited in `main.tex` §8.2 and `references.bib`: `Propositional_Proof_Systems` (Michaelis & Nipkow, 2017), `Ordered_Resolution_Prover` (Schlichtkrull et al., 2018), `PAC_Checker` (Fleury & Kaufmann, 2020), `Perron_Frobenius` (Divason et al., 2016), `Finite_Automata_HF` (Paulson, 2015), `CryptHOL` (Lochbihler, 2017), and `Expander_Graphs` (Karayel, 2023).

---

## 8. Claim-to-Declaration Mapping (`main.tex` to `PNP/*.lean`, 379 Audited Flag-Free Declarations)

Every declaration cited in `main.tex` appears below exactly once. Each is owned by the listed module, exported, free of every §4 flag in its full transitive closure, and not a `type_of%` wrapper. `Line` is the 1-based line of the declaration's name in the pinned source file.

### 8.1 `BussYolcuRes` (25 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `BussYolcuRegularResEffSimCore` | `bussYolcuEquivClauses` | def | L174 | `propext`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `substDAGProof` | def | L467 | `propext`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `substDAGProof_size` | thm | L484 | `propext`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `bussYolcu_dagRes_to_regularRes_bounded` | thm | L2084 | `propext`, `Classical.choice`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `bussYolcu_dagRes_to_regularRes_anyN` | thm | L2133 | `propext`, `Classical.choice`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `bussYolcu_general_dagRes_to_regularRes` | thm | L2179 | `propext`, `Classical.choice`, `Quot.sound` |
| `BussYolcuRegularResEffSimCore` | `bussYolcu_cnf_effPSim` | thm | L2204 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `regularRes_not_closed_under_var_subst` | thm | L219 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `regularRes_nonClosure_under_subst_superpoly` | thm | L252 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `regularResVerifier_accepts_cnf_sound` | thm | L1869 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `regularResVerifier_complete_cnf` | thm | L1884 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `dagRes_pSimulates_regularRes` | thm | L1899 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `bussYolcu_effSimVia_regularRes` | thm | L2844 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `bussYolcu_effSim_regularRes` | thm | L2940 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `bussYolcu_effPSim_transfers_superpoly_lb` | thm | L2967 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `regularRes_hasPolySizeProj` | thm | L2998 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `automatable_via_effSim_and_proj_is_np_hard` | thm | L3257 | `propext`, `Classical.choice`, `Quot.sound` |
| `RegularResNonClosureAndAutomHardnessTheorem` | `automating_regularRes_is_np_hard` | thm | L3423 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `spConflict_equiv_treeRes` | thm | L223 | `propext`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `regWRTI_equiv_dllLUP` | thm | L1300 | `propext`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `bhjVEx_ajpu_regWRTI_separation` | thm | L2340 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `rtlw_sound` | thm | L2508 | `propext`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `fphpCNF_rtlw_exp_lower_bound` | thm | L3306 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `phpCNF_rtlw_exp_lower_bound` | thm | L3418 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHJ08SeriesParallelRegWRTIVariableExtCore` | `rtlw_bounded_width_fphp_superpoly_lb` | thm | L3441 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.2 `BN16Supcrit` (16 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `BoundaryExpanderPeelingAndClosureCore` | `peeling_lemma_induced` | thm | L180 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundaryExpanderPeelingAndClosureCore` | `peeling_lemma` | thm | L307 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundaryExpanderPeelingAndClosureCore` | `lemma_4_4_closure` | thm | L437 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundaryExpanderPeelingAndClosureCore` | `lemma_4_5_exists_boundary_expander` | thm | L795 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `HomResProof` | ind | L1625 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `homRes_to_resConfig` | thm | L1723 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `resConfig_to_homRes` | thm | L1939 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `lemma_4_6_reconstruction` | thm | L2725 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `matching_width_lift` | thm | L3120 | `propext`, `Classical.choice`, `Quot.sound` |
| `RecycledXORCondensationCore` | `lemma_4_1_hardness_condensation` | thm | L3385 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `paddedPeb` | def | L86 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `paddedPeb_spec` | thm | L92 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `bn16_theorem_1_1` | thm | L118 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `bn16_theorem_1_1_supercritical` | thm | L205 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `bn16_theorem_1_1_little_o` | thm | L322 | `propext`, `Classical.choice`, `Quot.sound` |
| `SupercriticalResSpaceWidthCore` | `bn16_supercritical_vs_linear_separation` | thm | L350 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.3 `FourierSoSPCR` (26 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `FourierBasisQuadRepProofCore` | `FourierMLPoly` | ind | L72 | `propext`, `Quot.sound` |
| `FourierBasisQuadRepProofCore` | `FourierSoSProof` | ind | L1334 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisQuadRepProofCore` | `FourierPCRMLProof` | ind | L1879 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisQuadRepProofCore` | `qSize_le_size_cube` | thm | L2122 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisQuadRepProofCore` | `bool_to_fourier_sos_cnf_switch` | thm | L3234 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisQuadRepProofCore` | `pcr_to_fourierPCRML_switch` | thm | L3245 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisReverseSwitchCore` | `fourierPCRML_equiv_pc_deg_and_size` | thm | L1410 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisReverseSwitchCore` | `fourier_to_bool_sos_cnf_switch` | thm | L2180 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierBasisReverseSwitchCore` | `fourierSoS_equiv_realSoS` | thm | L2468 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `SymmGadget` | ind | L1616 | `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `sokolov_thm_4_1` | thm | L3175 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `sokolov_thm_4_2` | thm | L3242 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `sokolov_cor_4_3` | thm | L3356 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `tseitin_maj3_sos_exp_lb` | thm | L3435 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `tseitin_maj3_fourier_pcr_exp_lb` | thm | L3461 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovGadgetSymmetrySoSLB` | `tseitin_maj3_sos_pcr_f2_contrast` | thm | L3481 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `mn15_thm_3_8` | thm | L1503 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `mn15_thm_4_10` | thm | L2155 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `ghp_graphFPHP_fourierSoS_ub` | thm | L3090 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `sokolov_thm_5_10` | thm | L3158 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `sokolov_cor_5_11` | thm | L3211 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `sokolov_thm_6_3` | thm | L3239 | `propext`, `Classical.choice`, `Quot.sound` |
| `SokolovSplitExpanderAndMN15Core` | `sokolov_thm_6_6` | thm | L3282 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierSoSPCRSeparationAtlas` | `fourier_basis_equivalence_bridge` | thm | L111 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierSoSPCRSeparationAtlas` | `fourier_sos_pcr_duality_and_sa_bridge` | thm | L160 | `propext`, `Classical.choice`, `Quot.sound` |
| `FourierSoSPCRSeparationAtlas` | `fourier_sos_vs_pcr_two_way_separation_atlas` | thm | L215 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.4 `FMSV20MaxRes` (25 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `MaxSATResolutionCore` | `MaxResRefutation` | ind | L1119 | `propext` |
| `MaxSATResolutionCore` | `maxResRefutation_sound_unSatWord` | thm | L1139 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxSATResolutionCore` | `maxResRefutation_to_dagRes` | thm | L1385 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxSATResolutionCore` | `residual_drop_breaks_viol_invariance` | thm | L1480 | `propext` |
| `MaxSATResolutionCore` | `pyramid_pebHintOR_maxRes_linear` | thm | L3214 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxResWeakeningAndCompleteness` | `MaxResWDeriv` | ind | L165 | `propext` |
| `MaxResWeakeningAndCompleteness` | `maxResWRefutation_sound_unSatWord` | thm | L315 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxResWeakeningAndCompleteness` | `maxResW_simulates_treeRes` | thm | L929 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxResWeakeningAndCompleteness` | `maxResW_complete` | thm | L1033 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxResWeakeningAndCompleteness` | `treeRes_vs_maxRes_exp_separation` | thm | L2157 | `propext`, `Classical.choice`, `Quot.sound` |
| `MaxResWeakeningAndCompleteness` | `dt1_necessity_counterexample` | thm | L2375 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `SubCubeSumsProof` | ind | L69 | `propext` |
| `SubCubeSumsProofSystem` | `subCubeSums_sound_unSatWord` | thm | L91 | `propext`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `scf_subCubeSums_linear` | thm | L2485 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `php_subCubeSums_combSize_le` | thm | L3165 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `subCubeSums_p_simulates_maxResW` | thm | L3369 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `dagRes_cannot_p_simulate_algSubCubeSums` | thm | L3430 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `dagRes_cannot_p_simulate_subCubeSums` | thm | L3462 | `propext`, `Classical.choice`, `Quot.sound` |
| `SubCubeSumsProofSystem` | `dagRes_vs_subCubeSums_php_exp_separation` | thm | L3477 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `tseitin_subCubeSums_exp_lb` | thm | L2765 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `tseitin_algSubCubeSums_exp_lb` | thm | L2844 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `tseitin_maxRes_exp_lb` | thm | L2876 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `xor_restriction_survival_bound` | thm | L3184 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `subCubeSums_xor_lifting_lb` | thm | L3295 | `propext`, `Classical.choice`, `Quot.sound` |
| `TseitinSubCubeSumsLowerBound` | `algSubCubeSums_xor_lifting_lb` | thm | L3381 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.5 `Raz10Redirect` (24 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `Raz10CutObstructionAndNormalForms` | `not_cutHypothesis_of_elusive_circuit` | thm | L65 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `cutHypothesis_le_subsumed_by_elusive_map_to_single_poly` | thm | L134 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `coordEmbed_refutes_cutHypothesis` | thm | L293 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `momentCurve_refutes_cutHypothesis` | thm | L310 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `powerPair_refutes_cutHypothesis` | thm | L327 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `UArithCircuit` | ind | L378 | none (`#[]`) |
| `Raz10CutObstructionAndNormalForms` | `raz_prop_2_3_normalHomogForm` | thm | L2222 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10CutObstructionAndNormalForms` | `raz_prop_2_7_normalDepth4` | thm | L3479 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10UniversalCircuitParametrization` | `univHomogGraph` | def | L2218 | `propext` |
| `Raz10UniversalCircuitParametrization` | `univHomogGraph_spec` | thm | L3059 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10UniversalDepth4Parametrization` | `univDepth4Graph` | def | L1188 | `propext` |
| `Raz10UniversalDepth4Parametrization` | `univDepth4Graph_spec` | thm | L1965 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10UniversalDepth4Parametrization` | `valiant76_contrasted_with_raz10` | thm | L2314 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10BaurStrassenUArith` | `uCircGradBinary_spec` | thm | L1792 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10BaurStrassenUArith` | `uCircGradGeneral_spec` | thm | L2474 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10BaurStrassenUArith` | `uCircOfAlgCircuit_spec` | thm | L2559 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_lemma_4_1` | thm | L1235 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `razModMap_refutes_cutHypothesis` | thm | L1549 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_cor_3_9_vpNeVNP_bridge` | thm | L2588 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_cor_5_8_vpNeVNP_bridge` | thm | L2627 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_prop_3_11` | thm | L2806 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `razExplicitPoly` | def | L2977 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_cor_4_5_depth_d_tuple_lb` | thm | L2996 | `propext`, `Classical.choice`, `Quot.sound` |
| `Raz10ElusiveCoeffLiftAndDepthLB` | `raz_cor_4_6_unconditional_depth_d_div_3_lb` | thm | L3149 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.6 `Depth3Recon` (24 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_lemma9_multilinear_no_extra_linear_factor` | thm | L196 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_lemma12_multilinear_unique_lift_gt3` | thm | L711 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_cor7_sps2_uniqueness` | thm | L1449 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_thm29_alg5_full_reconstruct` | thm | L2423 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_thm31_high_rank_lifting_unique` | thm | L3075 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_footnote6_nonmultilinear_linear_factor` | thm | L3317 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_lemma11_n_eq_2d_tight` | thm | L3337 | `propext`, `Classical.choice`, `Quot.sound` |
| `Shpilka09Depth3TwoGateReconstructCore` | `shpilka09_low_rank_nonuniqueness_witness` | thm | L3400 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `GenProdGate` | ind | L88 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_thm2_3_gen_zero_rank_bound` | thm | L597 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_thm3_2_canonical_partition_exists` | thm | L1147 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_thm3_6_kappa_distant_unique` | thm | L1497 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_cor3_7_subspace_uniqueness` | thm | L1936 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_thm4_18_codim1_gluing_unique` | thm | L2289 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_gen_expansion_bound` | thm | L2372 | `propext`, `Classical.choice`, `Quot.sound` |
| `KarninShpilka09BoundedDepth3ReconstructCore` | `ks09_expansion_witness_3_7_4` | thm | L2405 | `propext` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_thm1_8_uniqueness_of_rank_bound` | thm | L284 | `propext`, `Classical.choice`, `Quot.sound` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_thmA_1_brill_necessity_all_deg` | thm | L672 | `propext`, `Classical.choice`, `Quot.sound` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_thmA_1_brill_deg2_iff` | thm | L752 | `propext`, `Classical.choice`, `Quot.sound` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_corB_5_elementary_flats` | thm | L1613 | `propext`, `Classical.choice`, `Quot.sound` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_claimC_4_reconstructor_exact` | thm | L2152 | `propext`, `Classical.choice`, `Quot.sound` |
| `Sinha16RealDepth3BrillReconstructTheorem` | `sinha16_sec4_project_reconstruct_lift` | thm | L2274 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3CircuitReconstructionAtlas` | `ss12_blackbox_verifies_depth3_reconstruction` | thm | L165 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3CircuitReconstructionAtlas` | `depth3_reconstruction_three_paper_synthesis` | thm | L221 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.7 `GCTBIP19` (26 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `BurgisserIkenmeyerFundInvCore` | `evalDesign_eq_sum_evalBasis` | thm | L727 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerFundInvCore` | `hookDesign_borderRank_lb_of_eval_ne_zero` | thm | L1152 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerFundInvCore` | `even_hookKappa_of_mod_four_eq_three` | thm | L2611 | `propext`, `Quot.sound` |
| `BurgisserIkenmeyerFundInvCore` | `eval_obstructionPoly_hookDesign_matMul_eq_zero_of_mod_four_eq_three` | thm | L2812 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerFundInvCore` | `eval_obstructionPoly_H4_matMul3_eq_zero` | thm | L2829 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerFundInvCore` | `odd_matmul_border_rank_lb_bridge` | thm | L2837 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerHookWitnesses` | `runHookList_H1_eq_four` | thm | L745 | `propext` |
| `BurgisserIkenmeyerHookWitnesses` | `runHookList_H2_eq_56` | thm | L747 | `propext` |
| `BurgisserIkenmeyerHookWitnesses` | `eval_obstructionPoly_H1_matMul2` | thm | L775 | `propext`, `Classical.choice`, `Quot.sound` |
| `BurgisserIkenmeyerHookWitnesses` | `eval_obstructionPoly_H2_matMul3` | thm | L785 | `propext`, `Classical.choice`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `pBox_strict_pos_diff` | thm | L744 | `propext`, `Classical.choice`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `RectKroneckerContext` | ind | L944 | `propext`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `ip17_padding_strict` | thm | L1211 | `propext`, `Classical.choice`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `ip17_block_aligned_rect_positivity` | thm | L1314 | `propext`, `Classical.choice`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `ip17_twoRow_rect_positivity` | thm | L1405 | `propext`, `Classical.choice`, `Quot.sound` |
| `IkenmeyerPanovaRectKroneckerCore` | `ip17_no_rect_kronecker_obstruction` | thm | L1433 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `bip19_padding_nonstrict` | thm | L75 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `hwv_partition_semigroup_over_domain` | thm | L240 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `BIP19OrbitClosureContext` | ind | L293 | `propext` |
| `BIP19NoOccurrenceObstructionsTheorem` | `concreteBIP19OrbitClosureContext` | def | L308 | `propext` |
| `BIP19NoOccurrenceObstructionsTheorem` | `bip19_main_theorem_1_4` | thm | L325 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `bip19_refutes_occurrence_obstruction_conjecture` | thm | L359 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `bip19_and_ip17_unified_padding_hierarchy` | thm | L370 | `propext`, `Classical.choice`, `Quot.sound` |
| `BIP19NoOccurrenceObstructionsTheorem` | `multObstruction_without_occObstruction_witness` | thm | L395 | `propext`, `Classical.choice`, `Quot.sound` |
| `GCTOccurrenceBarrierAndVPVNPAtlas` | `gct_three_paper_barrier_core` | thm | L81 | `propext`, `Classical.choice`, `Quot.sound` |
| `GCTOccurrenceBarrierAndVPVNPAtlas` | `algebraic_gct_nullcone_and_specht_synthesis` | thm | L130 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.8 `CKRST20AlgNat` (22 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `CKRST20FiniteFieldHittingSetEquationCore` | `ckrstFFEqPoly_largeness_card` | thm | L1138 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20FiniteFieldHittingSetEquationCore` | `ckrst20_thm4_1_finite_field_equation` | thm | L1206 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20FiniteFieldHittingSetEquationCore` | `ckrst20_thm1_7_vp_finite_field_equations` | thm | L1253 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20FiniteFieldHittingSetEquationCore` | `ckrst20_thm1_9_vnp_finite_field_equations` | thm | L1279 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20FiniteFieldHittingSetEquationCore` | `exists_galoisField_basis` | thm | L1302 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20FiniteFieldHittingSetEquationCore` | `ckrst20_zmod5_witness` | thm | L1312 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `centralBinom_dvd_lcm_Icc` | thm | L92 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `UnitCoeffSubclass` | def | L253 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `ckrst20_thm4_3_bounded_coeff_equation` | thm | L1060 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `HeintzSchnorrBoxHittingSet` | ind | L1098 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `ckrst20_thm1_6_vp_rat_bounded_coeff_equations` | thm | L1209 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `ckrst20_thm1_8_vnp_rat_bounded_coeff_equations` | thm | L1245 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKRST20BoundedCoeffCRTEquationCore` | `ckrst20_rat_deg2_witness` | thm | L1280 | `propext`, `Classical.choice`, `Quot.sound` |
| `KRST22RSDesignVNPSuccinctKIGenerator` | `rsMonomialBits_injective` | thm | L1064 | `propext`, `Classical.choice`, `Quot.sound` |
| `KRST22RSDesignVNPSuccinctKIGenerator` | `rsMonomialDesign_isNWDesign` | thm | L1085 | `propext`, `Classical.choice`, `Quot.sound` |
| `KRST22RSDesignVNPSuccinctKIGenerator` | `coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint` | thm | L1096 | `propext`, `Classical.choice`, `Quot.sound` |
| `KRST22RSDesignVNPSuccinctKIGenerator` | `vnpSuccinctKITruncPoly_has_vnp_witness` | thm | L1280 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `krst22_thm5_8_vnp_equation_circuit_lb` | thm | L160 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `krst22_thm5_8_arithDAG_vnp_equation_lb` | thm | L202 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `vnpSuccinctKIAlgebraicPRG` | def | L232 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs` | thm | L299 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicNaturalProofExistenceVsVNPHardnessTheorem` | `ckrst20_krst22_existence_vs_vnp_barrier_dichotomy` | thm | L341 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.9 `QAC0Ancilla` (25 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `QAC0CircuitParityAndNekomataCore` | `QACCircuit` | ind | L805 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0CircuitParityAndNekomataCore` | `qac_r_tensor_normal_form` | thm | L961 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0CircuitParityAndNekomataCore` | `nekomataParityCircuit_spec` | thm | L2630 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0CircuitParityAndNekomataCore` | `rosenthal21_thm31_nekomata_to_clean_parity` | thm | L2951 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0CircuitParityAndNekomataCore` | `rosenthal21_thm31_exact` | thm | L3220 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `ffghz06_clean_depth_ancilla_lb` | thm | L557 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `ffghz06_robust_depth_lb` | thm | L676 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `rosenthal21_thm15_fidelity_ceiling` | thm | L1481 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `rosenthal21_cor16_arbitrary_depth_sqrt_lb` | thm | L1519 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `rosenthal21_thm17_depth2_dichotomy` | thm | L2105 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `rosenthal21_thm11_cor12_approx_parity_ub` | thm | L2718 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `glss15_thm48_read_r_concentration` | thm | L3104 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0RosenthalDepthAndGateBoundsTheorem` | `rosenthal21_thm14_mostly_classical_ub` | thm | L3245 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_cor33_cz_approx` | thm | L1599 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_thm43_cor44_worst_case_ancilla_lb` | thm | L2060 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_thm46_avg_case_fourier_tail` | thm | L2103 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_thm410_classical_postprocessing` | thm | L2224 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_thm52_cor53_parity_bootstrap` | thm | L2374 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `adoy25_cor62_thm64_nekomata_pauli_deg_lb` | thm | L2515 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `slote24_thm4_ancilla_free_lightcone_parity_corr` | thm | L2679 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `slote24_thm10_cor11_indist_blocks_approx_deg` | thm | L2799 | `propext`, `Classical.choice`, `Quot.sound` |
| `ADOYPauliDegreeAndAncillaLowerBoundCore` | `slote24_thm13_nosignaling_dt_depth` | thm | L2915 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0ParityAncillaLowerBoundAtlas` | `qac0_ffghz06_and_rosenthal21_core_atlas` | thm | L149 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0ParityAncillaLowerBoundAtlas` | `qac0_adoy25_and_slote24_pauli_ancilla_atlas` | thm | L227 | `propext`, `Classical.choice`, `Quot.sound` |
| `QAC0ParityAncillaLowerBoundAtlas` | `qac0_cross_quantum_circuit_and_proof_atlas` | thm | L297 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.10 `Sherstov13Robust` (20 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `RobustParityMaclaurinCore` | `robustParityTruncPoly_eval` | thm | L743 | `propext`, `Classical.choice`, `Quot.sound` |
| `RobustParityMaclaurinCore` | `robustParityTruncPoly_error_le` | thm | L811 | `propext`, `Classical.choice`, `Quot.sound` |
| `RobustParityMaclaurinCore` | `theorem_3_2_robust_parity_poly` | thm | L964 | `propext`, `Classical.choice`, `Quot.sound` |
| `RobustParityMaclaurinCore` | `robustParityPoly_one_third_cube_exp_error` | thm | L1018 | `propext`, `Classical.choice`, `Quot.sound` |
| `MarkovBoundedPolyHomogeneousCore` | `lemma_4_1_poly_l1_bound` | thm | L644 | `propext`, `Classical.choice`, `Quot.sound` |
| `MarkovBoundedPolyHomogeneousCore` | `mlExt_cube_max_bound` | thm | L955 | `propext`, `Classical.choice`, `Quot.sound` |
| `MarkovBoundedPolyHomogeneousCore` | `homogPart` | def | L973 | `propext`, `Classical.choice`, `Quot.sound` |
| `MarkovBoundedPolyHomogeneousCore` | `sum_homogPart_eq` | thm | L1029 | `propext`, `Classical.choice`, `Quot.sound` |
| `MarkovBoundedPolyHomogeneousCore` | `theorem_4_2_homogPart_bound` | thm | L1058 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `theorem_5_1_boolean_error_cancellation` | thm | L665 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `theorem_5_2_real_error_cancellation` | thm | L1115 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `theorem_6_1_boolean_cancellation` | thm | L1407 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `fejerStepCore` | def | L1599 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `theorem_6_2_robust_bounded_poly` | thm | L2371 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `theorem_1_1_robust_bounded_poly_one_third` | thm | L2432 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `cubicAmpPoly_iter2_bound` | thm | L2466 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `approxDeg_compBlock_one_third_le` | thm | L2585 | `propext`, `Classical.choice`, `Quot.sound` |
| `CoordinatedErrorCancellationCore` | `approxDeg_compBlock_general_le` | thm | L2711 | `propext`, `Classical.choice`, `Quot.sound` |
| `RobustApproxDegreeCompositionAtlas` | `approxDeg_rat_compBlock_one_third_le` | thm | L191 | `propext`, `Classical.choice`, `Quot.sound` |
| `RobustApproxDegreeCompositionAtlas` | `robust_parity_concrete_n1` | thm | L204 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.11 `ABKRT21ApproxDeg` (26 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `SpectralSensitivityAdv1EquivCore` | `spectralSens` | def | L771 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `koutsoupias_eq_spectralSens` | thm | L1009 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `adv1_and_adv1PM_eq_spectralSens` | thm | L1255 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `swa1_eq_spectralSens` | thm | L1335 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `abkrt21_thm28_spectral_adv1_equiv` | thm | L2252 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `abkrt21_thm29_adv1_composition` | thm | L2747 | `propext`, `Classical.choice`, `Quot.sound` |
| `SpectralSensitivityAdv1EquivCore` | `abkrt21_lem32_spectralSens_le_sqrt_s0_s1` | thm | L2802 | `propext`, `Classical.choice`, `Quot.sound` |
| `HadamardSchurGamma2ApproxDegCore` | `abkrt21_lem19_spectralSens_le_Bq` | thm | L682 | `propext`, `Classical.choice`, `Quot.sound` |
| `HadamardSchurGamma2ApproxDegCore` | `abkrt21_lem24_toeplitz_ST_factorization` | thm | L1139 | `propext`, `Classical.choice`, `Quot.sound` |
| `HadamardSchurGamma2ApproxDegCore` | `abkrt21_thm18_optimal_lambda_le_approxDeg` | thm | L1377 | `propext`, `Classical.choice`, `Quot.sound` |
| `HadamardSchurGamma2ApproxDegCore` | `abkrt21_thm18_one_third` | thm | L1386 | `propext`, `Classical.choice`, `Quot.sound` |
| `HadamardSchurGamma2ApproxDegCore` | `abkrt21_thm10_lambda_le_deg` | thm | L1426 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `huang_exactDeg_le_spectralSens_sq` | thm | L723 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_thm17_s13r_tensor` | thm | L1418 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_thm4_deg_le_9_approxDeg_sq` | thm | L1535 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_quartic_det_vs_bunThaler` | thm | L1617 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_quartic_det_vs_q2` | thm | L1651 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_lem27_ro_deg_eq_n` | thm | L1835 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_thm6_ro_approxDeg_lower` | thm | L1854 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `nonReadOnce_cancellation_counterexample` | thm | L1966 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `tal13_exactDeg_compBlock` | thm | L1982 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_prop33_deg_le_s0_s1` | thm | L2321 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ApproxDegQuarticAndReadOnceCore` | `abkrt21_deg_le_s0_s1` | thm | L2370 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_thm6_readOnce_reichardt_theta_sqrt` | thm | L283 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_quartic_lifted_cc_bridge` | thm | L330 | `propext`, `Classical.choice`, `Quot.sound` |
| `ABKRT21ResidualAndCompositionAtlas` | `abkrt21_composed_measures_bridge` | thm | L339 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.12 `OneWayQFA` (23 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `OneWayQuantumAutomataCore` | `OneWayQFA` | ind | L1057 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `acceptance_probability` | def | L1263 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `singletonFalse_in_mm1qfa` | thm | L2946 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `singletonFalse_not_in_mo1qfa` | thm | L3003 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `endsWithTrue_in_mixed1qfa` | thm | L3010 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `endsWithTrue_not_in_mm1qfa` | thm | L3029 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumAutomataCore` | `oneway_qfa_strict_hierarchy` | thm | L3488 | `propext`, `Classical.choice`, `Quot.sound` |
| `MO1QFAGroupAndSuccinctnessCore` | `mo1qfa_modLang_succinct` | thm | L1141 | `propext`, `Classical.choice`, `Quot.sound` |
| `MO1QFAGroupAndSuccinctnessCore` | `coset_dobrushin_l1_contraction` | thm | L1693 | `propext`, `Classical.choice`, `Quot.sound` |
| `MO1QFAGroupAndSuccinctnessCore` | `pfa_modLang_isolated_card_ge` | thm | L1805 | `propext`, `Classical.choice`, `Quot.sound` |
| `MO1QFAGroupAndSuccinctnessCore` | `mo1qfa_exponential_succinctness_separation` | thm | L2418 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAClosureAndForbiddenTheorem` | `mm1qfa_strict_subset_mixed1qfa` | thm | L119 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAClosureAndForbiddenTheorem` | `po_cond_necessary` | thm | L2649 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAClosureAndForbiddenTheorem` | `po_min` | thm | L2738 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAClosureAndForbiddenTheorem` | `inter_po` | thm | L2831 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAClosureAndForbiddenTheorem` | `po_int` | thm | L2862 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAPiecewiseTestableTheorem` | `PiecewiseTestable` | ind | L68 | none (`#[]`) |
| `MM1QFAPiecewiseTestableTheorem` | `partial_subword_posAmp` | thm | L1137 | `propext`, `Classical.choice`, `Quot.sound` |
| `MM1QFAPiecewiseTestableTheorem` | `piecewise_testable_in_mm1qfa` | thm | L2091 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_hierarchy_and_thresholds` | thm | L100 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_succinctness_vs_rabin63_and_groups` | thm | L132 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_mm_closure_and_piecewise_testable` | thm | L189 | `propext`, `Classical.choice`, `Quot.sound` |
| `OneWayQuantumFiniteAutomataAtlas` | `oneway_qfa_grand_unification` | thm | L320 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.13 `CJSW24Refuters` (22 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `ConstantSizeListRefuterCore` | `OracleProg` | ind | L351 | none (`#[]`) |
| `ConstantSizeListRefuterCore` | `cjsw24_lemma52_p` | thm | L2542 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `cjsw24_lemma52_bpp_pseudodet` | thm | L2585 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `cjsw24_lemma52_zpp_pseudodet` | thm | L2608 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `constSize_bpp_list_refuter_weak_single` | thm | L2637 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `lemma52_pseudodet_necessity_sharpness` | thm | L2683 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `alg2Run_refutes_direct` | thm | L2876 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `alg2_polyTimeFn` | thm | L3282 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `alg2_pseudodet_bpp` | thm | L3316 | `propext`, `Classical.choice`, `Quot.sound` |
| `ConstantSizeListRefuterCore` | `alg2_pseudodet_zpp` | thm | L3382 | `propext`, `Classical.choice`, `Quot.sound` |
| `QuantifierClosedAndPHConstructiveSepCore` | `classOfRefuter` | def | L94 | `propext`, `Classical.choice`, `Quot.sound` |
| `QuantifierClosedAndPHConstructiveSepCore` | `cjsw24_thm53_quantifier_closed_constructive_sep` | thm | L511 | `propext`, `Classical.choice`, `Quot.sound` |
| `QuantifierClosedAndPHConstructiveSepCore` | `inBPP_subset_inSigmaK2` | thm | L2753 | `propext`, `Classical.choice`, `Quot.sound` |
| `QuantifierClosedAndPHConstructiveSepCore` | `cjsw24_cor54_constructive_sep` | thm | L3100 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `dsrNineCand_hasRefuter` | thm | L784 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `cjsw24_thm55_dsr_constructive_sep` | thm | L998 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `cjsw24_cor56_ph_constructive_sep` | thm | L1385 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `inBPP_subset_inMA` | thm | L1738 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `inMA_subset_inPP` | thm | L1788 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `cjsw24_thm57_pp_constructive_sep` | thm | L3031 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `valiant_vazirani_isolation` | thm | L3168 | `propext`, `Classical.choice`, `Quot.sound` |
| `CountingAndParityConstructiveSepTheorem` | `cjsw24_thm58_parityP_constructive_sep` | thm | L3444 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.14 `RS21KTMeta` (26 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `ParallelCryptoAndKTComplexityCore` | `pcmd_correct` | thm | L976 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParallelCryptoAndKTComplexityCore` | `pcmd_uniform_preimage_bijection` | thm | L1035 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParallelCryptoAndKTComplexityCore` | `one_add_strictlyUpper_det` | thm | L1198 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParallelCryptoAndKTComplexityCore` | `ClockedParityBP` | ind | L1293 | none (`#[]`) |
| `ParallelCryptoAndKTComplexityCore` | `RAMUniversalMachine` | ind | L1443 | none (`#[]`) |
| `ParallelCryptoAndKTComplexityCore` | `kt_typical_time_bound` | thm | L1703 | `propext`, `Classical.choice`, `Quot.sound` |
| `ParallelCryptoAndKTComplexityCore` | `kt_vs_levin_kt_exponential_gap` | thm | L1742 | `propext`, `Classical.choice`, `Quot.sound` |
| `KTParallelOneWayFunctionTheorem` | `pcmdBlock_shannon_entropy_exact` | thm | L453 | `propext`, `Classical.choice`, `Quot.sound` |
| `KTParallelOneWayFunctionTheorem` | `pcmdBlock_owf_inverter_reduction` | thm | L516 | `propext`, `Classical.choice`, `Quot.sound` |
| `KTParallelOneWayFunctionTheorem` | `ParallelCryptoEightWayContext` | ind | L1370 | none (`#[]`) |
| `KTParallelOneWayFunctionTheorem` | `rs21_eight_way_parallel_crypto_kt_equivalence` | thm | L1398 | none (`#[]`) |
| `KTParallelOneWayFunctionTheorem` | `parallelCryptoEightWayContext_nonvacuous` | thm | L1433 | none (`#[]`) |
| `KTParallelOneWayFunctionTheorem` | `pcmd_one_sided_reduction_theorem` | thm | L1597 | `propext`, `Classical.choice`, `Quot.sound` |
| `KTParallelOneWayFunctionTheorem` | `ZeroErrorMetaRobustnessContext` | ind | L1652 | none (`#[]`) |
| `KTParallelOneWayFunctionTheorem` | `rs21_zero_error_meta_complexity_robustness` | thm | L1668 | none (`#[]`) |
| `KTParallelOneWayFunctionTheorem` | `mcsp_stack_program_owf_domination` | thm | L1687 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `itrMCSP_diagonalization_stage_extension` | thm | L420 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `mcsp_half_vs_quarter_threshold_gap` | thm | L628 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `ktTilde_eq_fixedPointOracle` | thm | L873 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `vf_oracle_inverts_aux_owf` | thm | L1101 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `vf_oracle_no_natural_proofs` | thm | L1226 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `robust_conp_turing_gapminkt_barrier` | thm | L1416 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `robust_ppoly_gapminkt_func_barrier` | thm | L1521 | `propext`, `Classical.choice`, `Quot.sound` |
| `MetaComplexityRelativizationOracleCore` | `robust_ppoly_gapminkt_perm_barrier` | thm | L1638 | `propext`, `Classical.choice`, `Quot.sound` |
| `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_mcsp_padding_and_shannon_bridge` | thm | L230 | `propext`, `Classical.choice`, `Quot.sound` |
| `RenSanthanamMetaComplexityBarrierAtlas` | `ren_santhanam_cmd_mcsp_concrete_instantiation` | thm | L246 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.15 `HZ18RLHSG` (22 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `HZ18ROBPProgressSetCore` | `exists_hit_doubling_band` | thm | L587 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18ROBPProgressSetCore` | `hz18_lemma2_1_progress_set` | thm | L842 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18ROBPProgressSetCore` | `hz18_lemma2_1_unique_accept` | thm | L1023 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18ROBPProgressSetCore` | `r_le_four_no_progress_counterexample` | thm | L1057 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18ROBPProgressSetCore` | `widened_band_union_bound_fails` | thm | L1098 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `hz18_claim2_2_hsg_correct` | thm | L518 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `hz18_generic_hsg_theorem` | thm | L1134 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `aks87CubeWalkHitter_isHitter` | thm | L1265 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `hz18_nisan_endpoint_hsg` | thm | L1405 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `hz18_nz_optimal_polylog_hsg` | thm | L1471 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18HitterComposedHSGTheorem` | `hz18_thm2_3_armoni_interpolation` | thm | L1558 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `cor3_2_block_hsg_simulation` | thm | L607 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `cor3_2_nd_bit_bound` | thm | L801 | `propext`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `cor4_1_threshold_digraph_path_iff` | thm | L1017 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `HZ18SmallSuccessRLSchedule` | ind | L1180 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `cor4_1_small_success_rl_in_dspace` | thm | L1244 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `hz18_matches_saks_zhou_at_double_exp_eps` | thm | L1339 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `hz18_recovers_savitch_at_exp_eps` | thm | L1360 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `hz18_exponentially_beats_saks_zhou` | thm | L1417 | `propext`, `Classical.choice`, `Quot.sound` |
| `HZ18SmallSuccessRLSpaceCore` | `hz18_one_sided_hsg_vs_wprg_contrast` | thm | L1477 | `propext`, `Classical.choice`, `Quot.sound` |
| `SmallSuccessRLHittingSetAtlas` | `hz18_progress_sets_and_optimal_hsg_pillar` | thm | L111 | `propext`, `Classical.choice`, `Quot.sound` |
| `SmallSuccessRLHittingSetAtlas` | `hz18_small_success_rl_space_pillar` | thm | L207 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.16 `CLSPPADPLS` (27 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `FGHSBicubic2DKKTHardnessCore` | `PreprocEoLInstance` | ind | L88 | none (`#[]`) |
| `FGHSBicubic2DKKTHardnessCore` | `PreprocIterInstance` | ind | L162 | none (`#[]`) |
| `FGHSBicubic2DKKTHardnessCore` | `fghsKKTInstance` | def | L3415 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHSBicubic2DKKTHardnessCore` | `fghsKKTInstance_promise` | thm | L3424 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHSBicubic2DKKTHardnessCore` | `fghs_either_solution_to_2d_kkt_promise` | thm | L3437 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `gd_descent_lemma` | thm | L190 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `GDLocalSearchInstance` | ind | L238 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `fghs_either_solution_to_gd_local_search` | thm | L542 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `ContinuousLocalOptInstance` | ind | L557 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `fghs_either_solution_to_continuous_local_opt` | thm | L681 | `propext`, `Classical.choice`, `Quot.sound` |
| `ProjectedGDAndContinuousLocalOptCore` | `continuousLocalOpt_to_eol` | thm | L3440 | `propext`, `Classical.choice`, `Quot.sound` |
| `RevResAndEOPLDualityCore` | `RevResProof` | ind | L333 | none (`#[]`) |
| `RevResAndEOPLDualityCore` | `RevResTProof` | ind | L350 | `propext` |
| `RevResAndEOPLDualityCore` | `revRes_sound` | thm | L367 | `propext`, `Classical.choice`, `Quot.sound` |
| `RevResAndEOPLDualityCore` | `revRes_to_eopl` | thm | L1694 | `propext`, `Classical.choice`, `Quot.sound` |
| `RevResAndEOPLDualityCore` | `revResT_to_sopl` | thm | L2094 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `fp_strict_subset_cls` | thm | L742 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `cls_strict_subset_ppad` | thm | L748 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `cls_strict_subset_pls` | thm | L754 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `fghs_continuous_local_opt_cls_bridge` | thm | L766 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `eopl_dt_to_revRes` | thm | L899 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `fip_implies_fdp` | thm | L2425 | `propext`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `revRes_iff_eopl_duality` | thm | L2458 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLSEqualsPPADInterPLSTheorem` | `pv1_eopl_cls_bounded_arith_bridge` | thm | L2498 | `propext`, `Classical.choice`, `Quot.sound` |
| `TFNPIntersectionsRevResAndCLSAtlas` | `continuous_cls_and_query_diamond_atlas` | thm | L104 | `propext`, `Classical.choice`, `Quot.sound` |
| `TFNPIntersectionsRevResAndCLSAtlas` | `revRes_eopl_fdp_proof_duality_atlas` | thm | L154 | `propext`, `Classical.choice`, `Quot.sound` |
| `TFNPIntersectionsRevResAndCLSAtlas` | `tfnp_pentagram_bounded_arith_and_cake_atlas` | thm | L211 | `propext`, `Classical.choice`, `Quot.sound` |
