# Artifact Map for `circuit-tensor-compilation-lower-bounds`

*Authored by an AI agent acting on joshlf's behalf.*

- **Public Repository & Pinned Commit:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) at commit `4bade41b735e08e18de8142ab70ad26d66c845bf` (`0/60` source drift vs. the working source tree; `60/60` non-synthetic Lake build-trace text-hash and `.olean` content-hash matches).
- **Scope:** `15` clusters (`60` compiled Lean 4.34.0 modules across `4` tracks): `108,248` POSIX `wc -l` lines (`108,249` physical lines, as `PNP/FGHK16ExplicitDisperserAndSharpnessTheorem.lean` [`2,280` / `2,281`] lacks a trailing newline), `92,680` logical lines outside comments (`LLoC`), `17,812` raw `moduleData.constNames` (`17,807` cluster-owned declarations under `env.getModuleIdxFor?`, deducting `5` cross-module compiler-generated equational lemmas: four `B2Op.eval.eq_*` in `Paul77CircuitLBAndSharpnessTheorem` and `Fin.castAdd.eq_1` in `AFTExplicitOrderThreeTensorRank`), `14,735` exported owned declarations, `4,310` zero-axiom `#[]` (`24.20%`), `12,141` choice-free (`68.18%`), `5,666` uses-choice (`31.82%`), `17,675` computable (`99.26%`; `36/60` modules `100%` computable), `132` `noncomputable` (`115` exported + `17` private across `24/60` modules), `26/60` (`43.33%`) zero direct `import Mathlib.*` modules, `0` `sorry`s, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, and `313,574,160` bytes (`299.05` MiB) precompiled `.olean` artifacts.
- **Audit Convention:** All counts, line anchors (`L<n>`), kinds, and axiom sets in §§1–5 and §8 were computed natively inside Lean 4.34.0 `CoreM` (`Lean.collectAxioms`, `!Lean.isNoncomputable`, `env.getModuleIdxFor?`, and `findDeclarationRanges?`, using `selectionRange.pos.line`, the exact 1-based line of each declaration's name in the pinned source file). Every cited claim in `main.tex` and §8 (`310` audited declarations) is owned, exported, free of all §4 flagged constants in its full transitive dependency closure, and not a `type_of%` wrapper.

---

## 1. Cluster and Track Native Lean `CoreM` Summary

| Track / Cluster | Files | `wc -l` | `LLoC` | `Owned` | `Raw` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `ZM` | `.olean` (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `U2FiveN` | 4 | 11,210 | 9,993 | 1,838 | 1,838 | 1,784 | 147 | 913 | 925 | 1,838 | 0 (0/0) | 3/4 | 36.95 |
| `FGHK16` | 4 | 9,102 | 8,013 | 1,401 | 1,401 | 1,280 | 372 | 1,348 | 53 | 1,401 | 0 (0/0) | 4/4 | 24.76 |
| `Paul77` | 4 | 9,810 | 8,832 | 1,512 | 1,516 | 1,421 | 182 | 1,405 | 107 | 1,512 | 0 (0/0) | 4/4 | 30.05 |
| `HazardFree` | 4 | 8,776 | 7,478 | 2,341 | 2,341 | 1,450 | 1,021 | 2,107 | 234 | 2,329 | 12 (12/0) | 3/4 | 23.83 |
| **Track 1 --- Boolean, Unate, and Hazard-Free Circuit Lower Bounds** | **16** | **38,898** | **34,316** | **7,092** | **7,096** | **5,935** | **1,722** | **5,773** | **1,319** | **7,080** | **12 (12/0)** | **14/16** | **115.58** |
| `IPSCollapse` | 4 | 3,269 | 2,492 | 334 | 334 | 323 | 56 | 101 | 233 | 332 | 2 (2/0) | 1/4 | 4.97 |
| `Allender89` | 4 | 3,766 | 2,829 | 776 | 776 | 684 | 299 | 519 | 257 | 776 | 0 (0/0) | 2/4 | 6.35 |
| `MW18` | 4 | 2,709 | 1,721 | 535 | 535 | 524 | 196 | 481 | 54 | 535 | 0 (0/0) | 0/4 | 4.01 |
| `Vino05` | 4 | 10,715 | 9,621 | 1,643 | 1,643 | 1,138 | 404 | 1,104 | 539 | 1,636 | 7 (5/2) | 1/4 | 29.24 |
| **Track 2 --- Threshold, Constant-Depth, and Probabilistic-Class Circuit Lower Bounds** | **16** | **20,459** | **16,663** | **3,288** | **3,288** | **2,669** | **955** | **2,205** | **1,083** | **3,279** | **9 (7/2)** | **4/16** | **44.56** |
| `Raz13Tensor` | 4 | 4,911 | 4,093 | 1,372 | 1,372 | 1,146 | 530 | 885 | 487 | 1,360 | 12 (12/0) | 1/4 | 13.89 |
| `CKSVEsym` | 4 | 5,263 | 4,552 | 628 | 628 | 440 | 79 | 239 | 389 | 608 | 20 (17/3) | 2/4 | 12.11 |
| `TensorMatMul` | 4 | 7,233 | 6,019 | 964 | 965 | 661 | 115 | 498 | 466 | 957 | 7 (7/0) | 1/4 | 24.06 |
| `GR00` | 4 | 5,218 | 4,381 | 728 | 728 | 719 | 166 | 358 | 370 | 717 | 11 (11/0) | 1/4 | 13.18 |
| **Track 3 --- Tensor Rank, Algebraic Formulas and Branching Programs, and Depth-3 Circuits** | **16** | **22,625** | **19,045** | **3,692** | **3,693** | **2,966** | **890** | **1,980** | **1,712** | **3,642** | **50 (47/3)** | **5/16** | **63.24** |
| `SDDCompile` | 4 | 10,385 | 8,955 | 2,244 | 2,244 | 1,770 | 546 | 1,662 | 582 | 2,242 | 2 (2/0) | 1/4 | 35.98 |
| `SS12PIT` | 4 | 6,073 | 4,942 | 627 | 627 | 564 | 151 | 233 | 394 | 589 | 38 (26/12) | 1/4 | 13.29 |
| `SparseFPHP` | 4 | 9,808 | 8,759 | 864 | 864 | 831 | 46 | 288 | 576 | 843 | 21 (21/0) | 1/4 | 26.40 |
| **Track 4 --- Knowledge Compilation, Black-Box Identity Testing, and Sparse Resolution** | **12** | **26,266** | **22,656** | **3,735** | **3,735** | **3,165** | **743** | **2,183** | **1,552** | **3,674** | **61 (49/12)** | **3/12** | **75.67** |
| **Total (15 clusters / 60 modules)** | **60** | **108,248** | **92,680** | **17,807** | **17,812** | **14,735** | **4,310** | **12,141** | **5,666** | **17,675** | **132 (115/17)** | **26/60** | **299.05** |

Raw counts exceed owned counts by `5`: `Paul77CircuitLBAndSharpnessTheorem` re-exports `PNP.NearMaxCircuitAndLinearBounds.B2Op.eval.eq_3`, `PNP.NearMaxCircuitAndLinearBounds.B2Op.eval.eq_2`, `PNP.NearMaxCircuitAndLinearBounds.B2Op.eval.eq_4`, `PNP.NearMaxCircuitAndLinearBounds.B2Op.eval.eq_1`; `AFTExplicitOrderThreeTensorRank` re-exports `Fin.castAdd.eq_1` (compiler-generated equational lemmas whose owning module under `env.getModuleIdxFor?` lies outside the cluster).
POSIX `wc -l` and physical line counts differ by one because `PNP/FGHK16ExplicitDisperserAndSharpnessTheorem.lean` (`2,280` / `2,281`) lacks a trailing newline.

## 2. Complete 60-Module Native Lean `CoreM` Audit Table

| No. | Cluster | Module (`PNP/`) | `wc -l` | `LLoC` | `Owned` | `Raw` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `thm` | `def` | Mathlib imports | `.olean` bytes | Excl. |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|
| 1 | `U2FiveN` | `KMixedStronglyTwoDepCore` | 3,401 | 2,990 | 606 | 606 | 567 | 83 | 306 | 300 | 606 | 0 (0/0) | 533 | 73 | 2 | 12,198,856 | 0 |
| 2 | `U2FiveN` | `LachishRaz45nUnateGateElimCore` | 3,497 | 3,177 | 582 | 582 | 570 | 44 | 324 | 258 | 582 | 0 (0/0) | 552 | 30 | 0 | 12,125,152 | 0 |
| 3 | `U2FiveN` | `IwamaMorizumi5nUnateLBTheorem` | 3,491 | 3,227 | 574 | 574 | 574 | 6 | 237 | 337 | 574 | 0 (0/0) | 561 | 9 | 0 | 13,474,056 | 0 |
| 4 | `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | 821 | 599 | 76 | 76 | 73 | 14 | 46 | 30 | 76 | 0 (0/0) | 59 | 17 | 0 | 944,088 | 3 |
| 5 | `FGHK16` | `FGHK16QuadSubstAndCircuitCore` | 3,080 | 2,705 | 532 | 532 | 524 | 232 | 526 | 6 | 532 | 0 (0/0) | 348 | 163 | 0 | 7,607,760 | 0 |
| 6 | `FGHK16` | `FGHK16GateElimPotentialCore` | 3,365 | 3,073 | 463 | 463 | 449 | 58 | 443 | 20 | 463 | 0 (0/0) | 417 | 46 | 0 | 10,816,424 | 0 |
| 7 | `FGHK16` | `FGHK16ExplicitDisperserAndSharpnessTheorem` | 2,280 | 2,000 | 394 | 394 | 295 | 79 | 375 | 19 | 394 | 0 (0/0) | 334 | 60 | 0 | 7,375,808 | 0 |
| 8 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | 377 | 235 | 12 | 12 | 12 | 3 | 4 | 8 | 12 | 0 (0/0) | 9 | 3 | 0 | 161,160 | 3 |
| 9 | `Paul77` | `Paul77FullBasisCircuitCore` | 3,314 | 2,889 | 523 | 523 | 514 | 89 | 490 | 33 | 523 | 0 (0/0) | 471 | 52 | 0 | 9,417,800 | 0 |
| 10 | `Paul77` | `Paul77StorageAccessAndGateElimCore` | 3,300 | 3,097 | 549 | 549 | 528 | 42 | 520 | 29 | 549 | 0 (0/0) | 506 | 43 | 0 | 12,370,584 | 0 |
| 11 | `Paul77` | `Paul77CircuitLBAndSharpnessTheorem` | 2,888 | 2,651 | 434 | 438 | 373 | 51 | 395 | 39 | 434 | 0 (0/0) | 405 | 29 | 0 | 9,589,544 | 0 |
| 12 | `Paul77` | `FullBasisCircuitLBPaul77Atlas` | 308 | 195 | 6 | 6 | 6 | 0 | 0 | 6 | 6 | 0 (0/0) | 6 | 0 | 0 | 128,568 | 2 |
| 13 | `HazardFree` | `HazardFreeCircuitCore` | 3,497 | 2,933 | 1,137 | 1,137 | 725 | 532 | 1,057 | 80 | 1,129 | 8 (8/0) | 715 | 399 | 0 | 10,495,968 | 0 |
| 14 | `HazardFree` | `HazardDerivativeMonotoneBridge` | 2,614 | 2,288 | 707 | 707 | 345 | 220 | 644 | 63 | 704 | 3 (3/0) | 475 | 227 | 4 | 7,944,184 | 0 |
| 15 | `HazardFree` | `KBitHazardFreeMuxCompiler` | 1,414 | 1,222 | 321 | 321 | 251 | 218 | 298 | 23 | 321 | 0 (0/0) | 178 | 132 | 0 | 3,847,440 | 0 |
| 16 | `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | 1,251 | 1,035 | 176 | 176 | 129 | 51 | 108 | 68 | 175 | 1 (1/0) | 107 | 66 | 0 | 2,695,384 | 2 |
| 17 | `IPSCollapse` | `IPSGeneralizedMonotoneCore` | 692 | 497 | 100 | 100 | 97 | 13 | 16 | 84 | 100 | 0 (0/0) | 66 | 31 | 1 | 733,760 | 0 |
| 18 | `IPSCollapse` | `IPSRandomRestrictionCore` | 957 | 770 | 116 | 116 | 108 | 40 | 68 | 48 | 116 | 0 (0/0) | 83 | 28 | 1 | 1,476,520 | 0 |
| 19 | `IPSCollapse` | `IPSProcedureAProbabilistic` | 1,130 | 916 | 102 | 102 | 102 | 3 | 17 | 85 | 100 | 2 (2/0) | 86 | 16 | 8 | 2,814,984 | 0 |
| 20 | `IPSCollapse` | `IPSLayerCollapseDischarge` | 490 | 309 | 16 | 16 | 16 | 0 | 0 | 16 | 16 | 0 (0/0) | 15 | 1 | 0 | 186,384 | 4 |
| 21 | `Allender89` | `Allender89ProbGF2PolyAndParityCore` | 1,353 | 1,000 | 353 | 353 | 323 | 162 | 238 | 115 | 353 | 0 (0/0) | 213 | 127 | 7 | 2,268,928 | 0 |
| 22 | `Allender89` | `Allender89Depth3ThresholdCollapseCore` | 1,117 | 885 | 256 | 256 | 222 | 108 | 177 | 79 | 256 | 0 (0/0) | 156 | 88 | 1 | 2,292,168 | 0 |
| 23 | `Allender89` | `Allender89QuasipolyTC0AndSharpnessTheorem` | 766 | 573 | 124 | 124 | 102 | 21 | 70 | 54 | 124 | 0 (0/0) | 94 | 27 | 0 | 1,484,208 | 0 |
| 24 | `Allender89` | `Depth3ThresholdAC0Allender89Atlas` | 530 | 371 | 43 | 43 | 37 | 8 | 34 | 9 | 43 | 0 (0/0) | 35 | 8 | 0 | 608,416 | 1 |
| 25 | `MW18` | `MW18EasyWitnessForNPAndNQPCore` | 987 | 641 | 243 | 243 | 237 | 84 | 216 | 27 | 243 | 0 (0/0) | 141 | 87 | 7 | 1,746,760 | 0 |
| 26 | `MW18` | `MW18NQPNotInACC0AndCircuitSATCore` | 883 | 569 | 246 | 246 | 241 | 96 | 231 | 15 | 246 | 0 (0/0) | 101 | 124 | 5 | 1,742,304 | 0 |
| 27 | `MW18` | `MW18SharpnessHierarchyAndWitnessTheorem` | 401 | 226 | 39 | 39 | 39 | 15 | 33 | 6 | 39 | 0 (0/0) | 27 | 12 | 4 | 497,984 | 0 |
| 28 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | 438 | 285 | 7 | 7 | 7 | 1 | 1 | 6 | 7 | 0 (0/0) | 6 | 1 | 2 | 215,936 | 5 |
| 29 | `Vino05` | `Vino05PPAndMACircuitCore` | 3,474 | 2,992 | 683 | 683 | 577 | 225 | 467 | 216 | 683 | 0 (0/0) | 498 | 176 | 12 | 8,339,480 | 0 |
| 30 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | 3,495 | 3,186 | 536 | 536 | 326 | 129 | 341 | 195 | 529 | 7 (5/2) | 450 | 86 | 4 | 9,891,744 | 0 |
| 31 | `Vino05` | `Vino05PPFixedPolyLBAndSharpnessTheorem` | 3,491 | 3,290 | 414 | 414 | 225 | 50 | 293 | 121 | 414 | 0 (0/0) | 362 | 52 | 3 | 12,301,216 | 0 |
| 32 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | 255 | 153 | 10 | 10 | 10 | 0 | 3 | 7 | 10 | 0 (0/0) | 10 | 0 | 0 | 123,464 | 4 |
| 33 | `Raz13Tensor` | `ArithmeticFormulaCentroidBalancingCore` | 1,037 | 820 | 481 | 481 | 414 | 299 | 381 | 100 | 480 | 1 (1/0) | 314 | 151 | 6 | 5,155,856 | 0 |
| 34 | `Raz13Tensor` | `FormulaHomogenizationAndSetMultilitCore` | 1,701 | 1,456 | 522 | 522 | 476 | 168 | 362 | 160 | 518 | 4 (4/0) | 348 | 160 | 4 | 4,796,336 | 0 |
| 35 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | 1,609 | 1,413 | 263 | 263 | 184 | 9 | 58 | 205 | 256 | 7 (7/0) | 169 | 86 | 4 | 3,455,208 | 0 |
| 36 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | 564 | 404 | 106 | 106 | 72 | 54 | 84 | 22 | 106 | 0 (0/0) | 80 | 26 | 0 | 1,157,576 | 4 |
| 37 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | 1,947 | 1,721 | 149 | 149 | 100 | 3 | 36 | 113 | 140 | 9 (6/3) | 136 | 13 | 21 | 5,175,208 | 0 |
| 38 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | 1,224 | 1,055 | 275 | 275 | 196 | 66 | 147 | 128 | 269 | 6 (6/0) | 150 | 114 | 0 | 3,241,208 | 0 |
| 39 | `CKSVEsym` | `CKSVUnlayeredValiantCutLB` | 1,513 | 1,376 | 182 | 182 | 122 | 10 | 47 | 135 | 179 | 3 (3/0) | 119 | 57 | 1 | 3,443,680 | 0 |
| 40 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | 579 | 400 | 22 | 22 | 22 | 0 | 9 | 13 | 20 | 2 (2/0) | 20 | 2 | 0 | 834,992 | 4 |
| 41 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | 3,443 | 2,921 | 558 | 559 | 449 | 60 | 288 | 270 | 556 | 2 (2/0) | 445 | 104 | 5 | 12,452,992 | 4 |
| 42 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | 1,872 | 1,645 | 112 | 112 | 96 | 5 | 28 | 84 | 107 | 5 (5/0) | 94 | 18 | 13 | 4,179,480 | 0 |
| 43 | `TensorMatMul` | `LandsbergThreeNSquaredMatMulLB` | 1,663 | 1,325 | 289 | 289 | 111 | 50 | 182 | 107 | 289 | 0 (0/0) | 219 | 70 | 11 | 7,924,064 | 0 |
| 44 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | 255 | 128 | 5 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | 5 | 0 | 0 | 674,400 | 5 |
| 45 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | 923 | 708 | 149 | 149 | 149 | 54 | 77 | 72 | 144 | 5 (5/0) | 86 | 54 | 8 | 1,573,736 | 0 |
| 46 | `GR00` | `GR00SmolenskyTailAndExponentialLBCore` | 2,689 | 2,408 | 307 | 307 | 307 | 29 | 97 | 210 | 303 | 4 (4/0) | 262 | 42 | 5 | 8,762,016 | 0 |
| 47 | `GR00` | `GR00BenOrSharpnessAndWitnessTheorem` | 713 | 551 | 131 | 131 | 131 | 50 | 77 | 54 | 129 | 2 (2/0) | 75 | 47 | 2 | 1,529,016 | 0 |
| 48 | `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | 893 | 714 | 141 | 141 | 132 | 33 | 107 | 34 | 141 | 0 (0/0) | 122 | 19 | 0 | 1,957,112 | 2 |
| 49 | `SDDCompile` | `DM02KnowledgeCompilationMapCore` | 3,491 | 2,989 | 860 | 860 | 646 | 249 | 630 | 230 | 860 | 0 (0/0) | 626 | 219 | 11 | 12,547,520 | 0 |
| 50 | `SDDCompile` | `XCD12SDDCanonicityAndApplyCore` | 3,492 | 3,072 | 737 | 737 | 584 | 223 | 548 | 189 | 737 | 0 (0/0) | 497 | 219 | 10 | 12,962,120 | 0 |
| 51 | `SDDCompile` | `VBD15Bova16SDDExponentialSeparationsTheorem` | 2,993 | 2,659 | 640 | 640 | 533 | 74 | 484 | 156 | 638 | 2 (2/0) | 536 | 104 | 9 | 11,881,528 | 0 |
| 52 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | 409 | 235 | 7 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | 7 | 0 | 0 | 332,152 | 7 |
| 53 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | 3,240 | 2,742 | 432 | 432 | 400 | 144 | 174 | 258 | 409 | 23 (22/1) | 241 | 158 | 12 | 8,003,888 | 0 |
| 54 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | 1,509 | 1,301 | 85 | 85 | 60 | 1 | 10 | 75 | 71 | 14 (3/11) | 68 | 17 | 3 | 3,688,480 | 0 |
| 55 | `SS12PIT` | `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | 842 | 594 | 84 | 84 | 78 | 5 | 37 | 47 | 83 | 1 (1/0) | 63 | 21 | 7 | 1,744,312 | 0 |
| 56 | `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | 482 | 305 | 26 | 26 | 26 | 1 | 12 | 14 | 26 | 0 (0/0) | 23 | 3 | 0 | 501,344 | 2 |
| 57 | `SparseFPHP` | `SparseExpanderClosureAndFilterCore` | 2,557 | 2,296 | 240 | 240 | 240 | 4 | 91 | 149 | 237 | 3 (3/0) | 219 | 21 | 10 | 7,325,304 | 0 |
| 58 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | 3,466 | 3,095 | 366 | 366 | 349 | 26 | 122 | 244 | 351 | 15 (15/0) | 279 | 84 | 3 | 8,853,200 | 0 |
| 59 | `SparseFPHP` | `SparseGraphFPHPAndPMResolutionTheorem` | 3,384 | 3,116 | 250 | 250 | 234 | 16 | 75 | 175 | 247 | 3 (3/0) | 226 | 24 | 4 | 11,291,448 | 0 |
| 60 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | 401 | 252 | 8 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | 8 | 0 | 0 | 212,952 | 3 |
|  | **Total** | **60 modules** | **108,248** | **92,680** | **17,807** | **17,812** | **14,735** | **4,310** | **12,141** | **5,666** | **17,675** | **132 (115/17)** | **13,456** | **4,046** | **26/60 zero** | **313,574,160** | **55** |

Source-level scans over the comment-stripped text of all 60 files find `0` occurrences of `sorry`, `admit`, `native_decide`, `maxHeartbeats`, `maxRecDepth`, `axiom`, `unsafe`, `opaque`, `implemented_by`, or `extern`.

### 2.1 Direct `PNP` Imports Outside the 60 Modules

The 60 modules directly import `61` other modules of the same repository (documented in earlier companion papers or elsewhere in the repository). Theorems below that depend on them inherit their definitions and results.

| Cluster | Module (`PNP/`) | Direct `PNP` imports outside the 60 modules |
|---|---|---|
| `U2FiveN` | `KMixedStronglyTwoDepCore` | `Zwick91UnateBasisGateElimCore` |
| `U2FiveN` | `LachishRaz45nUnateGateElimCore` | `Zwick91Mod3AndThresholdCaseCore` |
| `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | `Zwick91FourNCircuitLowerBoundTheorem`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `FGHK16` | `FGHK16QuadSubstAndCircuitCore` | `NearMaxCircuitAndLinearBounds` |
| `FGHK16` | `FGHK16ExplicitDisperserAndSharpnessTheorem` | `ExplicitDisperserLinearBounds` |
| `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `NearMaxCircuitAndLinearBounds`, `ExplicitDisperserLinearBounds`, `Zwick91FourNCircuitLowerBoundTheorem`, `FiniteAutomata`, `GrandBarrierSynthesis` |
| `Paul77` | `Paul77FullBasisCircuitCore` | `NearMaxCircuitAndLinearBounds` |
| `Paul77` | `FullBasisCircuitLBPaul77Atlas` | `NearMaxCircuitAndLinearBounds`, `ExplicitDisperserLinearBounds`, `Zwick91FourNCircuitLowerBoundTheorem`, `FiniteAutomata`, `GrandBarrierSynthesis` |
| `HazardFree` | `HazardFreeCircuitCore` | `BoundedDepthFregeAndInterpolation`, `GJS76PlanarAndDegreeGraphCore` |
| `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | `RW92MatchingKWGameCore`, `CGRSSMatchingSunflowerMonotoneLB`, `MonotoneKWAndRazborovBarrier`, `FM71CircuitAndComplexityTheorem`, `RazborovUnprovabilityBarrier`, `AlgebraicNaturalProofsBarrier`, `GrandBarrierSynthesis` |
| `IPSCollapse` | `IPSGeneralizedMonotoneCore` | `IPSWireEliminationSwitching`, `IPSSuperlinearTC0WireLowerBound` |
| `IPSCollapse` | `IPSLayerCollapseDischarge` | `IPSWireEliminationSwitching`, `IPSSuperlinearTC0WireLowerBound`, `TC0WireVsGateFrontierAtlas`, `CT19ThresholdBootstrappingTheorem`, `TC0BootstrappingChenTell19Atlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `AffineRelativizationBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `Allender89` | `Depth3ThresholdAC0Allender89Atlas` | `AC0ParityLowerBound`, `Depth3TC0AndPRFFrontier`, `ThresholdAndNaturalProofsFrontier`, `FiniteAutomata`, `GrandBarrierSynthesis` |
| `MW18` | `MW18EasyWitnessForNPAndNQPCore` | `HardnessVsRandomnessNW`, `Nisan91AC0DesignCore` |
| `MW18` | `MW18NQPNotInACC0AndCircuitSATCore` | `WilliamsACC0Bridge` |
| `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `EasyWitnessWilliamsBridge`, `GrandBarrierSynthesis`, `Nisan91AC0DesignCore`, `WilliamsACC0Bridge`, `WilliamsPolynomialMethod` |
| `Vino05` | `Vino05PPAndMACircuitCore` | `PolyTimeTransducerBridge` |
| `Vino05` | `Vino05PPFixedPolyLBAndSharpnessTheorem` | `PolyTimeTransducerBridge` |
| `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis` |
| `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `MultilinearFormulaAndLogProdCore`, `HK71BilinearTensorRankCore`, `AlgebraicChasmAndVPBarrierAtlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `WeaklySkewAndABPEquivCore`, `AlgebraicNaturalProofsCore` |
| `CKSVEsym` | `CKSVUnlayeredValiantCutLB` | `WeaklySkewAndABPEquivCore` |
| `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `NisanWigdersonESymDepth3LB`, `AlgebraicGradientAndSuperlinearAtlas`, `NonCommABPNisan91Atlas`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `HK71BilinearTensorRankCore`, `LandsbergOttavianiMatMulBorderLB`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `TensorMatMul` | `LandsbergExactMatMulRankCore` | `BorderSubstitutionAndSymmetryNormalForm`, `HK71BilinearTensorRankCore`, `KoszulFlatteningTensorCore`, `LandsbergOttavianiMatMulBorderLB` |
| `TensorMatMul` | `LandsbergThreeNSquaredMatMulLB` | `BorderSubstitutionAndSymmetryNormalForm`, `HK71BilinearTensorRankCore`, `KoszulFlatteningTensorCore`, `LandsbergOttavianiMatMulBorderLB` |
| `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `AlgebraicChasmAndVPBarrierAtlas`, `AlgebrizationBarrier`, `BorderSubstitutionAndSymmetryNormalForm`, `GrandBarrierSynthesis`, `KoszulFlatteningAnd2NCeilingAtlas`, `LandsbergOttavianiMatMulBorderLB`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability` |
| `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | `AC0ParityLowerBound`, `ThresholdAndNaturalProofsFrontier`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis` |
| `SDDCompile` | `DM02KnowledgeCompilationMapCore` | `Bryant86OBDDCore` |
| `SDDCompile` | `XCD12SDDCanonicityAndApplyCore` | `Bryant86CanonicityAndApplyCore`, `Bryant86OBDDCore` |
| `SDDCompile` | `VBD15Bova16SDDExponentialSeparationsTheorem` | `Bryant86CanonicityAndApplyCore`, `Bryant86OBDDCore`, `Bryant86OrderingSeparationTheorem` |
| `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `Bryant86OBDDCore`, `Bryant86CanonicityAndApplyCore`, `Bryant86OrderingSeparationTheorem`, `ROBDDCanonicityBryant86Atlas`, `OBDDProofSystemCore`, `BIPSFBDDAndCachingLowerBounds`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |
| `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | `KS07DeterministicDepth3PITTheorem`, `KS01DeterministicSparsePITTheorem`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, `GrandBarrierSynthesis` |
| `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `DAGResolutionWidthSize`, `ExpanderOddMatchingResLB` |
| `SparseFPHP` | `SparseGraphFPHPAndPMResolutionTheorem` | `PerfectMatchingPrincipleCore` |
| `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `DAGResolutionWidthSize`, `GraphBijectivePHPExpanderResLB`, `ExpanderOddMatchingResLB`, `RazRazborovWPHPDAGResLB`, `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis` |

## 3. Complete Inventory of All 132 `noncomputable` Declarations (115 Exported, 17 Private)

| No. | Cluster | Module (`PNP/`) | Declaration | Kind | Visibility | Line | Audited Axioms |
|---:|---|---|---|---|---|---:|---|
| 1 | `HazardFree` | `HazardFreeCircuitCore` | `fixedHazardLang` | def | exported | L1417 | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `HazardFree` | `HazardFreeCircuitCore` | `noFixedHazardLang` | def | exported | L1427 | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `HazardFree` | `HazardFreeCircuitCore` | `threeSAT_to_noFixedHazard_red` | def | exported | L1763 | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `HazardFree` | `HazardFreeCircuitCore` | `threeUNSAT_to_fixedHazard_red` | def | exported | L1814 | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `HazardFree` | `HazardFreeCircuitCore` | `oneBitHazardLang` | def | exported | L1862 | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `HazardFree` | `HazardFreeCircuitCore` | `kBitHazardLang` | def | exported | L1872 | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `HazardFree` | `HazardFreeCircuitCore` | `threeSAT_to_oneBitHazard_red` | def | exported | L2368 | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `HazardFree` | `HazardFreeCircuitCore` | `hazardFreeComplexity` | def | exported | L3486 | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `HazardFree` | `HazardDerivativeMonotoneBridge` | `monotoneComplexity` | def | exported | L538 | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `HazardFree` | `HazardDerivativeMonotoneBridge` | `dualRailHazardDeriv` | def | exported | L874 | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `HazardFree` | `HazardDerivativeMonotoneBridge` | `kwUToFormula` | def | exported | L1238 | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | `hasCliqueFn` | def | exported | L239 | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `IPSCollapse` | `IPSProcedureAProbabilistic` | `deletedVars` | def | exported | L390 | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `IPSCollapse` | `IPSProcedureAProbabilistic` | `procedureARestr` | def | exported | L414 | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `firstHardTT` | def | exported | L904 | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `kannanDiagLang` | def | exported | L933 | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `klPrefLang` | def | private | L1493 | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `prattTree` | def | private | L2273 | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `arithPoly` | def | exported | L2905 | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `sumPoly` | def | exported | L2966 | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `Vino05` | `Vino05WinWinCollapseAndKannanCore` | `lagrangePoly` | def | exported | L3299 | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `Raz13Tensor` | `ArithmeticFormulaCentroidBalancingCore` | `toMvPoly` | def | exported | L236 | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `Raz13Tensor` | `FormulaHomogenizationAndSetMultilitCore` | `toMvPoly` | def | exported | L436 | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `Raz13Tensor` | `FormulaHomogenizationAndSetMultilitCore` | `setMultilinPart` | def | exported | L923 | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `Raz13Tensor` | `FormulaHomogenizationAndSetMultilitCore` | `toMvPoly` | def | exported | L1286 | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `Raz13Tensor` | `FormulaHomogenizationAndSetMultilitCore` | `setMultilin` | def | exported | L1396 | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `tensorBasisMonom` | def | exported | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `polyOfTensor` | def | exported | L157 | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `rankOneSM` | def | exported | L228 | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `orderRTensorRank` | def | exported | L316 | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `toMvPoly` | def | exported | L427 | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `smToOptExt` | def | exported | L1002 | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `Raz13Tensor` | `ExtendedSetMultilinearSynRankCore` | `razDelta` | def | exported | L1180 | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `zeroOriginIdeal` | def | exported | L79 | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `constShift` | def | exported | L114 | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `coordPrefixMap` | def | private | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `coordPrefixPrime` | def | exported | L143 | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `powerSumPoly` | def | exported | L235 | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `boundedExps` | def | exported | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `esymmSet` | def | private | L727 | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `homogZMon` | def | private | L1315 | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `CKSVEsym` | `CKSVPowerSumZeroDimCore` | `homogZ` | def | exported | L1323 | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `layerVal` | def | exported | L87 | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `toMvPoly` | def | exported | L96 | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `pullBackStep` | def | exported | L138 | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `pullBackIter` | def | exported | L222 | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `abpToLayeredPolyABP` | def | exported | L606 | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `CKSVEsym` | `CKSVLayeredABPDepthReduction` | `pathCoeff` | def | exported | L987 | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `CKSVEsym` | `CKSVUnlayeredValiantCutLB` | `evalWithBase` | def | exported | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `CKSVEsym` | `CKSVUnlayeredValiantCutLB` | `toMvPoly` | def | exported | L378 | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `CKSVEsym` | `CKSVUnlayeredValiantCutLB` | `abpToUnlayeredPolyABP` | def | exported | L1416 | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `esym01nFamily` | def | exported | L95 | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `powerSumNNFamily` | def | exported | L114 | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `orderDTensorRank` | def | exported | L191 | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `monotoneTensorDRank` | def | exported | L3071 | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | `affinePolyMatrix` | def | exported | L191 | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | `detAffinePoly` | def | exported | L198 | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | `extSplitZeroEquiv` | def | exported | L857 | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | `consOneColEquiv` | def | exported | L990 | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `TensorMatMul` | `LandsbergExactMatMulRankCore` | `consOneRowEquiv` | def | exported | L1021 | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | `toMvPoly` | def | exported | L67 | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | `coeffSpan` | def | exported | L132 | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | `rank` | def | exported | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | `zmodPointIndicator` | def | exported | L605 | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `GR00` | `GR00Depth3RankSupportAndDegreeCore` | `zmodInterpolate` | def | exported | L670 | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `GR00` | `GR00SmolenskyTailAndExponentialLBCore` | `lowDegYSpan` | def | exported | L210 | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `GR00` | `GR00SmolenskyTailAndExponentialLBCore` | `polyXToY` | def | exported | L356 | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `GR00` | `GR00SmolenskyTailAndExponentialLBCore` | `fallingFactPoly` | def | exported | L1055 | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `GR00` | `GR00SmolenskyTailAndExponentialLBCore` | `lowDegZModSpan` | def | exported | L1255 | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `GR00` | `GR00BenOrSharpnessAndWitnessTheorem` | `benOrCircuit` | def | exported | L324 | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `GR00` | `GR00BenOrSharpnessAndWitnessTheorem` | `benOrZModCircuit` | def | exported | L405 | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `SDDCompile` | `VBD15Bova16SDDExponentialSeparationsTheorem` | `extendAssign` | def | exported | L164 | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `SDDCompile` | `VBD15Bova16SDDExponentialSeparationsTheorem` | `permX` | def | exported | L2712 | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toPoly` | def | exported | L75 | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toPoly` | def | exported | L245 | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toPoly` | def | exported | L294 | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toPoly` | def | exported | L331 | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `evalPoly` | def | exported | L438 | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `circuitRank` | def | exported | L471 | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `evalPoly` | def | exported | L497 | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `evalZZero` | def | exported | L590 | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `zPart` | def | exported | L873 | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toLocalPoly` | def | exported | L888 | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toLocalPoly` | def | exported | L932 | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `evalLocalPoly` | def | exported | L967 | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `totalHomogComp` | def | exported | L979 | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `bot` | def | exported | L1359 | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `adjoinHomog` | def | exported | L1367 | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `colonHomog` | def | exported | L1410 | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `embedZ` | def | exported | L1444 | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `extendByCluster` | def | exported | L1555 | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `polyRetract` | def | exported | L1831 | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `mapLocalPoly` | def | exported | L1927 | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `clusterPoly` | def | exported | L2045 | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `linElimEquiv` | def | private | L2098 | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `SS12PIT` | `SS12ChineseRemainderIdealCore` | `toLocalPoly` | def | exported | L3060 | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `ss12CurveVal` | def | exported | L120 | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `ss12CurveMap` | def | exported | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `ratFuncX` | def | exported | L355 | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projMPoly` | def | private | L395 | `propext`, `Classical.choice`, `Quot.sound` |
| 101 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projTauVal` | def | private | L400 | `propext`, `Classical.choice`, `Quot.sound` |
| 102 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projTau` | def | private | L408 | `propext`, `Classical.choice`, `Quot.sound` |
| 103 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projSigmaZ` | def | private | L554 | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projSigma` | def | private | L562 | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projLPrevT` | def | private | L629 | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projLPrevS` | def | private | L636 | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projEvalLastT` | def | private | L643 | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projThetaZ` | def | private | L653 | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projTheta` | def | private | L665 | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `SS12PIT` | `SS12RankPreservingMapAndInductionCore` | `projThetaInv` | def | private | L674 | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `SS12PIT` | `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `vanishingGridCircuit` | def | exported | L648 | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `SparseFPHP` | `SparseExpanderClosureAndFilterCore` | `bipartiteClosure` | def | exported | L367 | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `SparseFPHP` | `SparseExpanderClosureAndFilterCore` | `filterWeight` | def | exported | L1031 | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `SparseFPHP` | `SparseExpanderClosureAndFilterCore` | `geomProb` | def | exported | L1036 | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `heavyPigeons` | def | exported | L564 | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `clausePseudoWidth` | def | exported | L602 | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `proofPseudoWidth` | def | exported | L607 | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `strengthenOneStep` | def | exported | L735 | `propext`, `Classical.choice`, `Quot.sound` |
| 119 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `strengthenSteps` | def | exported | L788 | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `fphpDim` | def | exported | L1191 | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `clauseSubspace` | def | exported | L1220 | `propext`, `Classical.choice`, `Quot.sound` |
| 122 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmHeavy` | def | exported | L2219 | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmErrorSet` | def | exported | L2226 | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmDim` | def | exported | L2927 | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmDims` | def | exported | L2933 | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmMatchingCoordSet` | def | exported | L2944 | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmMatchingSubspace` | def | exported | L2960 | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmClauseSubspace` | def | exported | L3010 | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `SparseFPHP` | `TensorLossyCountingPseudoWidthCore` | `pmLazyUpdate` | def | exported | L3407 | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `SparseFPHP` | `SparseGraphFPHPAndPMResolutionTheorem` | `functionalPigeonholeCNF` | def | exported | L277 | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `SparseFPHP` | `SparseGraphFPHPAndPMResolutionTheorem` | `longRefutationProbability` | def | exported | L293 | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `SparseFPHP` | `SparseGraphFPHPAndPMResolutionTheorem` | `leftDegree` | def | exported | L301 | `propext`, `Classical.choice`, `Quot.sound` |

## 4. Excluded Declarations (49 Flagged + 6 Flag-Free `type_of%` Wrappers = 55)

A declaration is *flagged* when the transitive closure of the constants in its type and proof term (followed through every non-Mathlib, non-core dependency) reaches one of the constants below. A declaration is a *`type_of%` wrapper* when its statement restates other declarations by reference (`type_of% foo`) instead of stating a proposition directly. Neither kind is cited as a result in `main.tex` or in §8.

| Flagged constant | Role |
|---|---|
| `FFL.Entailment.Consistent` | consistency predicate of the `Foundation` library (appears as the hypothesis `[Consistent Peano]` or inside imported barrier syntheses) |
| `FFL.FirstOrder.Arithmetic.Peano` | first-order Peano arithmetic of the `Foundation` library |
| `PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis` | structure-valued hypothesis of an earlier repository module |
| `PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem` | structure-valued hypothesis of an earlier repository module |
| `PNP.ConstructiveKarpLipton.InPPoly`, `PNP.KannanTheorem.InPolySigma2`, `PNP.KannanTheorem.InPolySigma3` | early unclocked complexity predicates of the repository |
| `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` | repository-wide synthesis theorems |

The cluster-owned definition `PNP.Vino05PPAndMACircuitCore.InPPoly` (polynomial-size fan-in-2 NAND circuits, `L1386`) is a concrete definition of this paper's `Vino05` cluster and is not a flag.

| No. | Cluster | Module (`PNP/`) | Excluded Declaration | Line | Scope | `type_of%` | Flagged constants in type | Flagged constants in proof term (1 hop) | Reached transitively only | First flagged dependencies (1 hop) |
|---:|---|---|---|---:|---|---|---|---|---|---|
| 1 | `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | `unate5n_natural_proofs_and_algebrization_bridge` | L621 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 2 | `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | `unate_5n_lower_bound_and_explicit_k_mixed_atlas` | L714 | transitive | no | none | none | `Consistent` | `Unate5nLowerBoundAndExplicitKMixedAtlas.unate5n_natural_proofs_and_algebrization_bridge` |
| 3 | `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | `unate5n_grand_barrier_synthesis_capstone` | L779 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `SATCertificate.satExists`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` ... |
| 4 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_grand_barrier_unconditional` | L229 | direct | no | `AlgorithmicLowerBoundHypothesis` | `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano` | `SATCertificate.satExists`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`, `EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound` |
| 5 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_grand_four_barrier_synthesis` | L252 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 6 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `better_than_3n_circuit_lb_fghk16_atlas` | L296 | direct | no | none | `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano` | `SATCertificate.satExists`, `BetterThan3nCircuitLBFGHK16Atlas.fghk16_bridge_grand_barrier_unconditional` |
| 7 | `Paul77` | `FullBasisCircuitLBPaul77Atlas` | `paul77_vs_grand_barrier_synthesis_bridge` | L209 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 8 | `Paul77` | `FullBasisCircuitLBPaul77Atlas` | `paul77_full_basis_circuit_lb_atlas` | L257 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `four_barrier_and_escape_route_synthesis`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `FullBasisCircuitLBPaul77Atlas.paul77_vs_grand_barrier_synthesis_bridge` |
| 9 | `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | `hazardFree_unconditional_separations_and_peano_free_barriers` | L1164 | direct | no | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `Consistent` | `RazborovUnprovability.four_barriers_p_vs_np_grand_synthesis`, `AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis` |
| 10 | `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | `hazardFree_and_grand_complexity_panorama` | L1228 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `unconditional_constructive_separations_choice_free` | `OracleCounterexample.counterexampleWordwiseEqBstar`, `HazardFreeCliqueAndSeparationTheorem.hazardFree_unconditional_separations_and_peano_free_barriers`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1` ... |
| 11 | `IPSCollapse` | `IPSLayerCollapseDischarge` | `tc0_bootstrapping_chen_tell19_atlas_unconditional` | L291 | transitive | no | none | none | `WilliamsComplexitySystem` | `TC0BootstrappingChenTell19Atlas.CT19NWPRGAndNEXPBridgePillar`, `TC0BootstrappingChenTell19Atlas.tc0_bootstrapping_chen_tell19_atlas` |
| 12 | `IPSCollapse` | `IPSLayerCollapseDischarge` | `ips_wire_lb_bridge_algebrization_and_natural_proofs` | L334 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 13 | `IPSCollapse` | `IPSLayerCollapseDischarge` | `ips_wire_lb_bridge_affine_relativization` | L374 | transitive | no | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `AffineRelativizationBarrier.affine_relativization_six_barriers_synthesis` |
| 14 | `IPSCollapse` | `IPSLayerCollapseDischarge` | `ips_layer_collapse_grand_barrier_capstone` | L449 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 15 | `Allender89` | `Depth3ThresholdAC0Allender89Atlas` | `depth3ThresholdAC0_allender89_with_barriers` | L487 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 16 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_easy_witness_ikw_vs_mw18` | L96 | direct | no | `WilliamsComplexitySystem` | `WilliamsComplexitySystem` | none | `EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge` |
| 17 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_williams_acc0_nexp_to_nqp` | L147 | direct | no | `WilliamsComplexitySystem` | `WilliamsComplexitySystem` | none | `WilliamsACC0Bridge.williams_symPlus_implies_nexp_lower_bound` |
| 18 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_williams_poly_method_and_capp` | L195 | direct | no | `WilliamsComplexitySystem` | `WilliamsComplexitySystem` | none | `WilliamsPolynomialMethod.williams_polynomial_batch_implies_nexp_lower_bound` |
| 19 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_grand_barrier_synthesis` | L287 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 20 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `murray_williams_2018_quasipoly_acc0_lower_bounds_atlas` | L350 | direct | no | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly`, `WilliamsComplexitySystem` | `four_barrier_and_escape_route_synthesis`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_easy_witness_ikw_vs_mw18`, `QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_williams_acc0_nexp_to_nqp`, `QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_williams_poly_method_and_capp`, `QuasipolyACC0LowerBoundsMW18Atlas.mw18_bridge_grand_barrier_synthesis` |
| 21 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_computable_peano_proof_and_pp_lb` | L116 | direct | no | `Peano` | `Peano` | `Consistent` | `FFL.FirstOrder.Arithmetic.Bootstrapping.Proof`, `FFL.FirstOrder.Theory.Δ₁.instUnion`, `FFL.FirstOrder.Arithmetic.PeanoMinus.delta1`, `FFL.FirstOrder.Arithmetic.InductionScheme.delta1_univ` ... |
| 22 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_self_reducible_pspace_vs_lfkn_collapse` | L161 | transitive | no | none | none | `Consistent` | `SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver` |
| 23 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_grand_barrier_synthesis_and_vino05` | L179 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 24 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `vinodchandran2005_grand_atlas` | L209 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano` | `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | `FFL.FirstOrder.Arithmetic.Bootstrapping.Proof`, `FFL.FirstOrder.Theory.Δ₁.instUnion`, `FFL.FirstOrder.Arithmetic.PeanoMinus.delta1`, `FFL.FirstOrder.Arithmetic.InductionScheme.delta1_univ` ... |
| 25 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `bridge_algebraic_chasm_and_vp_vnp` | L458 | transitive | yes | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas` |
| 26 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `bridge_four_peano_free_complexity_barriers` | L473 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `Consistent`, `Peano` | `SATCertificate.satExists`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` |
| 27 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `raz13_tensor_rank_arithmetic_formula_lb_atlas` | L504 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `TensorRankArithmeticFormulaLBTheorem.bridge_algebraic_chasm_and_vp_vnp`, `TensorRankArithmeticFormulaLBTheorem.bridge_four_peano_free_complexity_barriers` |
| 28 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `raz13_tensor_rank_arithmetic_formula_peano_capstone` | L553 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `OracleCounterexample.RelativizedQ1` ... |
| 29 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `cksv_valiant_chasm_scope_and_comm_noncomm_bridge` | L333 | transitive | no | none | none | `Consistent`, `ConstructiveKarpLipton.InPPoly` | `AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas` |
| 30 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `cksv_four_barriers_bridge` | L406 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 31 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `cksv_quadratic_lb_peano_free_synthesis` | L460 | transitive | no | none | none | `Consistent` | `CKSVEsymFormulaQuadraticAtlas.cksv_four_barriers_bridge` |
| 32 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `cksv_quadratic_lb_peano_capstone` | L536 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleWordwiseEqBstar`, `CKSVEsymFormulaQuadraticAtlas.cksv_quadratic_lb_peano_free_synthesis`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ4` ... |
| 33 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `bridge_hk71_and_landsberg_ottaviani` | L3326 | wrapper only | yes | none | none | none | none |
| 34 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `bridge_four_peano_free_complexity_barriers` | L3353 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `Consistent`, `Peano` | `SATCertificate.satExists`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` |
| 35 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `aft11_explicit_order3_tensor_rank_unconditional_atlas` | L3375 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `AFTExplicitOrderThreeTensorRank.bridge_four_peano_free_complexity_barriers` |
| 36 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `aft11_explicit_order3_tensor_rank_peano_capstone` | L3432 | direct | yes | `Consistent`, `Peano`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.counterexampleWordwiseEqBstar`, `OracleCounterexample.RelativizedQ1` ... |
| 37 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `exact_matmul_subst_comm_koszul_core_atlas` | L97 | wrapper only | yes | none | none | none | none |
| 38 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `landsberg14_3n2_exact_rank_and_crossover_atlas` | L140 | wrapper only | yes | none | none | none | none |
| 39 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `exact_matmul_border_vp_and_four_barriers_bridge` | L192 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `KoszulFlatteningAnd2NCeilingAtlas.koszul_egow_2N_ceiling_and_rank_barriers_bridge`, `AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, `ConstructiveKarpLipton.diagonalHardLang_not_inPPoly` |
| 40 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `exact_matmul_rank_3n2_peano_free_atlas` | L229 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent` | `ExactMatMulRank3n2Atlas.exact_matmul_border_vp_and_four_barriers_bridge` |
| 41 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `exact_matmul_rank_3n2_grand_capstone` | L246 | direct | yes | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly` | `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 42 | `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_grand_barrier_synthesis_bridge` | L770 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 43 | `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_depth3_finite_field_lower_bounds_unified_atlas` | L810 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `four_barrier_and_escape_route_synthesis` | `Depth3FiniteFieldLowerBoundsGR00Atlas.gr00_grand_barrier_synthesis_bridge` |
| 44 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `dm02_knowledge_compilation_map_atlas` | L109 | wrapper only | yes | none | none | none | none |
| 45 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `xcd12_sdd_canonicity_and_apply_atlas` | L182 | wrapper only | yes | none | none | none | none |
| 46 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `vbd15_bova16_sdd_separations_atlas` | L242 | wrapper only | yes | none | none | none | none |
| 47 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `live_obdd_fbdd_proof_complexity_bridge` | L278 | direct | yes | `ConstructiveKarpLipton.InPPoly` | `ConstructiveKarpLipton.InPPoly` | `Consistent`, `Peano`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `ROBDDCanonicityBryant86Atlas.bridge3_robdd_canonicity_sharpSAT_vs_qbf_nonuniformity`, `ROBDDCanonicityBryant86Atlas.bridge5_robdd_vs_general_circuits_synthesis` |
| 48 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `four_classical_barriers_peano_free_fence` | L349 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | `Consistent`, `Peano` | `SATCertificate.satExists`, `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`, `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` |
| 49 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `sdd_vtree_compilation_peano_free_atlas` | L381 | direct | yes | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free` | `SATCertificate.satExists`, `SententialDecisionDiagramCompilationAtlas.live_obdd_fbdd_proof_complexity_bridge`, `SententialDecisionDiagramCompilationAtlas.four_classical_barriers_peano_free_fence` |
| 50 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `sdd_vtree_compilation_grand_capstone` | L400 | direct | yes | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `ConstructiveKarpLipton.InPPoly`, `InPolySigma3`, `InPolySigma2`, `unconditional_constructive_separations_choice_free` | none | `SATCertificate.satExists`, `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2` ... |
| 51 | `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_grand_barrier_synthesis` | L369 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |
| 52 | `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | `blackbox_depth3_pit_ss12_atlas` | L418 | direct | no | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis` | `four_barrier_and_escape_route_synthesis` | `SS12BlackboxPIT.ss12_bridge_grand_barrier_synthesis` |
| 53 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `bridge_barriers_and_bounded_arithmetic_context` | L289 | transitive | no | none | none | `Consistent` | `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` |
| 54 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `sparse_weak_php_pseudowidth_resolution_atlas` | L321 | transitive | no | none | none | `Consistent`, `Peano` | `SATCertificate.satExists`, `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` |
| 55 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `sparse_weak_php_resolution_with_four_barrier_synthesis` | L375 | direct | no | `Consistent`, `Peano` | `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | none | `OracleCounterexample.counterexampleOracle`, `OracleCounterexample.RelativizedQ1`, `OracleCounterexample.RelativizedQ2`, `OracleCounterexample.RelativizedQ3` ... |

## 5. `Peano` Ledger (22 Direct, 10 Transitive-Only, 32 Total)

Across the 60 modules, `32` declarations reach `FFL.FirstOrder.Arithmetic.Peano`: `22` mention it in their type and `10` reach it only through imported repository theorems. All `32` are among the §4 exclusions; the other `44` modules contain no excluded declaration.

| No. | Cluster | Module (`PNP/`) | Declaration | Line | `Peano` scope |
|---:|---|---|---|---:|---|
| 1 | `U2FiveN` | `Unate5nLowerBoundAndExplicitKMixedAtlas` | `unate5n_grand_barrier_synthesis_capstone` | L779 | in type |
| 2 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_grand_barrier_unconditional` | L229 | transitive only |
| 3 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_grand_four_barrier_synthesis` | L252 | in type |
| 4 | `FGHK16` | `BetterThan3nCircuitLBFGHK16Atlas` | `better_than_3n_circuit_lb_fghk16_atlas` | L296 | transitive only |
| 5 | `Paul77` | `FullBasisCircuitLBPaul77Atlas` | `paul77_vs_grand_barrier_synthesis_bridge` | L209 | in type |
| 6 | `Paul77` | `FullBasisCircuitLBPaul77Atlas` | `paul77_full_basis_circuit_lb_atlas` | L257 | in type |
| 7 | `HazardFree` | `HazardFreeCliqueAndSeparationTheorem` | `hazardFree_and_grand_complexity_panorama` | L1228 | in type |
| 8 | `IPSCollapse` | `IPSLayerCollapseDischarge` | `ips_layer_collapse_grand_barrier_capstone` | L449 | in type |
| 9 | `Allender89` | `Depth3ThresholdAC0Allender89Atlas` | `depth3ThresholdAC0_allender89_with_barriers` | L487 | in type |
| 10 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_grand_barrier_synthesis` | L287 | in type |
| 11 | `MW18` | `QuasipolyACC0LowerBoundsMW18Atlas` | `murray_williams_2018_quasipoly_acc0_lower_bounds_atlas` | L350 | in type |
| 12 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_computable_peano_proof_and_pp_lb` | L116 | in type |
| 13 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_grand_barrier_synthesis_and_vino05` | L179 | in type |
| 14 | `Vino05` | `PPCircuitLowerBoundVinodchandran05Atlas` | `vinodchandran2005_grand_atlas` | L209 | in type |
| 15 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `bridge_four_peano_free_complexity_barriers` | L473 | transitive only |
| 16 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `raz13_tensor_rank_arithmetic_formula_lb_atlas` | L504 | transitive only |
| 17 | `Raz13Tensor` | `TensorRankArithmeticFormulaLBTheorem` | `raz13_tensor_rank_arithmetic_formula_peano_capstone` | L553 | in type |
| 18 | `CKSVEsym` | `CKSVEsymFormulaQuadraticAtlas` | `cksv_quadratic_lb_peano_capstone` | L536 | in type |
| 19 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `bridge_four_peano_free_complexity_barriers` | L3353 | transitive only |
| 20 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `aft11_explicit_order3_tensor_rank_unconditional_atlas` | L3375 | transitive only |
| 21 | `TensorMatMul` | `AFTExplicitOrderThreeTensorRank` | `aft11_explicit_order3_tensor_rank_peano_capstone` | L3432 | in type |
| 22 | `TensorMatMul` | `ExactMatMulRank3n2Atlas` | `exact_matmul_rank_3n2_grand_capstone` | L246 | in type |
| 23 | `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_grand_barrier_synthesis_bridge` | L770 | in type |
| 24 | `GR00` | `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_depth3_finite_field_lower_bounds_unified_atlas` | L810 | in type |
| 25 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `live_obdd_fbdd_proof_complexity_bridge` | L278 | transitive only |
| 26 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `four_classical_barriers_peano_free_fence` | L349 | transitive only |
| 27 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `sdd_vtree_compilation_peano_free_atlas` | L381 | transitive only |
| 28 | `SDDCompile` | `SententialDecisionDiagramCompilationAtlas` | `sdd_vtree_compilation_grand_capstone` | L400 | in type |
| 29 | `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_grand_barrier_synthesis` | L369 | in type |
| 30 | `SS12PIT` | `BlackboxDepth3PITSS12Atlas` | `blackbox_depth3_pit_ss12_atlas` | L418 | in type |
| 31 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `sparse_weak_php_pseudowidth_resolution_atlas` | L321 | transitive only |
| 32 | `SparseFPHP` | `SparseWeakPHPPseudoWidthResolutionAtlas` | `sparse_weak_php_resolution_with_four_barrier_synthesis` | L375 | in type |

## 6. External Specification Alignment (`facebookresearch/atlas-lean@1ee9d39b38` `WantedExt`)

Live verification against `facebookresearch/atlas-lean` at pinned commit `1ee9d39b38b745e434e2322439e2528fcabf6004` (and confirmed unchanged at HEAD `93a63289d84ab09def676712a05959ee40aec4a1`) inspects **`1` open `WantedExt` specification file** (`WantedExt/Logic/RandomFunctionalPigeonholeResolutionWanted.lean`, `86` lines, `0` `sorry` outside the `theorem_wanted` declaration at L79, `0` custom axioms).

| Cluster | External `WantedExt` File (`1ee9d39b38`) | Lines | Target (`theorem_wanted`) | Fidelity Classification | Our Declaration (`Module:Line`) |
|---|---|---:|---|---|---|
| `SparseFPHP` | `WantedExt/Logic/RandomFunctionalPigeonholeResolutionWanted.lean` | 86 | `resolution_length_lower_bound` (L79) | **Local mirror of exact statement** (`PNP`-local `BipartiteGraph`, `SeqClause`, `SeqCNF`, `IsSeqResolutionRefutation`, `functionalPigeonholeCNF`, `longRefutationProbability`, `leftDegree`; does not import `atlas-lean` `CSLibExt` types; upstream stub remains open) | `SparseGraphFPHPAndPMResolutionTheorem`: `resolution_length_lower_bound` (L1134, explicit `c = 1/10`, all `k >= 2`, `ε > 0`) |

---

## 7. Live-Verified External Lean 4 Prior Art (14 Repositories, 249 Unique HTTP-200 Files) & Source-Header Credit Omissions

Every external file counted below was fetched live (`HTTP 200 OK`) via `raw.githubusercontent.com` at its pinned default-branch commit (`249` unique `.lean` files across `13` directly audited public Lean 4 repositories, plus `openai/math` as the upstream origin of the `35` `FormulaHitting` files vendored in `wangqy031216-cloud/turing-agent-formalizations`; `245/249` files contain `0` `sorry`, `4/249` are intentional challenge/statement stubs [`lean/HazardFree/Challenge.lean` (`15` `sorry`) in `ObuchiYuki/hazard-free-xor-composition`, `proof/statements/aist-border-rank-3x3-matrix-multiplication.lean` (`1` `sorry`) in `jbasdekis7/border-rank-3x3-lean`, and `lean/MatMulRank/{Challenge,ChallengeFamily}.lean` (`1` `sorry` each) in `Justus42/matmul-rank-n2m`], while their companion proof/solution files contain `0` `sorry`; and `0/249` files contain custom `axiom` declarations).

**Zero Lean 4 or cross-prover precedence claims are made anywhere.** Across our `60` frozen source modules at `joshlf/pnp@4bade41b`, `59/60` (`98.33%`) contain zero external `https://github.com/...` URLs anywhere; only `PNP/SparseWeakPHPPseudoWidthResolutionAtlas.lean` contains external GitHub URLs.

### 7.1 Pinned External Lean 4 Repositories (14 Repositories)

| Repository | Pinned Commit (40-char) | Verified `.lean` Files | Total Lines | `sorry` Files | `axiom` Files | Clusters & Scope Summary |
|---|---|---:|---:|---:|---:|---|
| [`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier) | `c9ebd6c91da2c6027762f5c1a498cda2452cfde0` | 133 | 57,776 | 0 | 0 | **Same-theorem (`Vino05`, `GR00`):** `PP/Vinodchandran.lean` (`exists_mem_PP_notMem_SIZE`, `c*(n+1)^k`), `DepthThreeFiniteField.lean` (every finite field `K`: `dualSymmPoly`, `det`, `perm`, `MOD_3` on `F_2`), `DepthThreeSymmetric.lean` (Ben-Or `(n+1)`-gate `esymm`). **Partial (`U2FiveN`, `FGHK16`, `MW18`, `TensorMatMul`, `SS12PIT`, `SparseFPHP`):** `Basis/U2*` (`(4.6362-ε)n` given `DenseRectangleFree`), `AffineDisperser*` (`3.5n-7d`, `4n-9d`), `ENPNotACC0` & `EasyWitness/*` (`QPMA` conditional on `Structured K`), `MatrixMultiplication/*` (`ω`), `HittingSet/*` (char `0`), `Algebraic/FunctionalPigeonhole/*` (PC/PCR) & `Resolution/*`. **Adjacent (`Paul77`, `IPSCollapse`, `Raz13Tensor`, `CKSVEsym`, `SDDCompile`):** `Threshold/*`, `SyntacticMultilinear/*`, `KalorkotiFormulaLowerBound`, `NNF/*`. **Name-collision (`Allender89`):** `AllenderTC0.lean` (Allender 1999 `PP ⊄ DLOGTIME-uniform TC⁰`). |
| [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean) | `1ee9d39b38b745e434e2322439e2528fcabf6004` | 4 | 539 | 0 | 0 | `MW18` (`CSLibExt/Computability/Complexity/NQP.lean`, definition only), `SparseFPHP` (open `WantedExt/Logic/RandomFunctionalPigeonholeResolutionWanted.lean` + `CSLibExt/.../CNF/{Resolution,ResolutionWidth}.lean`). |
| [`ObuchiYuki/hazard-free-xor-composition`](https://github.com/ObuchiYuki/hazard-free-xor-composition) | `6b46acc482fb159ff94d24c1e95155976f56656f` | 41 | 6,415 | 1 | 0 | `HazardFree`: hazard-free De Morgan *formula* XOR-composition shrinkage (`Theorem W` / `Cor W'` unconditional; `Theorem S` / `Cor S'` conditional on `HastadShrinkage : Prop`; `15` intentional `sorry`s in `Challenge.lean`, `0` in the other `40` files). |
| [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) | `e40841e338ca701766205118b02a9f4339ceef94` | 5 | 5,128 | 0 | 0 | `SS12PIT` (`ArithmeticPITPillar.lean`: `saxena_seshadhri_depth3_hittingSet` of size `(n+1)^4 (d+1)^{12k}` for `d*n*k^2 < |F|` via Heintz–Schnorr, plus `ArithmeticPIT.lean`), `IPSCollapse` (`LinearThreshold.lean`), `CKSVEsym` (`AlgebraicBranchingProgram.lean`, definitions only), `SparseFPHP` (`ResolutionSizeWidth.lean`, BSW tradeoff). |
| [`google-deepmind/formal-papers-2025`](https://github.com/google-deepmind/formal-papers-2025) | `6ef2753ce1aa0af97ab518e696ca3cd9f6a75421` | 5 | 5,432 | 0 | 0 | `HazardFree`: Kleene-$K_3$ uncertainty decision-tree/query complexity (`lipics-mfcs-2025-17/{Mux,Monotone,TreeSize}.lean` and `arxiv/2507.00148/{MuxDepth,NonMonEasy}.lean`). |
| [`0thernes/coded-pir-mlwe-complexity-lab`](https://github.com/0thernes/coded-pir-mlwe-complexity-lab) | `87187302007b08e10eb0d7a519b0932cde95ed36` | 3 | 6,195 | 0 | 0 | `TensorMatMul`: `BlaserLowerBound.lean` (`blaser_matmul_rank_ge_five_halves`, `(5/2)m^2 - 3m` over every `SimpleField` including `F_2`, stronger in field generality than our `Infinite K` Bläser specialization), `KoszulTensor.lean`, `BrockettDobkin.lean`. |
| [`jbasdekis7/border-rank-3x3-lean`](https://github.com/jbasdekis7/border-rank-3x3-lean) | `b4de09004c077e39ef20ea901852f0341034acb5` | 2 | 5,005 | 1 | 0 | `TensorMatMul`: complex border rank `17 <= R_bar(<3,3,3>) <= 20` (`0` `sorry` in 4,948L proof file; `1` intentional `sorry` in 57L statement stub). |
| [`Justus42/matmul-rank-n2m`](https://github.com/Justus42/matmul-rank-n2m) | `cf78fa41a31ef977a99ccf36a81d85032a89590a` | 4 | 329 | 2 | 0 | `TensorMatMul`: exact rank `R_K(<4,2,4>) = 26` and family `<3,2,5k+2> >= 24k+11` (`0` `sorry` in `Solution*.lean`; `1` intentional `sorry` each in `Challenge*.lean`). |
| [`thatnealpatel/proofs`](https://github.com/thatnealpatel/proofs) | `523bc69e76a9b500ea3fc45731b69bb0474a4dba` | 3 | 519 | 0 | 0 | `TensorMatMul`: `Proofs/BilinearComplexity/{KoszulFlattening,MatMul22BorderRank,EuclideanBorderRank}.lean`. |
| [`alanoursland/arithmetic_ddnnf`](https://github.com/alanoursland/arithmetic_ddnnf) | `f424b3a88cd3168e5f493f915d28cf930d29b2e6` | 9 | 7,029 | 0 | 0 | `SDDCompile`: exponential DNNF and arbitrary-fan-in MultiDAG wire lower bounds for integer multiplication (`multiplication_dnnf_lower_bound`, `multiplication_sidon_lower_bound`). |
| [`wangqy031216-cloud/turing-agent-formalizations`](https://github.com/wangqy031216-cloud/turing-agent-formalizations) | `681a14fda800468573492042ccc7b9be7fa3b947` | 35 | 5,779 | 0 | 0 | `SS12PIT`: `vendor/openai-math/OAI/Algebra/FormulaHitting/*` (`universal_hitting`, noncommutative rational-matrix hitting points in characteristic `0`, vendored from `openai/math`). |
| [`openai/math`](https://github.com/openai/math) | `231fff3d84657fd4e36282e32c099d048bbe6b68` | (upstream of 35 above) | — | 0 | 0 | Upstream origin of the `35` `OAI/Algebra/FormulaHitting/*` files verified in `turing-agent-formalizations`. |
| [`aeyakovenko/3sat`](https://github.com/aeyakovenko/3sat) | `33e94a056031fc22967346cd5bc6ea477d7ba07d` | 4 | 5,331 | 0 | 0 | `FGHK16`/`Paul77` (`B2GateEliminationEngine.lean`, `2n-3`), `MW18` (`WilliamsNexpAlgorithmicLowerBound.lean`, abstract `ComplexityWorld`), `Vino05` (`KannanSigma2FixedPolyCircuitBound.lean`), `SparseFPHP` (`ChvatalSzemerediExpander3SatResolution.lean`). |
| [`Fundacion-de-Neurociencias/b2-capp-metacomplexity-lean4-dossier`](https://github.com/Fundacion-de-Neurociencias/b2-capp-metacomplexity-lean4-dossier) | `8fbbe3d7e78feea42715a6cc8bd8a47df89c527e` | 1 | 1,113 | 0 | 0 | `FGHK16`: `lean/tc0_capp/B2SchnorrLowerBound.lean` (`schnorr_t2_b2_lower_bound`, `2n-3` over `B_2`). |

### 7.2 Cluster-by-Cluster Overlap Classification & Cross-Prover Context

- **Same-theorem (`2`):** `Vino05` (`cslib-frontier` `exists_mem_PP_notMem_SIZE`), `GR00` (`cslib-frontier` `DepthThreeFiniteField.lean` + `DepthThreeSymmetric.lean`).
- **Partial (`7`):** `U2FiveN`, `FGHK16`, `HazardFree`, `MW18`, `TensorMatMul`, `SS12PIT`, `SparseFPHP`.
- **Adjacent (`5`):** `Paul77`, `IPSCollapse`, `Raz13Tensor`, `CKSVEsym`, `SDDCompile`.
- **Name-collision (`1`):** `Allender89` (`cslib-frontier` `AllenderTC0.lean` proves Allender 1999, not Allender 1989).
- **Cross-Prover Context (Isabelle/HOL Archive of Formal Proofs):** Four verified AFP entries covering related subcomponents are cited in `main.tex` §8.2 and `references.bib`: `ROBDD` (Michaelis et al., 2016), `Pratt_Certificate` (Wimmer & Noschinski, 2013), `Polynomial_Interpolation` (Thiemann & Yamada, 2016), and `Resolution_FOL` (Schlichtkrull, 2016).

## 8. Claim-to-Declaration Mapping (`main.tex` to `PNP/*.lean`, 310 Audited Flag-Free Declarations)

Every declaration cited in `main.tex` appears below exactly once. Each is owned by the listed module, exported, free of every §4 flag in its full transitive closure, and not a `type_of%` wrapper. `Line` is the 1-based line of the declaration's name in the pinned source file.

### 8.1 `U2FiveN` (25 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `KMixedStronglyTwoDepCore` | `symFn_not_twoDependent` | thm | L328 | `propext`, `Quot.sound` |
| `KMixedStronglyTwoDepCore` | `isKMixed_implies_isStronglyTwoDependent` | thm | L700 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMixedStronglyTwoDepCore` | `subsetSums_eq_univ_of_card_ge` | thm | L1436 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMixedStronglyTwoDepCore` | `savickyZakWS_isKMixed` | thm | L1620 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMixedStronglyTwoDepCore` | `explicitSavickyZakFn_stronglyTwoDependent` | thm | L1844 | `propext`, `Classical.choice`, `Quot.sound` |
| `KMixedStronglyTwoDepCore` | `szDepParam_is_little_o` | thm | L1865 | `propext`, `Classical.choice`, `Quot.sound` |
| `LachishRaz45nUnateGateElimCore` | `exists_lexMinSD` | thm | L218 | `propext`, `Classical.choice`, `Quot.sound` |
| `LachishRaz45nUnateGateElimCore` | `lexMinSD_degeneracy_le_k` | thm | L1395 | `propext`, `Classical.choice`, `Quot.sound` |
| `LachishRaz45nUnateGateElimCore` | `sd_induction_of_step` | thm | L3424 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `im02_lemma_4_1_step` | thm | L3332 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `iwamaMorizumi02_stronglyTwoDep_five_n_lb` | thm | L3406 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `iwamaMorizumi02_kMixed_five_n_lb` | thm | L3418 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `iwamaMorizumi02_explicit_five_n_lb` | thm | L3430 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `lachishRaz01_stronglyTwoDep_fourPointFive_n_lb` | thm | L3474 | `propext`, `Classical.choice`, `Quot.sound` |
| `IwamaMorizumi5nUnateLBTheorem` | `lachishRaz01_explicit_fourPointFive_n_lb` | thm | L3484 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `iwamaMorizumi02_explicit_beats_fourPointFive_n` | thm | L79 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `iwamaMorizumi02_beats_zwick91_four_n` | thm | L95 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `case4433_tight_witness_delta_sd` | thm | L151 | `propext`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `unate_basis_explicit_lb_ladder` | thm | L212 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `oracleCircuitToU2_eval` | thm | L333 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `oracleCircuit_iwamaMorizumi02_five_n_lb` | thm | L393 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `oracleCircuit_explicit_fifteen_n_bitSize_lb` | thm | L436 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `boolCircuitDAGToU2_eval` | thm | L521 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `boolCircuitDAG_iwamaMorizumi02_five_n_lb` | thm | L580 | `propext`, `Classical.choice`, `Quot.sound` |
| `Unate5nLowerBoundAndExplicitKMixedAtlas` | `boolCircuitDAG_explicit_five_n_asymptotic` | thm | L596 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.2 `FGHK16` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `FGHK16QuadSubstAndCircuitCore` | `gf2_row_dep_of_more_rows` | thm | L580 | `propext`, `Quot.sound` |
| `FGHK16QuadSubstAndCircuitCore` | `affineDisperser_survives_quadProgram` | thm | L1665 | `propext`, `Quot.sound` |
| `FGHK16GateElimPotentialCore` | `two_mul_troubledCount_le_activeInputs` | thm | L847 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16GateElimPotentialCore` | `fghkPotential86_le` | thm | L945 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `demenkov_kulikov_lp_potential_lower_bound` | thm | L546 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `demenkov_kulikov_unconditional_3n_lower_bound` | thm | L1284 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `FGHKWeighted20StepInvariant` | def | L1314 | `propext`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `fghk20_better_than_3n_lower_bound` | thm | L1376 | `propext`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `FGHK86StepInvariant` | def | L1393 | `propext`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `fghk16_exact_86_potential_lower_bound` | thm | L1457 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `troubledXorQuadKill_size_drop_4` | thm | L1503 | `propext` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `ipPairs_sharpness_refutes_3n_minus_3d` | thm | L1750 | `propext`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `exists_affineDisperser_counting` | thm | L2062 | `propext`, `Classical.choice`, `Quot.sound` |
| `FGHK16ExplicitDisperserAndSharpnessTheorem` | `exists_b2_lower_bound_3n_sub_4d` | thm | L2204 | `propext`, `Classical.choice`, `Quot.sound` |
| `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_near_max_and_linear_barrier` | thm | L86 | `propext`, `Classical.choice`, `Quot.sound` |
| `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_explicit_dispersers` | thm | L112 | `propext`, `Classical.choice`, `Quot.sound` |
| `BetterThan3nCircuitLBFGHK16Atlas` | `fghk16_bridge_zwick91_basis_contrast` | thm | L145 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.3 `Paul77` (13 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `Paul77FullBasisCircuitCore` | `b2Op_no_and_xor_bottleneck` | thm | L348 | `propext`, `Quot.sound` |
| `Paul77StorageAccessAndGateElimCore` | `hasPaulProps_substAny` | thm | L229 | `propext`, `Quot.sound` |
| `Paul77StorageAccessAndGateElimCore` | `paulProps_activeAndGateCount_ge` | thm | L995 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `firstSplitPath_disjoint` | thm | L93 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `terminal_s2_count` | thm | L483 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `paul77_active_gate_lower_bound` | thm | L1534 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `paul77_exact_2_5m_lower_bound` | thm | L2239 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `paul77_2_5n_minus_o_n_lower_bound` | thm | L2256 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `paul77_strictly_beats_2n` | thm | L2293 | `propext`, `Classical.choice`, `Quot.sound` |
| `Paul77CircuitLBAndSharpnessTheorem` | `paulFn_hasB2Size_linear` | thm | L2673 | `propext`, `Classical.choice`, `Quot.sound` |
| `FullBasisCircuitLBPaul77Atlas` | `paul77_vs_nearMax_and_linear_bounds_bridge` | thm | L66 | `propext`, `Classical.choice`, `Quot.sound` |
| `FullBasisCircuitLBPaul77Atlas` | `paul77_vs_explicit_disperser_bounds_bridge` | thm | L112 | `propext`, `Classical.choice`, `Quot.sound` |
| `FullBasisCircuitLBPaul77Atlas` | `paul77_vs_zwick91_u2_basis_bridge` | thm | L140 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.4 `HazardFree` (20 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `HazardFreeCircuitCore` | `hazardExt_coarsest_sound` | thm | L417 | `propext`, `Quot.sound` |
| `HazardFreeCircuitCore` | `isHazardFree_iff_no_hazards` | thm | L890 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `noFixedHazard_npVerifier` | def | L1454 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `threeSAT_to_noFixedHazard_red` | def | L1763 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `threeUNSAT_to_fixedHazard_red` | def | L1814 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `oneBitHazard_npVerifier` | def | L1883 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `threeSAT_to_oneBitHazard_red` | def | L2368 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `dnf_hazardFree_iff_all_primeImplicants` | thm | L2814 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `formula_hazardFree_iff_prime_implicants_and_implicates` | thm | L2890 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCircuitCore` | `jukna_hazardFree_circuit_two_pow_div_n` | thm | L3388 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardDerivativeMonotoneBridge` | `hazardFreeComplexity_eq_monotoneComplexity` | thm | L553 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardDerivativeMonotoneBridge` | `kwU_leafCount_iff_hazardFree_formula` | thm | L1539 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardDerivativeMonotoneBridge` | `kwU_depth_iff_hazardFree_formula` | thm | L1565 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardDerivativeMonotoneBridge` | `mux_hazardFree_formula_leafCount_exact` | thm | L2608 | `propext`, `Classical.choice`, `Quot.sound` |
| `KBitHazardFreeMuxCompiler` | `compileKBitHazardFree_spec` | thm | L1165 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCliqueAndSeparationTheorem` | `hazardFree_lb_of_monotone_lb` | thm | L113 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCliqueAndSeparationTheorem` | `bipPM_hazardFree_exp_lb` | thm | L166 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCliqueAndSeparationTheorem` | `bipPM_hazardFree_beats_quasipoly` | thm | L175 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCliqueAndSeparationTheorem` | `clique_hazardFree_exp_lb` | thm | L273 | `propext`, `Classical.choice`, `Quot.sound` |
| `HazardFreeCliqueAndSeparationTheorem` | `hazardFree_bmm_exact_cubic_complexity` | thm | L1060 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.5 `IPSCollapse` (21 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `IPSGeneralizedMonotoneCore` | `thrGenMonotone` | def | L290 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSGeneralizedMonotoneCore` | `depthOneFamily_total_wires_le` | thm | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSGeneralizedMonotoneCore` | `literal_on_fixSubset_of_keep_one` | thm | L672 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSRandomRestrictionCore` | `eval_alphaSweep_iff_lt` | thm | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSRandomRestrictionCore` | `bad_pair_card_le_jump` | thm | L910 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `procedureARestr_all_literals` | thm | L421 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `card_initFree_eq` | thm | L553 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `card_deletedByGate_le` | thm | L632 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `expected_freeCount_ge_per_var` | thm | L826 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `ips_procedureA_expected_free_ge` | thm | L988 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `ips_genMonotone_family_collapse` | thm | L1032 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSProcedureAProbabilistic` | `ips_layer_collapse_2_2` | thm | L1074 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_bottom_layer_collapse_restriction_unconditional` | thm | L125 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_parity_depth_d_superlinear_wire_lb_unconditional` | thm | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_parity_wire_lb_root_form_unconditional` | thm | L148 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `s5_word_wire_lb_unconditional` | thm | L159 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `gates_vs_wires_depth2_dichotomy_unconditional` | thm | L170 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_depth_dependent_wire_lb_unconditional` | thm | L186 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_vs_allender_koucky_quantifier_chasm_unconditional` | thm | L201 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ct19_sharpness_vs_ips97_and_ak10_unconditional` | thm | L224 | `propext`, `Classical.choice`, `Quot.sound` |
| `IPSLayerCollapseDischarge` | `ips_layer_collapse_full_discharge_summary` | thm | L307 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.6 `Allender89` (18 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `Allender89ProbGF2PolyAndParityCore` | `reduce_monomialCount_le` | thm | L428 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89ProbGF2PolyAndParityCore` | `probOrGF2_nonzero_err_card` | thm | L630 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89ProbGF2PolyAndParityCore` | `allender89_ac0_prob_gf2_poly` | thm | L1274 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89Depth3ThresholdCollapseCore` | `parity_eq_alt_sum_thresholds` | thm | L224 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89Depth3ThresholdCollapseCore` | `allender89_adleman_majority_derand` | thm | L970 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89Depth3ThresholdCollapseCore` | `allender89_ac0_to_depth3_maj` | thm | L1076 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `allender89_ac0_in_depth3_quasipoly_maj` | thm | L80 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `allender89_ac0_subset_quasipoly_tc0_3` | thm | L242 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `allender89_lower_bound_transfer` | thm | L259 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `allender89_super_quasipoly_not_in_ac0` | thm | L270 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `parity_exact_depth2_maj_size` | thm | L324 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `parity_not_single_threshold` | thm | L408 | `propext`, `Classical.choice`, `Quot.sound` |
| `Allender89QuasipolyTC0AndSharpnessTheorem` | `det_gf2_poly_or_degree_ge` | thm | L625 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3ThresholdAC0Allender89Atlas` | `allender89_bridge_ac0_parity_contrast` | thm | L194 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3ThresholdAC0Allender89Atlas` | `allender89_bridge_depth3_tc0_prf_frontier` | thm | L232 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3ThresholdAC0Allender89Atlas` | `allender89_bridge_threshold_natural_proofs` | thm | L274 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3ThresholdAC0Allender89Atlas` | `allender89_bridge_finite_automata` | thm | L406 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3ThresholdAC0Allender89Atlas` | `depth3ThresholdAC0_allender89_grand_atlas` | thm | L439 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.7 `MW18` (25 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `MW18EasyWitnessForNPAndNQPCore` | `mw18_nw_witness_hardness_implies_prg` | thm | L614 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `zak_delayed_diag_contradiction` | thm | L768 | `propext`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `NTimeHierarchyGap` | ind | L796 | none (`#[]`) |
| `MW18EasyWitnessForNPAndNQPCore` | `quasipoly_gap_strict` | thm | L808 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `MW18BootstrapSpec` | ind | L909 | `propext`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `mw18_easy_witness_lemma_general` | thm | L928 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `mw18_easy_witness_lemma_np` | thm | L943 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18EasyWitnessForNPAndNQPCore` | `mw18_easy_witness_lemma_nqp` | thm | L960 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `acc0ToACC0Thr_spec` | thm | L266 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `sharpSAT_to_nontrivialCAPP` | def | L475 | `propext` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `nontrivialCAPP_decides_gapSAT` | thm | L498 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `MW18AlgorithmicLBSystem` | ind | L575 | none (`#[]`) |
| `MW18NQPNotInACC0AndCircuitSATCore` | `mw18_nontrivial_capp_plus_ewl_implies_nqp_lb` | thm | L623 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `mw18_nqp_not_in_quasipoly_class` | thm | L648 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `symPlus_fastZeta_counts_exact` | thm | L693 | `propext`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `PolyMethodSymPlusCAPP` | ind | L714 | `propext` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `mw18_nqp_not_in_acc0_from_poly_method` | thm | L841 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18NQPNotInACC0AndCircuitSATCore` | `mw18_nqp_not_in_acc0_thr_from_poly_method` | thm | L859 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `np_subset_nqp_subset_nexp` | thm | L75 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `quasipoly_pow_lt_exp_eventually` | thm | L95 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `brute_force_capp_fails_quasipoly_savings` | thm | L148 | `propext`, `Quot.sound` |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `poly_savings_insufficient_for_quasipoly_gap` | thm | L163 | `propext`, `Classical.choice`, `Quot.sound` |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `zero_speedup_no_hierarchy_contradiction` | thm | L212 | none (`#[]`) |
| `MW18SharpnessHierarchyAndWitnessTheorem` | `capp_errDenom_four_not_strict` | thm | L221 | `propext` |
| `QuasipolyACC0LowerBoundsMW18Atlas` | `mw18_bridge_nisan91_design_and_nw_witness` | thm | L238 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.8 `Vino05` (18 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `Vino05PPAndMACircuitCore` | `InSize` | def | L1381 | `propext` |
| `Vino05PPAndMACircuitCore` | `InPPoly` | def | L1386 | `propext` |
| `Vino05PPAndMACircuitCore` | `card_circuits_size_le` | thm | L1458 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPAndMACircuitCore` | `exists_hard_truth_table` | thm | L1498 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPAndMACircuitCore` | `InPP` | def | L2033 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPAndMACircuitCore` | `InMA` | def | L2040 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPAndMACircuitCore` | `vino05_ma_subset_pp` | thm | L2942 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPAndMACircuitCore` | `vino05_np_subset_pp` | thm | L2965 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05WinWinCollapseAndKannanCore` | `vino05_kannan_fixed_poly_lb` | thm | L1319 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05WinWinCollapseAndKannanCore` | `core_prattCertValid` | thm | L1946 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05WinWinCollapseAndKannanCore` | `exists_lfkn_prime` | thm | L2856 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPFixedPolyLBAndSharpnessTheorem` | `vino05_pp_in_ppoly_implies_sigma2_in_ma` | thm | L2877 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPFixedPolyLBAndSharpnessTheorem` | `vinodchandran2005_pp_not_in_size_nk` | thm | L3392 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPFixedPolyLBAndSharpnessTheorem` | `vino05_pp_in_ppoly_collapses_ph_to_ma` | thm | L3408 | `propext`, `Classical.choice`, `Quot.sound` |
| `Vino05PPFixedPolyLBAndSharpnessTheorem` | `kannanDiagLang_inPPoly` | thm | L3436 | `propext`, `Classical.choice`, `Quot.sound` |
| `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_finite_automata_vs_pp_fixed_poly_lb` | thm | L74 | `propext`, `Classical.choice`, `Quot.sound` |
| `PPCircuitLowerBoundVinodchandran05Atlas` | `kannanDiagLang_slice_regular_vs_asymptotic_lb` | thm | L89 | `propext`, `Classical.choice`, `Quot.sound` |
| `PPCircuitLowerBoundVinodchandran05Atlas` | `bridge_cks_alternation_and_vino05_collapse` | thm | L134 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.9 `Raz13Tensor` (22 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `ArithmeticFormulaCentroidBalancingCore` | `exists_centroid_split` | thm | L563 | `propext`, `Classical.choice`, `Quot.sound` |
| `ArithmeticFormulaCentroidBalancingCore` | `balanceFormula_toMvPoly` | thm | L991 | `propext`, `Classical.choice`, `Quot.sound` |
| `ArithmeticFormulaCentroidBalancingCore` | `balanceFormula_leafSize_le` | thm | L996 | `propext`, `Classical.choice`, `Quot.sound` |
| `ArithmeticFormulaCentroidBalancingCore` | `balanceFormula_depth_le` | thm | L1001 | `propext`, `Classical.choice`, `Quot.sound` |
| `ArithmeticFormulaCentroidBalancingCore` | `balanceFormula_prodDepth_le` | thm | L1006 | `propext`, `Classical.choice`, `Quot.sound` |
| `FormulaHomogenizationAndSetMultilitCore` | `raz_thm1_homogAt_spec` | thm | L585 | `propext`, `Classical.choice`, `Quot.sound` |
| `FormulaHomogenizationAndSetMultilitCore` | `raz_thm1_balanced_homogenization` | thm | L869 | `propext`, `Classical.choice`, `Quot.sound` |
| `FormulaHomogenizationAndSetMultilitCore` | `setMultilinPart_mul` | thm | L1125 | `propext`, `Classical.choice`, `Quot.sound` |
| `FormulaHomogenizationAndSetMultilitCore` | `raz_thm3_setMultilin_spec` | thm | L1415 | `propext`, `Classical.choice`, `Quot.sound` |
| `FormulaHomogenizationAndSetMultilitCore` | `raz_thm3_balanced_setMultilin` | thm | L1638 | `propext`, `Classical.choice`, `Quot.sound` |
| `ExtendedSetMultilinearSynRankCore` | `hasTensorRankOn_le_synRank` | thm | L830 | `propext`, `Classical.choice`, `Quot.sound` |
| `ExtendedSetMultilinearSynRankCore` | `heavy_level_path_pigeonhole_decomposition` | thm | L899 | `propext`, `Classical.choice`, `Quot.sound` |
| `ExtendedSetMultilinearSynRankCore` | `raz_thm5_smFormula_tensorRank_le` | thm | L1526 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `raz13_general_arithFormula_tensorRank_ub` | thm | L72 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `raz13_sublog_regime_size_bound` | thm | L84 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `raz13_log_div_loglog_regime_witness` | thm | L158 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `raz13_explicit_formula_lb_of_high_tensor_rank` | thm | L217 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `raz13_main_superpoly_formula_lb_of_tensor_rank` | thm | L242 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `bridge_multilinearFormula_and_logProd` | thm | L310 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `arithCirc_arithFormula_iso` | thm | L348 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `bilinearRank_eq_orderRTensorRank` | thm | L433 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorRankArithmeticFormulaLBTheorem` | `matMulTensor_order3_rank_ge` | thm | L448 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.10 `CKSVEsym` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `CKSVPowerSumZeroDimCore` | `zero_dim_powerSum_decomp_lb` | thm | L580 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVPowerSumZeroDimCore` | `esymm_pderiv_eq_poly_eval` | thm | L857 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVPowerSumZeroDimCore` | `esym_decomp_gen_lb` | thm | L1581 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `layeredABP_block_cut_decomp` | thm | L331 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `cksv_layered_polyABP_quadratic_lb` | thm | L539 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `cksv_layered_standard_abp_quadratic_lb` | thm | L861 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `kumar19_homogeneous_abp_quadratic_lb` | thm | L881 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `arithCirc_cut_decomp` | thm | L1074 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `cksv_esymm_arithCirc_formula_lb` | thm | L1160 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVLayeredABPDepthReduction` | `cksv_powerSum_arithCirc_formula_lb` | thm | L1193 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVUnlayeredValiantCutLB` | `exists_light_bit_buckets` | thm | L281 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVUnlayeredValiantCutLB` | `unlayeredABP_edge_cut_decomp` | thm | L870 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVUnlayeredValiantCutLB` | `cksv_unlayered_valiant_cut_abp_lb` | thm | L1158 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVUnlayeredValiantCutLB` | `cksv_unlayered_standard_abp_lb` | thm | L1490 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVEsymFormulaQuadraticAtlas` | `cksv_esym_01n_formula_quadratic_lb` | thm | L134 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVEsymFormulaQuadraticAtlas` | `cksv_esym_01n_vs_benOr_nw_strassen_landscape` | thm | L178 | `propext`, `Classical.choice`, `Quot.sound` |
| `CKSVEsymFormulaQuadraticAtlas` | `cksv_kumar_abp_formula_unified_suite` | thm | L227 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.11 `TensorMatMul` (21 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `AFTExplicitOrderThreeTensorRank` | `orderDTensorRank_kron_le` | thm | L337 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `orderDTensorRank_toTensorD_eq_bilinearRank` | thm | L382 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_theorem_5_6` | thm | L1366 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_corollary_5_7` | thm | L1544 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_cubic_le_two_n_for_le_eight` | thm | L1683 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_cubic_crossover_ge_nine` | thm | L1712 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_theorem_6_5_rep_rank` | thm | L2192 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_cor_6_11_abelian_any_field` | thm | L2901 | `propext`, `Classical.choice`, `Quot.sound` |
| `AFTExplicitOrderThreeTensorRank` | `aft11_theorem_7_3_monotone_separation` | thm | L3270 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergExactMatMulRankCore` | `mvPoly_exists_eval_ne_zero_of_ne_zero` | thm | L104 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergExactMatMulRankCore` | `exists_sparse_invertible_affine` | thm | L263 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergExactMatMulRankCore` | `exists_sparse_invertible_in_basis` | thm | L557 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergExactMatMulRankCore` | `hasBilinearDecomp_compressMode1_drop` | thm | L579 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergExactMatMulRankCore` | `matMul_subst_plus_koszul_lb` | thm | L759 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_p1_blaser_lb` | thm | L1278 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_p2_eight_thirds_lb` | thm | L1294 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_general_unconditional_lb` | thm | L1310 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_crossover_boundary_84_85` | thm | L1422 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_beats_blaser_lo15_lm18` | thm | L1443 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_quantitative_3n2_minus_log_lb` | thm | L1513 | `propext`, `Classical.choice`, `Quot.sound` |
| `LandsbergThreeNSquaredMatMulLB` | `landsberg14_asymptotic_3n2_minus_little_o` | thm | L1584 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.12 `GR00` (17 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `GR00Depth3RankSupportAndDegreeCore` | `gr00_high_rank_product_support_le` | thm | L512 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00Depth3RankSupportAndDegreeCore` | `gr00_indep_product_support_card_eq` | thm | L540 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00Depth3RankSupportAndDegreeCore` | `gr00_low_rank_product_deg_le` | thm | L699 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00Depth3RankSupportAndDegreeCore` | `gr00_depth3_low_degree_plus_sparse_error` | thm | L891 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00SmolenskyTailAndExponentialLBCore` | `gr00_mod3_degree_d_error_lower_bound` | thm | L608 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00SmolenskyTailAndExponentialLBCore` | `gr00_mod3_indicator_depth3_exp_lb` | thm | L966 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00SmolenskyTailAndExponentialLBCore` | `gr00_maj_f2_depth3_exp_lb` | thm | L1697 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00SmolenskyTailAndExponentialLBCore` | `gr00_weightThreshold_fp_depth3_exp_lb` | thm | L2551 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00BenOrSharpnessAndWitnessTheorem` | `gr00_ben_or_esym_poly_depth3_large_field` | thm | L349 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00BenOrSharpnessAndWitnessTheorem` | `gr00_ben_or_esym_rat` | thm | L392 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00BenOrSharpnessAndWitnessTheorem` | `gr00_ben_or_esym_zmod_large_prime` | thm | L416 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00BenOrSharpnessAndWitnessTheorem` | `gr00_ben_or_large_field_contrast` | thm | L578 | `propext`, `Classical.choice`, `Quot.sound` |
| `GR00BenOrSharpnessAndWitnessTheorem` | `gr00_witness_f2_parity_topFanIn_one` | thm | L707 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_ac0_parity_vs_sigma_pi_sigma_mod3_bridge` | thm | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_threshold_and_natural_proofs_bridge` | thm | L373 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_finite_automata_mod3_bridge` | thm | L461 | `propext`, `Classical.choice`, `Quot.sound` |
| `Depth3FiniteFieldLowerBoundsGR00Atlas` | `gr00_cks_alternation_cvp_mod3_bridge` | thm | L738 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.13 `SDDCompile` (26 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `DM02KnowledgeCompilationMapCore` | `dnnf_consistent_iff_sat` | thm | L706 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `dnnf_entailsClause_iff` | thm | L746 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `dnnf_forgetVar_spec` | thm | L978 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `ddnnf_modelCount_eq_card` | thm | L1313 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `ddnnf_valid_iff` | thm | L1323 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `ddnnf_implicant_iff` | thm | L1339 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `smoothDDNNF_spec` | thm | L2134 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `obddToDDNNF_spec` | thm | L2358 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `ddnnf_equiv_sddnnf` | thm | L2722 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `dnf_cnf_incomparable` | thm | L3128 | `propext`, `Classical.choice`, `Quot.sound` |
| `DM02KnowledgeCompilationMapCore` | `dnnf_strictly_more_succinct_dnf` | thm | L3430 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `partition_size_ge_distinct_cofactors` | thm | L777 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `compressed_partition_size_eq_cofactors` | thm | L826 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `compressed_partition_unique` | thm | L853 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `xcd12_compressed_trimmed_sdd_canonicity` | thm | L1038 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `xcd12_compressed_normalized_sdd_canonicity` | thm | L1129 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `robddToCompressedTrimmedSDD_spec` | thm | L1330 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `sddToDDNNF_spec` | thm | L2161 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `sddNot_spec` | thm | L2360 | `propext`, `Classical.choice`, `Quot.sound` |
| `XCD12SDDCanonicityAndApplyCore` | `xcd12_uncompressed_apply_poly_size` | thm | L2996 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `vbd15_thm3_uncompressed_vs_compressed_same_vtree` | thm | L1912 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `vbd15_supp_thm6_conditioning_blowup` | thm | L1930 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `vbd15_supp_thm7_apply_conjunction_blowup` | thm | L1947 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `bova16_ghwb_sddc_cubic_ub` | thm | L2355 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `bova16_ghwb_obdd_exp_lb` | thm | L2921 | `propext`, `Classical.choice`, `Quot.sound` |
| `VBD15Bova16SDDExponentialSeparationsTheorem` | `bova16_sddc_strictly_more_succinct_obdd` | thm | L2935 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.14 `SS12PIT` (22 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `SS12ChineseRemainderIdealCore` | `cluster_crt_local` | thm | L2527 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12ChineseRemainderIdealCore` | `list_cluster_crt_local` | thm | L2996 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12ChineseRemainderIdealCore` | `factor_localProdGate` | thm | L3088 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12RankPreservingMapAndInductionCore` | `ss12_single_gate_nonvanishing_mod_local` | thm | L286 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12RankPreservingMapAndInductionCore` | `ss12_local_induction` | thm | L1018 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12RankPreservingMapAndInductionCore` | `ss12_homog_curve_preserves_nonzero` | thm | L1218 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12RankPreservingMapAndInductionCore` | `ss12_aff_curve_preserves_nonzero` | thm | L1238 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12RankPreservingMapAndInductionCore` | `mvPoly_ne_zero_exists_grid_point` | thm | L1468 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_field_independent_var_reduction` | thm | L327 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_homog_hits_over_extension` | thm | L376 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_polytime_blackbox_depth3_pit` | thm | L418 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_aff_polytime_blackbox_depth3_pit` | thm | L474 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_beats_quasipoly_exponent` | thm | L531 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_single_var_fails_k2` | thm | L589 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_single_curve_fails_k2` | thm | L629 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_grid_size_sharp` | thm | L676 | `propext`, `Classical.choice`, `Quot.sound` |
| `SS12PolyTimeBlackboxPITAndSharpnessTheorem` | `ss12_char2_witness` | thm | L776 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3PITSS12Atlas` | `ss12_blackbox_decides_ks07_circuit` | thm | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_ks07_whitebox_vs_blackbox` | thm | L132 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_ks01_sparse_vs_depth3` | thm | L227 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_finite_automata_grid_evaluation` | thm | L291 | `propext`, `Classical.choice`, `Quot.sound` |
| `BlackboxDepth3PITSS12Atlas` | `ss12_bridge_cks_aptime_pspace` | thm | L320 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.15 `SparseFPHP` (28 cited declarations)

| Module (`PNP/`) | Declaration | Kind | Line | Audited Axioms |
|---|---|---|---:|---|
| `SparseExpanderClosureAndFilterCore` | `boundary_expander_of_expander` | thm | L215 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `bipartiteClosure_card_le` | thm | L423 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `bipartiteClosure_residual_boundary_expander` | thm | L479 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `peeling_disjoint_private_holes` | thm | L531 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `chernoff_lower_tail` | thm | L791 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `chernoff_upper_tail` | thm | L866 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `pigeon_filter_lemma` | thm | L1531 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseExpanderClosureAndFilterCore` | `random_graph_non_boundary_expander_bound` | thm | L1805 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `vandermonde_span_top_of_card_ge` | thm | L68 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `fphp_filter_to_low_pseudowidth` | thm | L1027 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `fphp_axioms_proper_subspace` | thm | L1564 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `fphp_resolution_span_preservation` | thm | L1794 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `fphp_pseudowidth_lower_bound` | thm | L1934 | `propext`, `Classical.choice`, `Quot.sound` |
| `TensorLossyCountingPseudoWidthCore` | `pm_exists_balanced_partition` | thm | L2493 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_theorem_4_4_finite` | thm | L115 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb` | thm | L197 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_corollary_4_5_random_fphp_dagRes_lb` | thm | L734 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb` | thm | L1099 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `resolution_length_lower_bound` | thm | L1134 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `bsw_exponent_vanishes_sparse_fphp` | thm | L1264 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `sparse_fphp_exponent_collapses_at_razborov_threshold` | thm | L1292 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_theorem_5_4_sparse_pm_dagRes_lb` | thm | L2637 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseGraphFPHPAndPMResolutionTheorem` | `dRNRS25_theorem_5_4_pmCNF_dagRes_lb` | thm | L3364 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseWeakPHPPseudoWidthResolutionAtlas` | `sparse_expander_filter_tensor_core_synthesis` | thm | L125 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseWeakPHPPseudoWidthResolutionAtlas` | `drnrs25_sparse_fphp_and_pm_resolution_synthesis` | thm | L159 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseWeakPHPPseudoWidthResolutionAtlas` | `bridge_bsw_width_size_barrier_broken_by_sparse_fphp` | thm | L208 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseWeakPHPPseudoWidthResolutionAtlas` | `bridge_balanced_expander_php_odd_pm_vs_unbalanced_sparse_pm` | thm | L229 | `propext`, `Classical.choice`, `Quot.sound` |
| `SparseWeakPHPPseudoWidthResolutionAtlas` | `bridge_raz_razborov_wphp_and_sparse_dense_threshold` | thm | L268 | `propext`, `Classical.choice`, `Quot.sound` |

