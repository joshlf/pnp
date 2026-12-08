# Artifact Map for `bounded-unprovability-automata-verification-and-security-lean4`

*Authored by an AI agent acting on joshlf's behalf.*

- **Public Repository & Pinned Commit:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) at commit `75dd83f6ae3cbdaf96c767bc020f43efe7a8aa85` (`0/60` source drift vs. the working source tree; `59/60` non-synthetic Lake build-trace source-hash matches, with `AccessControlAndInformationFlowAtlas` missing a `.trace` file alongside its precompiled `.olean`/`.ilean` binaries).
- **Scope:** `15` frontier clusters (`60` compiled Lean 4.34.0 modules across `4` tracks): `120,523` POSIX `wc -l` lines (`120,524` physical lines, as `PNP/YanTightBuchiComplementLowerBoundTheorem.lean` [`3,493` / `3,494`] lacks a trailing newline), `104,533` logical lines outside comments (`LLoC`), `27,054` raw `moduleData.constNames` (`27,053` cluster-owned declarations under `env.getModuleIdxFor?`, deducting `1` cross-module compiler-generated equational lemma `PNP.QBFFregeStrategyCore.qLitToPForm.eq_1` inside `ImplicationFreeDependencySchemesCore`; importing full 16-module tracks simultaneously additionally deduplicates `2` compiler equational lemmas `splitVarZ.eq_1` and `Fin.succ.eq_1`), `16,442` exported owned declarations, `9,476` zero-axiom `#[]` (`35.03%`), `19,653` choice-free (`72.65%`), `7,400` uses-choice (`27.35%`), `26,878` computable (`99.35%`; `35/60` modules `100%` computable), `175` `noncomputable` (`121` exported + `54` private across `25/60` modules), `22/60` (`36.67%`) zero direct `import Mathlib.*` modules, `0` `sorry`s, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, and `412,101,424` bytes (`393.01` MiB) precompiled `.olean` artifacts.
- **Audit Convention:** All counts, line anchors (`sL`), kinds, and axiom sets in §§1–5 and §8 were computed natively inside Lean 4.34.0 `CoreM` (`Lean.collectAxioms`, `!Lean.isNoncomputable`, `env.getModuleIdxFor?`, and `findDeclarationRanges?`, which starts at a declaration's preceding `/-- ... -/` doc-comment if present). Every cited claim in `main.tex` and §8 uses an audited `tm = 0` declaration verified free of all §4 exclusions and §5 `Peano` hypotheses.

---

## 1. Cluster and Track Native Lean `CoreM` Summary

| Track / Cluster | Files | `wc -l` | `LLoC` | `Owned` | `Raw` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `ZM` | `.olean` (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `GameWitnessing` | 4 | 6,376 | 5,217 | 1,271 | 1,271 | 1,153 | 366 | 1,013 | 258 | 1,269 | 2 (2/0) | 1/4 | 15.92 |
| `UniformRefuters` | 4 | 6,735 | 5,591 | 1,565 | 1,565 | 1,199 | 599 | 1,137 | 428 | 1,563 | 2 (2/0) | 2/4 | 23.42 |
| `RazborovCore` | 4 | 3,643 | 3,129 | 498 | 498 | 327 | 21 | 162 | 336 | 496 | 2 (0/2) | 1/4 | 7.62 |
| `ChewQBF` | 4 | 13,954 | 12,722 | 3,205 | 3,206 | 995 | 753 | 2,589 | 616 | 3,204 | 1 (0/1) | 4/4 | 49.54 |
| **Track 1 --- Bounded-Arithmetic Unprovability, DAG-Resolution, and QBF Proof Complexity** | **16** | **30,708** | **26,659** | **6,539** | **6,540** | **3,674** | **1,739** | **4,901** | **1,638** | **6,532** | **7 (4/3)** | **8/16** | **96.51** |
| `DPDAEquiv` | 4 | 12,675 | 11,658 | 3,284 | 3,284 | 2,043 | 1,355 | 2,337 | 947 | 3,227 | 57 (49/8) | 1/4 | 59.15 |
| `TightBuchi` | 4 | 9,471 | 8,316 | 1,517 | 1,517 | 1,142 | 223 | 794 | 723 | 1,483 | 34 (25/9) | 1/4 | 29.65 |
| `CFHGHyperLTL` | 4 | 7,555 | 6,139 | 2,122 | 2,122 | 1,616 | 1,092 | 1,823 | 299 | 2,121 | 1 (1/0) | 1/4 | 18.39 |
| `TwinWidth` | 4 | 11,628 | 10,857 | 4,686 | 4,686 | 1,209 | 1,579 | 3,657 | 1,029 | 4,682 | 4 (0/4) | 4/4 | 56.52 |
| **Track 2 --- Formal Languages, Omega-Automata, Hyperproperties, and Twin-Width** | **16** | **41,329** | **36,970** | **11,609** | **11,609** | **6,010** | **4,249** | **8,611** | **2,998** | **11,513** | **96 (75/21)** | **7/16** | **163.71** |
| `SupervisoryDES` | 4 | 9,857 | 8,461 | 1,915 | 1,915 | 1,282 | 879 | 1,607 | 308 | 1,904 | 11 (4/7) | 0/4 | 21.72 |
| `CounterNetsVASS` | 4 | 8,219 | 6,939 | 1,420 | 1,420 | 1,164 | 206 | 733 | 687 | 1,408 | 12 (12/0) | 1/4 | 26.35 |
| `DistMSTStab` | 4 | 5,594 | 4,230 | 1,421 | 1,421 | 1,324 | 804 | 1,204 | 217 | 1,421 | 0 (0/0) | 1/4 | 13.74 |
| `LinearLoopHull` | 4 | 7,912 | 6,891 | 599 | 599 | 537 | 100 | 283 | 316 | 594 | 5 (5/0) | 2/4 | 18.68 |
| **Track 3 --- Supervisory Control, Counter/Petri Nets, Distributed Stabilization, and Linear Loops** | **16** | **31,582** | **26,521** | **5,355** | **5,355** | **4,307** | **1,989** | **3,827** | **1,528** | **5,327** | **28 (21/7)** | **4/16** | **80.48** |
| `AccessIFC` | 4 | 8,143 | 7,410 | 2,442 | 2,442 | 1,483 | 1,372 | 1,855 | 587 | 2,409 | 33 (10/23) | 1/4 | 32.80 |
| `FuncInversion` | 4 | 5,190 | 4,345 | 567 | 567 | 561 | 72 | 195 | 372 | 556 | 11 (11/0) | 1/4 | 9.71 |
| `TrapdoorHNP` | 4 | 3,571 | 2,628 | 541 | 541 | 407 | 55 | 264 | 277 | 541 | 0 (0/0) | 1/4 | 9.80 |
| **Track 4 --- Access Control, Information Flow, Inversion Tradeoffs, and Algebraic Trapdoors** | **12** | **16,904** | **14,383** | **3,550** | **3,550** | **2,451** | **1,499** | **2,314** | **1,236** | **3,506** | **44 (21/23)** | **3/12** | **52.31** |
| **Grand Total** | **60** | **120,523** | **104,533** | **27,053** | **27,054** | **16,442** | **9,476** | **19,653** | **7,400** | **26,878** | **175 (121/54)** | **22/60** | **393.01** |

---

## 2. Complete 60-Module Native Lean `CoreM` Audit Table

| Module (`PNP/`) | Cluster | `wc -l` | `LLoC` | `Owned` | `Raw` | `Exp.` | `#[]` | `CF` | `Ch` | `Comp.` | `nc` (`e/p`) | `ZM` | `.olean` (B) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `TreeExplorationHerbrandGameCore` | `GameWitnessing` | 1,515 | 1,198 | 336 | 336 | 315 | 133 | 280 | 56 | 336 | 0 (0/0) | No | 3,463,928 |
| `LiOliveiraBoundedAlternationWitnessing` | `GameWitnessing` | 3,493 | 3,127 | 718 | 718 | 624 | 184 | 537 | 181 | 716 | 2 (2/0) | No | 11,789,120 |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `GameWitnessing` | 964 | 658 | 212 | 212 | 209 | 49 | 196 | 16 | 212 | 0 (0/0) | No | 1,251,320 |
| `GameTheoreticWitnessingAndReverseMathAtlas` | `GameWitnessing` | 404 | 234 | 5 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | Yes | 192,520 |
| `CLO25CoNondetCircuitRefuterCore` | `UniformRefuters` | 1,567 | 1,232 | 599 | 599 | 504 | 324 | 518 | 81 | 598 | 1 (1/0) | No | 4,338,864 |
| `CLO25UniformRefuterSubexpNPTheorem` | `UniformRefuters` | 3,402 | 3,050 | 626 | 626 | 389 | 132 | 333 | 293 | 626 | 0 (0/0) | Yes | 17,298,080 |
| `Atserias06BlackBoxSATRefuterCore` | `UniformRefuters` | 1,517 | 1,174 | 334 | 334 | 300 | 143 | 286 | 48 | 333 | 1 (1/0) | No | 2,691,968 |
| `UniformRefutersUnconditionalIS12Atlas` | `UniformRefuters` | 249 | 135 | 6 | 6 | 6 | 0 | 0 | 6 | 6 | 0 (0/0) | Yes | 230,304 |
| `PositiveCalculusFPHPNormalFormCore` | `RazborovCore` | 660 | 523 | 159 | 159 | 134 | 10 | 69 | 90 | 159 | 0 (0/0) | No | 1,425,416 |
| `RazborovPigeonFilterPseudoWidthCore` | `RazborovCore` | 1,593 | 1,473 | 207 | 207 | 91 | 4 | 70 | 137 | 205 | 2 (0/2) | No | 3,993,880 |
| `RazborovMatroidTensorCoreBoundTheorem` | `RazborovCore` | 1,060 | 919 | 119 | 119 | 89 | 7 | 23 | 96 | 119 | 0 (0/0) | No | 2,444,384 |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `RazborovCore` | 330 | 214 | 13 | 13 | 13 | 0 | 0 | 13 | 13 | 0 (0/0) | Yes | 128,824 |
| `BoundedAltQResExpansionSimulation` | `ChewQBF` | 3,499 | 3,251 | 541 | 541 | 121 | 123 | 477 | 64 | 541 | 0 (0/0) | Yes | 12,636,776 |
| `QRATStrategyExtractionHardness` | `ChewQBF` | 3,464 | 3,131 | 637 | 637 | 307 | 224 | 516 | 121 | 637 | 0 (0/0) | Yes | 7,587,464 |
| `ImplicationFreeDependencySchemesCore` | `ChewQBF` | 3,493 | 2,980 | 905 | 906 | 461 | 194 | 857 | 48 | 905 | 0 (0/0) | Yes | 8,311,272 |
| `IndExtFregeUniversalRedSimulationAtlas` | `ChewQBF` | 3,498 | 3,360 | 1,122 | 1,122 | 106 | 212 | 739 | 383 | 1,121 | 1 (0/1) | Yes | 23,414,768 |
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `DPDAEquiv` | 3,490 | 3,242 | 1,039 | 1,039 | 721 | 489 | 815 | 224 | 1,029 | 10 (10/0) | No | 19,392,368 |
| `SenizerguesStirlingJancarDPDAEquivCore` | `DPDAEquiv` | 3,346 | 3,085 | 1,071 | 1,071 | 794 | 494 | 811 | 260 | 1,059 | 12 (12/0) | No | 12,521,608 |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `DPDAEquiv` | 3,443 | 3,122 | 735 | 735 | 319 | 202 | 420 | 315 | 707 | 28 (20/8) | No | 17,447,776 |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `DPDAEquiv` | 2,396 | 2,209 | 439 | 439 | 209 | 170 | 291 | 148 | 432 | 7 (7/0) | Yes | 12,657,400 |
| `YanFullAutomataReductionCore` | `TightBuchi` | 2,288 | 1,962 | 435 | 435 | 341 | 110 | 328 | 107 | 431 | 4 (4/0) | No | 5,109,088 |
| `TightLevelRankingCombinatoricsCore` | `TightBuchi` | 3,311 | 3,022 | 456 | 456 | 389 | 59 | 162 | 294 | 443 | 13 (10/3) | No | 14,358,472 |
| `YanTightBuchiComplementLowerBoundTheorem` | `TightBuchi` | 3,493 | 3,126 | 621 | 621 | 407 | 54 | 304 | 317 | 604 | 17 (11/6) | No | 11,459,088 |
| `TightBuchiComplementationBoundsAtlas` | `TightBuchi` | 379 | 206 | 5 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | Yes | 165,328 |
| `ContextFreeHypergrammarCore` | `CFHGHyperLTL` | 3,487 | 2,992 | 745 | 745 | 446 | 238 | 652 | 93 | 745 | 0 (0/0) | No | 8,698,416 |
| `HyperpropertySafetyLivenessCore` | `CFHGHyperLTL` | 1,098 | 807 | 149 | 149 | 148 | 28 | 74 | 75 | 149 | 0 (0/0) | No | 1,148,512 |
| `HyperLTLAlternationAutomataTheorem` | `CFHGHyperLTL` | 2,607 | 2,131 | 1,220 | 1,220 | 1,014 | 826 | 1,097 | 123 | 1,219 | 1 (1/0) | No | 9,180,920 |
| `HyperlanguagesAndCFHGAtlas` | `CFHGHyperLTL` | 363 | 209 | 8 | 8 | 8 | 0 | 0 | 8 | 8 | 0 (0/0) | Yes | 257,472 |
| `MixedMinorMatrixTwinWidthCore` | `TwinWidth` | 3,495 | 3,339 | 1,442 | 1,442 | 294 | 363 | 1,228 | 214 | 1,442 | 0 (0/0) | Yes | 19,303,880 |
| `ContractionSequenceFOModelCheck` | `TwinWidth` | 3,437 | 3,049 | 947 | 947 | 612 | 531 | 813 | 134 | 947 | 0 (0/0) | Yes | 8,037,624 |
| `TwinWidthSmallClassesAndChiBound` | `TwinWidth` | 3,450 | 3,372 | 2,080 | 2,080 | 249 | 670 | 1,447 | 633 | 2,076 | 4 (0/4) | Yes | 28,314,432 |
| `OrderedGraphTwinWidthDichotomyAtlas` | `TwinWidth` | 1,246 | 1,097 | 217 | 217 | 54 | 15 | 169 | 48 | 217 | 0 (0/0) | Yes | 3,612,568 |
| `RamadgeWonhamControllabilityCore` | `SupervisoryDES` | 1,013 | 682 | 216 | 216 | 213 | 143 | 184 | 32 | 216 | 0 (0/0) | No | 951,008 |
| `LinWonhamObservabilityNormalityCore` | `SupervisoryDES` | 2,211 | 1,849 | 580 | 580 | 458 | 314 | 496 | 84 | 576 | 4 (4/0) | No | 5,294,368 |
| `RudieWonhamTripakisDecentralizedControl` | `SupervisoryDES` | 3,147 | 2,834 | 424 | 424 | 253 | 192 | 361 | 63 | 424 | 0 (0/0) | No | 5,005,896 |
| `KomendaMasopustObservationConsistencyAtlas` | `SupervisoryDES` | 3,486 | 3,096 | 695 | 695 | 358 | 230 | 566 | 129 | 688 | 7 (0/7) | No | 11,520,984 |
| `Almagor24CounterNetDimensionCore` | `CounterNetsVASS` | 2,552 | 2,148 | 388 | 388 | 385 | 82 | 198 | 190 | 380 | 8 (8/0) | No | 7,860,608 |
| `JLL77FreeChoicePetriNonLivenessCore` | `CounterNetsVASS` | 1,783 | 1,442 | 282 | 282 | 261 | 25 | 64 | 218 | 278 | 4 (4/0) | No | 4,188,704 |
| `BHMR21AffineIntVASSUndecidabilityTheorem` | `CounterNetsVASS` | 3,480 | 3,103 | 743 | 743 | 511 | 99 | 471 | 272 | 743 | 0 (0/0) | No | 15,377,472 |
| `CounterNetsPetriAndAffineVASSAtlas` | `CounterNetsVASS` | 404 | 246 | 7 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | Yes | 198,168 |
| `GHS83AsyncFIFORefinementCore` | `DistMSTStab` | 1,404 | 985 | 606 | 606 | 599 | 512 | 559 | 47 | 606 | 0 (0/0) | No | 3,532,304 |
| `Awerbuch87LinearTimeMSTTheorem` | `DistMSTStab` | 553 | 304 | 233 | 233 | 223 | 112 | 206 | 27 | 233 | 0 (0/0) | No | 1,349,584 |
| `SelfStabilizingDaemonAtomicityCore` | `DistMSTStab` | 3,218 | 2,692 | 576 | 576 | 496 | 180 | 439 | 137 | 576 | 0 (0/0) | No | 9,295,944 |
| `DistributedMSTAndStabilizationAtlas` | `DistMSTStab` | 419 | 249 | 6 | 6 | 6 | 0 | 0 | 6 | 6 | 0 (0/0) | Yes | 226,776 |
| `RationalPolyhedronBitSizeCore` | `LinearLoopHull` | 3,215 | 2,888 | 222 | 222 | 195 | 43 | 118 | 104 | 220 | 2 (2/0) | No | 7,257,416 |
| `IntegerHullBitSizeAndMeyerTheorem` | `LinearLoopHull` | 932 | 788 | 37 | 37 | 37 | 0 | 13 | 24 | 37 | 0 (0/0) | Yes | 2,416,136 |
| `LinearLoopRankingDichotomyCore` | `LinearLoopHull` | 3,465 | 3,043 | 330 | 330 | 295 | 57 | 152 | 178 | 327 | 3 (3/0) | No | 9,646,824 |
| `LinearLoopTerminationComplexityAtlas` | `LinearLoopHull` | 300 | 172 | 10 | 10 | 10 | 0 | 0 | 10 | 10 | 0 (0/0) | Yes | 266,272 |
| `HRU76SafetyAndTakeGrantLinearCore` | `AccessIFC` | 3,500 | 3,359 | 1,325 | 1,325 | 569 | 474 | 825 | 500 | 1,297 | 28 (5/23) | No | 21,355,424 |
| `VolpanoSmith97TSNINoninterferenceCore` | `AccessIFC` | 1,091 | 882 | 189 | 189 | 170 | 148 | 173 | 16 | 188 | 1 (1/0) | No | 1,778,048 |
| `MSZ06RobustDeclassificationTheorem` | `AccessIFC` | 3,340 | 3,033 | 923 | 923 | 739 | 750 | 857 | 66 | 919 | 4 (4/0) | No | 10,778,648 |
| `AccessControlAndInformationFlowAtlas` | `AccessIFC` | 212 | 136 | 5 | 5 | 5 | 0 | 0 | 5 | 5 | 0 (0/0) | Yes | 477,976 |
| `Hellman80FiatNaor00InversionTradeoffCore` | `FuncInversion` | 1,428 | 1,170 | 163 | 163 | 163 | 1 | 38 | 125 | 155 | 8 (8/0) | No | 3,378,568 |
| `Yao90DTT10CompressionInversionLB` | `FuncInversion` | 2,320 | 2,090 | 249 | 249 | 246 | 45 | 95 | 154 | 249 | 0 (0/0) | No | 4,622,696 |
| `CDGS18AIROMBitFixingPresamplingCore` | `FuncInversion` | 1,062 | 848 | 146 | 146 | 143 | 26 | 60 | 86 | 143 | 3 (3/0) | No | 1,976,168 |
| `FunctionInversionTradeoffAndPresamplingAtlas` | `FuncInversion` | 380 | 237 | 9 | 9 | 9 | 0 | 2 | 7 | 9 | 0 (0/0) | Yes | 202,792 |
| `ACGS88NoisyRSABitInversionCore` | `TrapdoorHNP` | 1,240 | 966 | 202 | 202 | 155 | 38 | 123 | 79 | 202 | 0 (0/0) | No | 3,136,048 |
| `FS00ElementaryRSARabinHardCore` | `TrapdoorHNP` | 791 | 580 | 57 | 57 | 55 | 1 | 19 | 38 | 57 | 0 (0/0) | No | 1,562,328 |
| `BV96HiddenNumberProblemLatticeCore` | `TrapdoorHNP` | 1,190 | 891 | 275 | 275 | 190 | 16 | 122 | 153 | 275 | 0 (0/0) | No | 5,222,496 |
| `AlgebraicTrapdoorBitSecurityAtlas` | `TrapdoorHNP` | 350 | 191 | 7 | 7 | 7 | 0 | 0 | 7 | 7 | 0 (0/0) | Yes | 357,928 |

*Notes:* `YanTightBuchiComplementLowerBoundTheorem.lean` has `3,493` POSIX `wc -l` lines and `3,494` physical lines (missing trailing newline; total `120,523` `wc -l` / `120,524` physical). `ImplicationFreeDependencySchemesCore` has `raw = 906` vs. `owned = 905` due to `PNP.QBFFregeStrategyCore.qLitToPForm.eq_1`. All `60/60` modules have `0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` `maxHeartbeats` overrides, and `0` drift vs. the working source tree.

---

## 3. Complete Inventory of All 175 `noncomputable` Declarations (121 Exported, 54 Private)

Across the `25/60` modules with non-zero counts (`35/60` modules are `100%` computable), all `175` `noncomputable` declarations are itemized below:

| No. | Cluster | Module | Declaration | Vis. | Line (`sL`) | Axioms |
|---:|---|---|---|---|---:|---|
| 1 | `GameWitnessing` | `LiOliveiraBoundedAlternationWitnessing` | `PNP.LiOliveiraBoundedAlternationWitnessing.firstBranchVal` | exp | L230 | `propext`, `Classical.choice`, `Quot.sound` |
| 2 | `GameWitnessing` | `LiOliveiraBoundedAlternationWitnessing` | `PNP.LiOliveiraBoundedAlternationWitnessing.compileSkTerm` | exp | L2066 | `propext`, `Classical.choice`, `Quot.sound` |
| 3 | `UniformRefuters` | `CLO25CoNondetCircuitRefuterCore` | `PNP.CLO25CoNondetCircuitRefuterCore.subexponentialTime` | exp | L1291 | `propext`, `Classical.choice`, `Quot.sound` |
| 4 | `UniformRefuters` | `Atserias06BlackBoxSATRefuterCore` | `PNP.Atserias06BlackBoxSATRefuterCore.randSuccessProb` | exp | L238 | `propext`, `Classical.choice`, `Quot.sound` |
| 5 | `RazborovCore` | `RazborovPigeonFilterPseudoWidthCore` | `_private.PNP.RazborovPigeonFilterPseudoWidthCore.0.PNP.RazborovPigeonFilterPseudoWidthCore.strengthenPCStep` | priv | L1224 | `propext`, `Classical.choice`, `Quot.sound` |
| 6 | `RazborovCore` | `RazborovPigeonFilterPseudoWidthCore` | `_private.PNP.RazborovPigeonFilterPseudoWidthCore.0.PNP.RazborovPigeonFilterPseudoWidthCore.strengthenPCSteps` | priv | L1246 | `propext`, `Classical.choice`, `Quot.sound` |
| 7 | `ChewQBF` | `IndExtFregeUniversalRedSimulationAtlas` | `_private.PNP.IndExtFregeUniversalRedSimulationAtlas.0.PNP.IndExtFregeUniversalRedSimulationAtlas.dqresToIndExt` | priv | L675 | `propext`, `Classical.choice`, `Quot.sound` |
| 8 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.pdaTailPool` | exp | L359 | `propext`, `Classical.choice`, `Quot.sound` |
| 9 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.pdaGrammarRules` | exp | L368 | `propext`, `Classical.choice`, `Quot.sound` |
| 10 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.pdaGrammar` | exp | L395 | `propext`, `Classical.choice`, `Quot.sound` |
| 11 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.activeNT` | exp | L634 | `propext`, `Classical.choice`, `Quot.sound` |
| 12 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.consQuotSummary` | exp | L892 | `propext`, `Classical.choice`, `Quot.sound` |
| 13 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.quotSummaryOfStack` | exp | L907 | `propext`, `Classical.choice`, `Quot.sound` |
| 14 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.buildQuotPushed` | exp | L1001 | `propext`, `Classical.choice`, `Quot.sound` |
| 15 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.summarySplitPDA` | exp | L1210 | `propext`, `Classical.choice`, `Quot.sound` |
| 16 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.invGSMPDA` | exp | L1846 | `propext`, `Classical.choice`, `Quot.sound` |
| 17 | `DPDAEquiv` | `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.quotPDA` | exp | L2148 | `propext`, `Classical.choice`, `Quot.sound` |
| 18 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.pushOpToFOTerm` | exp | L259 | `propext`, `Classical.choice`, `Quot.sound` |
| 19 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.dpdaToDetFOG` | exp | L279 | `propext`, `Classical.choice`, `Quot.sound` |
| 20 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.acceptTbl` | exp | L2695 | `propext`, `Classical.choice`, `Quot.sound` |
| 21 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.updateAcceptTbl` | exp | L2698 | `propext`, `Classical.choice`, `Quot.sound` |
| 22 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.foldAcceptTbl` | exp | L2713 | `propext`, `Classical.choice`, `Quot.sound` |
| 23 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.annotateAccPush` | exp | L2721 | `propext`, `Classical.choice`, `Quot.sound` |
| 24 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.annotateAccStack` | exp | L2726 | `propext`, `Classical.choice`, `Quot.sound` |
| 25 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.epsCollapse` | exp | L2755 | `propext`, `Classical.choice`, `Quot.sound` |
| 26 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.readPushList` | exp | L2767 | `propext`, `Classical.choice`, `Quot.sound` |
| 27 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.normRevTails` | exp | L2777 | `propext`, `Classical.choice`, `Quot.sound` |
| 28 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.normReadPushOp` | exp | L2817 | `propext`, `Classical.choice`, `Quot.sound` |
| 29 | `DPDAEquiv` | `SenizerguesStirlingJancarDPDAEquivCore` | `PNP.SenizerguesStirlingJancarDPDAEquivCore.atlasToKnuthDPDA` | exp | L2860 | `propext`, `Classical.choice`, `Quot.sound` |
| 30 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.instFintypeLookaheadBuf` | exp | L80 | `propext`, `Classical.choice`, `Quot.sound` |
| 31 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.firstKSet` | exp | L91 | `propext`, `Classical.choice`, `Quot.sound` |
| 32 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.foldFirstK` | exp | L255 | `propext`, `Classical.choice`, `Quot.sound` |
| 33 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.annotateLLPush` | exp | L283 | `propext`, `Classical.choice`, `Quot.sound` |
| 34 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.annotateLLStack` | exp | L293 | `propext`, `Classical.choice`, `Quot.sound` |
| 35 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.instFintypeLLState` | exp | L317 | `propext`, `Classical.choice`, `Quot.sound` |
| 36 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.llkCandidates` | exp | L324 | `propext`, `Classical.choice`, `Quot.sound` |
| 37 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.llkExpandNT` | exp | L352 | `propext`, `Classical.choice`, `Quot.sound` |
| 38 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.llkPredPDA` | exp | L388 | `propext`, `Classical.choice`, `Quot.sound` |
| 39 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.instFintypeBStack` | exp | L901 | `propext`, `Classical.choice`, `Quot.sound` |
| 40 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.epsStepB` | exp | L921 | `propext`, `Classical.choice`, `Quot.sound` |
| 41 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.epsCloseB` | exp | L933 | `propext`, `Classical.choice`, `Quot.sound` |
| 42 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.stepTokB` | exp | L941 | `propext`, `Classical.choice`, `Quot.sound` |
| 43 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpdaBoundedToDFA` | exp | L957 | `propext`, `Classical.choice`, `Quot.sound` |
| 44 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dfaToKnuthDPDA` | exp | L1243 | `propext`, `Classical.choice`, `Quot.sound` |
| 45 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_dfa_decidable_of_cutoff` | exp | L1319 | `propext`, `Classical.choice`, `Quot.sound` |
| 46 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_regularity_decidable_of_bound` | exp | L1336 | `propext`, `Classical.choice`, `Quot.sound` |
| 47 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_llk_decidable_of_cutoff` | exp | L1354 | `propext`, `Classical.choice`, `Quot.sound` |
| 48 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_oneCounter_decidable_of_cutoff` | exp | L1924 | `propext`, `Classical.choice`, `Quot.sound` |
| 49 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.kTurn_equiv_decidable_of_cutoff` | exp | L2474 | `propext`, `Classical.choice`, `Quot.sound` |
| 50 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.tripleChains` | priv | L2791 | `propext`, `Classical.choice`, `Quot.sound` |
| 51 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.dpdaTripleGrammar` | priv | L2839 | `propext`, `Classical.choice`, `Quot.sound` |
| 52 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.sdUsedNT` | priv | L3066 | `propext`, `Classical.choice`, `Quot.sound` |
| 53 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.sdUsedBlock` | priv | L3069 | `propext`, `Classical.choice`, `Quot.sound` |
| 54 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.sdUsedPrefix` | priv | L3072 | `propext`, `Classical.choice`, `Quot.sound` |
| 55 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.sdUsedTm` | priv | L3075 | `propext`, `Classical.choice`, `Quot.sound` |
| 56 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.instFintypeSDState` | priv | L3102 | `propext`, `Classical.choice`, `Quot.sound` |
| 57 | `DPDAEquiv` | `StearnsValiantDPDARegularityAndStrictDetCore` | `_private.PNP.StearnsValiantDPDARegularityAndStrictDetCore.0.PNP.StearnsValiantStrictDet.strictDetPDA` | priv | L3112 | `propext`, `Classical.choice`, `Quot.sound` |
| 58 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.loopTable` | exp | L346 | `propext`, `Classical.choice`, `Quot.sound` |
| 59 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.updateLoopTable` | exp | L350 | `propext`, `Classical.choice`, `Quot.sound` |
| 60 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.foldLoopTable` | exp | L367 | `propext`, `Classical.choice`, `Quot.sound` |
| 61 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.annotatePush` | exp | L377 | `propext`, `Classical.choice`, `Quot.sound` |
| 62 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.annotateStack` | exp | L383 | `propext`, `Classical.choice`, `Quot.sound` |
| 63 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.compPDA` | exp | L419 | `propext`, `Classical.choice`, `Quot.sound` |
| 64 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `PNP.DPDADecidabilityAndBinaryDCFLAtlas.interRegPDA` | exp | L947 | `propext`, `Classical.choice`, `Quot.sound` |
| 65 | `TightBuchi` | `YanFullAutomataReductionCore` | `PNP.YanFullAutomataReductionCore.concatOmega` | exp | L500 | `propext`, `Classical.choice`, `Quot.sound` |
| 66 | `TightBuchi` | `YanFullAutomataReductionCore` | `PNP.YanFullAutomataReductionCore.wordTtoF` | exp | L1239 | `propext`, `Classical.choice`, `Quot.sound` |
| 67 | `TightBuchi` | `YanFullAutomataReductionCore` | `PNP.YanFullAutomataReductionCore.wordFtoT` | exp | L1243 | `propext`, `Classical.choice`, `Quot.sound` |
| 68 | `TightBuchi` | `YanFullAutomataReductionCore` | `PNP.YanFullAutomataReductionCore.wordDrop` | exp | L1357 | `propext`, `Classical.choice`, `Quot.sound` |
| 69 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.surjCount` | exp | L75 | `propext`, `Classical.choice`, `Quot.sound` |
| 70 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.qRankingCount` | exp | L274 | `propext`, `Classical.choice`, `Quot.sound` |
| 71 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.yanLowerBound` | exp | L278 | `propext`, `Classical.choice`, `Quot.sound` |
| 72 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.totalQRankingCount` | exp | L290 | `propext`, `Classical.choice`, `Quot.sound` |
| 73 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.yanAsymptoticLB` | exp | L1487 | `propext`, `Classical.choice`, `Quot.sound` |
| 74 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.fkvPhase2ForM` | exp | L1883 | `propext`, `Classical.choice`, `Quot.sound` |
| 75 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.fkvPhase2StateCount` | exp | L1890 | `propext`, `Classical.choice`, `Quot.sound` |
| 76 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.fkvStateFintype` | exp | L2072 | `propext`, `Classical.choice`, `Quot.sound` |
| 77 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.fkvStateEquiv` | exp | L2078 | `propext`, `Classical.choice`, `Quot.sound` |
| 78 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `PNP.TightLevelRankingCombinatoricsCore.fkvComplement` | exp | L2100 | `propext`, `Classical.choice`, `Quot.sound` |
| 79 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `_private.PNP.TightLevelRankingCombinatoricsCore.0.PNP.TightLevelRankingCombinatoricsCore.fkvReach` | priv | L2138 | `propext`, `Classical.choice`, `Quot.sound` |
| 80 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `_private.PNP.TightLevelRankingCombinatoricsCore.0.PNP.TightLevelRankingCombinatoricsCore.fkvLayer` | priv | L2164 | `propext`, `Classical.choice`, `Quot.sound` |
| 81 | `TightBuchi` | `TightLevelRankingCombinatoricsCore` | `_private.PNP.TightLevelRankingCombinatoricsCore.0.PNP.TightLevelRankingCombinatoricsCore.fkvBreakpoint` | priv | L2174 | `propext`, `Classical.choice`, `Quot.sound` |
| 82 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.wordDescUpTo` | exp | L74 | `propext`, `Classical.choice`, `Quot.sound` |
| 83 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.wordDesc` | exp | L162 | `propext`, `Classical.choice`, `Quot.sound` |
| 84 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.cWord7` | exp | L188 | `propext`, `Classical.choice`, `Quot.sound` |
| 85 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.wSeg7` | exp | L200 | `propext`, `Classical.choice`, `Quot.sound` |
| 86 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.yanBestM` | exp | L411 | `propext`, `Classical.choice`, `Quot.sound` |
| 87 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.yanRankEquiv` | priv | L434 | `propext`, `Classical.choice`, `Quot.sound` |
| 88 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.yanRankSeq` | exp | L438 | `propext`, `Classical.choice`, `Quot.sound` |
| 89 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.yanHardWord7` | exp | L462 | `propext`, `Classical.choice`, `Quot.sound` |
| 90 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.pgclVisitAll` | priv | L1713 | `propext`, `Classical.choice`, `Quot.sound` |
| 91 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.pgclSegUpTo` | priv | L1847 | `propext`, `Classical.choice`, `Quot.sound` |
| 92 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.pgclSeg` | exp | L1860 | `propext`, `Classical.choice`, `Quot.sound` |
| 93 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwRankStateFintype` | exp | L2516 | `propext`, `Classical.choice`, `Quot.sound` |
| 94 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwRankStateEquiv` | exp | L2521 | `propext`, `Classical.choice`, `Quot.sound` |
| 95 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwRankComplement` | exp | L2562 | `propext`, `Classical.choice`, `Quot.sound` |
| 96 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwReach` | priv | L2608 | `propext`, `Classical.choice`, `Quot.sound` |
| 97 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwLayer` | priv | L2633 | `propext`, `Classical.choice`, `Quot.sound` |
| 98 | `TightBuchi` | `YanTightBuchiComplementLowerBoundTheorem` | `_private.PNP.YanTightBuchiComplementLowerBoundTheorem.0.PNP.YanTightBuchiComplementLowerBoundTheorem.ngbwBPSeq` | priv | L2658 | `propext`, `Classical.choice`, `Quot.sound` |
| 99 | `CFHGHyperLTL` | `HyperLTLAlternationAutomataTheorem` | `PNP.HyperLTLAlternationAutomataTheorem.nnfWitnessEdge` | exp | L1427 | `propext`, `Classical.choice`, `Quot.sound` |
| 100 | `TwinWidth` | `TwinWidthSmallClassesAndChiBound` | `_private.PNP.TwinWidthSmallClassesAndChiBound.0.PNP.TwinWidthSmallClassesAndChiBound.vF` | priv | L1624 | `propext`, `Quot.sound` |
| 101 | `TwinWidth` | `TwinWidthSmallClassesAndChiBound` | `_private.PNP.TwinWidthSmallClassesAndChiBound.0.PNP.TwinWidthSmallClassesAndChiBound.vG` | priv | L1626 | `propext`, `Quot.sound` |
| 102 | `TwinWidth` | `TwinWidthSmallClassesAndChiBound` | `_private.PNP.TwinWidthSmallClassesAndChiBound.0.PNP.TwinWidthSmallClassesAndChiBound.vM` | priv | L1687 | `propext`, `Quot.sound` |
| 103 | `TwinWidth` | `TwinWidthSmallClassesAndChiBound` | `_private.PNP.TwinWidthSmallClassesAndChiBound.0.PNP.TwinWidthSmallClassesAndChiBound.yd` | priv | L2839 | `propext`, `Classical.choice`, `Quot.sound` |
| 104 | `SupervisoryDES` | `LinWonhamObservabilityNormalityCore` | `PNP.LinWonhamObservabilityNormalityCore.finDFAOfFintype` | exp | L1307 | `propext`, `Classical.choice`, `Quot.sound` |
| 105 | `SupervisoryDES` | `LinWonhamObservabilityNormalityCore` | `PNP.LinWonhamObservabilityNormalityCore.dfaFormatInitAccept` | exp | L1425 | `propext`, `Classical.choice`, `Quot.sound` |
| 106 | `SupervisoryDES` | `LinWonhamObservabilityNormalityCore` | `PNP.LinWonhamObservabilityNormalityCore.dfaCellCheck` | exp | L1517 | `propext`, `Classical.choice`, `Quot.sound` |
| 107 | `SupervisoryDES` | `LinWonhamObservabilityNormalityCore` | `PNP.LinWonhamObservabilityNormalityCore.kozenDFAs` | exp | L1523 | `propext`, `Classical.choice`, `Quot.sound` |
| 108 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.symIndex` | priv | L229 | `propext`, `Classical.choice`, `Quot.sound` |
| 109 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.stmtSyms` | priv | L265 | `propext`, `Classical.choice`, `Quot.sound` |
| 110 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.tmSyms` | priv | L299 | `propext`, `Classical.choice`, `Quot.sound` |
| 111 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.peekVar` | priv | L332 | `propext`, `Classical.choice`, `Quot.sound` |
| 112 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.evalStmtCode` | priv | L377 | `propext`, `Classical.choice`, `Quot.sound` |
| 113 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.evalByIdx` | priv | L445 | `propext`, `Classical.choice`, `Quot.sound` |
| 114 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `_private.PNP.KomendaMasopustObservationConsistencyAtlas.0.PNP.KomendaMasopustObservationConsistencyAtlas.stepTMCode` | priv | L480 | `propext`, `Classical.choice`, `Quot.sound` |
| 115 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.dfaToZeroCN` | exp | L384 | `propext`, `Classical.choice`, `Quot.sound` |
| 116 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.zeroCNToDFA` | exp | L462 | `propext`, `Classical.choice`, `Quot.sound` |
| 117 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.CounterNet.padDim` | exp | L560 | `propext`, `Classical.choice`, `Quot.sound` |
| 118 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.CounterNet.union` | exp | L699 | `propext`, `Classical.choice`, `Quot.sound` |
| 119 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.CounterNet.prod` | exp | L822 | `propext`, `Classical.choice`, `Quot.sound` |
| 120 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.CounterNet.projCoord` | exp | L986 | `propext`, `Classical.choice`, `Quot.sound` |
| 121 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.dimSepCN` | exp | L1318 | `propext`, `Classical.choice`, `Quot.sound` |
| 122 | `CounterNetsVASS` | `Almagor24CounterNetDimensionCore` | `PNP.Almagor24CounterNetDimensionCore.primeSuffix` | exp | L1853 | `propext`, `Classical.choice`, `Quot.sound` |
| 123 | `CounterNetsVASS` | `JLL77FreeChoicePetriNonLivenessCore` | `PNP.JLL77FreeChoicePetriNonLivenessCore.PetriNet.maxTrap` | exp | L387 | `propext`, `Classical.choice`, `Quot.sound` |
| 124 | `CounterNetsVASS` | `JLL77FreeChoicePetriNonLivenessCore` | `PNP.JLL77FreeChoicePetriNonLivenessCore.PetriNet.peeledOrder` | exp | L391 | `propext`, `Classical.choice`, `Quot.sound` |
| 125 | `CounterNetsVASS` | `JLL77FreeChoicePetriNonLivenessCore` | `PNP.JLL77FreeChoicePetriNonLivenessCore.PetriNet.deadTransitions` | exp | L539 | `propext`, `Classical.choice`, `Quot.sound` |
| 126 | `CounterNetsVASS` | `JLL77FreeChoicePetriNonLivenessCore` | `PNP.JLL77FreeChoicePetriNonLivenessCore.PetriNet.verifyNonLiveSiphon` | exp | L988 | `propext`, `Classical.choice`, `Quot.sound` |
| 127 | `LinearLoopHull` | `RationalPolyhedronBitSizeCore` | `PNP.RationalPolyhedronBitSizeCore.facetSize` | exp | L128 | `propext`, `Classical.choice`, `Quot.sound` |
| 128 | `LinearLoopHull` | `RationalPolyhedronBitSizeCore` | `PNP.RationalPolyhedronBitSizeCore.vertexSize` | exp | L141 | `propext`, `Classical.choice`, `Quot.sound` |
| 129 | `LinearLoopHull` | `LinearLoopRankingDichotomyCore` | `PNP.LinearLoopRankingDichotomyCore.polyDivSub` | exp | L1359 | `propext`, `Classical.choice`, `Quot.sound` |
| 130 | `LinearLoopHull` | `LinearLoopRankingDichotomyCore` | `PNP.LinearLoopRankingDichotomyCore.recipPoly` | exp | L1470 | `propext`, `Classical.choice`, `Quot.sound` |
| 131 | `LinearLoopHull` | `LinearLoopRankingDichotomyCore` | `PNP.LinearLoopRankingDichotomyCore.recipNum` | exp | L1475 | `propext`, `Classical.choice`, `Quot.sound` |
| 132 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.idxS` | priv | L137 | `propext`, `Classical.choice`, `Quot.sound` |
| 133 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.sSym` | priv | L153 | `propext`, `Classical.choice`, `Quot.sound` |
| 134 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.allS` | priv | L171 | `propext`, `Classical.choice`, `Quot.sound` |
| 135 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.pkV` | priv | L188 | `propext`, `Classical.choice`, `Quot.sound` |
| 136 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.ssc` | priv | L219 | `propext`, `Classical.choice`, `Quot.sound` |
| 137 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.sbl` | priv | L260 | `propext`, `Classical.choice`, `Quot.sound` |
| 138 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.sc` | priv | L276 | `propext`, `Classical.choice`, `Quot.sound` |
| 139 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hrRB` | priv | L590 | `propext`, `Classical.choice`, `Quot.sound` |
| 140 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.rM` | priv | L593 | `propext`, `Classical.choice`, `Quot.sound` |
| 141 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.HruCfg` | priv | L594 | `propext`, `Classical.choice`, `Quot.sound` |
| 142 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.HruMTr` | priv | L595 | `propext`, `Classical.choice`, `Quot.sound` |
| 143 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hCH` | priv | L601 | `propext`, `Classical.choice`, `Quot.sound` |
| 144 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hCW` | priv | L604 | `propext`, `Classical.choice`, `Quot.sound` |
| 145 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hCMI` | priv | L609 | `propext`, `Classical.choice`, `Quot.sound` |
| 146 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hCMB` | priv | L613 | `propext`, `Classical.choice`, `Quot.sound` |
| 147 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hrCmdsOf` | priv | L619 | `propext`, `Classical.choice`, `Quot.sound` |
| 148 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hrCmds` | priv | L625 | `propext`, `Classical.choice`, `Quot.sound` |
| 149 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hrInitD` | priv | L628 | `propext`, `Classical.choice`, `Quot.sound` |
| 150 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.hrSimIn` | priv | L635 | `propext`, `Classical.choice`, `Quot.sound` |
| 151 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.fresh2` | priv | L1579 | `propext`, `Classical.choice`, `Quot.sound` |
| 152 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `PNP.HRU76SafetyAndTakeGrantLinearCore.monoOp_safetyInput_decidable` | exp | L1891 | `propext`, `Classical.choice`, `Quot.sound` |
| 153 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `PNP.HRU76SafetyAndTakeGrantLinearCore.enterOnlyUnsafeLang` | exp | L2094 | `propext`, `Classical.choice`, `Quot.sound` |
| 154 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.nArgs` | priv | L2253 | `propext`, `Classical.choice`, `Quot.sound` |
| 155 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgEdgeCount` | exp | L3166 | `propext`, `Classical.choice`, `Quot.sound` |
| 156 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgA2` | priv | L3169 | `propext`, `Classical.choice`, `Quot.sound` |
| 157 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgBFSWithWork` | exp | L3181 | `propext`, `Classical.choice`, `Quot.sound` |
| 158 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.tgBFS` | exp | L3192 | `propext`, `Classical.choice`, `Quot.sound` |
| 159 | `AccessIFC` | `HRU76SafetyAndTakeGrantLinearCore` | `_private.PNP.HRU76SafetyAndTakeGrantLinearCore.0.PNP.HRU76SafetyAndTakeGrantLinearCore.ProtectionGraph.Adj2Reach` | priv | L3228 | `propext`, `Classical.choice`, `Quot.sound` |
| 160 | `AccessIFC` | `VolpanoSmith97TSNINoninterferenceCore` | `PNP.VolpanoSmith97TSNINoninterferenceCore.execTotal` | exp | L1052 | `propext`, `Classical.choice`, `Quot.sound` |
| 161 | `AccessIFC` | `MSZ06RobustDeclassificationTheorem` | `PNP.MSZ06RobustDeclassificationTheorem.observations` | exp | L330 | `propext`, `Classical.choice`, `Quot.sound` |
| 162 | `AccessIFC` | `MSZ06RobustDeclassificationTheorem` | `PNP.MSZ06RobustDeclassificationTheorem.LocationTraceCompatibility.locationObs` | exp | L3255 | `propext`, `Classical.choice`, `Quot.sound` |
| 163 | `AccessIFC` | `MSZ06RobustDeclassificationTheorem` | `PNP.MSZ06RobustDeclassificationTheorem.OutputNoninterference.traceOutputs` | exp | L3307 | `propext`, `Classical.choice`, `Quot.sound` |
| 164 | `AccessIFC` | `MSZ06RobustDeclassificationTheorem` | `PNP.MSZ06RobustDeclassificationTheorem.OutputNoninterference.channelOutputs` | exp | L3312 | `propext`, `Classical.choice`, `Quot.sound` |
| 165 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.cycleLen` | exp | L95 | `propext`, `Classical.choice`, `Quot.sound` |
| 166 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.cycleOrbit` | exp | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| 167 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.canonRep` | exp | L209 | `propext`, `Classical.choice`, `Quot.sound` |
| 168 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.canonReps` | exp | L223 | `propext`, `Classical.choice`, `Quot.sound` |
| 169 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.cycleCheckpoints` | exp | L261 | `propext`, `Classical.choice`, `Quot.sound` |
| 170 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.hellmanPermCheckpoints` | exp | L299 | `propext`, `Classical.choice`, `Quot.sound` |
| 171 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.hellmanPermPrevCheckpoint` | exp | L323 | `propext`, `Classical.choice`, `Quot.sound` |
| 172 | `FuncInversion` | `Hellman80FiatNaor00InversionTradeoffCore` | `PNP.Hellman80FiatNaor00InversionTradeoffCore.hellmanCoverageSum` | exp | L874 | `propext`, `Classical.choice`, `Quot.sound` |
| 173 | `FuncInversion` | `CDGS18AIROMBitFixingPresamplingCore` | `PNP.CDGS18AIROMBitFixingPresamplingCore.condDist` | exp | L171 | `propext`, `Classical.choice`, `Quot.sound` |
| 174 | `FuncInversion` | `CDGS18AIROMBitFixingPresamplingCore` | `PNP.CDGS18AIROMBitFixingPresamplingCore.bfUniformDist` | exp | L504 | `propext`, `Classical.choice`, `Quot.sound` |
| 175 | `FuncInversion` | `CDGS18AIROMBitFixingPresamplingCore` | `PNP.CDGS18AIROMBitFixingPresamplingCore.airomWinProb` | exp | L705 | `propext`, `Classical.choice`, `Quot.sound` |

---

## 4. Strictly Excluded Flagged Complexity-Barrier and Consistency-Gate Declarations (39 Atlas + 2 Core Object-Level)

Every declaration whose direct 1-hop `getUsedConstants` over type or proof term, or whose full transitive closure across `PNP`/`FFL` imports, touches legacy unclocked complexity predicates (`InPolySigma2`, `InPolySigma3`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `WilliamsComplexitySystem`, `TimeSpaceDecider`), complexity-barrier stubs (`four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`), `FFL.Entailment.Consistent`, or `FFL.FirstOrder.Arithmetic.Peano` is **strictly excluded** from all technical claims in `main.tex` and §8. Across the `15` Atlas modules, native transitive `CoreM` closure flags **`39` declarations** (`32` direct + `7` transitive-only: `1` transitive `InPPoly` bridge in `UniformRefutersUnconditionalIS12Atlas` and `6` transitive `FFL.Entailment.Consistent` bridges via `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` / `CookThapenKPTWitnessing`), plus **`2` concrete `QRATStrategyExtractionHardness` object-level `Peano ⊢ qbfCert` derivations** (`L3092` direct, `L2987` transitive-only) excluded from barrier claims and itemized separately in §5:

| No. | Cluster | Module | Excluded Declaration | Kind | Line (`sL`) | Scope | Flagged Dependencies | Verified `tm = 0` Clean Replacement(s) |
|---:|---|---|---|---|---:|---|---|---|
| 1 | `GameWitnessing` | `GameTheoreticWitnessingAndReverseMathAtlas` | `game_theoretic_witnessing_reverse_math_unconditional_core` | thm | L268 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `Peano` | Core theorems in `TreeExplorationHerbrandGameCore`, `LiOliveiraBoundedAlternationWitnessing`, `MultiQuantifierCircuitLBUnprovabilityCore` + Atlas `bridge_clo24_reverse_math_and_ilw_pv1_separation` (L167), `bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12` (L222) |
| 2 | `GameWitnessing` | `GameTheoreticWitnessingAndReverseMathAtlas` | `game_theoretic_witnessing_reverse_math_grand_atlas` | thm | L372 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`; trans: `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Core theorems in `TreeExplorationHerbrandGameCore`, `LiOliveiraBoundedAlternationWitnessing`, `MultiQuantifierCircuitLBUnprovabilityCore` + Atlas `bridge_clo24_reverse_math_and_ilw_pv1_separation` (L167), `bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12` (L222) |
| 3 | `UniformRefuters` | `UniformRefutersUnconditionalIS12Atlas` | `four_barriers_peano_free_fence` | thm | L196 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | `clo25_unconditional_is12_unprovability_atlas` (L83), `atserias06_blackbox_sat_refuter_atlas` (L128), and all core theorems |
| 4 | `UniformRefuters` | `UniformRefutersUnconditionalIS12Atlas` | `uniform_refuters_unconditional_is12_peano_free_atlas` | thm | L218 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `unconditional_constructive_separations_choice_free` | `clo25_unconditional_is12_unprovability_atlas` (L83), `atserias06_blackbox_sat_refuter_atlas` (L128), and all core theorems |
| 5 | `UniformRefuters` | `UniformRefutersUnconditionalIS12Atlas` | `uniform_refuters_unconditional_is12_grand_capstone` | thm | L233 | direct | type: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | `clo25_unconditional_is12_unprovability_atlas` (L83), `atserias06_blackbox_sat_refuter_atlas` (L128), and all core theorems |
| 6 | `RazborovCore` | `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_grand_barrier_synthesis_capstone` | thm | L285 | direct | type: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `dense_wphp_core_const_ge_4096` (L89) .. `dense_wphp_bridge_pich_bounded_arith_unprovability` (L244) (`11` clean Atlas theorems) + all core theorems |
| 7 | `ChewQBF` | `IndExtFregeUniversalRedSimulationAtlas` | `indExtFrege_qbf_space_barriers_bridge` | thm | L3416 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `Peano` | `indExtFrege_nine_way_simulation_atlas` (L3368) and all `42` clean Atlas/core simulation & hardness theorems |
| 8 | `ChewQBF` | `IndExtFregeUniversalRedSimulationAtlas` | `indExtFrege_universal_simulation_and_barriers_peano_capstone` | thm | L3462 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`; trans: `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | `indExtFrege_nine_way_simulation_atlas` (L3368) and all `42` clean Atlas/core simulation & hardness theorems |
| 9 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `dpda_dcfl_peano_grand_barrier_capstone` | thm | L2358 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | `atlas_deterministic_cfl_separation_binary` (L2230), `oneCounter_strict_hierarchy` (L2212), `knuthDCFL_iff_atlasDCFL` (L1099), and all core theorems |
| 10 | `TightBuchi` | `TightBuchiComplementationBoundsAtlas` | `tight_buchi_complementation_unconditional_core` | thm | L247 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `Peano` | Atlas `bridge_yan_full_automata_and_tight_nbw_lower_bound` (L117), `bridge_fkv_tight_complementation_and_buchi62_ramsey` (L164), `bridge_ngbw_tight_complementation_bounds` (L212) + all core theorems |
| 11 | `TightBuchi` | `TightBuchiComplementationBoundsAtlas` | `tight_buchi_complementation_grand_atlas` | thm | L346 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`; trans: `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `bridge_yan_full_automata_and_tight_nbw_lower_bound` (L117), `bridge_fkv_tight_complementation_and_buchi62_ramsey` (L164), `bridge_ngbw_tight_complementation_bounds` (L212) + all core theorems |
| 12 | `CFHGHyperLTL` | `HyperlanguagesAndCFHGAtlas` | `four_classical_barriers_peano_free_fence` | thm | L289 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | Atlas `fs22_cfhg_complexity_and_undecidability_atlas` (L82), `cs10_hyperproperty_safety_liveness_atlas` (L126), `cfkmrs14_frs15_hyperltl_alternation_atlas` (L166), `hyperltl_security_topology_bridge` (L217), `live_greib65_ogden68_minsky61_buchi62_bridge` (L244) + all core theorems |
| 13 | `CFHGHyperLTL` | `HyperlanguagesAndCFHGAtlas` | `hyperlanguages_and_cfhg_peano_free_atlas` | thm | L327 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `unconditional_constructive_separations_choice_free` | Atlas `fs22_cfhg_complexity_and_undecidability_atlas` (L82), `cs10_hyperproperty_safety_liveness_atlas` (L126), `cfkmrs14_frs15_hyperltl_alternation_atlas` (L166), `hyperltl_security_topology_bridge` (L217), `live_greib65_ogden68_minsky61_buchi62_bridge` (L244) + all core theorems |
| 14 | `CFHGHyperLTL` | `HyperlanguagesAndCFHGAtlas` | `hyperlanguages_and_cfhg_grand_capstone` | thm | L347 | direct | type: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `fs22_cfhg_complexity_and_undecidability_atlas` (L82), `cs10_hyperproperty_safety_liveness_atlas` (L126), `cfkmrs14_frs15_hyperltl_alternation_atlas` (L166), `hyperltl_security_topology_bridge` (L217), `live_greib65_ogden68_minsky61_buchi62_bridge` (L244) + all core theorems |
| 15 | `TwinWidth` | `OrderedGraphTwinWidthDichotomyAtlas` | `grand_twin_width_and_four_barrier_peano_capstone` | thm | L1223 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | `grand_twin_width_and_structural_width_atlas` (L1082), `bgodmstt24_ordered_five_way_equivalence` (L217), `bgodmstt24_ordered_vs_unordered_separation` (L813), `grid2Simple_tww_le_vs_tw_exact` (L1070) + all core theorems |
| 16 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `supervisory_des_grand_barrier_peano_capstone` | thm | L3452 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | `not_tm2Decidable_observationConsistent` (L2988), `km23_observationConsistent_iff_not_pcp` (L2380), `oc_not_moc_solvable_pcp_witness` (L3058), `km23_appendixE_oc_not_moc_unsolvable_pcp` (L3192) + all core theorems |
| 17 | `CounterNetsVASS` | `CounterNetsPetriAndAffineVASSAtlas` | `four_classical_barriers_peano_free_fence` | thm | L259 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | Atlas `almagor24_counter_net_dimension_atlas` (L88), `jll77_murata89_petri_nonliveness_atlas` (L111), `bhmr21_monogenic_affine_vass_atlas` (L149), `live_vas_petri_minsky_spectrum_bridge` (L177) + all core theorems |
| 18 | `CounterNetsVASS` | `CounterNetsPetriAndAffineVASSAtlas` | `counter_nets_petri_and_affine_vass_peano_free_atlas` | thm | L322 | direct | type: `InPPoly`; proof: `InPPoly`; trans: `Consistent`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `almagor24_counter_net_dimension_atlas` (L88), `jll77_murata89_petri_nonliveness_atlas` (L111), `bhmr21_monogenic_affine_vass_atlas` (L149), `live_vas_petri_minsky_spectrum_bridge` (L177) + all core theorems |
| 19 | `CounterNetsVASS` | `CounterNetsPetriAndAffineVASSAtlas` | `counter_nets_petri_and_affine_vass_grand_capstone` | thm | L375 | direct | type: `Consistent`, `Peano`, `InPPoly`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `almagor24_counter_net_dimension_atlas` (L88), `jll77_murata89_petri_nonliveness_atlas` (L111), `bhmr21_monogenic_affine_vass_atlas` (L149), `live_vas_petri_minsky_spectrum_bridge` (L177) + all core theorems |
| 20 | `DistMSTStab` | `DistributedMSTAndStabilizationAtlas` | `four_classical_barriers_peano_free_fence` | thm | L283 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | Atlas `ghs83_awerbuch87_distributed_mst_atlas` (L100), `self_stabilizing_daemon_atomicity_atlas` (L146), `live_congest_crt05_popprot_bridge` (L211) + all core theorems |
| 21 | `DistMSTStab` | `DistributedMSTAndStabilizationAtlas` | `distributed_mst_and_stabilization_peano_free_atlas` | thm | L351 | direct | type: `InPPoly`; proof: `InPPoly`; trans: `Consistent`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `ghs83_awerbuch87_distributed_mst_atlas` (L100), `self_stabilizing_daemon_atomicity_atlas` (L146), `live_congest_crt05_popprot_bridge` (L211) + all core theorems |
| 22 | `DistMSTStab` | `DistributedMSTAndStabilizationAtlas` | `distributed_mst_and_stabilization_grand_capstone` | thm | L393 | direct | type: `Consistent`, `Peano`, `InPPoly`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `ghs83_awerbuch87_distributed_mst_atlas` (L100), `self_stabilizing_daemon_atomicity_atlas` (L146), `live_congest_crt05_popprot_bridge` (L211) + all core theorems |
| 23 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `bridge_classical_and_bounded_arith_barriers` | thm | L233 | direct | type: `InPPoly`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `Peano` | Atlas `rational_polyhedron_bitsize_synthesis` (L78) .. `bridge_py84_facets_and_bg14_conp` (L210) (`7` clean Atlas syntheses) + all core theorems |
| 24 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `linear_loop_termination_complexity_unconditional_atlas` | thm | L260 | direct | type: `InPPoly`; proof: `InPPoly`; trans: `Consistent`, `Peano`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `rational_polyhedron_bitsize_synthesis` (L78) .. `bridge_py84_facets_and_bg14_conp` (L210) (`7` clean Atlas syntheses) + all core theorems |
| 25 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `linear_loop_termination_grand_barrier_peano_capstone` | thm | L282 | direct | type: `Consistent`, `Peano`, `InPPoly`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`; trans: `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `rational_polyhedron_bitsize_synthesis` (L78) .. `bridge_py84_facets_and_bg14_conp` (L210) (`7` clean Atlas syntheses) + all core theorems |
| 26 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `semantics_computability_and_secret_sharing_bridge` | thm | L148 | direct | type: `Peano`, `InPPoly`; proof: `Peano`, `InPPoly`; trans: `Consistent`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `access_control_hru_takegrant_models_atlas` (L53), `information_flow_tsni_and_robust_declassification_atlas` (L98) + all core theorems |
| 27 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `access_ifc_peano_free_barriers_atlas` | thm | L169 | direct | type: `Peano`, `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `Peano`, `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | Atlas `access_control_hru_takegrant_models_atlas` (L53), `information_flow_tsni_and_robust_declassification_atlas` (L98) + all core theorems |
| 28 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `access_control_ifc_and_four_barriers_peano_capstone` | thm | L198 | direct | type: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `InPolySigma2`, `InPolySigma3`; trans: `unconditional_constructive_separations_choice_free` | Atlas `access_control_hru_takegrant_models_atlas` (L53), `information_flow_tsni_and_robust_declassification_atlas` (L98) + all core theorems |
| 29 | `FuncInversion` | `FunctionInversionTradeoffAndPresamplingAtlas` | `func_inversion_tradeoff_peano_capstone` | thm | L344 | direct | type: `Consistent`, `Peano`; proof: `Consistent`, `Peano`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis` | Atlas `perm_inversion_tight_ST_theta_N_window` (L73), `three_regime_inversion_hierarchy_synthesis` (L107), `airom_presampling_and_inversion_synthesis` (L135), `func_inversion_valiant_impagliazzo_bridge` (L173) + all core theorems |
| 30 | `TrapdoorHNP` | `AlgebraicTrapdoorBitSecurityAtlas` | `four_barriers_peano_free_fence` | thm | L289 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent` | Atlas `acgs88_bcs83_noisy_rsa_atlas` (L116), `fs00_elementary_rsa_rabin_atlas` (L166), `bv96_hnp_lattice_recovery_atlas` (L211), `live_crypto_lattice_anchors_bridge` (L253) + all core theorems |
| 31 | `TrapdoorHNP` | `AlgebraicTrapdoorBitSecurityAtlas` | `algebraic_trapdoor_bit_security_peano_free_atlas` | thm | L316 | direct | type: `InPPoly`, `InPolySigma2`, `InPolySigma3`; proof: `InPPoly`, `InPolySigma2`, `InPolySigma3`; trans: `Consistent`, `unconditional_constructive_separations_choice_free` | Atlas `acgs88_bcs83_noisy_rsa_atlas` (L116), `fs00_elementary_rsa_rabin_atlas` (L166), `bv96_hnp_lattice_recovery_atlas` (L211), `live_crypto_lattice_anchors_bridge` (L253) + all core theorems |
| 32 | `TrapdoorHNP` | `AlgebraicTrapdoorBitSecurityAtlas` | `algebraic_trapdoor_bit_security_grand_capstone` | thm | L333 | direct | type: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `InPolySigma2`, `InPolySigma3`; proof: `Consistent`, `Peano`, `InPPoly`, `AlgorithmicLowerBoundHypothesis`, `four_barrier_and_escape_route_synthesis`, `unconditional_constructive_separations_choice_free`, `InPolySigma2`, `InPolySigma3` | Atlas `acgs88_bcs83_noisy_rsa_atlas` (L116), `fs00_elementary_rsa_rabin_atlas` (L166), `bv96_hnp_lattice_recovery_atlas` (L211), `live_crypto_lattice_anchors_bridge` (L253) + all core theorems |
| 33 | `GameWitnessing` | `GameTheoreticWitnessingAndReverseMathAtlas` | `bridge_k_round_game_witnessing_and_kpt_witnessing` | thm | L109 | transitive-only | trans: `Consistent` | Core theorems in `TreeExplorationHerbrandGameCore`, `LiOliveiraBoundedAlternationWitnessing`, `MultiQuantifierCircuitLBUnprovabilityCore` + Atlas `bridge_clo24_reverse_math_and_ilw_pv1_separation` (L167), `bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12` (L222) |
| 34 | `UniformRefuters` | `UniformRefutersUnconditionalIS12Atlas` | `live_uniform_refuters_and_is12_anchors_bridge` | thm | L162 | transitive-only | trans: `InPPoly` | `clo25_unconditional_is12_unprovability_atlas` (L83), `atserias06_blackbox_sat_refuter_atlas` (L128), and all core theorems |
| 35 | `RazborovCore` | `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_bridge_algebrization_and_natural_proofs` | thm | L205 | transitive-only | trans: `Consistent` | Atlas `dense_wphp_core_const_ge_4096` (L89) .. `dense_wphp_bridge_pich_bounded_arith_unprovability` (L244) (`11` clean Atlas theorems) + all core theorems |
| 36 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `dpda_dcfl_chomsky_complexity_barriers_atlas` | thm | L2237 | transitive-only | trans: `Consistent` | `atlas_deterministic_cfl_separation_binary` (L2230), `oneCounter_strict_hierarchy` (L2212), `knuthDCFL_iff_atlasDCFL` (L1099), and all core theorems |
| 37 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `supervisory_des_observation_consistency_master_atlas` | thm | L3314 | transitive-only | trans: `Consistent` | `not_tm2Decidable_observationConsistent` (L2988), `km23_observationConsistent_iff_not_pcp` (L2380), `oc_not_moc_solvable_pcp_witness` (L3058), `km23_appendixE_oc_not_moc_unsolvable_pcp` (L3192) + all core theorems |
| 38 | `FuncInversion` | `FunctionInversionTradeoffAndPresamplingAtlas` | `func_inversion_four_barriers_bridge` | thm | L212 | transitive-only | trans: `Consistent` | Atlas `perm_inversion_tight_ST_theta_N_window` (L73), `three_regime_inversion_hierarchy_synthesis` (L107), `airom_presampling_and_inversion_synthesis` (L135), `func_inversion_valiant_impagliazzo_bridge` (L173) + all core theorems |
| 39 | `FuncInversion` | `FunctionInversionTradeoffAndPresamplingAtlas` | `func_inversion_tradeoff_peano_free_synthesis` | thm | L276 | transitive-only | trans: `Consistent` | Atlas `perm_inversion_tight_ST_theta_N_window` (L73), `three_regime_inversion_hierarchy_synthesis` (L107), `airom_presampling_and_inversion_synthesis` (L135), `func_inversion_valiant_impagliazzo_bridge` (L173) + all core theorems |
| 40 | `ChewQBF` | `QRATStrategyExtractionHardness` | `ordinaryPSPACE_Q3_of_inP_qbfWord` | thm | L3092 | direct | type: `Peano`; trans: `Consistent` | `indExtFrege_nine_way_simulation_atlas` (L3368) and all `42` clean Atlas/core simulation & hardness theorems |
| 41 | `ChewQBF` | `QRATStrategyExtractionHardness` | `pTime_qratExp_strategy_extraction_implies_inP_qbfWord` | thm | L2987 | transitive-only | trans: `Consistent`, `Peano` | `indExtFrege_nine_way_simulation_atlas` (L3368) and all `42` clean Atlas/core simulation & hardness theorems |

---

## 5. Complete `Peano` Hypothesis Ledger (18 Direct; 6 Transitive-Only; 24 Total)

Across all `60` modules, exactly `24` declarations reference `FFL.FirstOrder.Arithmetic.Peano`: `18` directly (`15` Atlas capstones, `2` direct bridges in `AccessControlAndInformationFlowAtlas`, and `1` object-level `Peano ⊢ qbfCert` theorem in `QRATStrategyExtractionHardness` at `L3092`) and `6` transitively (`5` Atlas bridges pulling `Peano` through barrier syntheses in `GameWitnessing L268`, `ChewQBF L3416`, `TightBuchi L247`, `LinearLoopHull L233`, `LinearLoopHull L260`, plus `1` `QRATStrategyExtractionHardness` theorem `L2987` deriving `Peano ⊢ qbfCert/[w]` without `[Consistent Peano]`). Exactly `22` of the `24` appear inside the `39` Atlas §4 rows (`0` occur in the other `44` non-atlas core modules):

| No. | Cluster | Module | Declaration | Kind | Line (`sL`) | `Peano` Scope | Role |
|---:|---|---|---|---|---:|---|---|
| 1 | `GameWitnessing` | `GameTheoreticWitnessingAndReverseMathAtlas` | `game_theoretic_witnessing_reverse_math_grand_atlas` | thm | L372 | direct | Atlas exclusion in §4 |
| 2 | `UniformRefuters` | `UniformRefutersUnconditionalIS12Atlas` | `uniform_refuters_unconditional_is12_grand_capstone` | thm | L233 | direct | Atlas exclusion in §4 |
| 3 | `RazborovCore` | `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_grand_barrier_synthesis_capstone` | thm | L285 | direct | Atlas exclusion in §4 |
| 4 | `ChewQBF` | `QRATStrategyExtractionHardness` | `ordinaryPSPACE_Q3_of_inP_qbfWord` | thm | L3092 | direct | Object-level `Peano ⊢ qbfCert` derivation (non-consistency; excluded in §4) |
| 5 | `ChewQBF` | `IndExtFregeUniversalRedSimulationAtlas` | `indExtFrege_universal_simulation_and_barriers_peano_capstone` | thm | L3462 | direct | Atlas exclusion in §4 |
| 6 | `DPDAEquiv` | `DPDADecidabilityAndBinaryDCFLAtlas` | `dpda_dcfl_peano_grand_barrier_capstone` | thm | L2358 | direct | Atlas exclusion in §4 |
| 7 | `TightBuchi` | `TightBuchiComplementationBoundsAtlas` | `tight_buchi_complementation_grand_atlas` | thm | L346 | direct | Atlas exclusion in §4 |
| 8 | `CFHGHyperLTL` | `HyperlanguagesAndCFHGAtlas` | `hyperlanguages_and_cfhg_grand_capstone` | thm | L347 | direct | Atlas exclusion in §4 |
| 9 | `TwinWidth` | `OrderedGraphTwinWidthDichotomyAtlas` | `grand_twin_width_and_four_barrier_peano_capstone` | thm | L1223 | direct | Atlas exclusion in §4 |
| 10 | `SupervisoryDES` | `KomendaMasopustObservationConsistencyAtlas` | `supervisory_des_grand_barrier_peano_capstone` | thm | L3452 | direct | Atlas exclusion in §4 |
| 11 | `CounterNetsVASS` | `CounterNetsPetriAndAffineVASSAtlas` | `counter_nets_petri_and_affine_vass_grand_capstone` | thm | L375 | direct | Atlas exclusion in §4 |
| 12 | `DistMSTStab` | `DistributedMSTAndStabilizationAtlas` | `distributed_mst_and_stabilization_grand_capstone` | thm | L393 | direct | Atlas exclusion in §4 |
| 13 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `linear_loop_termination_grand_barrier_peano_capstone` | thm | L282 | direct | Atlas exclusion in §4 |
| 14 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `semantics_computability_and_secret_sharing_bridge` | thm | L148 | direct | Atlas exclusion in §4 |
| 15 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `access_ifc_peano_free_barriers_atlas` | thm | L169 | direct | Atlas exclusion in §4 |
| 16 | `AccessIFC` | `AccessControlAndInformationFlowAtlas` | `access_control_ifc_and_four_barriers_peano_capstone` | thm | L198 | direct | Atlas exclusion in §4 |
| 17 | `FuncInversion` | `FunctionInversionTradeoffAndPresamplingAtlas` | `func_inversion_tradeoff_peano_capstone` | thm | L344 | direct | Atlas exclusion in §4 |
| 18 | `TrapdoorHNP` | `AlgebraicTrapdoorBitSecurityAtlas` | `algebraic_trapdoor_bit_security_grand_capstone` | thm | L333 | direct | Atlas exclusion in §4 |
| 19 | `GameWitnessing` | `GameTheoreticWitnessingAndReverseMathAtlas` | `game_theoretic_witnessing_reverse_math_unconditional_core` | thm | L268 | transitive-only | Atlas exclusion in §4 |
| 20 | `ChewQBF` | `QRATStrategyExtractionHardness` | `pTime_qratExp_strategy_extraction_implies_inP_qbfWord` | thm | L2987 | transitive-only | Object-level `Peano ⊢ qbfCert` derivation (non-consistency; excluded in §4) |
| 21 | `ChewQBF` | `IndExtFregeUniversalRedSimulationAtlas` | `indExtFrege_qbf_space_barriers_bridge` | thm | L3416 | transitive-only | Atlas exclusion in §4 |
| 22 | `TightBuchi` | `TightBuchiComplementationBoundsAtlas` | `tight_buchi_complementation_unconditional_core` | thm | L247 | transitive-only | Atlas exclusion in §4 |
| 23 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `bridge_classical_and_bounded_arith_barriers` | thm | L233 | transitive-only | Atlas exclusion in §4 |
| 24 | `LinearLoopHull` | `LinearLoopTerminationComplexityAtlas` | `linear_loop_termination_complexity_unconditional_atlas` | thm | L260 | transitive-only | Atlas exclusion in §4 |

---

## 6. Addressed `facebookresearch/atlas-lean@8fa1788d0d` `WantedExt` Specifications (14 Open Stubs + 1 Upstream Discharged + 3 Adjacent Non-Discharges)

Live verification against `facebookresearch/atlas-lean` at pinned commit `8fa1788d0d1a5673304e9b51348c29b91c2a435a` confirms **`14` open `WantedExt` specification files** (`0` `sorry` in `WantedExt` bodies beyond `theorem_wanted`/`def_wanted` placeholders) addressed structurally across `11` clusters, plus **`1` upstream discharge** (`TerminationSensitiveNoninterferenceWanted.lean` returned `HTTP 404` because upstream commit `c4bc389698` on `2026-12-08` discharged it into `CSLibExt/ComputerScience/TerminationSensitiveNoninterference.lean` [`287` L, `0` `sorry`, `0` custom axioms]). **Strictly honest classification:** none of the `14` stubs import-compile directly against `atlas-lean`'s `MetaMathlibExt`/`Cslib` environment (`PNP` defines local or Mathlib-backed interfaces as tabulated below):

| Cluster | External `WantedExt` File (`8fa1788d0d`) | Lines | Target (`wanted`) | Fidelity Classification | Our Declaration (`Module:sL`) |
|---|---|---:|---|---|---|
| `GameWitnessing` | `WantedExt/TheoryOfComputation/GameTheoreticWitnessingWanted.lean` | 243 | `game_theoretic_witnessing` | `PNP`-local FO `Prov`/`TheoryEntails` via `hSC` soundness-completeness | `LiOliveiraBoundedAlternationWitnessing`: `game_theoretic_witnessing` (L3116), `game_theoretic_witnessing_of_sound_complete` (L3139) |
| `UniformRefuters` | `WantedExt/TheoryOfComputation/UniformRefutersWanted.lean` | 126 | `uniform_refuters_imply_np_subexponential_time` | `PNP`-local `CoCircuit`/`NP`/`BinaryMachine` mirror (strict `0 < δ < 1` side-condition) | `CLO25UniformRefuterSubexpNPTheorem`: `uniform_refuters_imply_np_subexponential_time` (L609) |
| `DPDAEquiv` | `WantedExt/TheoryOfComputation/DeterministicCFLSeparationWanted.lean` | 48 | `exists_isContextFree_not_isDeterministicContextFree` | Mathlib `Language.IsContextFree` + `PNP`-local binary `Fin 2` `DCFL` predicate | `BinaryDCFLSeparationAndLLHierarchyTheorem`: `BinaryDCFL.exists_isContextFree_not_isDeterministicContextFree` (L1749) |
| `TightBuchi` | `WantedExt/TheoryOfComputation/BuchiComplementLowerBoundWanted.lean` | 58 | `yan_buchi_complement_lower_bound_wanted` | `PNP`-local `NBW (Fin 7)` matching `Θ((0.76 n)^n)` bound | `YanTightBuchiComplementLowerBoundTheorem`: `yan_buchi_complement_lower_bound_discharged` (L895) |
| `CFHGHyperLTL` | `WantedExt/TheoryOfComputation/ContextFreeHypergrammarWanted.lean` | 43 | `exists_star_nonempty_in_P` | `PNP`-local `PolyTimeDeciderWitness ExistsStarCFHGNonemptyLang` | `ContextFreeHypergrammarCore`: `exists_star_nonempty_in_P` (L1729), `decideExistsStarCounted_correct` (L1668) |
| `SupervisoryDES` | `WantedExt/ComputerScience/ObservationConsistencyUndecidableWanted.lean` | 169 | `not_tm2Decidable_observationConsistent` | `PNP`-local `TM2Decidable`/`EncodedInstance` + computable 1-turn DPDA PCP reduction | `KomendaMasopustObservationConsistencyAtlas`: `not_tm2Decidable_observationConsistent` (L2988) |
| `CounterNetsVASS` | `WantedExt/TheoryOfComputation/CounterNetsWanted.lean` | 108 | `isRegular_iff_exists_zeroCN_language` | Mathlib `Language.IsRegular` & `Finite α` + `PNP`-local `CounterNet α Q 0` | `Almagor24CounterNetDimensionCore`: `isRegular_iff_exists_zeroCN_language` (L519) |
| `CounterNetsVASS` | `WantedExt/Complexity/NPComplete/NonLivenessOfFreeChoicePetriNetsWanted.lean` | 69 | `nonLivenessOfFreeChoicePetriNets_npComplete` | Structural `PNP`-local `3-SAT` many-one reduction (`bitLen ≤ 7·|φ|`, `maxVal ≤ 2`); no bitstring `CookLevin.PolyManyOneRed` | `JLL77FreeChoicePetriNonLivenessCore`: `jll77_3sat_to_fcNonLive_iff` (L1676), `jll77_fcNonLive_isStronglyNPHard` (L1724) |
| `CounterNetsVASS` | `WantedExt/ComputerScience/MonogenicAffineIntVASSReachabilityWanted.lean` | 71 | `monogenic_reachability_undecidable` | `PNP`-local `IsMonogenic` proving `¬ ComputablePred` (Mathlib `PartrecCode`) instead of `Cslib.Decidability.TM2Decidable` | `BHMR21AffineIntVASSUndecidabilityTheorem`: `monogenic_reachability_undecidable` (L3429) |
| `DistMSTStab` | `WantedExt/ComputerScience/GallagerHumbletSpiraWanted.lean` | 165 | `invariants_and_progress` | Narrowed concrete FIFO queue refinement & ledger invariants (does not prove general `∀ Q M (D : Digraph V) (π : Protocol D Q M)`) | `GHS83AsyncFIFORefinementCore`: `ghs83_async_fifo_refinement_theorem` (L1386) |
| `LinearLoopHull` | `WantedExt/ComputerScience/IntegerHullBitSizeWanted.lean` | 150 | `isRationalPolyhedron_integerHull_and_isLeast_sizes` | Verbatim formula over Mathlib `Matrix`/`convexHull`/`PointedCone`/`IsLeast` + `PNP`-local bit-size mirrors | `IntegerHullBitSizeAndMeyerTheorem`: `isRationalPolyhedron_integerHull_and_isLeast_sizes` (L883) |
| `LinearLoopHull` | `WantedExt/ComputerScience/LinearLoopEigenvectorWanted.lean` | 53 | `nonterminating_eigenvector_witness` | Verbatim `HasEigenvector` signature over Mathlib linear maps + `PNP`-local `Nonterminating`/`RunsForever` | `LinearLoopRankingDichotomyCore`: `nonterminating_iff_exists_real_eigenvector` (L3272) |
| `AccessIFC` | `WantedExt/ComputerScience/HRUSafetyUndecidabilityWanted.lean` | 95 | `not_tm2Decidable_safety` | `PNP`-local `TM2Decidable` & `SafetyInput.Safe` mirror | `HRU76SafetyAndTakeGrantLinearCore`: `not_tm2Decidable_safety` (L1524) |
| `AccessIFC` | `WantedExt/ComputerScience/RobustDeclassificationWanted.lean` | 192 | `robustDeclassification` (`def_wanted`) | Trivial `def_wanted` subtype witness (`Iff.rfl`), paired cleanly with product-lattice soundness `robust_of_typed` | `MSZ06RobustDeclassificationTheorem`: `robustDeclassification` (L354), `robust_of_typed` (L2605) |

**Upstream Discharged & Adjacent Non-Discharged `WantedExt` Specifications:**

- **Upstream Discharged (`TerminationSensitiveNoninterferenceWanted.lean`, `HTTP 404` at `8fa1788d0d`):** Discharged upstream in `facebookresearch/atlas-lean` commit `c4bc389698` (`2026-12-08T03:44:45Z`) via `CSLibExt/ComputerScience/TerminationSensitiveNoninterference.lean` (`287` L, `0` `sorry`, `0` custom axioms). Our `VolpanoSmith97TSNINoninterferenceCore` was developed prior to `8fa1788d0d` and is **not** counted among open-stub discharges above; we highlight its complementary `poset_tini_sound`, `branchLoopLeakProg_tini_not_tsni`, and Rushby unwinding `tsni_induces_unwinding_equiv` results alongside full credit to `atlas-lean`.
- **Adjacent Non-Discharges (`0` counted):** `WantedExt/ComputerScience/MarcusTardosWanted.lean` (uses `Matrix (Fin n) (Fin n) Bool`, whereas `MixedMinorMatrixTwinWidthCore.marcus_tardos_perm_avoidance` uses `Nat -> Nat -> Bool` grids), `WantedExt/ComputerScience/RSAHalfPredicateInversionWanted.lean`, and `WantedExt/ComputerScience/RainbowTableInversionWanted.lean` (uniform poly-time inversion reduction / randomized rainbow-table construction vs. query/variance/checkpoint bounds in `ACGS88`/`FS00`/`Hellman80`).

---

## 7. Live-Verified External Lean 4 Prior Art (16 Repositories, 232 HTTP-200 Files) & Source-Header Credit Omissions

Every external file summarized below was fetched live (`HTTP 200 OK`) via `raw.githubusercontent.com` at its pinned default-branch commit (`232` unique `.lean` files across `16` public Lean 4 repositories: `187` direct overlaps across `15` overlap repositories, `24` adjacent, `6` name-collision false friends, `14` open `WantedExt` stubs, and `1` upstream-discharged `WantedExt` implementation; `228/232` contain `0` `sorry`, `4/232` contain `sorry` [`3` in `ruplet/formalization-of-bounded-arithmetic`, `1` (`AC0pFrege.lean`) in `astrogirlnim/SATurday`], and `232/232` contain `0` custom axioms). Zero Lean 4 precedence claims are made anywhere. Across our `60` frozen source modules at `joshlf/pnp@75dd83f6`, `52/60` (`86.67%`) contain zero external `https://github.com/...` URLs anywhere (`53/60` [`88.33%`] contain zero external URLs in their module headers); the `8` modules containing URLs are `GameTheoreticWitnessingAndReverseMathAtlas`, `ImplicationFreeDependencySchemesCore`, `IndExtFregeUniversalRedSimulationAtlas`, `BinaryDCFLSeparationAndLLHierarchyTheorem`, `TightBuchiComplementationBoundsAtlas`, `MixedMinorMatrixTwinWidthCore`, `ContractionSequenceFOModelCheck`, and `LinearLoopRankingDichotomyCore` (the last outside the header at line `2512`). Note also that `cslib-community/complexitylib` was renamed back upstream to `cslib-community/cslib-frontier` (`2d18179470`).

| Repository | Pinned Commit | Verified Files | Roles | Clusters & Verified Representative Files |
|---|---|---:|---|---|
| `facebookresearch/atlas-lean` | `8fa1788d0d` | 59 | 8 adjacent, 36 overlap, 1 wanted-discharged, 14 wanted-open | All 15 clusters (`HRU/Basic`, `TakeGrant`, `BellLaPadula`, `RBAC0`, `LatticeBased`, `TerminationSensitiveNoninterference`, `Noninterference/{Basic,Typing,Soundness,PosetSoundness}`, `Unwinding`, `DelimitedRelease`, `ObservationalDeterminism`, `AttackerKnowledge`; `RSA/{HalfPredicate,UnitPreimage,FermatFactoring,ShamirTrick,SharedPrime}`, `OneWayAndUnpredictability`, `RSAInsecurity`, `Rabin`, `GapSVPAndSIVP`, `HalfModulusBitDecoding`, `BabaiNearestPlane`; `Automata/NA/{BuchiEmptiness,BuchiKosarajuEmptiness,BuchiProjection,BuchiRankComplement,BuchiMichel,GeneralizedBuchi,RabinStreett}`, `Languages/BuchiDeterminism`, `LTL/{BuchiSize,FragmentBuchi,FullBuchi}`; `CounterMachineEquivalence`, `VASSMarkov`, `PCPUniversality`, `FOLHerbrand`, `NaturalProofs`, + 14 open `WantedExt`) |
| `cslib-community/cslib-frontier` | `2d18179470` | 43 | 5 adjacent, 5 false-friend, 33 overlap | ChewQBF, DPDAEquiv, TightBuchi, DistMSTStab, LinearLoopHull, UniformRefuters, RazborovCore, FuncInversion, TrapdoorHNP (`MinimumSpanningTree/GHS`, `SelfStabilization/{Basic,DijkstraRing}`, `QBF`, `QBF/{QResolution,Arithmetization}`, `BuchiOmega`, `Machines/Memory/DPDA`, `DPDA/Basic`, `OmegaHierarchy`, `Farkas`, `ProofSystem/{Razborov,Optimal}`, `RefuterBound`, `LLL`, `Babai`, `NearestPlane`, `RationalGramSchmidt`, `Potential`, `Reduced`, `RSAHalfPredicate`, `RSALeastSignificantBit`, `RabinFactoring`, `RSATrapdoor`, `RSAUnitInversion`, `HardCore/NoUniversal`, `Crypto/Game/{Inversion,RepeatedInversion,SlotBound}`, `Presample`, `CryptoHardness/{Inversion,OneWayInversion}`; adj. `GIVP*`, `ShortestVector`, `MR07Shorten`, `ParityGameDeterminacy`; 5 boolean NOT-gate `Inversion` false friends incl. `MarkovInversion`) |
| `google-deepmind/formal-papers` | `e40841e338` | 41 | 3 adjacent, 38 overlap | GameWitnessing, UniformRefuters, RazborovCore, ChewQBF, DPDAEquiv, TightBuchi, TwinWidth, SupervisoryDES, CounterNetsVASS, LinearLoopHull, FuncInversion (`ExtendedFregeQBF`, `QResolution`, `QBFGame`, `QCDCL`, `QNPResolution`, `Sigma2QBF/Completeness`, `DecisionTreeSearchCNFRefutationQBFGameBridge`, `RefutationSystem`, `ResolutionSizeWidth`, `FregePigeonhole`, `PigeonholeDesign`, `GraphPigeonhole`, `HerbrandWitnessing`, `BuchiComplementation`, `BuchiAutomaton`, `LimitDeterministicBuchi`, `RabinAutomaton`, `SafraTree`, `WordMSOAutomata`, `DiscreteEventSystem`, `OneCounter`, `PushdownAutomata`, `GreibachNormalForm`, `TwinWidth*`, `BinaryMatrix*`, `IntegerHull/{MinkowskiWeyl,ConeDuality}`, `ChvatalGomory`, `ChvatalRank`, `AlternativesConicFarkas`; adj. `PetriNet/Dynamics`, `OneWayFunctions/Selman`, `KalmanObservability/RankSupport`) |
| `LeanPool/lean-pool` | `780029137f` | 29 | 29 overlap | GameWitnessing, UniformRefuters, RazborovCore, TightBuchi, CFHGHyperLTL (`21/21` `FormalizationOfBoundedArithmetic/*` incl. `Complexity`, `IDelta0`, `V0`, `IOPEN`, `Semantics`, `Syntax`, `V0StrSuccAssoc` [`0` `sorry`/`axiom`]; `ABW`, `ABWNBW`, `LTLNBWResult`, `LTLNBWStatement`, `SafetyLivenessDecomposition`, `ProofComplexity`, `CircuitLowerBounds`, `MetaBarriers`) |
| `nielstron/langlib` | `54e073a800` | 12 | 12 overlap | DPDAEquiv (`OneTurnDPDA`, `DeterministicPushdown/Definition`, `DPDAToLR`, `ClosureProperties/Complement`, `Inclusion/StrictPushdown`, `FiniteState/Inclusion/StrictDeterministicPushdown`, `Classes/DeterministicContextFree/{Closure/{Complement,UnionRegular},Decidability/{Emptiness,Membership}}`, `Classes/Regular/Inclusion/StrictDeterministicContextFree`, `Classes/DeterministicLinear/Inclusion/StrictDeterministicContextFree`) |
| `leanprover/cslib` | `dbd650f236` | 8 | 1 adjacent, 7 overlap | TightBuchi, TrapdoorHNP (`BuchiEquiv`, `BuchiInter`, `SafraConstruction/DeepLeft`, `DA/{Buchi,RabinPair}`, `BuchiCongruence`, `OmegaRegularLanguage`; adj. `DiffieHellman/Basic`) |
| `ctchou/AutomataTheory` | `f196548710` | 1 | 1 overlap | TightBuchi (`BuchiCongr`) |
| `fslivovsky/qu-check` | `a407c6ed00` | 6 | 6 overlap | ChewQBF (`QRes`, `Semantics`, `QbfLean/{Syntax,CNF}`, `QlrupChecker/{Check,Derive}`) |
| `mahdi-jfri/tcs-formalizations` | `a0ce13ed0f` | 2 | 2 overlap | ChewQBF, SupervisoryDES (`QBF`, `PCP`) |
| `Shilun-Allan-Li/tcslib` | `bd4707b528` | 5 | 2 adjacent, 1 false-friend, 2 overlap | ChewQBF, GameWitnessing, TrapdoorHNP (`Formulas/{QBF,QBFEncoding}`; adj. `DAGCircuit`, `SchnorrProtocol`; false friend `Cryptography/RSA` [`TimeM`/sorting]) |
| `TauCetiProject/TauCeti` | `f98bd9c3c2` | 2 | 2 overlap | RazborovCore, UniformRefuters (`Pigeonhole`, `Resolution`) |
| `FormalizedFormalLogic/Foundation` | `1a233b4f9b` | 2 | 2 overlap | GameWitnessing, UniformRefuters (`FirstOrder/Arithmetic/Basic`, `FixedPoint`) |
| `ruplet/formalization-of-bounded-arithmetic` | `0477b134d8` | 3 | 3 overlap; 3 with `sorry` | GameWitnessing, UniformRefuters (`Complexity`, `Extraction`, `VTC0`; all 3 contain `sorry`) |
| `mcmorrod-web/lean-complexity-theory` | `26dd9b5c65` | 5 | 1 adjacent, 4 overlap | GameWitnessing, UniformRefuters, TrapdoorHNP (`AlgebrizationBarrier`, `GoldreichLevin`, `ProofComplexity`, `ImpagliazzoHardcore`; adj. `CircuitLowerBound`) |
| `open-goat/pequalnp-proofs` | `02c3933c4e` | 2 | 2 adjacent | RazborovCore, UniformRefuters (adjacent `ProofComplexity`, `CircuitLowerBounds`) |
| `astrogirlnim/SATurday` | `32fbd91abd` | 12 | 2 adjacent, 10 overlap; 1 with `sorry` | RazborovCore, UniformRefuters, ChewQBF (`BraunDag`, `BraunBitPHPTransfer`, `BraunBitPHPInitial`, `ResDag`, `PangDag`, `ResLinDag`, `ResLinDagSize`, `ResLinFDag`, `PHPFrege`, `PHP` [`10` `0`-sorry/`0`-axiom]; adj. `ARBound`, `AC0pFrege` [`sorry`]) |

**Cross-Prover Context:** `10` verified Isabelle/HOL Archive of Formal Proofs entries (`Buchi_Complementation`, `Transition_Systems_and_Automata`, `LTL_to_GBA`, `CAVA_LTL_Modelchecker`, `Parity_Game`, `Minsky_Machines`, `Context_Free_Grammar`, `LLL_Basis_Reduction`, `Farkas`, `QBF_Solver_Verification`) and Rocq/Coq formalizations (`Coq-Undecidability` Minsky/PCP/Hilbert-10 synthetic undecidability and `Coq` IFC developments) are credited explicitly in `main.tex` §8 and `references.bib`.

---

## 8. Section-by-Section Claim-to-Declaration Mapping (`main.tex` to `PNP/*.lean`, 334 Audited `tm = 0` Declarations)

### 8.1 `GameWitnessing` (22 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `TreeExplorationHerbrandGameCore` | `baryTreeMoves_exact_ratio` | thm | L1349 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeExplorationHerbrandGameCore` | `baryTreeMoves_leaf_bounds` | thm | L1359 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeExplorationHerbrandGameCore` | `completeBaryStrategy_depth_le_iff` | thm | L1422 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeExplorationHerbrandGameCore` | `completeBaryStrategy_leaf_count` | thm | L1468 | `propext`, `Classical.choice`, `Quot.sound` |
| `TreeExplorationHerbrandGameCore` | `QuasiStrategy.truthifierValid_iff_parent_path` | thm | L447 | `propext`, `Quot.sound` |
| `TreeExplorationHerbrandGameCore` | `canonicalBoardCount_eq` | thm | L1033 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `unbounded_game_witnessing` | thm | L2849 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `game_theoretic_witnessing` | thm | L3116 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `game_theoretic_witnessing_of_sound_complete` | thm | L3139 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `kpt_k1_witnessing_from_game_witnessing` | thm | L3155 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `necessity_of_zero_le_precondition` | thm | L3185 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `necessity_of_universal_theory` | thm | L3221 | `propext`, `Classical.choice`, `Quot.sound` |
| `LiOliveiraBoundedAlternationWitnessing` | `necessity_of_ite_closure` | thm | L3330 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `shannon_hard_truth_table_half_density` | thm | L829 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `apc1_proves_hardTT` | thm | L866 | `propext`, `Quot.sound` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `pv1_dwphp_implies_hardTT` | thm | L872 | `propext` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `clo24_classical_reverse_math_equiv` | thm | L890 | `propext` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `clo24_principle_unprovable_of_reduces_dwphp` | thm | L917 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `clo24_ilw_reverse_math_unprovability_transfer` | thm | L929 | `propext`, `Classical.choice`, `Quot.sound` |
| `MultiQuantifierCircuitLBUnprovabilityCore` | `clo24_classical_pv1_dwphp_reverse_math_summary` | thm | L942 | `propext`, `Classical.choice`, `Quot.sound` |
| `GameTheoreticWitnessingAndReverseMathAtlas` | `bridge_clo24_reverse_math_and_ilw_pv1_separation` | thm | L167 | `propext`, `Classical.choice`, `Quot.sound` |
| `GameTheoreticWitnessingAndReverseMathAtlas` | `bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12` | thm | L222 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.2 `UniformRefuters` (22 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `CLO25CoNondetCircuitRefuterCore` | `npVerifierToCoCircuit_eval_eq_not_lang` | thm | L1025 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25CoNondetCircuitRefuterCore` | `detProgramToCoCircuit_eval` | thm | L1086 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25CoNondetCircuitRefuterCore` | `oracleCircuitToCoCircuit_eval` | thm | L1416 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25CoNondetCircuitRefuterCore` | `coCircuit_refuter_deduces_oracleCircuit_refuter` | thm | L1488 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25CoNondetCircuitRefuterCore` | `is12_derivation_extracts_pv1_refuter` | thm | L1505 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25CoNondetCircuitRefuterCore` | `is12_coCircuit_lb_extracts_bm_refuter` | thm | L1552 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `self_defeat_threshold_256_exact` | thm | L351 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `self_defeat_256_cubic_witness` | thm | L401 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `selfDefeatCoCircuit_eval` | thm | L2405 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `uniform_refuters_imply_np_subexponential_time` | thm | L609 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `clo25_thm11_is12_unconditional_unprovability` | thm | L2805 | `propext`, `Classical.choice`, `Quot.sound` |
| `CLO25UniformRefuterSubexpNPTheorem` | `clo25_thm12_is12_poly_unconditional_unprovability` | thm | L3101 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `adaptive_decision_refuter_collapses_to_nonadaptive` | thm | L201 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `findLocalDefect_sound_of_false_positive` | thm | L451 | `propext`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `pointDefect_nonadaptive_lower_bounds` | thm | L574 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `atserias06_adaptive_vs_nonadaptive_certified_separation` | thm | L915 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `atserias06_blackbox_learn_or_refute` | thm | L1313 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `atserias06_sat_not_in_maj_class_implies_blackbox_refuter` | thm | L1423 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `atserias06_deduces_uniform_sat_refuter` | thm | L1476 | `propext`, `Classical.choice`, `Quot.sound` |
| `Atserias06BlackBoxSATRefuterCore` | `atserias06_deduces_kab01_and_ctw23_refutation` | thm | L1497 | `propext`, `Classical.choice`, `Quot.sound` |
| `UniformRefutersUnconditionalIS12Atlas` | `clo25_unconditional_is12_unprovability_atlas` | thm | L83 | `propext`, `Classical.choice`, `Quot.sound` |
| `UniformRefutersUnconditionalIS12Atlas` | `atserias06_blackbox_sat_refuter_atlas` | thm | L128 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.3 `RazborovCore` (23 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `PositiveCalculusFPHPNormalFormCore` | `fwphpOn_zero_restrict_to_fwphpCNF` | def | L210 | `propext`, `Classical.choice`, `Quot.sound` |
| `PositiveCalculusFPHPNormalFormCore` | `isFPHPPCAxiom_iff` | thm | L259 | `propext`, `Classical.choice`, `Quot.sound` |
| `PositiveCalculusFPHPNormalFormCore` | `pcProof_sound` | thm | L384 | `propext`, `Classical.choice`, `Quot.sound` |
| `PositiveCalculusFPHPNormalFormCore` | `thetaClause_fwphpCNF_axiom` | thm | L516 | `propext`, `Classical.choice`, `Quot.sound` |
| `PositiveCalculusFPHPNormalFormCore` | `thetaClause_resolve` | thm | L527 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovPigeonFilterPseudoWidthCore` | `pigeon_filter_nat` | thm | L981 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovPigeonFilterPseudoWidthCore` | `restrictPClause_heavy_eq` | thm | L1192 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovPigeonFilterPseudoWidthCore` | `fphp_pc_filter_to_low_pseudowidth` | thm | L1479 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovMatroidTensorCoreBoundTheorem` | `fphpPCAxiom_subspace_bot` | thm | L396 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovMatroidTensorCoreBoundTheorem` | `cutAxiom_finrank_le` | thm | L447 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovMatroidTensorCoreBoundTheorem` | `fphp_pc_pseudowidth_lower_bound` | thm | L832 | `propext`, `Classical.choice`, `Quot.sound` |
| `RazborovMatroidTensorCoreBoundTheorem` | `razborovDenseCoreConst` | def | L895 | `#[]` |
| `RazborovMatroidTensorCoreBoundTheorem` | `razborovCoreBound_proved` | thm | L946 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_core_const_ge_4096` | thm | L89 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `razborov_m_independent_unconditional` | thm | L95 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `raz_razborov_wphp_dagRes_exp_lb_unconditional` | thm | L102 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `dagRes_vs_resLog_wphpSq_unconditional` | thm | L113 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `dagRes_strictly_qp_below_rLogVar_unconditional` | thm | L138 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `weak_pigeonhole_rLog_wphpSq_separation_unconditional` | thm | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `regularRes_wphp_arbitrary_m_lb_unconditional` | thm | L157 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `weak_pigeonhole_subexp_res_unconditional_sandwich` | thm | L168 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_vs_completeOddPM_dagRes_atlas` | thm | L186 | `propext`, `Classical.choice`, `Quot.sound` |
| `DenseWeakPHPUnconditionalDAGResAtlas` | `dense_wphp_bridge_pich_bounded_arith_unprovability` | thm | L244 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.4 `ChewQBF` (26 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BoundedAltQResExpansionSimulation` | `pi3_qRes_forallExp_mutual_p_sim` | thm | L2706 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundedAltQResExpansionSimulation` | `sigma2_qRes_forallExp_mutual_p_sim` | thm | L2715 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundedAltQResExpansionSimulation` | `pi2_qRes_forallExp_mutual_p_sim` | thm | L2721 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundedAltQResExpansionSimulation` | `sigma3_asymmetry_via_qparity` | thm | L3434 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundedAltQResExpansionSimulation` | `treeQRes_unconditional_to_forallExpRes` | thm | L3449 | `propext`, `Classical.choice`, `Quot.sound` |
| `BoundedAltQResExpansionSimulation` | `boundedAlt_vs_unboundedAlt_synthesis` | thm | L3459 | `propext`, `Classical.choice`, `Quot.sound` |
| `QRATStrategyExtractionHardness` | `qratExpProof_sound` | thm | L817 | `propext`, `Classical.choice`, `Quot.sound` |
| `QRATStrategyExtractionHardness` | `interleavedQRATExpProof_sound` | thm | L996 | `propext`, `Classical.choice`, `Quot.sound` |
| `QRATStrategyExtractionHardness` | `qratExpProof_complete` | thm | L1025 | `propext`, `Classical.choice`, `Quot.sound` |
| `QRATStrategyExtractionHardness` | `univStrategy_splitToSigma3_separates` | thm | L1808 | `propext`, `Classical.choice`, `Quot.sound` |
| `QRATStrategyExtractionHardness` | `qrat_strategy_extraction_hardness_synthesis` | thm | L3103 | `propext`, `Classical.choice`, `Quot.sound` |
| `ImplicationFreeDependencySchemesCore` | `indExtFrege_sound` | thm | L1589 | `propext`, `Classical.choice`, `Quot.sound` |
| `ImplicationFreeDependencySchemesCore` | `indExtFrege_pcnf_sound` | thm | L1602 | `propext`, `Classical.choice`, `Quot.sound` |
| `ImplicationFreeDependencySchemesCore` | `guardWitnessDQBF_true` | thm | L1658 | `propext`, `Classical.choice`, `Quot.sound` |
| `ImplicationFreeDependencySchemesCore` | `chewPeitl_guard_necessity` | thm | L3252 | `propext`, `Classical.choice`, `Quot.sound` |
| `ImplicationFreeDependencySchemesCore` | `qef_p_simulated_by_indExtFrege` | thm | L3480 | `propext`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `dqRes_p_simulated_by_indExtFrege` | thm | L694 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `dquRes_p_simulated_by_indExtFrege` | thm | L701 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `qRes_p_simulated_by_indExtFrege` | thm | L766 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `quRes_p_simulated_by_indExtFrege` | thm | L776 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `dqForallExpRes_p_simulated_by_indExtFrege` | thm | L1095 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `forallExpRes_p_simulated_by_indExtFrege` | thm | L1172 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `irCalc_p_simulated_by_indExtFrege` | thm | L1776 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `extQRAT_p_simulated_by_indExtFrege` | thm | L3296 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `qrat_p_simulated_by_indExtFrege` | thm | L3358 | `propext`, `Classical.choice`, `Quot.sound` |
| `IndExtFregeUniversalRedSimulationAtlas` | `indExtFrege_nine_way_simulation_atlas` | thm | L3368 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.5 `DPDAEquiv` (25 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.exists_isContextFree_not_isDeterministicContextFree` | thm | L1749 | `propext`, `Classical.choice`, `Quot.sound` |
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.kurkiSuonio_hierarchy` | thm | L2970 | `propext`, `Classical.choice`, `Quot.sound` |
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.not_llk_L_sep` | thm | L3274 | `propext`, `Classical.choice`, `Quot.sound` |
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.union_llk_strict_subset_dcfl` | thm | L3473 | `propext`, `Classical.choice`, `Quot.sound` |
| `BinaryDCFLSeparationAndLLHierarchyTheorem` | `PNP.BinaryDCFL.rosenkrantz_stearns_70_ll_hierarchy` | thm | L3477 | `propext`, `Classical.choice`, `Quot.sound` |
| `SenizerguesStirlingJancarDPDAEquivCore` | `cvp_eval_iff_dpda_equiv` | thm | L2302 | `propext`, `Classical.choice`, `Quot.sound` |
| `SenizerguesStirlingJancarDPDAEquivCore` | `strongBisim_imp_lang_eq` | thm | L2453 | `propext`, `Classical.choice`, `Quot.sound` |
| `SenizerguesStirlingJancarDPDAEquivCore` | `nfog_langEq_not_strongBisim` | thm | L2484 | `propext`, `Classical.choice`, `Quot.sound` |
| `SenizerguesStirlingJancarDPDAEquivCore` | `tower_vs_ackermann_separation` | thm | L2566 | `propext`, `Classical.choice`, `Quot.sound` |
| `SenizerguesStirlingJancarDPDAEquivCore` | `atlasDCFL_subset_knuthDCFL` | thm | L3336 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dfaToKnuthDPDA_language_eq` | thm | L1294 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_regularity_decidable_of_bound` | def | L1336 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_dfa_decidable_of_cutoff` | def | L1319 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_llk_decidable_of_cutoff` | def | L1354 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.oneCounter_subset_dcfl` | thm | L1915 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.dpda_equiv_oneCounter_decidable_of_cutoff` | def | L1924 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.kTurn_subset_dcfl` | thm | L2000 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.L_kTurn_one_not_regular` | thm | L2450 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.kTurn_equiv_decidable_of_cutoff` | def | L2474 | `propext`, `Classical.choice`, `Quot.sound` |
| `StearnsValiantDPDARegularityAndStrictDetCore` | `PNP.StearnsValiantStrictDet.harrison_havel_73_strictDet_iff_emptyStack_dpda` | thm | L3435 | `propext`, `Classical.choice`, `Quot.sound` |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `knuthDCFL_iff_atlasDCFL` | thm | L1099 | `propext`, `Classical.choice`, `Quot.sound` |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `L_anbn_oneCounter_not_regular` | thm | L1258 | `propext`, `Classical.choice`, `Quot.sound` |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `L_wcwR_dcfl_not_oneCounter` | thm | L1990 | `propext`, `Classical.choice`, `Quot.sound` |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `oneCounter_strict_hierarchy` | thm | L2212 | `propext`, `Classical.choice`, `Quot.sound` |
| `DPDADecidabilityAndBinaryDCFLAtlas` | `atlas_deterministic_cfl_separation_binary` | thm | L2230 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.6 `TightBuchi` (21 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `YanFullAutomataReductionCore` | `fullNBW_pullback_eq` | thm | L124 | `#[]` |
| `YanFullAutomataReductionCore` | `yanSevenNBW_mainSafe_no_hit` | thm | L1436 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanFullAutomataReductionCore` | `exists_word_perm` | thm | L1747 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanFullAutomataReductionCore` | `exists_word_blockRel` | thm | L1930 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `yanAsymptoticLB_le` | thm | L1492 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `yanAsymptoticLB_isTheta` | thm | L1496 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `qRankingCount_upper_bound` | thm | L1798 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `totalQRankingCount_upper_bound` | thm | L1858 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `fkvComplement_lang` | thm | L2296 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `fkvComplement_states_le` | thm | L3096 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightLevelRankingCombinatoricsCore` | `eventually_fkvComplement_states_le` | thm | L3297 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `yan_buchi_complement_lower_bound_exact` | thm | L879 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `yan_buchi_complement_lower_bound_discharged` | thm | L895 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `conflictSet_ngbw_complement_lower_bound` | thm | L1305 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `yan_ngbw_complement_lower_bound` | thm | L2411 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `exists_ngbw_complement_lower_bound` | thm | L2478 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `ngbwRankComplement_lang` | thm | L2685 | `propext`, `Classical.choice`, `Quot.sound` |
| `YanTightBuchiComplementLowerBoundTheorem` | `ngbwRankComplement_states_le` | thm | L3475 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightBuchiComplementationBoundsAtlas` | `bridge_yan_full_automata_and_tight_nbw_lower_bound` | thm | L117 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightBuchiComplementationBoundsAtlas` | `bridge_fkv_tight_complementation_and_buchi62_ramsey` | thm | L164 | `propext`, `Classical.choice`, `Quot.sound` |
| `TightBuchiComplementationBoundsAtlas` | `bridge_ngbw_tight_complementation_bounds` | thm | L212 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.7 `CFHGHyperLTL` (27 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ContextFreeHypergrammarCore` | `decideExistsStarCounted_correct` | thm | L1668 | `propext` |
| `ContextFreeHypergrammarCore` | `decideExistsStarCounted_steps_le` | thm | L1674 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContextFreeHypergrammarCore` | `exists_star_nonempty_in_P` | def | L1729 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContextFreeHypergrammarCore` | `tagHaltsFrom_iff_cfg_inter_nonempty` | thm | L2992 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContextFreeHypergrammarCore` | `forall_exists_cfhg_nonempty_undecidable` | thm | L3411 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContextFreeHypergrammarCore` | `exists_forall_cfhg_nonempty_undecidable` | thm | L3433 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContextFreeHypergrammarCore` | `witness_2tag_cfhg_halting_vs_loop` | thm | L3455 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `isHypersafety_iff_cl_eq` | thm | L252 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `isHyperliveness_iff_cl_eq_univ` | thm | L275 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `isHypersafety_and_isHyperliveness_iff_univ` | thm | L328 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `kSafety_strict_hierarchy` | thm | L677 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `obsDet_not_one_safety_and_not_traceProp` | thm | L771 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `gni_is_hyperliveness` | thm | L802 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `gni_not_hypersafety_and_not_traceProp` | thm | L811 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `hypersafety_strictly_above_all_kSafety` | thm | L948 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperpropertySafetyLivenessCore` | `four_trace_hyperproperty_separations` | thm | L995 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `ltlToABW_accepts_iff` | thm | L1712 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `frs15_sync_automata_model_check_iff` | thm | L2091 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `decideHyperLTLViaNBW_iff` | thm | L2126 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `frs15_zero_alt_poly_in_kripke` | thm | L2342 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `frs15_alternation_tower_bounds` | thm | L2544 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperLTLAlternationAutomataTheorem` | `witness_hyperltl_alternation_depths` | thm | L2595 | `propext` |
| `HyperlanguagesAndCFHGAtlas` | `fs22_cfhg_complexity_and_undecidability_atlas` | thm | L82 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperlanguagesAndCFHGAtlas` | `cs10_hyperproperty_safety_liveness_atlas` | thm | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperlanguagesAndCFHGAtlas` | `cfkmrs14_frs15_hyperltl_alternation_atlas` | thm | L166 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperlanguagesAndCFHGAtlas` | `hyperltl_security_topology_bridge` | thm | L217 | `propext`, `Classical.choice`, `Quot.sound` |
| `HyperlanguagesAndCFHGAtlas` | `live_greib65_ogden68_minsky61_buchi62_bridge` | thm | L244 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.8 `TwinWidth` (21 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `MixedMinorMatrixTwinWidthCore` | `step_red_iff_mixed_part` | thm | L283 | `propext`, `Classical.choice`, `Quot.sound` |
| `MixedMinorMatrixTwinWidthCore` | `marcus_tardos_perm_avoidance` | thm | L1081 | `propext`, `Classical.choice`, `Quot.sound` |
| `MixedMinorMatrixTwinWidthCore` | `hasTwinWidthLe_implies_mixedMinorFree` | thm | L1613 | `propext`, `Classical.choice`, `Quot.sound` |
| `MixedMinorMatrixTwinWidthCore` | `mixedMinorFree_implies_hasTwinWidthLe` | thm | L3481 | `propext`, `Classical.choice`, `Quot.sound` |
| `MixedMinorMatrixTwinWidthCore` | `tww_bounded_iff_mixedMinorFree` | thm | L3488 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `seqKIndepSetDP_iff` | thm | L2667 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `seqKCliqueDP_iff` | thm | L2864 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `seqKDomSetDP_iff` | thm | L3083 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `seqRScatteredDP_iff` | thm | L3332 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `seq_param_fpt_vs_unparam_mis_guard` | thm | L3353 | `propext`, `Classical.choice`, `Quot.sound` |
| `ContractionSequenceFOModelCheck` | `given_contraction_seq_vs_search_guard` | thm | L3372 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `bgktw21_bounded_twin_width_small_class` | thm | L1074 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `kns_subdiv_log_upper_bound` | thm | L1517 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `kns_subdiv_sublog_lower_bound` | thm | L1839 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `bgktw24_exp_chi_bound` | thm | L3317 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `bgktw24_exp_vs_bt25_poly_chi_bound_sep` | thm | L3347 | `propext`, `Classical.choice`, `Quot.sound` |
| `TwinWidthSmallClassesAndChiBound` | `ps23_k_nn_tww_zero_vs_unbounded_tw` | thm | L3443 | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderedGraphTwinWidthDichotomyAtlas` | `bgodmstt24_ordered_five_way_equivalence` | thm | L217 | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderedGraphTwinWidthDichotomyAtlas` | `bgodmstt24_ordered_vs_unordered_separation` | thm | L813 | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderedGraphTwinWidthDichotomyAtlas` | `grid2Simple_tww_le_vs_tw_exact` | thm | L1070 | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderedGraphTwinWidthDichotomyAtlas` | `grand_twin_width_and_structural_width_atlas` | thm | L1082 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.9 `SupervisoryDES` (20 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `RamadgeWonhamControllabilityCore` | `isControllable_iff_concat_inter_subset` | thm | L423 | `#[]` |
| `RamadgeWonhamControllabilityCore` | `supC_eq_greatest_fixedPoint` | thm | L777 | `propext`, `Classical.choice`, `Quot.sound` |
| `RamadgeWonhamControllabilityCore` | `rw87_optimal_supervisor_prefixClosed` | thm | L816 | `propext`, `Classical.choice`, `Quot.sound` |
| `RamadgeWonhamControllabilityCore` | `rw87_concrete_uncontrollable_supC_witness` | thm | L932 | `propext`, `Classical.choice`, `Quot.sound` |
| `RamadgeWonhamControllabilityCore` | `ramadge_wonham87_core_synthesis` | thm | L988 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinWonhamObservabilityNormalityCore` | `tsitsiklis89_dfa_inter_iff_nonblocking_po_supervisor` | thm | L822 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinWonhamObservabilityNormalityCore` | `kozen77_space_tm_iff_dfa_inter` | thm | L2034 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinWonhamObservabilityNormalityCore` | `tsitsiklis89_pspace_hardness_po_supervisor` | thm | L2163 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinWonhamObservabilityNormalityCore` | `lin_wonham88_tsitsiklis89_synthesis` | thm | L2191 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `pcp_bool_undecidable` | thm | L2035 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `tripakis04_joint_observability_iff_not_pcp` | thm | L2499 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `tripakis04_decentralized_control_iff_not_pcp` | thm | L2738 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `tripakis04_regular_joint_observability_undecidable` | thm | L3087 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `tripakis04_regular_decentralized_control_undecidable` | thm | L3099 | `propext`, `Classical.choice`, `Quot.sound` |
| `RudieWonhamTripakisDecentralizedControl` | `rudie_wonham92_tripakis04_synthesis` | thm | L3120 | `propext`, `Classical.choice`, `Quot.sound` |
| `KomendaMasopustObservationConsistencyAtlas` | `km23EncodeInstance_isValid` | thm | L1538 | `propext`, `Classical.choice`, `Quot.sound` |
| `KomendaMasopustObservationConsistencyAtlas` | `km23_observationConsistent_iff_not_pcp` | thm | L2380 | `propext`, `Classical.choice`, `Quot.sound` |
| `KomendaMasopustObservationConsistencyAtlas` | `not_tm2Decidable_observationConsistent` | thm | L2988 | `propext`, `Classical.choice`, `Quot.sound` |
| `KomendaMasopustObservationConsistencyAtlas` | `oc_not_moc_solvable_pcp_witness` | thm | L3058 | `propext`, `Classical.choice`, `Quot.sound` |
| `KomendaMasopustObservationConsistencyAtlas` | `km23_appendixE_oc_not_moc_unsolvable_pcp` | thm | L3192 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.10 `CounterNetsVASS` (17 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Almagor24CounterNetDimensionCore` | `isRegular_iff_exists_zeroCN_language` | thm | L519 | `propext`, `Classical.choice`, `Quot.sound` |
| `Almagor24CounterNetDimensionCore` | `primeTwoLang_isDimPrime` | thm | L2474 | `propext`, `Classical.choice`, `Quot.sound` |
| `Almagor24CounterNetDimensionCore` | `twoDCN_ssubset_twoCN` | thm | L2515 | `propext`, `Classical.choice`, `Quot.sound` |
| `Almagor24CounterNetDimensionCore` | `almagor24_counter_net_dimension_core_main` | thm | L2527 | `propext`, `Classical.choice`, `Quot.sound` |
| `JLL77FreeChoicePetriNonLivenessCore` | `PetriNet.isFreeChoice_iff_card_one_or_disjoint` | thm | L171 | `propext`, `Classical.choice`, `Quot.sound` |
| `JLL77FreeChoicePetriNonLivenessCore` | `PetriNet.commoner_theorem_free_choice` | thm | L980 | `propext`, `Classical.choice`, `Quot.sound` |
| `JLL77FreeChoicePetriNonLivenessCore` | `jll77_3sat_to_fcNonLive_iff` | thm | L1676 | `propext`, `Classical.choice`, `Quot.sound` |
| `JLL77FreeChoicePetriNonLivenessCore` | `jll77_fcNonLive_isStronglyNPHard` | thm | L1724 | `propext`, `Classical.choice`, `Quot.sound` |
| `JLL77FreeChoicePetriNonLivenessCore` | `jll77_murata89_free_choice_nonliveness_main` | thm | L1752 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHMR21AffineIntVASSUndecidabilityTheorem` | `PNP.BHMR21AffineIntVASSUndecidability.minsky2CM_halting_dioph` | thm | L3199 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHMR21AffineIntVASSUndecidabilityTheorem` | `PNP.BHMR21AffineIntVASSUndecidability.hilbert10_fixed_poly_undecidable` | thm | L3405 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHMR21AffineIntVASSUndecidabilityTheorem` | `PNP.BHMR21AffineIntVASSUndecidability.monogenic_reachability_undecidable` | thm | L3429 | `propext`, `Classical.choice`, `Quot.sound` |
| `BHMR21AffineIntVASSUndecidabilityTheorem` | `PNP.BHMR21AffineIntVASSUndecidability.bhmr21_monogenic_affine_vass_undecidability_main` | thm | L3452 | `propext`, `Classical.choice`, `Quot.sound` |
| `CounterNetsPetriAndAffineVASSAtlas` | `almagor24_counter_net_dimension_atlas` | thm | L88 | `propext`, `Classical.choice`, `Quot.sound` |
| `CounterNetsPetriAndAffineVASSAtlas` | `jll77_murata89_petri_nonliveness_atlas` | thm | L111 | `propext`, `Classical.choice`, `Quot.sound` |
| `CounterNetsPetriAndAffineVASSAtlas` | `bhmr21_monogenic_affine_vass_atlas` | thm | L149 | `propext`, `Classical.choice`, `Quot.sound` |
| `CounterNetsPetriAndAffineVASSAtlas` | `live_vas_petri_minsky_spectrum_bridge` | thm | L177 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.11 `DistMSTStab` (17 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `GHS83AsyncFIFORefinementCore` | `ghs_fragment_size_ge_two_pow_level` | thm | L1252 | `propext`, `Quot.sound` |
| `GHS83AsyncFIFORefinementCore` | `ghs_message_complexity_5NlogN_plus_2E` | thm | L1310 | `propext`, `Classical.choice`, `Quot.sound` |
| `GHS83AsyncFIFORefinementCore` | `ghs_sync_awakening_rounds_le_5N_log2_N` | thm | L1373 | `propext`, `Quot.sound` |
| `GHS83AsyncFIFORefinementCore` | `ghs83_async_fifo_refinement_theorem` | thm | L1386 | `propext`, `Classical.choice`, `Quot.sound` |
| `Awerbuch87LinearTimeMSTTheorem` | `ghs83_exceeds_any_linear_bound` | thm | L122 | `propext`, `Classical.choice`, `Quot.sound` |
| `Awerbuch87LinearTimeMSTTheorem` | `awerbuch87_optimal_mst_time_and_messages` | thm | L358 | `propext`, `Classical.choice`, `Quot.sound` |
| `Awerbuch87LinearTimeMSTTheorem` | `awerbuch87_mst_counting_and_leader_election_optimal` | thm | L476 | `propext`, `Classical.choice`, `Quot.sound` |
| `Awerbuch87LinearTimeMSTTheorem` | `awerbuch87_consistent_with_low_diam_congest_lb` | thm | L498 | `propext` |
| `Awerbuch87LinearTimeMSTTheorem` | `awerbuch87_linear_time_mst_master_theorem` | thm | L525 | `propext`, `Classical.choice`, `Quot.sound` |
| `SelfStabilizingDaemonAtomicityCore` | `herman90_expected_time_le_two_thirds_n_sq` | thm | L2946 | `propext`, `Classical.choice`, `Quot.sound` |
| `SelfStabilizingDaemonAtomicityCore` | `witness_herman90_breaks_burns_pachl89_at_n9` | thm | L2955 | `propext`, `Classical.choice`, `Quot.sound` |
| `SelfStabilizingDaemonAtomicityCore` | `dim93_rw_atomicity_fails_at_K3_18_and_36_cycle` | thm | L3106 | `#[]` |
| `SelfStabilizingDaemonAtomicityCore` | `dim93_infinite_fair_nonstabilizing_exec_K3` | thm | L3127 | `propext`, `Quot.sound` |
| `SelfStabilizingDaemonAtomicityCore` | `self_stabilizing_daemon_atomicity_core_theorem` | thm | L3182 | `propext`, `Classical.choice`, `Quot.sound` |
| `DistributedMSTAndStabilizationAtlas` | `ghs83_awerbuch87_distributed_mst_atlas` | thm | L100 | `propext`, `Classical.choice`, `Quot.sound` |
| `DistributedMSTAndStabilizationAtlas` | `self_stabilizing_daemon_atomicity_atlas` | thm | L146 | `propext`, `Classical.choice`, `Quot.sound` |
| `DistributedMSTAndStabilizationAtlas` | `live_congest_crt05_popprot_bridge` | thm | L211 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.12 `LinearLoopHull` (23 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `RationalPolyhedronBitSizeCore` | `farkas_homogeneous_iff` | thm | L930 | `propext`, `Classical.choice`, `Quot.sound` |
| `RationalPolyhedronBitSizeCore` | `farkas_affine_iff` | thm | L1014 | `propext`, `Classical.choice`, `Quot.sound` |
| `RationalPolyhedronBitSizeCore` | `polyhedron_hrep_to_vrep_bounded` | thm | L2132 | `propext`, `Classical.choice`, `Quot.sound` |
| `RationalPolyhedronBitSizeCore` | `schrijver_rational_vrep_bitSize_bound` | thm | L2497 | `propext`, `Classical.choice`, `Quot.sound` |
| `RationalPolyhedronBitSizeCore` | `schrijver_vrep_to_hrep_bitSize_bound` | thm | L2652 | `propext`, `Classical.choice`, `Quot.sound` |
| `IntegerHullBitSizeAndMeyerTheorem` | `meyer74_integerHull_vrep_bounded` | thm | L325 | `propext`, `Classical.choice`, `Quot.sound` |
| `IntegerHullBitSizeAndMeyerTheorem` | `isIntegerPolyhedron_integerHull` | thm | L723 | `propext`, `Classical.choice`, `Quot.sound` |
| `IntegerHullBitSizeAndMeyerTheorem` | `schrijver_vertexSize_bounds` | thm | L849 | `propext`, `Classical.choice`, `Quot.sound` |
| `IntegerHullBitSizeAndMeyerTheorem` | `isRationalPolyhedron_integerHull_and_isLeast_sizes` | thm | L883 | `propext`, `Classical.choice`, `Quot.sound` |
| `IntegerHullBitSizeAndMeyerTheorem` | `meyer74_quantitative_integer_hull_synthesis` | thm | L911 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `bg14_not_hasZLRF_iff_poly_cert` | thm | L608 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `hasZLRF_cnfToLinearLoop_iff_unsat` | thm | L1212 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `nonterminating_iff_exists_real_eigenvector` | thm | L3272 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `tiwari04_jordan_block_boundary_sharpness` | thm | L3295 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `braverman06_homogeneous_integer_scaling_equiv` | thm | L3369 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopRankingDichotomyCore` | `linear_loop_ranking_dichotomy_synthesis` | thm | L3442 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `rational_polyhedron_bitsize_synthesis` | thm | L78 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `integer_hull_meyer74_synthesis` | thm | L100 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `linear_loop_ranking_and_termination_synthesis` | thm | L122 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `hoffman_kruskal_vertex_mem_integerPoints` | thm | L155 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `bridge_tu_hoffman_kruskal_integrality` | thm | L170 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `bridge_bghmp_chvatal_gomory_protection` | thm | L193 | `propext`, `Classical.choice`, `Quot.sound` |
| `LinearLoopTerminationComplexityAtlas` | `bridge_py84_facets_and_bg14_conp` | thm | L210 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.13 `AccessIFC` (22 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `HRU76SafetyAndTakeGrantLinearCore` | `not_tm2Decidable_safety` | thm | L1524 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `monoOp_unsafe_iff_finite_domain` | thm | L1830 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `enterOnly_bounded_reach` | thm | L1943 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `ProtectionGraph.canShare_iff_islandBridge` | thm | L3068 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `ProtectionGraph.subjectGraph_canShare_iff_tgBFS` | thm | L3380 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `blp_tranquility_safety` | thm | L3469 | `propext`, `Classical.choice`, `Quot.sound` |
| `HRU76SafetyAndTakeGrantLinearCore` | `rbac0_session_access_sound` | thm | L3494 | `#[]` |
| `VolpanoSmith97TSNINoninterferenceCore` | `TerminationSensitive.termination_sensitive_noninterference` | thm | L495 | `propext`, `Classical.choice`, `Quot.sound` |
| `VolpanoSmith97TSNINoninterferenceCore` | `poset_tini_sound` | thm | L749 | `propext`, `Classical.choice`, `Quot.sound` |
| `VolpanoSmith97TSNINoninterferenceCore` | `loopLeakProg_tini_not_tsni` | thm | L844 | `propext`, `Classical.choice`, `Quot.sound` |
| `VolpanoSmith97TSNINoninterferenceCore` | `branchLoopLeakProg_tini_not_tsni` | thm | L915 | `propext`, `Quot.sound` |
| `VolpanoSmith97TSNINoninterferenceCore` | `DomainMachine.rushby_unwinding` | thm | L1023 | `propext` |
| `VolpanoSmith97TSNINoninterferenceCore` | `tsni_induces_unwinding_equiv` | thm | L1059 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `robustDeclassification` | def | L354 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `robust_of_typed` | thm | L2605 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `expr_laundering_not_robust` | thm | L2641 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `DelimitedRelease.delimitedRelease_separates_noninterference` | thm | L2919 | `propext`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `AttackerKnowledge.gradual_release_prefix_knowledge` | thm | L3215 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `LocationTraceCompatibility.locationTraceCompatible_of_highStutter` | thm | L3265 | `propext`, `Classical.choice`, `Quot.sound` |
| `MSZ06RobustDeclassificationTheorem` | `ObservationalDeterminism.obsDeterministic_of_weakIndist` | thm | L3296 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccessControlAndInformationFlowAtlas` | `access_control_hru_takegrant_models_atlas` | thm | L53 | `propext`, `Classical.choice`, `Quot.sound` |
| `AccessControlAndInformationFlowAtlas` | `information_flow_tsni_and_robust_declassification_atlas` | thm | L98 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.14 `FuncInversion` (21 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `Hellman80FiatNaor00InversionTradeoffCore` | `hellman80_perm_exact_inversion_tradeoff` | thm | L538 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `hellman80_single_table_expected_coverage_lb` | thm | L895 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `hellman80_multitable_amplification_S2T_eq_N2` | thm | L989 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `hellman80_perm_vs_func_balanced_separation` | thm | L1029 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `fiat_naor_pairwise_indep_collision_bound` | thm | L1149 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `fiat_naor_S3T_eq_8N3_tradeoff` | thm | L1213 | `propext`, `Classical.choice`, `Quot.sound` |
| `Hellman80FiatNaor00InversionTradeoffCore` | `fiat_naor_heavy_splitting_8x_collision_cut_witness` | thm | L1413 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao90DTT10CompressionInversionLB` | `dtt10_randomized_compression_bitlen_lb` | thm | L126 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao90DTT10CompressionInversionLB` | `yao90_nonuniform_perm_inversion_lb` | thm | L1457 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao90DTT10CompressionInversionLB` | `yao90_exact_compression_constants` | thm | L1516 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao90DTT10CompressionInversionLB` | `dtt10_random_function_image_inversion_lb` | thm | L2160 | `propext`, `Classical.choice`, `Quot.sound` |
| `Yao90DTT10CompressionInversionLB` | `dtt10_input_to_image_cauchy_schwarz_bridge` | thm | L2264 | `propext`, `Classical.choice`, `Quot.sound` |
| `CDGS18AIROMBitFixingPresamplingCore` | `cdgs18_dense_bitfixing_decomposition` | thm | L285 | `propext`, `Classical.choice`, `Quot.sound` |
| `CDGS18AIROMBitFixingPresamplingCore` | `cdgs18_airom_to_bfrom_presampling_theorem` | thm | L712 | `propext`, `Classical.choice`, `Quot.sound` |
| `CDGS18AIROMBitFixingPresamplingCore` | `cdgs18_airom_presampling_factor_two` | thm | L921 | `propext`, `Classical.choice`, `Quot.sound` |
| `CDGS18AIROMBitFixingPresamplingCore` | `cdgs18_bfrom_owf_fixed_hit_bound` | thm | L981 | `propext`, `Classical.choice`, `Quot.sound` |
| `CDGS18AIROMBitFixingPresamplingCore` | `cdgs18_unsalted_vs_salted_collision_separation_witness` | thm | L1026 | `propext`, `Classical.choice`, `Quot.sound` |
| `FunctionInversionTradeoffAndPresamplingAtlas` | `perm_inversion_tight_ST_theta_N_window` | thm | L73 | `propext`, `Classical.choice`, `Quot.sound` |
| `FunctionInversionTradeoffAndPresamplingAtlas` | `three_regime_inversion_hierarchy_synthesis` | thm | L107 | `propext`, `Classical.choice`, `Quot.sound` |
| `FunctionInversionTradeoffAndPresamplingAtlas` | `airom_presampling_and_inversion_synthesis` | thm | L135 | `propext`, `Classical.choice`, `Quot.sound` |
| `FunctionInversionTradeoffAndPresamplingAtlas` | `func_inversion_valiant_impagliazzo_bridge` | thm | L173 | `propext`, `Classical.choice`, `Quot.sound` |

### 8.15 `TrapdoorHNP` (27 cited `tm = 0` declarations)

| Module (`PNP/`) | Declaration | Kind | Line (`sL`) | Audited Axioms |
|---|---|---|---:|---|
| `ACGS88NoisyRSABitInversionCore` | `bcs83_lsb_double_iff_half` | thm | L190 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `bcs83_half_invTwo_iff_lsb` | thm | L215 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `acgs88_pairwise_majority_error_bound` | thm | L652 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `acgs88_noisy_multistep_union_bound` | thm | L710 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `acgs88_masked_vote_correct_iff` | thm | L799 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `rsa143_bcs83_witness` | thm | L827 | `propext`, `Classical.choice`, `Quot.sound` |
| `ACGS88NoisyRSABitInversionCore` | `acgs88_p71_noisy_witness` | thm | L1181 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_walsh_parseval` | thm | L374 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_simultaneous_k_bits_xor_lemma` | thm | L418 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_vs_acgs88_query_complexity_gap` | thm | L548 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_rabin_qr_blinding` | thm | L571 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_rabin_qr_lsb_double_iff_half` | thm | L613 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_rabin_qr_inverter_factors_blum` | thm | L627 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_blum77_rabin_witness` | thm | L670 | `propext`, `Classical.choice`, `Quot.sound` |
| `FS00ElementaryRSARabinHardCore` | `fs00_two_bit_xor_lemma_tight_witness` | thm | L756 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_lll_gs_step_bound` | thm | L382 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_lll_gs_geometric_bound` | thm | L396 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_babai_residual_in_box` | thm | L636 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_hnp_centered_target_distance` | thm | L739 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_hnp_secret_from_hidden_vec` | thm | L783 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_spurious_collision_card_le` | thm | L793 | `propext`, `Classical.choice`, `Quot.sound` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_dh_msb_reduces_to_hnp` | thm | L861 | `propext` |
| `BV96HiddenNumberProblemLatticeCore` | `bv96_p257_hnp_end_to_end_witness` | thm | L1143 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicTrapdoorBitSecurityAtlas` | `acgs88_bcs83_noisy_rsa_atlas` | thm | L116 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicTrapdoorBitSecurityAtlas` | `fs00_elementary_rsa_rabin_atlas` | thm | L166 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicTrapdoorBitSecurityAtlas` | `bv96_hnp_lattice_recovery_atlas` | thm | L211 | `propext`, `Classical.choice`, `Quot.sound` |
| `AlgebraicTrapdoorBitSecurityAtlas` | `live_crypto_lattice_anchors_bridge` | thm | L253 | `propext`, `Classical.choice`, `Quot.sound` |

