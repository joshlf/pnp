# Artifact Map for `pl-semantics-and-verification-lean4`

This document maps every technical result, theorem, definition, sharp counterexample, and complexity bridge in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `754f4ce1e314aa617e53dcb7597ea7669cb34d84`, all 104 source files verified with zero drift through live commit `64e9800` and zero drift across all 56 v1 baseline modules relative to `2efdcf75`).

All 104 modules were kernel-audited in Lean 4.34.0 `CoreM` via `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` artifacts (`233,292,608` bytes / `222.49` MiB = `119,676,624` v1 + `113,615,984` v2), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), **zero `native_decide` calls**, and **zero `maxHeartbeats` overrides**. Totals count `30,622` owned declarations deduplicated by `env.getModuleIdxFor?` across the combined 104-module environment (`30,625` raw `moduleData.constNames`, deduplicating three shared Mathlib lemmas: `List.lookup.eq_def` in `Huet80TermUnificationCriticalPairCore` owned by `Mathlib.Computability.Primrec.List`, plus `Eq.mpr.congr_simp` and `Eq.ndrec.congr_simp` in `HHP93HOASAdequacyAndSubjectRedTheorem` owned by `Mathlib.Logic.Equiv.Basic` and `Mathlib.Data.Nat.Init`).

---

## Cluster Summary (Audited Metrics)

| Cluster (`PNP/`) | Primary Work | Files | LoC (`wc -l`) | Logical LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` (MiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CR36` | Church & Rosser (1936) | 4 | 3,794 | 2,731 | 736 | 687 | 401 | 684 | 52 | 736 | 0 | 0/4 | 3.94 |
| `Landin64` | Landin (1964) | 4 | 4,167 | 3,137 | 1,461 | 1,300 | 893 | 1,456 | 5 | 1,461 | 0 | 0/4 | 10.84 |
| `Tait67` | Tait (1967) | 4 | 3,653 | 2,657 | 835 | 802 | 704 | 808 | 27 | 835 | 0 | 1/4 | 9.80 |
| `Reynolds74` | Reynolds (1974) | 4 | 4,333 | 3,151 | 1,276 | 1,199 | 913 | 1,254 | 22 | 1,276 | 0 | 0/4 | 5.44 |
| `Milner78` | Milner (1978) | 4 | 4,377 | 3,518 | 1,249 | 1,128 | 884 | 1,143 | 106 | 1,249 | 0 | 2/4 | 8.58 |
| `Scott76` | Scott (1976) | 4 | 3,404 | 2,420 | 612 | 593 | 203 | 334 | 278 | 612 | 0 | 1/4 | 3.22 |
| `Plotkin77` | Plotkin (1977) | 4 | 4,095 | 3,059 | 1,346 | 1,269 | 965 | 1,124 | 222 | 1,331 | 15 (`15/0`) | 0/4 | 11.19 |
| `Huet80` | Huet (1980) | 4 | 4,679 | 3,639 | 1,040 | 956 | 612 | 789 | 251 | 1,040 | 0 | 1/4 | 7.54 |
| `Dijkstra75` | Dijkstra (1975) | 4 | 3,352 | 2,411 | 963 | 849 | 579 | 943 | 20 | 962 | 1 (`1/0`) | 2/4 | 4.53 |
| `Cook78` | Cook (1978) | 4 | 6,249 | 5,197 | 1,664 | 1,533 | 1,050 | 1,442 | 222 | 1,663 | 1 (`1/0`) | 3/4 | 11.70 |
| `Cousot77` | Cousot & Cousot (1977) | 4 | 3,952 | 2,893 | 1,480 | 1,283 | 767 | 1,291 | 189 | 1,474 | 6 (`6/0`) | 3/4 | 11.92 |
| `Reynolds02` | Reynolds (2002) | 4 | 3,351 | 2,421 | 969 | 874 | 681 | 958 | 11 | 969 | 0 | 0/4 | 5.59 |
| `Hoare78` | Hoare (1978) | 4 | 3,460 | 2,450 | 736 | 701 | 428 | 653 | 83 | 736 | 0 | 3/4 | 14.97 |
| `HM85` | Hennessy & Milner (1985) | 4 | 2,595 | 1,860 | 799 | 681 | 622 | 752 | 47 | 797 | 2 (`1/1`) | 3/4 | 4.87 |
| *v1 Subtotal* | *14 baseline works* | *56* | *55,461* | *41,544* | *15,166* | *13,855* | *9,702* | *13,631* | *1,535* | *15,141* | *25 (`24/1`)* | *19/56* | *114.13* |
| `MPW92` | Milner, Parrow, & Walker (1992) | 4 | 5,257 | 4,004 | 994 | 933 | 715 | 947 | 47 | 994 | 0 | 0/4 | 12.68 |
| `Moggi91` | Moggi (1991) | 4 | 5,742 | 4,210 | 1,389 | 1,357 | 1,042 | 1,383 | 6 | 1,389 | 0 | 0/4 | 9.56 |
| `CW85` | Cardelli & Wegner (1985) | 4 | 4,899 | 3,833 | 1,347 | 1,207 | 645 | 1,321 | 26 | 1,347 | 0 | 0/4 | 9.93 |
| `Pnueli77` | Pnueli (1977) | 4 | 2,968 | 2,074 | 608 | 594 | 420 | 539 | 69 | 608 | 0 | 2/4 | 3.56 |
| `Plotkin75` | Plotkin (1975) | 4 | 4,090 | 2,903 | 676 | 641 | 475 | 671 | 5 | 676 | 0 | 0/4 | 3.08 |
| `Felleisen91` | Felleisen (1991) | 4 | 7,271 | 5,760 | 2,985 | 2,321 | 1,866 | 2,953 | 32 | 2,985 | 0 | 0/4 | 20.11 |
| `HHP93` | Harper, Honsell, & Plotkin (1993) | 4 | 5,457 | 3,951 | 2,914 | 2,640 | 1,692 | 2,891 | 23 | 2,914 | 0 | 1/4 | 15.69 |
| `PP03` | Plotkin & Power (2003) | 4 | 3,189 | 2,205 | 845 | 825 | 628 | 766 | 79 | 831 | 14 (`14/0`) | 2/4 | 4.06 |
| `SF93` | Sabry & Felleisen (1993) | 4 | 3,740 | 2,873 | 961 | 899 | 666 | 927 | 34 | 961 | 0 | 1/4 | 5.25 |
| `CH88` | Coquand & Huet (1988) | 4 | 4,054 | 2,980 | 834 | 790 | 621 | 829 | 5 | 834 | 0 | 0/4 | 6.36 |
| `FL79` | Fischer & Ladner (1979) / Kozen & Parikh (1981) | 4 | 4,600 | 3,630 | 990 | 692 | 534 | 821 | 169 | 984 | 6 (`5/1`) | 2/4 | 6.28 |
| `AD94` | Alur & Dill (1994) | 4 | 5,514 | 4,587 | 913 | 765 | 211 | 432 | 481 | 913 | 0 | 3/4 | 11.81 |
| *v2 Added* | *12 added works* | *48* | *56,781* | *43,010* | *15,456* | *13,664* | *9,515* | *14,480* | *976* | *15,436* | *20 (`19/1`)* | *11/48* | *108.35* |
| **Total** | **26 classical works** | **104** | **112,242** | **84,554** | **30,622** | **27,519** | **19,217** | **28,111** | **2,511** | **30,577** | **45 (`43/2`)** | **30/104** | **222.49** |

Choice-free fraction: `28,111 / 30,622 = 91.80%`. Zero-axiom `#[]` fraction: `19,217 / 30,622 = 62.76%`. Computable fraction: `30,577 / 30,622 = 99.85%`. Zero-Mathlib modules: `74 / 104 = 71.15%`.

---

## Per-Module Kernel Audit Table (All 104 Modules)

| Module (`PNP/<Module>.lean`) | Cluster | LoC (`wc -l`) | Logical LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` (`exp/priv`) | Direct Mathlib | `.olean` bytes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CR36UntypedLambdaCore` | `CR36` | 1,507 | 1,104 | 382 | 367 | 263 | 371 | 11 | 382 | 0 | no | 1,709,224 |
| `CR36ParallelReductionDiamondCore` | `CR36` | 1,104 | 881 | 165 | 148 | 55 | 141 | 24 | 165 | 0 | no | 1,378,368 |
| `CR36ChurchRosserAndNormalFormTheorem` | `CR36` | 847 | 594 | 180 | 163 | 81 | 169 | 11 | 180 | 0 | no | 893,432 |
| `ChurchRosserLambdaCR36Atlas` | `CR36` | 336 | 152 | 9 | 9 | 2 | 3 | 6 | 9 | 0 | no | 155,456 |
| `Landin64SECDMachineCore` | `Landin64` | 814 | 519 | 662 | 604 | 393 | 662 | 0 | 662 | 0 | no | 4,342,712 |
| `Landin64EnvironmentClosureCore` | `Landin64` | 1,449 | 1,140 | 601 | 562 | 388 | 601 | 0 | 601 | 0 | no | 3,847,360 |
| `Landin64BigStepEquivalenceTheorem` | `Landin64` | 1,518 | 1,281 | 186 | 122 | 108 | 186 | 0 | 186 | 0 | no | 3,002,128 |
| `SECDMachineLandin64Atlas` | `Landin64` | 386 | 197 | 12 | 12 | 4 | 7 | 5 | 12 | 0 | no | 176,720 |
| `Tait67SystemTAndReductionCore` | `Tait67` | 1,328 | 1,047 | 442 | 442 | 390 | 442 | 0 | 442 | 0 | no | 6,667,000 |
| `Tait67ComputabilityMethodCore` | `Tait67` | 467 | 293 | 58 | 51 | 43 | 58 | 0 | 58 | 0 | no | 1,172,992 |
| `Tait67StrongNormalizationTheorem` | `Tait67` | 1,472 | 1,154 | 328 | 302 | 271 | 308 | 20 | 328 | 0 | yes | 2,291,280 |
| `StrongNormalizationTait67Atlas` | `Tait67` | 386 | 163 | 7 | 7 | 0 | 0 | 7 | 7 | 0 | no | 147,872 |
| `Reynolds74SystemFSyntaxCore` | `Reynolds74` | 2,388 | 1,877 | 674 | 636 | 449 | 674 | 0 | 674 | 0 | no | 3,014,080 |
| `Reynolds74ReducibilitySNCore` | `Reynolds74` | 552 | 359 | 90 | 86 | 68 | 85 | 5 | 90 | 0 | no | 494,592 |
| `Reynolds74ParametricityFreeTheorem` | `Reynolds74` | 968 | 690 | 487 | 454 | 395 | 487 | 0 | 487 | 0 | no | 1,819,000 |
| `SystemFParametricityReynolds74Atlas` | `Reynolds74` | 425 | 225 | 25 | 23 | 1 | 8 | 17 | 25 | 0 | no | 377,624 |
| `Milner78TypeSystemAndSubstCore` | `Milner78` | 1,686 | 1,362 | 828 | 794 | 685 | 799 | 29 | 828 | 0 | yes | 4,253,944 |
| `Milner78AlgorithmWAndUnifyCore` | `Milner78` | 1,612 | 1,410 | 234 | 174 | 83 | 199 | 35 | 234 | 0 | yes | 2,602,320 |
| `Milner78PrincipalTypeAndBlowupTheorem` | `Milner78` | 703 | 527 | 162 | 137 | 115 | 142 | 20 | 162 | 0 | no | 1,733,912 |
| `PolymorphicTypesMilner78Atlas` | `Milner78` | 376 | 219 | 25 | 23 | 1 | 3 | 22 | 25 | 0 | no | 404,208 |
| `Scott76PomegaLatticeCore` | `Scott76` | 1,043 | 764 | 204 | 199 | 19 | 89 | 115 | 204 | 0 | yes | 1,480,504 |
| `Scott76GraphModelLambdaCore` | `Scott76` | 662 | 438 | 207 | 200 | 152 | 163 | 44 | 207 | 0 | no | 689,832 |
| `Scott76FixedPointAndRetractTheorem` | `Scott76` | 1,278 | 955 | 163 | 159 | 19 | 59 | 104 | 163 | 0 | no | 929,488 |
| `DataTypesAsLatticesScott76Atlas` | `Scott76` | 421 | 263 | 38 | 35 | 13 | 23 | 15 | 38 | 0 | no | 278,304 |
| `Plotkin77PCFSemanticsCore` | `Plotkin77` | 1,766 | 1,371 | 740 | 724 | 598 | 657 | 83 | 729 | 11 / 0 | no | 6,313,472 |
| `Plotkin77AdequacyLogicalRelCore` | `Plotkin77` | 359 | 257 | 39 | 39 | 3 | 3 | 36 | 39 | 0 | no | 326,752 |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `Plotkin77` | 1,604 | 1,234 | 531 | 470 | 342 | 436 | 95 | 528 | 3 / 0 | no | 4,836,440 |
| `PCFFullAbstractionPlotkin77Atlas` | `Plotkin77` | 366 | 197 | 36 | 36 | 22 | 28 | 8 | 35 | 1 / 0 | no | 255,368 |
| `Huet80AbstractRewritingCore` | `Huet80` | 704 | 450 | 183 | 174 | 175 | 181 | 2 | 183 | 0 | no | 640,344 |
| `Huet80TermUnificationCriticalPairCore` | `Huet80` | 2,376 | 1,958 | 607 | 548 | 294 | 434 | 173 | 607 | 0 | yes | 5,128,304 |
| `Huet80KnuthBendixConfluenceTheorem` | `Huet80` | 1,285 | 1,084 | 236 | 220 | 137 | 166 | 70 | 236 | 0 | no | 1,958,424 |
| `TermRewritingHuet80Atlas` | `Huet80` | 314 | 147 | 14 | 14 | 6 | 8 | 6 | 14 | 0 | no | 181,184 |
| `Dijkstra75GuardedCommandCore` | `Dijkstra75` | 1,043 | 721 | 669 | 598 | 482 | 669 | 0 | 669 | 0 | yes | 2,642,472 |
| `Dijkstra75WPHealthinessCore` | `Dijkstra75` | 970 | 760 | 90 | 62 | 17 | 87 | 3 | 90 | 0 | no | 699,128 |
| `Dijkstra75CompletenessAndDemonicTheorem` | `Dijkstra75` | 824 | 600 | 143 | 134 | 48 | 137 | 6 | 143 | 0 | yes | 893,432 |
| `GuardedCommandsDijkstra75Atlas` | `Dijkstra75` | 515 | 330 | 61 | 55 | 32 | 50 | 11 | 60 | 1 / 0 | no | 517,032 |
| `Cook78WhileSemanticsCore` | `Cook78` | 1,250 | 968 | 636 | 590 | 549 | 592 | 44 | 636 | 0 | yes | 3,226,624 |
| `Cook78HoareSoundnessAndWPCore` | `Cook78` | 2,518 | 2,208 | 513 | 472 | 347 | 382 | 131 | 512 | 1 / 0 | yes | 4,532,344 |
| `Cook78RelativeCompletenessTheorem` | `Cook78` | 1,993 | 1,750 | 473 | 433 | 131 | 440 | 33 | 473 | 0 | yes | 4,144,680 |
| `HoareCompletenessCook78Atlas` | `Cook78` | 488 | 271 | 42 | 38 | 23 | 28 | 14 | 42 | 0 | no | 368,400 |
| `Cousot77GaloisLatticeCore` | `Cousot77` | 554 | 345 | 66 | 62 | 29 | 57 | 9 | 66 | 0 | yes | 442,040 |
| `Cousot77WideningAndTransferCore` | `Cousot77` | 620 | 424 | 137 | 131 | 102 | 124 | 13 | 137 | 0 | yes | 811,384 |
| `Cousot77IntervalAndSignAnalysisTheorem` | `Cousot77` | 2,442 | 1,959 | 1,271 | 1,084 | 636 | 1,110 | 161 | 1,265 | 6 / 0 | yes | 10,973,728 |
| `AbstractInterpretationCousot77Atlas` | `Cousot77` | 336 | 165 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | no | 268,976 |
| `Reynolds02HeapAndSepConjCore` | `Reynolds02` | 1,209 | 789 | 523 | 483 | 396 | 523 | 0 | 523 | 0 | no | 1,992,048 |
| `Reynolds02SepLogicFrameRuleCore` | `Reynolds02` | 924 | 765 | 274 | 259 | 184 | 271 | 3 | 274 | 0 | no | 2,451,952 |
| `Reynolds02ListReversalAndAliasingTheorem` | `Reynolds02` | 908 | 706 | 166 | 126 | 101 | 164 | 2 | 166 | 0 | no | 1,292,752 |
| `SeparationLogicReynolds02Atlas` | `Reynolds02` | 310 | 161 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | no | 119,848 |
| `Hoare78CSPSyntaxTraceCore` | `Hoare78` | 717 | 480 | 208 | 198 | 171 | 207 | 1 | 208 | 0 | yes | 1,381,800 |
| `Hoare78FailuresRefinementCore` | `Hoare78` | 729 | 512 | 121 | 117 | 65 | 90 | 31 | 121 | 0 | yes | 1,099,288 |
| `Hoare78AlgebraicLawsDeadlockTheorem` | `Hoare78` | 1,598 | 1,222 | 389 | 368 | 182 | 344 | 45 | 389 | 0 | yes | 12,905,776 |
| `CommunicatingProcessesHoare78Atlas` | `Hoare78` | 416 | 236 | 18 | 18 | 10 | 12 | 6 | 18 | 0 | no | 308,800 |
| `HM85LTSAndBisimulationCore` | `HM85` | 576 | 399 | 158 | 122 | 98 | 139 | 19 | 157 | 0 / 1 | yes | 957,616 |
| `HM85ModalLogicAndHennessyMilnerCore` | `HM85` | 665 | 509 | 320 | 274 | 267 | 309 | 11 | 319 | 1 / 0 | yes | 1,935,368 |
| `HM85AlgebraicLawsAndDistinguishabilityTheorem` | `HM85` | 797 | 585 | 227 | 203 | 188 | 224 | 3 | 227 | 0 | yes | 1,385,168 |
| `BisimulationModalLogicHM85Atlas` | `HM85` | 557 | 367 | 94 | 82 | 69 | 80 | 14 | 94 | 0 | no | 823,328 |
| `MPW92PiCalculusSyntaxCore` | `MPW92` | 1,025 | 659 | 358 | 344 | 296 | 349 | 9 | 358 | 0 | no | 1,351,736 |
| `MPW92ReductionAndStructCongCore` | `MPW92` | 2,200 | 1,875 | 261 | 242 | 144 | 243 | 18 | 261 | 0 | no | 4,363,512 |
| `MPW92MobilityAndEncodingTheorem` | `MPW92` | 1,667 | 1,295 | 361 | 336 | 268 | 347 | 14 | 361 | 0 | no | 7,392,360 |
| `PiCalculusMobileMPW92Atlas` | `MPW92` | 365 | 175 | 14 | 11 | 7 | 8 | 6 | 14 | 0 | no | 183,552 |
| `Moggi91StrongMonadKleisliCore` | `Moggi91` | 911 | 594 | 253 | 253 | 203 | 253 | 0 | 253 | 0 | no | 1,150,704 |
| `Moggi91CompLambdaSemanticsCore` | `Moggi91` | 3,096 | 2,502 | 861 | 832 | 721 | 861 | 0 | 861 | 0 | no | 7,346,312 |
| `Moggi91EffectMonadsAndCompletenessTheorem` | `Moggi91` | 1,245 | 822 | 222 | 219 | 100 | 222 | 0 | 222 | 0 | no | 1,109,192 |
| `ComputationalMonadsMoggi91Atlas` | `Moggi91` | 490 | 292 | 53 | 53 | 18 | 47 | 6 | 53 | 0 | no | 415,464 |
| `CW85SubtypingAndRecordsCore` | `CW85` | 1,966 | 1,598 | 729 | 664 | 410 | 720 | 9 | 729 | 0 | no | 4,972,824 |
| `CW85BoundedQuantAndExistentialsCore` | `CW85` | 1,720 | 1,469 | 416 | 344 | 166 | 416 | 0 | 416 | 0 | no | 4,140,456 |
| `CW85SoundnessAndVarianceTheorem` | `CW85` | 709 | 470 | 167 | 167 | 50 | 161 | 6 | 167 | 0 | no | 896,032 |
| `SubtypingPolymorphismCW85Atlas` | `CW85` | 504 | 296 | 35 | 32 | 19 | 24 | 11 | 35 | 0 | no | 399,400 |
| `Pnueli77TransitionSystemCore` | `Pnueli77` | 697 | 455 | 116 | 116 | 65 | 105 | 11 | 116 | 0 | yes | 466,008 |
| `Pnueli77InvarianceAndEventualityCore` | `Pnueli77` | 1,093 | 874 | 171 | 168 | 83 | 125 | 46 | 171 | 0 | yes | 1,644,384 |
| `Pnueli77FairnessRankingCompletenessTheorem` | `Pnueli77` | 749 | 482 | 298 | 287 | 259 | 292 | 6 | 298 | 0 | no | 1,358,096 |
| `TemporalLogicProgramsPnueli77Atlas` | `Pnueli77` | 429 | 263 | 23 | 23 | 13 | 17 | 6 | 23 | 0 | no | 266,648 |
| `Plotkin75CBVLambdaCore` | `Plotkin75` | 1,556 | 1,089 | 445 | 424 | 326 | 445 | 0 | 445 | 0 | no | 1,630,744 |
| `Plotkin75CPSTranslationCore` | `Plotkin75` | 1,398 | 1,101 | 149 | 135 | 95 | 149 | 0 | 149 | 0 | no | 881,344 |
| `Plotkin75SimulationIndifferenceTheorem` | `Plotkin75` | 650 | 433 | 63 | 63 | 46 | 63 | 0 | 63 | 0 | no | 491,936 |
| `CBVCPSPlotkin75Atlas` | `Plotkin75` | 486 | 280 | 19 | 19 | 8 | 14 | 5 | 19 | 0 | no | 223,296 |
| `Felleisen91LanguageAndMacroCore` | `Felleisen91` | 1,716 | 1,247 | 1,267 | 1,115 | 978 | 1,259 | 8 | 1,267 | 0 | no | 5,662,376 |
| `Felleisen91EliminabilityAndTerminationCore` | `Felleisen91` | 3,015 | 2,518 | 1,263 | 1,041 | 772 | 1,256 | 7 | 1,263 | 0 | no | 10,912,840 |
| `Felleisen91ControlAndStateSeparationTheorem` | `Felleisen91` | 2,111 | 1,783 | 434 | 145 | 109 | 426 | 8 | 434 | 0 | no | 4,270,992 |
| `MacroExpressivenessFelleisen91Atlas` | `Felleisen91` | 429 | 212 | 21 | 20 | 7 | 12 | 9 | 21 | 0 | no | 242,696 |
| `HHP93DependentLambdaPiCore` | `HHP93` | 1,750 | 1,218 | 724 | 705 | 562 | 724 | 0 | 724 | 0 | yes | 3,054,128 |
| `HHP93CanonicalFormsAndDecideCore` | `HHP93` | 1,760 | 1,353 | 830 | 749 | 517 | 823 | 7 | 830 | 0 | no | 6,081,696 |
| `HHP93HOASAdequacyAndSubjectRedTheorem` | `HHP93` | 1,572 | 1,182 | 1,354 | 1,180 | 613 | 1,344 | 10 | 1,354 | 0 | no | 7,147,288 |
| `LogicalFrameworkHHP93Atlas` | `HHP93` | 375 | 198 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | no | 164,048 |
| `PP03AlgebraicOpAndGenericEffectCore` | `PP03` | 738 | 480 | 274 | 268 | 220 | 274 | 0 | 274 | 0 | yes | 1,114,736 |
| `PP03FreeModelAndHandlerCore` | `PP03` | 1,035 | 759 | 241 | 238 | 151 | 203 | 38 | 235 | 6 / 0 | no | 1,535,040 |
| `PP03StateExceptionAndNonAlgTheorem` | `PP03` | 1,123 | 801 | 317 | 306 | 251 | 283 | 34 | 309 | 8 / 0 | yes | 1,456,040 |
| `AlgebraicEffectsPlotkinPower03Atlas` | `PP03` | 293 | 165 | 13 | 13 | 6 | 6 | 7 | 13 | 0 | no | 152,624 |
| `SF93LambdaCAndCPSCore` | `SF93` | 1,245 | 903 | 542 | 516 | 424 | 542 | 0 | 542 | 0 | no | 1,813,568 |
| `SF93InverseUnCPSTransCore` | `SF93` | 839 | 690 | 164 | 148 | 124 | 164 | 0 | 164 | 0 | no | 1,291,592 |
| `SF93EquationalCorrespondenceTheorem` | `SF93` | 1,423 | 1,155 | 249 | 229 | 118 | 221 | 28 | 249 | 0 | yes | 2,324,192 |
| `CPSEquationalSabryFelleisen93Atlas` | `SF93` | 233 | 125 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | no | 73,552 |
| `CH88PureTypeSystemCore` | `CH88` | 1,301 | 911 | 621 | 590 | 488 | 621 | 0 | 621 | 0 | no | 3,194,792 |
| `CH88LambdaCubeSubjectRedCore` | `CH88` | 680 | 487 | 85 | 75 | 67 | 85 | 0 | 85 | 0 | no | 2,224,784 |
| `CH88CoCEncodingsAndSeparationTheorem` | `CH88` | 1,757 | 1,419 | 122 | 119 | 66 | 122 | 0 | 122 | 0 | no | 1,090,240 |
| `CalculusOfConstructionsCH88Atlas` | `CH88` | 316 | 163 | 6 | 6 | 0 | 1 | 5 | 6 | 0 | no | 155,936 |
| `FL79PDLSyntaxKripkeCore` | `FL79` | 624 | 418 | 375 | 343 | 272 | 355 | 20 | 375 | 0 | yes | 1,441,072 |
| `FL79FiltrationFiniteModelCore` | `FL79` | 1,955 | 1,659 | 353 | 196 | 118 | 244 | 109 | 348 | 4 / 1 | yes | 2,986,824 |
| `FL79SegerbergCompleteAndHoareTheorem` | `FL79` | 1,668 | 1,382 | 227 | 124 | 118 | 194 | 33 | 226 | 1 / 0 | no | 1,920,728 |
| `DynamicLogicFischerLadner79Atlas` | `FL79` | 353 | 171 | 35 | 29 | 26 | 28 | 7 | 35 | 0 | no | 236,960 |
| `AD94TimedAutomataClockCore` | `AD94` | 1,043 | 785 | 388 | 368 | 175 | 256 | 132 | 388 | 0 | yes | 2,830,688 |
| `AD94ClockRegionEquivalenceCore` | `AD94` | 1,916 | 1,681 | 226 | 161 | 23 | 72 | 154 | 226 | 0 | yes | 3,801,088 |
| `AD94RegionEmptinessAndComplementTheorem` | `AD94` | 2,254 | 1,980 | 290 | 227 | 13 | 104 | 186 | 290 | 0 | yes | 5,606,600 |
| `TimedAutomataAlurDill94Atlas` | `AD94` | 301 | 141 | 9 | 9 | 0 | 0 | 9 | 9 | 0 | no | 144,864 |

---

## Complete Inventory of All 45 `noncomputable` Declarations (43 Exported, 2 Private)

All remaining `30,577` declarations (`99.85%`) across the 104 modules are computable (`25` in v1 + `20` in v2). Zero `native_decide` calls occur anywhere in the 104 files.

| Module | Declaration | Visibility | Signature / Definition Line | Mathematical Reason |
|---|---|---|---:|---|
| `GuardedCommandsDijkstra75Atlas` | `PNP.Dijkstra75.Atlas.reindexDFA` | exported | L371 | Transports arbitrary `Fintype` DFA states via `Fintype.equivFin` |
| `Cook78HoareSoundnessAndWPCore` | `PNP.Cook78HoareSoundnessAndWPCore.exactWhileIters` | exported | L2329 | Exact loop iteration count via `Nat.find` on `∃ k t, WhileIter b c k s t` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.αSign` | exported | L376 | Classical decidability of `∃ z ∈ S, z < 0` on arbitrary `S : Set ℤ` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.signGaloisInsertion` | exported | L445 | Bundles `αSign` into `GaloisInsertion αSign γSign` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.instCompleteLatticeSignDom` | exported | L788 | Mathlib `CompleteLattice` via `sSup` on arbitrary sets `Set SignDom` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.αInt` | exported | L1127 | Infimum/supremum over arbitrary `S : Set ℤ` via `sInf`/`sSup` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.intervalGaloisInsertion` | exported | L1263 | Bundles `αInt` into `GaloisInsertion αInt γInt` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.instCompleteLatticeIntervalDom` | exported | L2022 | Mathlib `CompleteLattice` on `IntervalDom` using `sInf`/`sSup` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.flatLub` | exported | L845 | Classical `ω`-chain least upper bound in flat domain `Option α` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.instOmegaCPOOption` | exported | L863 | `OmegaCPO (Option α)` instance backed by `flatLub` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.semDomain` | exported | L1367 | Recursive `Σ`-domain pairing `Sem τ` with `OmegaCPO (Sem τ)` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.semOmegaCPO` | exported | L1378 | Derived `OmegaCPO (Sem τ)` projection |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.semEnvOmegaCPO` | exported | L1385 | Product `OmegaCPO (SemEnv Γ)` projection |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.lookupCont` | exported | L1390 | Continuous variable lookup `ContFun (SemEnv Γ) (Sem τ)` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.lookupEnv` | exported | L1396 | Value-level environment lookup via `lookupCont` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.denote` | exported | L1401 | Continuous denotation in the classical `ω`-CPO model |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.denoteClosed` | exported | L1416 | Closed term evaluation in `Sem τ` |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.renameEnv` | exported | L1455 | Semantic environment pullback under renaming |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.substEnv` | exported | L1520 | Semantic environment pullback under substitution |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.denotePor` | exported | L859 | Continuous denotation extended to `PCF + por` |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.denotePorClosed` | exported | L876 | Closed term evaluation in `PCF + por` |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.substPorEnv` | exported | L956 | Semantic substitution evaluation for `PCF + por` |
| `PCFFullAbstractionPlotkin77Atlas` | `PNP.PCFFullAbstractionPlotkin77Atlas.pcfObserverBarrier` | exported | L138 | Packages classical `denoteClosed` separation in `ObserverBarrier` |
| `HM85LTSAndBisimulationCore` | `PNP.HM85LTSAndBisimulationCore.bisimNCard` | private | L473 | `Fintype.card` over `Classical` equivalence classes of `Fin m` |
| `HM85ModalLogicAndHennessyMilnerCore` | `PNP.HM85ModalLogicAndHennessyMilnerCore.distinguishFormula` | exported | L272 | Infinitary choice `Classical.choose` over arbitrary `ImageFinite` LTSs (contrast computable `finDistinguishFormula`) |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.FreeTheory.qOp` | exported | L146 | `Quot.lift` algebraic operation on equational-theory quotient `FreeTheory T X` |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.FreeTheory.qBind` | exported | L160 | `Quot.lift` monadic bind on `FreeTheory T X` |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.FreeTheory.instPPMonad` | exported | L211 | `PPMonad (FreeTheory T)` instance backed by `qBind` |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.FreeTheory.algOp` | exported | L242 | Algebraic operation record backed by `qOp` |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.freeTheoryAlgebra` | exported | L306 | Free `EffAlgebra` on `FreeTheory T X` via `qOp` |
| `PP03FreeModelAndHandlerCore` | `PNP.PP03FreeModelAndHandlerCore.freeTheoryModel` | exported | L329 | Free `TheoryModel T` on `FreeTheory T X` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.pp03_state_theory_iso` | exported | L282 | Monad isomorphism `FreeTheory (StateTheory S) ≃ StateM' S` via quotient lifting |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.pp03_exc_theory_iso` | exported | L390 | Monad isomorphism `FreeTheory (ExcTheory E) ≃ Except E` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.qOr` | exported | L503 | Quotient binary choice on `FreeTheory ChoiceTheory X` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.instCommutativeFreeTheoryChoiceTheoryQOr` | exported | L600 | `Std.Commutative` instance for noncomputable `qOr` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.instAssociativeFreeTheoryChoiceTheoryQOr` | exported | L601 | `Std.Associative` instance for noncomputable `qOr` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.finsetToChoice` | exported | L610 | `Finset.fold qOr` embedding finite sets into `FreeTheory ChoiceTheory` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.pp03_choice_finset_iso` | exported | L657 | Equivalence `FreeTheory ChoiceTheory X ≃ Finset X` |
| `PP03StateExceptionAndNonAlgTheorem` | `PNP.PP03StateExceptionAndNonAlgTheorem.pp03_writer_theory_iso` | exported | L829 | Monad isomorphism `FreeTheory (WriterTheory W) ≃ WriterM W` |
| `FL79FiltrationFiniteModelCore` | `PNP.FL79FiltrationFiniteModelCore.filtrationRepSet` | exported | L426 | Classical `Finset.filter` by `pdlSat M w ψ` inside `flClosure` |
| `FL79FiltrationFiniteModelCore` | `PNP.FL79FiltrationFiniteModelCore.filtrationRep` | exported | L450 | Filtration quotient state projection backed by `filtrationRepSet` |
| `FL79FiltrationFiniteModelCore` | `PNP.FL79FiltrationFiniteModelCore.instFintypeFiltrationState` | exported | L455 | Classical `Fintype` instance on `FiltrationState M FSet` |
| `FL79FiltrationFiniteModelCore` | `PNP.FL79FiltrationFiniteModelCore.FiltrationModel` | exported | L491 | Quotient Kripke model over `FiltrationState` |
| `FL79FiltrationFiniteModelCore` | `PNP.FL79FiltrationFiniteModelCore.modelGenRep` | private | L1714 | Classical representative map inside filtration completeness proof |
| `FL79SegerbergCompleteAndHoareTheorem` | `PNP.FL79SegerbergCompleteAndHoareTheorem.instFintypeKPAtom` | exported | L606 | Classical `Fintype` instance on maximally consistent Kozen--Parikh atoms |

---

## Strict Exclusions (`InPolySigma3` Wrappers) and `Peano` Hypothesis Ledger

### Strictly Excluded `InPolySigma3` Wrappers (5 Legacy v1 Declarations; 0 New in v2)

The following five bridge declarations from the v1 baseline reference `PNP.KannanTheorem.InPolySigma3` (not included in our claims, and omitted from all theorems reported in `main.tex`). Zero declarations across the 48 added v2 modules reference `InPoly*`, `AlgorithmicLowerBoundHypothesis`, `WilliamsComplexitySystem`, or `TimeSpaceDecider`. None of these five legacy declarations is imported or called by any PL/semantics theorem or by any remaining complexity-bridge theorem.

| Excluded Declaration | Module | Lines | Replacement Entry Point |
|---|---|---:|---|
| `scott76_bridge_grand_barrier_synthesis` | `DataTypesAsLatticesScott76Atlas` | L365–380 | `scott76_data_types_as_lattices_atlas` (L389) |
| `abstractInterpretation_cousot77_grand_atlas` | `AbstractInterpretationCousot77Atlas` | L263–318 | `abstractInterpretation_cousot77_with_barriers` (L323) & `Cousot77` core/theorem modules |
| `communicatingProcesses_hoare78_grand_atlas` | `CommunicatingProcessesHoare78Atlas` | L353–399 | `communicatingProcesses_hoare78_with_barriers` (L405) & `Hoare78` core/theorem modules |
| `hm85_bridge_grand_barrier_synthesis` | `BisimulationModalLogicHM85Atlas` | L496–514 | `hm85_bisimulation_modal_logic_atlas` (L524) |
| `separationLogic_reynolds02_grand_atlas` | `SeparationLogicReynolds02Atlas` | L232–295 | `separationLogic_reynolds02_with_barriers` (L300) & `Reynolds02` core/theorem modules |

### Complete Audit of All 48 Declarations Referencing `Peano`

Core and Theorem modules across all 26 clusters contain **zero** references to `Peano`. Within the 26 Atlas modules, 48 exported theorems mention `Peano` (`28` v1 + `20` v2), splitting cleanly into two classes:
- **Class A — Unconditional Constructive Comparisons vs. `ComputablePeanoProof` / `Proof Peano` (28 theorems = 17 v1 + 11 v2, ZERO `[Entailment.Consistent Peano]` hypothesis):**
  - `ChurchRosserLambdaCR36Atlas`: `bridge_computable_peano_vs_lambda_calculus` (L150)
  - `SECDMachineLandin64Atlas`: `bridge_computable_peano_vs_secd_machine` (L154)
  - `StrongNormalizationTait67Atlas`: `peanoProofChecker_systemTDefinable` (L185), `bridge_computable_peano_proof_tait67` (L212)
  - `SystemFParametricityReynolds74Atlas`: `bridge_peano_proof_checker_vs_systemF` (L271)
  - `PolymorphicTypesMilner78Atlas`: `bridge_peano_proof_checker_vs_hm_inference` (L250)
  - `DataTypesAsLatticesScott76Atlas`: `scott76_bridge_computable_peano_proof` (L199)
  - `PCFFullAbstractionPlotkin77Atlas`: `bridge1_computable_peano_proof_and_pcf_adequacy` (L183)
  - `TermRewritingHuet80Atlas`: `bridge_computable_peano_vs_convergent_trs` (L180)
  - `GuardedCommandsDijkstra75Atlas`: `bridge_peano_proof_check_and_wp_derivations` (L264)
  - `HoareCompletenessCook78Atlas`: `computablePred_peano_proof_comp` (L155), `peano_proof_system_cannot_complete_hoare` (L163), `checkProofPeanoNat_cannot_complete_hoare` (L172), `cook78_oracle_vs_peano_sharpness` (L183), `cook78_hoare_completeness_grand_atlas_synthesis` (L415)
  - `AbstractInterpretationCousot77Atlas`: `cousot77_bridge_peano_sound_approximation` (L151)
  - `SeparationLogicReynolds02Atlas`: `reynolds02_bridge_peano_sound_proof_systems` (L131)
  - `PiCalculusMobileMPW92Atlas`: `bridge_computable_peano_vs_milner_encodings` (L213)
  - `ComputationalMonadsMoggi91Atlas`: `moggi91_bridge_computable_peano_proof` (L408)
  - `SubtypingPolymorphismCW85Atlas`: `bridge_peano_proof_checker_vs_cw85` (L284)
  - `TemporalLogicProgramsPnueli77Atlas`: `pnueli77_peano_inv_bridge` (L290)
  - `CBVCPSPlotkin75Atlas`: `bridge_computable_peano_vs_plotkin75_lambda_v` (L301)
  - `MacroExpressivenessFelleisen91Atlas`: `bridge_peano_proof_checker_vs_felleisen91` (L259)
  - `LogicalFrameworkHHP93Atlas`: `hhp93_bridge_peano_decidable_proof_checking` (L153)
  - `AlgebraicEffectsPlotkinPower03Atlas`: `pp03_computable_peano_fold_bridge` (L122)
  - `CPSEquationalSabryFelleisen93Atlas`: `sf93_computable_peano_compiler_bridge` (L94)
  - `CalculusOfConstructionsCH88Atlas`: `ch88_bridge_peano_impredicative_coc` (L132)
  - `DynamicLogicFischerLadner79Atlas`: `fl79_bridge_peano_segerberg_hoare` (L224)
- **Class B — Consistency-Conditional Four-Barrier Bridges Requiring `[Entailment.Consistent Peano]` (20 theorems = 11 v1 + 9 v2, explicitly marked conditional in `main.tex`):**
  - `ChurchRosserLambdaCR36Atlas`: `cr36_four_barrier_bridge` (L323)
  - `SECDMachineLandin64Atlas`: `landin64_four_barrier_bridge` (L366)
  - `StrongNormalizationTait67Atlas`: `tait_1967_four_barrier_bridge` (L373)
  - `SystemFParametricityReynolds74Atlas`: `reynolds_1974_four_barrier_bridge` (L412)
  - `PolymorphicTypesMilner78Atlas`: `milner_1978_four_barrier_bridge` (L365)
  - `PCFFullAbstractionPlotkin77Atlas`: `plotkin77_pcf_and_complexity_barriers_synthesis` (L328)
  - `TermRewritingHuet80Atlas`: `huet_1980_four_barrier_bridge` (L303)
  - `HoareCompletenessCook78Atlas`: `cook78_four_barrier_and_peano_bridge` (L474)
  - `AbstractInterpretationCousot77Atlas`: `abstractInterpretation_cousot77_with_barriers` (L323)
  - `CommunicatingProcessesHoare78Atlas`: `communicatingProcesses_hoare78_with_barriers` (L405)
  - `SeparationLogicReynolds02Atlas`: `separationLogic_reynolds02_with_barriers` (L300)
  - `PiCalculusMobileMPW92Atlas`: `mpw92_four_barrier_bridge` (L352)
  - `ComputationalMonadsMoggi91Atlas`: `computationalMonads_moggi91_with_barriers` (L479)
  - `SubtypingPolymorphismCW85Atlas`: `cardelli_wegner_1985_four_barrier_bridge` (L491)
  - `CBVCPSPlotkin75Atlas`: `plotkin75_four_barrier_bridge` (L468)
  - `MacroExpressivenessFelleisen91Atlas`: `felleisen_1991_four_barrier_bridge` (L405)
  - `LogicalFrameworkHHP93Atlas`: `logicalFramework_hhp93_with_barriers` (L360)
  - `CalculusOfConstructionsCH88Atlas`: `calculusOfConstructions_ch88_with_barriers` (L302)
  - `DynamicLogicFischerLadner79Atlas`: `dynamicLogic_fischerLadner79_with_barriers` (L342)
  - `TimedAutomataAlurDill94Atlas`: `bridge5_grand_barrier_and_timed_automata_synthesis` (L282)
  - *(Six clusters carry zero `[Entailment.Consistent Peano]` bridges: `Dijkstra75`, `Scott76`, `HM85`, `Pnueli77`, `PP03`, `SF93`.)*

---

## Source-Header External Prior-Art Credit Omissions (Disclosed Transparently)

Many core/theorem/atlas headers inside `PNP/` predate newer external Lean 4 developments or omit repository citations documented in `main.tex`:
- `CR36` (`ChurchRosserLambdaCR36Atlas`) cites Coq and Isabelle/HOL generally, omitting `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/Lambda/{Complete,Confluence,Eta}.lean`), `leanprover/cslib` (`63e8565c`, `Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/{FullBetaConfluence,FullBetaEtaConfluence,StandardReduction,LeftmostReduction}.lean`), and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Computability/LambdaCalculus/ConfluenceNormalization/TakahashiChurchRosserTaitSN.lean`).
- `Landin64` (`SECDMachineLandin64Atlas`) does not cite `facebookresearch/atlas-lean` (`fa4d5f05`, which covers CEK and Krivine machines), `google-deepmind/formal-papers@91adefe6` (`PaperLib/Computability/LambdaCalculus/AbstractMachine.lean`), or `Arthur742Ramos/Metatheory`.
- `Tait67` (`StrongNormalizationTait67Atlas`) cites only generic `"Lean 4 metatheory developments"` (`L119–120`), omitting `Arthur742Ramos/Metatheory` (`70bae843`), `facebookresearch/atlas-lean` (`fa4d5f05`, `CSLibExt/Languages/LambdaCalculus/SystemT/`), and `google-deepmind/formal-papers@91adefe6` (`TakahashiChurchRosserTaitSN.lean`).
- `Reynolds74` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/LambdaCalculus/SystemF/`, which formalizes erased-term syntactic parametricity and representation independence) and `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/SystemF/{StrongNormalization,Parametricity}.lean`).
- `Milner78` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/LambdaCalculus/HindleyMilner/{AlgorithmW,Completeness,Principality,Semantics,Safety}.lean`, which includes Algorithm `W` completeness and CBV type safety `typeSafety_of_W`).
- `Scott76` omits `catskillsresearch/DomainTheory` (`5c19a92d`, `DomainTheory/DataTypesAsLattices/`), `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/LambdaCalculus/LocallyNameless/Untyped/GraphModel.lean`), and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Order/Domain/ScottInduction.lean`, `PaperLib/Computability/ComputableTopology/ScottPowerset.lean`).
- `Plotkin77` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/LambdaCalculus/PCF/{Adequacy,ContextLemma,Activity}.lean`, `PlotkinPCF/{Model,Operational}.lean`, `CSLibExtTest/Languages/LambdaCalculus/PlotkinPCF/ParallelConditionalTests.lean`) and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Data/PFun/KleeneScottDomain/PartialFunctionDomain.lean`).
- `Huet80` (`TermRewritingHuet80Atlas.lean:L78–80`) cites Sternagel & Thiemann's Isabelle AFP entries `Abstract-Rewriting` and `First_Order_Terms` (2010–2018) alongside `CoLoR`, `Coccinelle`, and `leanprover/cslib`, omitting the `IsaFoR`/`CeTA` certifier names alongside `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/TRS/FirstOrder/{CriticalPairs,Confluence,UnificationComplete,Completion}.lean`), `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Foundations/Unification/`, `CSLibExt/Foundations/Semantics/Rewriting/{Confluence,KnuthBendix}.lean`), and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Computability/TermRewriting/{AbstractRewriting,ConfluenceCriticalPairs/NewmanKnuthBendixRpo}.lean`).
- `Dijkstra75` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/IMP/GuardedCommands.lean`) and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Logic/HoareRefinement/{GuardedCommand,Refinement}.lean`).
- `Cook78` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/IMP/{HoareCompleteness,HoareTotal}.lean`), `google-deepmind/formal-papers@91adefe6` (`PaperLib/Logic/HoareRefinement/Refinement.lean`), and `cslib-community/cslib-frontier@ffafd5fd` (`StateTransition/{Hoare,CostHoare}.lean`).
- `Cousot77` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/AbstractInterpretation.lean`, `SignDomain.lean`, `IMP/{AbstractInterpreter,ParityDomain}.lean`, `StaticAnalysis/`) and `Arthur742Ramos/Metatheory`.
- `Reynolds02` omits `leanprover-community/iris-lean` (`75ee3f3d`) in its Atlas reference list (`Iris` Coq is cited), `verse-lab/splean` (`e24286f5`), and `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/IMP/{SeparationLogic,SeparationRules}.lean`, `CSLibExt/Logics/SeparationLogic/ResourceAlgebra.lean`, `CSLibExtTest/Languages/IMP/SeparationVCGReversal.lean`).
- `Hoare78` cites Isabelle `HOL-CSP` but omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Foundations/Semantics/LTS/CSPObservations.lean` — CSP traces, failures, and divergences — plus `CSLibExt/Languages/CCS/{Expansion,SumEquivalence,HeadNormalForm,StrongCongruence}.lean`) and `leanprover/cslib` (`Cslib/Languages/CCS/`).
- `HM85` cites `leanprover/cslib` and `FormalizedFormalLogic/Foundation` (`Bisimulation.lean`) cleanly while omitting `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Foundations/Semantics/LTS/PartitionRefinement.lean`, `CSLibExt/Languages/CCS/{Expansion,SumEquivalence,HeadNormalForm,StrongCongruence}.lean`, `CSLibExt/Logics/HML/WeakSemantics.lean`), `google-deepmind/formal-papers@91adefe6` (`PaperLib/Logic/Bisimulation/{Defs,Expansion}.lean`, `PaperLib/Logic/Modal/Bisimulation.lean`), `m4lvin/lean4-pdl` (`77fa7c0f`), and `cameronfreer/infinitary-logic` (`518a366c`), all documented in `main.tex`.
- **v2 Added Clusters (`48` modules; aggregate omissions: `48/48` omit `facebookresearch/atlas-lean`, `48/48` omit `google-deepmind/formal-papers`, `48/48` omit `cslib-community/cslib-frontier`, `48/48` omit `Arthur742Ramos/Metatheory`, `44/48` omit `leanprover/cslib`, and `44/48` omit `m4lvin/lean4-pdl`):**
  - `MPW92` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/PiCalculus/{Basic,Behavioural,Contextual,Scoping}.lean`, `AppliedPiCalculus/EquationalTheory.lean`).
  - `Moggi91` omits `google-deepmind/formal-papers@91adefe6` (`PaperLib/CategoryTheory/Monad/{KleisliTriple,KleisliTripleAlgebra,Kleisli}.lean`), `leanprover/cslib@63e8565c` (`Free/Effects.lean`), and `facebookresearch/atlas-lean@fa4d5f05` (`Free/Handlers.lean`).
  - `CW85` cites `leanprover/cslib`'s `Fsub/*` across all 4 modules while omitting `facebookresearch/atlas-lean@fa4d5f05` (`LocallyNameless/Fsub/{Kernel,KernelDecide,Deterministic,Safety}.lean`) and `cslib-frontier@ffafd5fd` (`LocallyNameless/Fsub/Determinism.lean`).
  - `Pnueli77` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Foundations/Semantics/LTS/{Fairness,InductiveInvariant}.lean`, `CSLibExt/Logics/CTL/FairModelChecking.lean`, `CSLibExt/Logics/LTL/{Basic,Induction,VardiWolper,ModelChecking,DecidableModelChecking,SafetyAutomaton,Satisfiability,Tableau,FullBuchi,ValidityChecking}.lean`, `CSLibExt/Languages/IMP/Liveness.lean`, `CSLibExtTest/Logics/LTL/PetersonTests.lean`), `google-deepmind/formal-papers@91adefe6` (`PaperLib/Logic/Temporal/{Basic,Syntax,BuchiTranslation,CTLStar,Monitorability,LTLCTLModelChecking/CTLFixpointBisimulation}.lean`), `leanprover/cslib@63e8565c` (`OmegaSequence/Temporal.lean`), and `Arthur742Ramos/Metatheory@70bae843` (`TemporalTypes.lean`).
  - `Plotkin75` & `SF93` omit `facebookresearch/atlas-lean@fa4d5f05` (`CPS/{Translation,Simulation,CallByName,CallByNameSimulation}.lean`), `Arthur742Ramos/Metatheory@70bae843` (`Lambda/CBV.lean`, `STLCextBool/CBV.lean`, `CPS.lean`, `CPSTransformation.lean`), and `google-deepmind/formal-papers@91adefe6` (`PaperLib/Computability/LambdaCalculus/{CallByValue,CallByValue/Reduction}.lean`, `GameSemantics/OperationalCBV.lean`).
  - `Felleisen91` omits `Arthur742Ramos/Metatheory@70bae843` (`MacroSystems.lean`, `MacroTyping.lean`, `HygienicMacros.lean`) and `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Languages/LambdaCalculus/{Callcc/Basic,Callcc/Safety,Exceptions/Safety,References/Preservation}.lean`).
  - `HHP93` & `CH88` omit `google-deepmind/formal-papers@91adefe6` (`PureTypeSystem/{Conversion,Typing}.lean`), `cslib-frontier@ffafd5fd` (`PureTypeSystem/{Syntax,Scoping,Typing,TypingScoping,Reduction,Morphism}.lean`), and `facebookresearch/atlas-lean@fa4d5f05` (`CoC/{Typing,Reduction}.lean`, `PTS/{Syntax,Typing}.lean`).
  - `PP03` omits `leanprover/cslib@63e8565c` (`Free/Effects.lean`), `facebookresearch/atlas-lean@fa4d5f05` (`EffectHandlers/{Basic,Safety,Substitution}.lean`, `Free/Handlers.lean`), and `Arthur742Ramos/Metatheory@70bae843` (`AlgebraicEffects.lean`, `EffectHandlers.lean`, `EffectSystems.lean`).
  - `FL79` mentions Malvin Gattinger's Lean 4 `pdl` development by name across all 4 modules without citing the `m4lvin/lean4-pdl@77fa7c0f` repo URL/commit, and omits `google-deepmind/formal-papers@91adefe6` (`DynamicLogic/{Syntax,Semantics,Unfolding}.lean`, `Modal/Bisimulation.lean`) and `facebookresearch/atlas-lean@fa4d5f05` (`PDL/{Basic,Algebra,Hoare,ParallelPDL}.lean`, `Modal/{Filtration,FiniteModelProperty}.lean`).
  - `AD94` omits `facebookresearch/atlas-lean@fa4d5f05` (`CSLibExt/Logics/Timed/{ClockRegions,TimedAutomaton,TimedWord}.lean`, `LTS/UntimedAutomaton.lean`) and related timed semantics in `google-deepmind/formal-papers@91adefe6` (`TimedSession/Semantics.lean`).

We make **zero Lean 4 or cross-prover precedence claims** for classical theorems already mechanized in Lean 4 (`CR36` confluence & leftmost normalization in `cslib`/`Metatheory`/`formal-papers`; `Landin64` abstract machines in `atlas-lean`/`formal-papers`; `Tait67` System `T` SN in `atlas-lean`/`formal-papers`; `Reynolds74` System `F` SN & parametricity in `atlas-lean`/`Metatheory`; `Milner78` Algorithm `W` & CBV soundness in `atlas-lean`; `CW85` Kernel $F_{<:}$ & deterministic subtyping in `cslib`/`cslib-frontier`/`atlas-lean`; `Plotkin75` CBV/CPS in `atlas-lean`/`Metatheory`/`formal-papers`; `Felleisen91` macro systems and `call/cc`/exceptions/references in `Metatheory`/`atlas-lean`; `CH88` PTS/CoC in `formal-papers`/`cslib-frontier`/`atlas-lean`; `Scott76` `Pω` graph model, Scott induction, & Scott powerset in `DomainTheory`/`atlas-lean`/`formal-papers`; `Plotkin77` PCF adequacy/context lemma/activity/parallel conditional & partial function domains in `atlas-lean`/`formal-papers`; `Huet80` ARS/Newman/MGU/critical pairs/Knuth--Bendix in `Metatheory`/`atlas-lean`/`formal-papers`; `Moggi91` Kleisli triples in `formal-papers`; `PP03` free effects & handlers in `cslib`/`atlas-lean`/`Metatheory`; `Dijkstra75` guarded commands & refinement in `atlas-lean`/`formal-papers`; `Cook78` partial/total Hoare completeness & refinement in `atlas-lean`/`formal-papers`/`cslib-frontier`; `Cousot77` Galois/sign/parity in `atlas-lean`/`Metatheory`; `Reynolds02` separation logic, resource algebra, & list reversal VCG in `iris-lean`/`splean`/`atlas-lean`; `FL79` PDL & modal filtration/FMP/bisimulation in `lean4-pdl`/`formal-papers`/`atlas-lean`; `Hoare78` CSP traces/failures/divergences in `atlas-lean`; `HM85` image-finite HML, partition refinement, & CCS expansion/congruence in `cslib`/`atlas-lean`/`formal-papers`; `MPW92` $\pi$-calculus in `atlas-lean`; `Pnueli77` LTL/CTL/Büchi, weak/strong fairness, inductive invariants, & Peterson LTL tests in `atlas-lean`/`formal-papers`/`cslib`/`Metatheory`; `AD94` clock regions, timed words, & timed automata in `atlas-lean`/`formal-papers`) or in Isabelle/HOL (`HOLCF`, `IsaFoR`/`CeTA`, `HOL-CSP`, `Munta`, *Concrete Semantics*), Twelf, and Coq/Rocq (`Iris`, `VST`, `Verasco`, `CoLoR`, `CompCert`, Doczkal--Bard converse-PDL).

---

## Section-by-Section Claim-to-Declaration Correspondence

### Section 3 — Lambda Calculi, Abstract Machines, and Polymorphic Type Systems

| Paper Claim / Concept | Lean Module (`PNP/*.lean`) | Lean Declaration | Line | Audited Axiom Closure |
|---|---|---|---:|---|
| Untyped de Bruijn terms & steps | `CR36UntypedLambdaCore` | `LTerm`, `BetaStep`, `EtaStep`, `BetaConv` | L211, L683, L696, L723 | `#[]` |
| One-step $\beta$ fails diamond | `CR36UntypedLambdaCore` | `betaStep_not_diamond` | L1499 | `#[]` |
| Takahashi triangle & confluence | `CR36ParallelReductionDiamondCore` | `completeDev`, `parBeta_completeDev`, `betaStep_confluent` | L136, L144, L174 | `[propext]` |
| Hindley--Rosen & $\beta\eta$ diamond | `CR36ParallelReductionDiamondCore` | `parBetaEta_completeDevBetaEta`, `beta_eta_commute`, `hindley_rosen_lemma` | L758, L1030, L1050 | `[propext, Classical.choice, Quot.sound]` (`hindley_rosen_lemma`: `#[]`) |
| Church--Rosser, NF uniqueness, consistency | `CR36ChurchRosserAndNormalFormTheorem` | `cr36_church_rosser_beta`, `cr36_unique_normal_form`, `cr36_lambda_consistency` | L61, L86, L194 | `[propext]` (`consistency`: `[propext, Classical.choice, Quot.sound]`) |
| Standardization & weak-vs-strong sep. | `CR36ChurchRosserAndNormalFormTheorem` | `cr36_normal_order_normalization`, `weak_vs_strong_normalization_separation`, `evalNormOrder_sound` | L598, L680, L799 | `[propext]` |
| SECD bytecode `(S,E,C,D)` & compilers | `Landin64SECDMachineCore` | `AE`, `Instr`, `Val`, `SECDState`, `compile`, `compileTail` | L61, L133, L244, L339, L690, L728 | `#[]` |
| Env vs. substitution $\lambda_v$ equiv. | `Landin64EnvironmentClosureCore` | `landin64_env_subst_iff`, `lexical_closure_captures_def_env` | L1071, L1109 | `[propext, Quot.sound]` (`lexical_closure`: `[propext]`) |
| Standard & TCO SECD equivalence | `Landin64BigStepEquivalenceTheorem` | `landin64_secd_iff_evalEnv`, `landin64_secd_iff_evalSubst_nat`, `secd_tail_equiv` | L459, L486, L1163 | `[propext, Quot.sound]` |
| $O(1)$ vs $\Omega(k)$ Dump & scope sep. | `Landin64BigStepEquivalenceTheorem` | `landin64_dump_depth_sharpness`, `landin64_static_vs_dynamic_scope_separation`, `landin64_concrete_secd_traces` | L1309, L1329, L1498 | `[propext, Quot.sound]` |
| System $T$ syntax & parallel CR | `Tait67SystemTAndReductionCore` | `Ty`, `Term`, `ParStep`, `parStep_completeDev`, `tait67_systemT_confluent` | L62, L81, L1079, L1218, L1305 | `#[]` / `[propext]` |
| Tait `CR1`--`CR3`, `red_lam`, `red_rec` | `Tait67ComputabilityMethodCore` | `SN`, `Red`, `NatOrder`, `red_implies_sn`, `red_lam`, `red_rec` | L59, L226, L384, L300, L348, L431 | `#[]` / `[propext, Quot.sound]` |
| System $T$ SN & canonical numerals | `Tait67StrongNormalizationTheorem` | `tait67_fundamental_lemma`, `tait67_systemT_strong_normalization`, `tait67_canonical_numeral_nf` | L80, L105, L268 | `[propext, Quot.sound]` (`canonical`: + `Classical.choice`) |
| $\mathrm{PR} \subsetneq \text{System } T$ & $\Omega$ sharpness | `Tait67StrongNormalizationTheorem` | `primrec_implies_systemTDefinable`, `ackTerm_eval_eq_ack`, `tait67_primrec_strict_subset_systemT`, `omega_not_sn`, `omega_untypable` | L1117, L1243, L1265, L1348, L1417 | `[propext, Classical.choice, Quot.sound]` (`omega_*`: `#[]`) |
| Church-style System $F$ metatheory | `Reynolds74SystemFSyntaxCore` | `Ty`, `Term`, `HasType`, `subject_reduction`, `progress`, `church_rosser` | L61, L70, L910, L1362, L1426, L1668 | `[propext]` / `[propext, Quot.sound]` |
| Girard--Reynolds candidates & consistency | `Reynolds74ReducibilitySNCore` | `Cand`, `fundamental_theorem_reducibility`, `systemF_strong_normalization`, `systemF_logical_consistency` | L247, L447, L507, L538 | `[propext, Quot.sound]` (`consistency`: + `Classical.choice`) |
| Binary `ParamRel` & Abstraction Theorem | `Reynolds74ParametricityFreeTheorem` | `ParamRel`, `allParamRel`, `parametricity_fundamental_theorem`, `parametricity_consistency` | L108, L149, L225, L297 | `#[]` / `[propext, Quot.sound]` |
| Free Theorems (`id`, `Bool`, `Nat`, `Apply`) | `Reynolds74ParametricityFreeTheorem` | `free_theorem_id`, `free_theorem_bool`, `free_theorem_nat_map_fusion`, `free_theorem_nat_classification`, `free_theorem_apply` | L311, L335, L400, L437, L471 | `[propext, Quot.sound]` |
| System $F$ vs STLC / rank-1 HM (`selfAppF`, `ackF`) | `Reynolds74ParametricityFreeTheorem` | `selfAppF`, `ackF_represents`, `stlc_rejects_selfApp`, `rank1Let_rejects_selfApp`, `systemF_impredicative_separation` | L484, L682, L790, L889, L917 | `#[]` / `[propext, Quot.sound]` |
| Core ML locally nameless & soundness | `Milner78TypeSystemAndSubstCore` | `Expr`, `TypeScheme`, `HMHasType`, `hmHasType_subst`, `hm_progress`, `milner78_type_soundness` | L148, L235, L1016, L1127, L1560, L1663 | `[propext, Classical.choice, Quot.sound]` (`progress`: `[propext]`) |
| Computable MGU & Algorithm $W$ | `Milner78AlgorithmWAndUnifyCore` | `hmUnify`, `hmUnify_mgu`, `algoW`, `milner78_algoW_sound`, `milner78_algoW_complete_principal` | L337, L752, L891, L1162, L1340 | `[propext, Classical.choice, Quot.sound]` (`hmUnify`/`algoW`: `[propext]`) |
| Principal types, $2^{2^k}$ blowup, STLC sep. | `Milner78PrincipalTypeAndBlowupTheorem` | `milner78_principal_type_and_decidability`, `letBlowup`, `milner78_let_polymorphism_doubly_exp_type_size`, `hm_strictly_more_expressive_than_stlc` | L169, L236, L437, L668 | `[propext, Classical.choice, Quot.sound]` (`traces`: `[propext]`) |
| Kernel $F_{<:}$ subtyping, trans. elim., decidability | `CW85SubtypingAndRecordsCore` | `Ty`, `Term`, `algSub_iff_sub`, `sub_subst`, `decideSub_iff_sub` | L79, L92, L1341, L1528, L1945 | `#[]` / `[propext, Quot.sound]` (`decideSub_iff_sub`: + `Classical.choice`) |
| Kernel $F_{<:}$ CBV progress, preservation, soundness | `CW85BoundedQuantAndExistentialsCore` | `Step`, `evalCBV_sound`, `hasType_substTy`, `cw85_progress`, `cw85_preservation`, `cw85_type_soundness` | L332, L697, L942, L1575, L1621, L1712 | `[propext]` / `[propext, Quot.sound]` (`0` Choice) |
| Bounded records, Counter ADTs, variance/escape sharpness | `CW85SoundnessAndVarianceTheorem` | `simpleSubtyping_loses_field`, `natCounterPkg_hasType`, `cw85_covariant_arrow_unsound`, `cw85_scope_escape_unsound`, `cw85_bound_escape_unsound`, `cw85_soundness_variance_and_abstraction_theorem` | L91, L232, L481, L558, L635, L679 | `[propext, Quot.sound]` (`master`: + `Classical.choice`) |
| Pure $\lambda_v$ confluence, CR, consistency, CPS subst. | `Plotkin75CBVLambdaCore`, `Plotkin75CPSTranslationCore` | `plotkin75_lambda_v_confluent`, `plotkin75_lambda_v_church_rosser`, `plotkin75_lambda_v_consistent`, `AllArgsVal.evalN_iff_evalV`, `cpsV_subst`, `cpsN_subst` | L1377, L1385, L1432; L253, L377, L1181 | `[propext, Quot.sound]` (`0` Choice) |
| CPS simulation, adequacy, indifference, CBV/CBN sep. | `Plotkin75SimulationIndifferenceTheorem` | `plotkin75_cpsV_simulation_beta`, `plotkin75_cpsV_adequacy`, `plotkin75_cpsN_adequacy`, `plotkin75_indifference_theorem`, `plotkin75_cbv_cbn_termination_separation`, `plotkin75_lambda_v_vs_beta_separation`, `plotkin75_naive_subst_failure_without_cps` | L76, L364, L384, L424, L502, L525, L573 | `[propext, Quot.sound]` (`0` Choice) |
| Felleisen Thm. 3.14, `LvExpr`/`Abort`/`State` cores | `Felleisen91LanguageAndMacroCore`, `Felleisen91EliminabilityAndTerminationCore` | `ProgLang`, `felleisen91_macro_implies_conservative`, `felleisen91_non_conservative_implies_not_macro`, `evalLv_iff_evalLabort_on_pure`, `evalLv_iff_evalLstate_on_pure`, `lv_lawA_strict_discard_obsEquiv` | L59, L331, L378; L1333, L2097, L2472 | `#[]` / `[propext, Quot.sound]` |
| Non-macro-expressibility of `abort`/state vs. CPS/SP | `Felleisen91ControlAndStateSeparationTheorem` | `felleisen91_abort_not_macro_expressible`, `felleisen91_state_not_macro_expressible`, `abortStep_runCPS_halts_iff`, `cps_breaks_base_obsEquiv`, `stateStep_sp_halts_iff`, `felleisen91_global_compilation_contrast` | L99, L204, L723, L1097, L1480, L2059 | `[propext, Quot.sound]` (`contrast`: + `Classical.choice`) |
| $\lambda_c$, `unCPS`, equational correspondence, $\lambda_v$ gap | `SF93LambdaCAndCPSCore`, `SF93InverseUnCPSTransCore`, `SF93EquationalCorrespondenceTheorem` | `LambdaCEq`, `sf93_four_core_lemmas`, `sf93_equational_correspondence_source`, `sf93_main_equational_correspondence`, `sf93_sharpness_betaLiftL`, `sf93_plotkin_lambdaV_strictly_incomplete` | L369; L829; L55, L128, L1320, L1371 | `[propext, Quot.sound]` (`quotient`: + `Classical.choice`) |
| $\lambda\Pi$ confluence, metatheory, Canonical LF decider | `HHP93DependentLambdaPiCore`, `HHP93CanonicalFormsAndDecideCore` | `hhp93_obj_confluent`, `hhp93_fam_confluent`, `hhp93_lambda_pi_metatheory`, `hsubstCan_sound_beta`, `hhp93_canonical_check_decidable` | L1208, L1216; L658, L1446, L1740 | `[propext, Quot.sound]` (`canonical_check`: + `Classical.choice`) |
| HOAS adequacy (IPC, $\lambda$) & non-canonical sharpness | `HHP93HOASAdequacyAndSubjectRedTheorem` | `hhp93_ipc_formula_adequacy`, `hhp93_ipc_proof_adequacy`, `hhp93_lam_adequacy`, `hhp93_noncanonical_breaks_bijection`, `hhp93_concrete_decide_witnesses` | L879, L891, L1225, L1457, L1545 | `[propext, Quot.sound]` (`witnesses`: `#[]`) |
| General PTS CR, subject reduction, CoC, $\lambda$-cube, $\lambda^*$ | `CH88PureTypeSystemCore`, `CH88LambdaCubeSubjectRedCore`, `CH88CoCEncodingsAndSeparationTheorem` | `ch88_pts_confluent`, `ch88_pi_injective`, `ch88_pts_subject_reduction`, `ch88_pts_metatheory_flagship`, `ch88_coc_impredicative_logic_and_leibniz`, `ch88_lambda_cube_separations`, `ch88_type_in_type_sharpness` | L994, L1072; L628, L662; L1409, L1683, L1739 | `[propext, Quot.sound]` (`0` Choice) |

### Section 4 — Denotational Domains, Full Abstraction, and Term Rewriting

| Paper Claim / Concept | Lean Module (`PNP/*.lean`) | Lean Declaration | Line | Audited Axiom Closure |
|---|---|---|---:|---|
| $P_\omega$ coding & graph retraction | `Scott76PomegaLatticeCore` | `Pomega`, `pair`, `finSetOf`, `ScottCont`, `graph`, `pApp`, `scott76_graph_retraction_theorem` | L58, L104, L214, L487, L791, L814, L1024 | `[propext, Classical.choice, Quot.sound]` (`Pomega`/`pair`: `#[]`) |
| Sound $\lambda$-model, $\Omega=\bot$, $\eta$ failure | `Scott76GraphModelLambdaCore` | `denote`, `denote_betaConv`, `denote_lamOmega`, `denote_K_ne_KI`, `pApp_etaCounterexample`, `denote_etaExpand_lam` | L192, L343, L451, L480, L561, L623 | `[propext, Classical.choice, Quot.sound]` |
| $Y = \mathrm{fix}$ & recursive domain retract | `Scott76FixedPointAndRetractTheorem` | `fixPomega_least`, `scott76_Y_eq_fix`, `recNatFunDomain_isRetract`, `recNatFunDomain_unfold`, `universalClosureRetract`, `concrete_eta_separation_witness` | L117, L297, L991, L985, L1050, L1232 | `[propext, Classical.choice, Quot.sound]` |
| Intrinsically-typed PCF & $\omega$-CPO model | `Plotkin77PCFSemanticsCore` | `PCFTerm`, `PCFStep`, `OmegaCPO`, `semDomain` (`nc`), `kleeneFix`, `denote` (`nc`), `plotkin77_soundness` | L65, L521, L744, L1367, L1282, L1401, L1750 | `[propext, Classical.choice, Quot.sound]` (`PCFTerm`/`OmegaCPO`: `#[]`) |
| Tait--Plotkin `LogRel` & computational adequacy | `Plotkin77AdequacyLogicalRelCore` | `LogRel`, `plotkin77_fundamental_lemma`, `plotkin77_computational_adequacy`, `denotational_eq_implies_contextEquiv` | L47, L128, L280, L337 | `[propext, Classical.choice, Quot.sound]` |
| `parallelOr`, `SeqRel`, full-abstraction failure | `Plotkin77ParallelOrFullAbstractionTheorem` | `parallelOr`, `SeqRel`, `plotkin77_parallel_or_not_definable`, `testerTrue`, `testerFalse`, `plotkin77_failure_of_full_abstraction`, `plotkin77_por_separates_testers` | L134, L234, L414, L460, L463, L656, L1224 | `[propext, Classical.choice, Quot.sound]` (`tester*`: `#[]`) |
| ARS confluence, Lemma 2.5, Newman & counterexample | `Huet80AbstractRewritingCore` | `ARS`, `cr_iff_confluent`, `strongConf_implies_confluent`, `huet80_newman_lemma`, `huet80_wcr_not_confluent_counterexample`, `decideConvOfConvergent` | L52, L353, L390, L449, L548, L653 | `#[]` (`counterexample`: `[propext, Quot.sound]`) |
| First-order unification MGU & critical pairs | `Huet80TermUnificationCriticalPairCore` | `Term`, `unify`, `huet80_mgu_theorem`, `computeCriticalPairs`, `mem_computeCriticalPairs_iff` | L54, L1362, L1680, L2291, L2313 | `[propext, Classical.choice, Quot.sound]` (`Term`: `#[]`) |
| Critical Pair Lemma, decider, orthogonal CR | `Huet80KnuthBendixConfluenceTheorem` | `huet80_critical_pair_lemma`, `huet80_terminating_trs_confluence_iff_critical_pairs`, `decideConfluentOfTerminating`, `huet80_orthogonal_confluent`, `nonTermOrthogonalTRS`, `assocTRS_convergent`, `nonConfTRS_not_confluent` | L233, L285, L309, L822, L845, L1078, L1224 | `[propext, Classical.choice, Quot.sound]` |
| Kleisli $\leftrightarrow$ StrongMonad, $\lambda_{ml}$ completeness | `Moggi91StrongMonadKleisliCore`, `Moggi91CompLambdaSemanticsCore` | `KleisliTriple`, `StrongMonad`, `moggi91_kleisli_strong_monad_equivalence`, `isCommutative_iff_bind_comm`, `moggi91_type_soundness`, `moggi91_soundness_and_completeness` | L58, L317, L890, L720; L944, L2437 | `[propext, Quot.sound]` (`0` Choice) |
| Six effect monads, commutativity, transformer & CBV/CBN sep. | `Moggi91EffectMonadsAndCompletenessTheorem` | `option_exceptUnit_iso`, `stateOverExcept_not_iso_exceptOverState`, `writerStrongMonad_commutative_iff`, `cbv_vs_cbn_option_separation`, `cbv_vs_cbn_state_separation`, `moggi91_effect_monads_and_separation_theorem` | L187, L764, L826, L1077, L1158, L1217 | `[propext, Quot.sound]` (`0` Choice) |
| `AlgOp ≃ GenEff`, free theories, deep handler fusion | `PP03AlgebraicOpAndGenericEffectCore`, `PP03FreeModelAndHandlerCore` | `pp03_algOp_equiv_genEff`, `pp03_algOp_equiv_genEff_natural`, `FreeTheory`, `freeTheory_algHom_equiv`, `pp03_handler_equiv_algebra`, `pp03_handler_homomorphism`, `pp03_theoryHandler_homomorphism` | L446, L466; L120, L413, L954, L968, L1014 | `[propext, Quot.sound]` (`FreeTheory` ops: + `Classical.choice`) |
| State/Exc/Choice/Writer isos & non-algebraicity sharpness | `PP03StateExceptionAndNonAlgTheorem` | `pp03_state_theory_iso` (`nc`), `pp03_exc_theory_iso` (`nc`), `pp03_choice_finset_iso` (`nc`), `pp03_writer_theory_iso` (`nc`), `pp03_state_exc_sum_vs_tensor_separation`, `pp03_catch_not_algebraic`, `pp03_local_not_algebraic`, `pp03_callCC_not_algebraic`, `pp03_reset_not_algebraic` | L282, L390, L657, L829, L885, L955, L1027, L1051, L1064 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 — Imperative Program Logics, Weakest Preconditions, and Abstract Interpretation

| Paper Claim / Concept | Lean Module (`PNP/*.lean`) | Lean Declaration | Line | Audited Axiom Closure |
|---|---|---|---:|---|
| Guarded commands, demonic semantics, `wp`/`wlp` | `Dijkstra75GuardedCommandCore` | `Cmd`, `Eval`, `MustTerm`, `wp`, `wlp`, `execFirst` | L246, L429, L558, L880, L963, L665 | `#[]` / `[propext, Quot.sound]` |
| Five healthiness laws & Law 4/5 sharpness | `Dijkstra75WPHealthinessCore` | `dijkstra75_five_healthiness_laws`, `wp_doOd_least_fixpoint`, `wp_eq_term_and_wlp`, `nondetCoin_law4_strict`, `chooseAnyNat_violates_law5` | L450, L497, L711, L857, L950 | `[propext, Quot.sound]` |
| Operational completeness, refinement, `max`/`gcd`/`div` | `Dijkstra75CompletenessAndDemonicTheorem` | `wlp_iff_forall_eval`, `wp_iff_mustTerm_and_eval`, `doOd_invariance_variant`, `refines_iff_operational`, `wp_maxProg_correct`, `maxProg_refines_maxDetProg`, `wp_gcdProg_correct`, `wp_divProg_correct` | L131, L209, L285, L347, L538, L561, L639, L734 | `[propext, Quot.sound]` (`invariance`, `gcd`, `div`: + `Classical.choice`) |
| `While` semantics, fuel equiv., `sp ⊣ wlp` | `Cook78WhileSemanticsCore` | `Stmt`, `BigStep`, `SmallStep`, `evalFuel`, `bigStep_iff_smallStepStar`, `bigStep_iff_exists_fuel`, `sp_wlp_galois` | L120, L301, L560, L687, L671, L819, L924 | `#[]` (`fuel_iff`: `[propext]`) |
| Hoare soundness, relative completeness, $\mathcal{L}_{\mathrm{FO}}$ & $\beta$ | `Cook78HoareSoundnessAndWPCore` | `HoareProvable`, `cook78_hoare_sound`, `cook78_relative_completeness`, `isExpressive_iff_isSPExpressive`, `godelBeta`, `cook78_fo_arithmetic_isExpressive`, `cook78_fo_arithmetic_complete`, `exactWhileIters` (`nc`), `cook78_total_relative_completeness` | L106, L206, L261, L555, L1270, L2173, L2247, L2329, L2354 | `#[]` / `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| $\mathcal{L}_{\mathrm{QF}}$ parity incompleteness, undecidability, derivations | `Cook78RelativeCompletenessTheorem` | `parityProg`, `cook78_incompleteness_without_expressiveness`, `compileCode_spec`, `cook78_nonhalting_not_partrec_dom`, `cook78_validTriple_undecidable`, `cook78_no_effective_complete_hoare`, `mulByAdd_hoare_total_provable`, `divMod_hoare_total_provable`, `gcd_hoare_provable` | L392, L451, L786, L1340, L1358, L1384, L1508, L1658, L1833 | `[propext, Classical.choice, Quot.sound]` (`parityProg`: `#[]`) |
| Galois optimality, fixpoint transfer, ACC | `Cousot77GaloisLatticeCore` | `bestAbstractTransformer`, `cousot77_best_transformer_optimal`, `cousot77_lfp_soundness`, `cousot77_lfp_completeness`, `cousot77_gfp_soundness`, `acc_lfp_computable` | L126, L149, L274, L293, L305, L480 | `[propext, Quot.sound]` (`acc`: + `Classical.choice`) |
| Widening & narrowing soundness/termination | `Cousot77WideningAndTransferCore` | `Widening`, `Narrowing`, `cousot77_widening_sound_termination`, `cousot77_narrowing_sound_refinement`, `cousot77_widen_then_narrow_sound` | L75, L275, L447, L468, L492 | `#[]` / `[propext, Quot.sound]` |
| Verified `SignDom`, `IntervalDom`, precision & widening gaps | `Cousot77IntervalAndSignAnalysisTheorem` | `SignDom`, `αSign` (`nc`), `signDom_finiteHeight`, `analyzeSign_sound`, `IntervalDom`, `αInt` (`nc`), `intervalDom_infinite_height`, `solveIntervalLoop_sound`, `cousot77_sign_precision_loss`, `cousot77_interval_needs_widening` | L244, L376, L457, L839, L1011, L1127, L1282, L2043, L2125, L2305 | `[propext, Classical.choice, Quot.sound]` (`SignDom`, `IntervalDom`: `#[]`) |
| Partial-heap PCM & BI `(∗, -∗)` algebra | `Reynolds02HeapAndSepConjCore` | `Heap`, `SAssn`, `sepConj`, `sepWand`, `reynolds02_bi_algebra_theorem` | L257, L682, L763, L768, L1187 | `#[]` / `[propext]` / `[propext, Quot.sound]` |
| Locality, Frame Rule, & derived backwards axioms | `Reynolds02SepLogicFrameRuleCore` | `HeapCmd`, `reynolds02_locality`, `reynolds02_safety_monotonicity`, `reynolds02_frame_property`, `SepHoare`, `reynolds02_sepHoare_sound`, `sepHoare_mutate_backwards` | L71, L310, L451, L458, L477, L561, L813 | `[propext, Quot.sound]` (`sepHoare_sound`: + `Classical.choice`) |
| In-place `reverseList`, modvar & aliasing sharpness | `Reynolds02ListReversalAndAliasingTheorem` | `sll`, `reverseList`, `reynolds02_reverseList_spec`, `reynolds02_reverseList_framed`, `frame_rule_unsound_without_modvar_check`, `reynolds02_aliasing_separation`, `reynolds02_reverseList_concrete_trace` | L98, L319, L496, L520, L564, L596, L876 | `[propext, Quot.sound]` (`aliasing`: + `Classical.choice`) |
| PDL Kripke bisimulation, FL filtration, FMP & decider | `FL79PDLSyntaxKripkeCore`, `FL79FiltrationFiniteModelCore` | `PDLModel`, `pdl_bisimulation_invariance`, `fl79_filtration_lemma`, `fl79_finite_model_property`, `fl79_pdl_decidable` | L152, L592; L685, L717, L1943 | `[propext, Classical.choice, Quot.sound]` |
| Kozen--Parikh Segerberg completeness, Hoare, non-compactness | `FL79SegerbergCompleteAndHoareTheorem` | `PDLProof`, `kp81_segerberg_sound_and_complete`, `pdlProof_decidable`, `hoare_while_proof`, `fl79_pdl_not_compact`, `fl79_explicit_finite_countermodels` | L47, L1288, L1295, L1464, L1561, L1641 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 & Section 7 — Concurrency, Modal Equivalences, and Complexity Bridges

| Paper Claim / Concept | Lean Module (`PNP/*.lean`) | Lean Declaration | Line | Audited Axiom Closure |
|---|---|---|---:|---|
| CSP syntax & trace healthiness `T1`--`T2` | `Hoare78CSPSyntaxTraceCore` | `CSPProc`, `traces`, `traces_T1`, `traces_T2`, `traceEquiv_extChoice_intChoice` | L60, L432, L497, L512, L696 | `#[]` (`T2`: `[propext]`) |
| Brookes--Hoare--Roscoe stable failures `F1`--`F4` & congruence | `Hoare78FailuresRefinementCore` | `failures`, `failures_healthy`, `StableFailures`, `failuresRefines_strictly_finer_than_traceRefines`, `hoare78_flagship_failures_refinement_congruence` | L158, L235, L472, L603, L698 | `[propext, Classical.choice, Quot.sound]` (`strict`: `#[]`) |
| CSP laws, expansion law, Dining Philosophers | `Hoare78AlgebraicLawsDeadlockTheorem` | `par_prefixChoice_expansion`, `hoare78_flagship_complete_algebraic_laws`, `symCollege_deadlocks`, `symDeadlockState_no_enabled_decide`, `asymCollege_deadlockFree`, `checkAsymInvPreserved_eq_true`, `hoare78_flagship_deadlock_and_separation` | L392, L596, L1315, L1307, L1451, L1405, L1564 | `[propext, Classical.choice, Quot.sound]` (`checkAsym*`: `[propext]`) |
| LTS, `Bisim = gfp`, computable `decideBisim` | `HM85LTSAndBisimulationCore` | `LTS`, `Bisim`, `F_bisim`, `bisim_iff_gfp`, `imageFinite_bisim_iff_forall_bisimN`, `FinLTS`, `decideBisim`, `decideBisim_eq_true_iff_bisim` | L48, L94, L98, L113, L290, L301, L559, L565 | `[propext, Classical.choice, Quot.sound]` (`LTS`, `Bisim`, `FinLTS`: `#[]`; `F_bisim`, `decideBisim`: `[propext]`) |
| Hennessy--Milner theorem & `infBranchLTS` sharpness | `HM85ModalLogicAndHennessyMilnerCore` | `HML`, `distinguishFormula` (`nc`), `finDistinguishFormula`, `hm85_bisimN_iff_hml_depth`, `hm85_hennessy_milner_theorem`, `hm85_infinite_branching_counterexample` | L49, L272, L302, L287, L520, L655 | `[propext, Classical.choice, Quot.sound]` (`HML`, `finDistinguishFormula`: `#[]`) |
| Finite CCS `A1`--`A4` completeness & vending separation | `HM85AlgebraicLawsAndDistinguishabilityTheorem` | `Proc`, `HMEq`, `hm85_algebra_sound`, `hm85_algebra_complete`, `hm85_algebra_sound_and_complete`, `hm85_vending_machine_separation`, `hm85_left_distributivity_fails` | L56, L199, L226, L456, L463, L676, L689 | `[propext]` / `[propext, Quot.sound]` |
| Monadic $\pi$-calculus, Harmony Lemma, mobility, secrecy | `MPW92PiCalculusSyntaxCore`, `MPW92ReductionAndStructCongCore`, `MPW92MobilityAndEncodingTheorem` | `PiProc`, `structCong_freeNames_iff`, `scope_extrusion_mobility`, `harmony_lemma`, `linkPassing_mobility`, `encodeLam_beta_env`, `nu_blocks_external_listener`, `staticPiRed_scope_extrusion_deadlock`, `mpw92_concrete_witnesses` | L300, L929; L222, L2169; L342, L598, L879, L1480, L1643 | `[propext, Quot.sound]` (`bisim`: + `Classical.choice`) |
| FTS, Alpern--Schneider, `INV`/`WAIT`/`WELL`, Peterson & Semaphore | `Pnueli77TransitionSystemCore`, `Pnueli77InvarianceAndEventualityCore`, `Pnueli77FairnessRankingCompletenessTheorem` | `FTS`, `pnueli77_safety_liveness_decomposition`, `pnueli77_inv_sound_and_complete`, `pnueli77_wait_sound_and_complete`, `pnueli77_eventuality_sound_and_complete`, `peterson_just_liveness`, `peterson_unfair_starvation`, `semaphore_compassion_liveness`, `pnueli77_fairness_hierarchy_strict` | L318, L684; L191, L296, L1080; L407, L295, L713, L736 | `[propext, Classical.choice, Quot.sound]` (`decide` checks: `#[]`) |
| Timed automata, clock regions, emptiness, non-det. & complement | `AD94TimedAutomataClockCore`, `AD94ClockRegionEquivalenceCore`, `AD94RegionEmptinessAndComplementTheorem` | `TimedAut`, `ad94_region_card_le`, `ad94_region_delay_bisim`, `ad94_regionNFA_untime_eq`, `ad94_emptiness_decidable`, `ad94_no_detTA_recognizes_unitGap`, `ad94_no_ta_recognizes_noUnitGap`, `ad94_not_closed_under_complement` | L400; L898, L1369; L995, L1201, L1795, L1990, L2153 | `[propext, Classical.choice, Quot.sound]` (`witnesses`: `#[]`) |
| Selected Cross-Module Atlas Bridges (excluding 5 legacy `InPolySigma3` wrappers; 0 new in v2) | 26 `*Atlas` modules | 14 v1 atlases + 12 v2 Peano-free syntheses (`mpw92_grand_atlas_synthesis`, `computationalMonads_moggi91_grand_atlas`, `cardelli_wegner_1985_grand_atlas_synthesis`, `pnueli77_grand_atlas_synthesis`, `plotkin75_grand_atlas_synthesis`, `felleisen_1991_grand_atlas_synthesis`, `logicalFramework_hhp93_grand_atlas`, `pp03_algebraic_effects_master`, `sf93_cps_equational_correspondence_master`, `calculusOfConstructions_ch88_grand_atlas`, `dynamicLogic_fischerLadner79_grand_atlas`, `bridge5_timed_automata_and_unconditional_separations`), plus 28 unconditional Peano bridges & 20 `[Entailment.Consistent Peano]` bridges | L94--491 | `[propext, Classical.choice, Quot.sound]` |
