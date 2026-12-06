# Artifact Map for `pl-semantics-and-verification-lean4`

This document maps every technical result, theorem, definition, sharp counterexample, and complexity bridge in `main.tex` one-to-one to verified Lean 4.34.0 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `2efdcf75346559f748b40e6cf6910f85d4ec5fde`, corresponding to internal Lean working commit `b472d29`, all 56 source files byte-identical).

All 56 modules were kernel-audited in a single Lean 4.34.0 `CoreM` environment via `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` artifacts (`119,676,624` bytes / `114.13` MiB), yielding **zero `sorry` placeholders**, **zero custom axioms** (`allowed = [propext, Quot.sound, Classical.choice]`), and **zero `maxHeartbeats` overrides**. Totals count `15,166` declarations deduplicated by `env.getModuleIdxFor?` across the combined 56-module environment (`15,167` raw `moduleData.constNames`, deduplicating one shared `List.lookup.eq_def` equation lemma owned by `Mathlib.Computability.Primrec.List` alongside `Huet80TermUnificationCriticalPairCore`).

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
| **Total** | **14 classical works** | **56** | **55,461** | **41,544** | **15,166** | **13,855** | **9,702** | **13,631** | **1,535** | **15,141** | **25 (`24/1`)** | **19/56** | **114.13** |

Choice-free fraction: `13,631 / 15,166 = 89.88%`. Computable fraction: `15,141 / 15,166 = 99.84%`.

---

## Per-Module Kernel Audit Table (All 56 Modules)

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

---

## Complete Inventory of All 25 `noncomputable` Declarations (24 Exported, 1 Private)

All remaining `15,141` declarations (`99.84%`) across the 56 modules are computable. Zero `native_decide` calls occur anywhere in the 56 files.

| Module | Declaration | Visibility | Signature / Definition Line | Mathematical Reason |
|---|---|---|---:|---|
| `GuardedCommandsDijkstra75Atlas` | `PNP.Dijkstra75.Atlas.reindexDFA` | exported | L371 | Transports arbitrary `Fintype` DFA states via `Fintype.equivFin` |
| `Cook78HoareSoundnessAndWPCore` | `PNP.Cook78HoareSoundnessAndWPCore.exactWhileIters` | exported | L2329 | Exact loop iteration count via `Nat.find` on `∃ k t, WhileIter b c k s t` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.αSign` | exported | L376 | Classical decidability of `∃ z ∈ S, z < 0` on arbitrary `S : Set ℤ` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.signGaloisInsertion` | exported | L445 | Bundles `αSign` into `GaloisInsertion αSign γSign` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.instCompleteLatticeSignDom` | exported | L788 | Mathlib `CompleteLattice` via `sSup` on arbitrary sets `Set SignDom` |
| `Cousot77IntervalAndSignAnalysisTheorem` | `PNP.Cousot77IntervalAndSignAnalysisTheorem.αInt` | exported | L1126 | Infimum/supremum over arbitrary `S : Set ℤ` via `sInf`/`sSup` |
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
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.renameEnv` | exported | L1454 | Semantic environment pullback under renaming |
| `Plotkin77PCFSemanticsCore` | `PNP.Plotkin77PCFSemanticsCore.substEnv` | exported | L1519 | Semantic environment pullback under substitution |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.denotePor` | exported | L859 | Continuous denotation extended to `PCF + por` |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.denotePorClosed` | exported | L876 | Closed term evaluation in `PCF + por` |
| `Plotkin77ParallelOrFullAbstractionTheorem` | `PNP.Plotkin77ParallelOrFullAbstractionTheorem.substPorEnv` | exported | L955 | Semantic substitution evaluation for `PCF + por` |
| `PCFFullAbstractionPlotkin77Atlas` | `PNP.PCFFullAbstractionPlotkin77Atlas.pcfObserverBarrier` | exported | L138 | Packages classical `denoteClosed` separation in `ObserverBarrier` |
| `HM85LTSAndBisimulationCore` | `PNP.HM85LTSAndBisimulationCore.bisimNCard` | private | L473 | `Fintype.card` over `Classical` equivalence classes of `Fin m` |
| `HM85ModalLogicAndHennessyMilnerCore` | `PNP.HM85ModalLogicAndHennessyMilnerCore.distinguishFormula` | exported | L272 | Infinitary choice `Classical.choose` over arbitrary `ImageFinite` LTSs (contrast computable `finDistinguishFormula`) |

---

## Strict Exclusions (`InPolySigma3` Wrappers) and `Peano` Hypothesis Ledger

### Strictly Excluded `InPolySigma3` Wrappers (5 Declarations)

The following five bridge declarations reference `PNP.KannanTheorem.InPolySigma3` (not included in our claims, and omitted from all theorems reported in `main.tex`). Note that none of these five declarations is imported or called by any PL/semantics theorem or by any remaining complexity-bridge theorem (not even by `scott76_data_types_as_lattices_atlas`, `hm85_bisimulation_modal_logic_atlas`, `abstractInterpretation_cousot77_with_barriers`, `communicatingProcesses_hoare78_with_barriers`, or `separationLogic_reynolds02_with_barriers`).

| Excluded Declaration | Module | Lines | Replacement Entry Point |
|---|---|---:|---|
| `scott76_bridge_grand_barrier_synthesis` | `DataTypesAsLatticesScott76Atlas` | L365–380 | `scott76_data_types_as_lattices_atlas` (L389) |
| `abstractInterpretation_cousot77_grand_atlas` | `AbstractInterpretationCousot77Atlas` | L263–318 | `abstractInterpretation_cousot77_with_barriers` (L323) & `Cousot77` core/theorem modules |
| `communicatingProcesses_hoare78_grand_atlas` | `CommunicatingProcessesHoare78Atlas` | L353–399 | `communicatingProcesses_hoare78_with_barriers` (L405) & `Hoare78` core/theorem modules |
| `hm85_bridge_grand_barrier_synthesis` | `BisimulationModalLogicHM85Atlas` | L496–514 | `hm85_bisimulation_modal_logic_atlas` (L524) |
| `separationLogic_reynolds02_grand_atlas` | `SeparationLogicReynolds02Atlas` | L232–295 | `separationLogic_reynolds02_with_barriers` (L300) & `Reynolds02` core/theorem modules |

### Complete Audit of All 28 Declarations Referencing `Peano`

Core and Theorem modules contain **zero** references to `Peano`. Within the 14 Atlas modules, 28 exported theorems mention `Peano`, splitting cleanly into two classes:
- **Class A — Unconditional Constructive Comparisons vs. `ComputablePeanoProof` / `Proof Peano` (17 theorems, ZERO `[Entailment.Consistent Peano]` hypothesis):**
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
- **Class B — Consistency-Conditional Four-Barrier Bridges Requiring `[Entailment.Consistent Peano]` (11 theorems, explicitly marked conditional in `main.tex`):**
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

---

## Source-Header External Prior-Art Credit Omissions (Disclosed Transparently)

Many core/theorem/atlas headers inside `PNP/` predate newer external Lean 4 developments or omit repository citations documented in `main.tex`:
- `CR36` (`ChurchRosserLambdaCR36Atlas`) cites Coq and Isabelle/HOL generally, omitting `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/Lambda/{Complete,Confluence,Eta}.lean`) and `leanprover/cslib` (`63e8565c`, `Cslib/Languages/LambdaCalculus/LocallyNameless/Untyped/{FullBetaConfluence,FullBetaEtaConfluence,StandardReduction,LeftmostReduction}.lean`).
- `Landin64` (`SECDMachineLandin64Atlas`) does not cite `facebookresearch/atlas-lean` (`57430f00`, which covers CEK and Krivine machines) or `Arthur742Ramos/Metatheory`.
- `Tait67` (`StrongNormalizationTait67Atlas`) cites only generic `"Lean 4 metatheory developments"` (`L119–120`), omitting both `Arthur742Ramos/Metatheory` (`70bae843`) and `facebookresearch/atlas-lean` (`57430f00`, `CSLibExt/Languages/LambdaCalculus/SystemT/`).
- `Reynolds74` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/LambdaCalculus/SystemF/`, which formalizes erased-term syntactic parametricity and representation independence) and `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/SystemF/{StrongNormalization,Parametricity}.lean`).
- `Milner78` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/LambdaCalculus/HindleyMilner/{AlgorithmW,Completeness,Principality,Semantics,Safety}.lean`, which includes Algorithm `W` completeness and CBV type safety `typeSafety_of_W`).
- `Scott76` omits `catskillsresearch/DomainTheory` (`5c19a92d`, `DomainTheory/DataTypesAsLattices/`).
- `Plotkin77` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/LambdaCalculus/PCF/{Adequacy,ContextLemma,Activity}.lean`).
- `Huet80` (`TermRewritingHuet80Atlas.lean:L78–80`) cites Sternagel & Thiemann's Isabelle AFP entries `Abstract-Rewriting` and `First_Order_Terms` (2010–2018) alongside `CoLoR`, `Coccinelle`, and `leanprover/cslib`, omitting only the `IsaFoR`/`CeTA` certifier names alongside `Arthur742Ramos/Metatheory` (`70bae843`, `Metatheory/TRS/FirstOrder/{CriticalPairs,Confluence,UnificationComplete,Completion}.lean`) and `facebookresearch/atlas-lean` (`CSLibExt/Foundations/Unification/`).
- `Dijkstra75` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/IMP/GuardedCommands.lean`).
- `Cook78` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/IMP/HoareCompleteness.lean`) and `cslib-community/cslib-frontier` (`StateTransition/{Hoare,CostHoare}.lean`).
- `Cousot77` omits `facebookresearch/atlas-lean` (`CSLibExt/Languages/AbstractInterpretation.lean`, `SignDomain.lean`, `IMP/{AbstractInterpreter,ParityDomain}.lean`, `StaticAnalysis/`) and `Arthur742Ramos/Metatheory`.
- `Reynolds02` omits `leanprover-community/iris-lean` (`75ee3f3d`) in its Atlas reference list (`Iris` Coq is cited), `verse-lab/splean` (`e24286f5`), and `facebookresearch/atlas-lean` (`CSLibExt/Languages/IMP/SeparationLogic.lean`, `SeparationRules.lean`).
- `Hoare78` cites Isabelle `HOL-CSP` but omits `leanprover/cslib` (`Cslib/Languages/CCS/`) and `facebookresearch/atlas-lean` (`CSLibExt/Languages/CCS/{Expansion,SumEquivalence,HeadNormalForm,StrongCongruence}.lean`) for related process calculi (`Hoare78` itself formalizes CSP stable failures).
- `HM85` cites `leanprover/cslib` and `FormalizedFormalLogic/Foundation` (`Bisimulation.lean`) cleanly while omitting `facebookresearch/atlas-lean` (`CSLibExt/Languages/CCS/{Expansion,SumEquivalence,HeadNormalForm,StrongCongruence}.lean`, `CSLibExt/Logics/HML/WeakSemantics.lean`), `m4lvin/lean4-pdl` (`77fa7c0f`), and `cameronfreer/infinitary-logic` (`518a366c`), all documented in `main.tex`.

We make **zero Lean 4 or cross-prover precedence claims** for classical theorems already mechanized in Lean 4 (`CR36` confluence & leftmost normalization in `cslib`/`Metatheory`; `Tait67` System `T` SN in `atlas-lean`; `Reynolds74` System `F` SN & parametricity in `atlas-lean`/`Metatheory`; `Milner78` Algorithm `W` & CBV soundness in `atlas-lean`; `Scott76` `Pω` in `DomainTheory`; `Plotkin77` PCF adequacy/context lemma/activity in `atlas-lean`; `Huet80` ARS/Newman/MGU/critical pairs in `Metatheory`/`atlas-lean`; `Cook78` semantic completeness in `atlas-lean`; `Cousot77` Galois/sign/parity in `atlas-lean`/`Metatheory`; `Reynolds02` separation logic in `iris-lean`/`splean`/`atlas-lean`; `HM85` image-finite HML & CCS expansion/congruence in `cslib`/`atlas-lean`) or in Isabelle/HOL (`HOLCF`, `IsaFoR`/`CeTA`, `HOL-CSP`, *Concrete Semantics*) and Coq/Rocq (`Iris`, `VST`, `Verasco`, `CoLoR`, `CompCert`).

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
| Verified `SignDom`, `IntervalDom`, precision & widening gaps | `Cousot77IntervalAndSignAnalysisTheorem` | `SignDom`, `αSign` (`nc`), `signDom_finiteHeight`, `analyzeSign_sound`, `IntervalDom`, `αInt` (`nc`), `intervalDom_infinite_height`, `solveIntervalLoop_sound`, `cousot77_sign_precision_loss`, `cousot77_interval_needs_widening` | L244, L376, L457, L839, L1011, L1126, L1282, L2043, L2125, L2305 | `[propext, Classical.choice, Quot.sound]` (`SignDom`, `IntervalDom`: `#[]`) |
| Partial-heap PCM & BI `(∗, -∗)` algebra | `Reynolds02HeapAndSepConjCore` | `Heap`, `SAssn`, `sepConj`, `sepWand`, `reynolds02_bi_algebra_theorem` | L257, L682, L763, L768, L1187 | `#[]` / `[propext]` / `[propext, Quot.sound]` |
| Locality, Frame Rule, & derived backwards axioms | `Reynolds02SepLogicFrameRuleCore` | `HeapCmd`, `reynolds02_locality`, `reynolds02_safety_monotonicity`, `reynolds02_frame_property`, `SepHoare`, `reynolds02_sepHoare_sound`, `sepHoare_mutate_backwards` | L71, L310, L451, L458, L477, L561, L813 | `[propext, Quot.sound]` (`sepHoare_sound`: + `Classical.choice`) |
| In-place `reverseList`, modvar & aliasing sharpness | `Reynolds02ListReversalAndAliasingTheorem` | `sll`, `reverseList`, `reynolds02_reverseList_spec`, `reynolds02_reverseList_framed`, `frame_rule_unsound_without_modvar_check`, `reynolds02_aliasing_separation`, `reynolds02_reverseList_concrete_trace` | L98, L319, L496, L520, L564, L596, L876 | `[propext, Quot.sound]` (`aliasing`: + `Classical.choice`) |

### Section 6 & Section 7 — Concurrency, Modal Equivalences, and Complexity Bridges

| Paper Claim / Concept | Lean Module (`PNP/*.lean`) | Lean Declaration | Line | Audited Axiom Closure |
|---|---|---|---:|---|
| CSP syntax & trace healthiness `T1`--`T2` | `Hoare78CSPSyntaxTraceCore` | `CSPProc`, `traces`, `traces_T1`, `traces_T2`, `traceEquiv_extChoice_intChoice` | L60, L432, L497, L512, L696 | `#[]` (`T2`: `[propext]`) |
| Brookes--Hoare--Roscoe stable failures `F1`--`F4` & congruence | `Hoare78FailuresRefinementCore` | `failures`, `failures_healthy`, `StableFailures`, `failuresRefines_strictly_finer_than_traceRefines`, `hoare78_flagship_failures_refinement_congruence` | L158, L235, L472, L603, L698 | `[propext, Classical.choice, Quot.sound]` (`strict`: `#[]`) |
| CSP laws, expansion law, Dining Philosophers | `Hoare78AlgebraicLawsDeadlockTheorem` | `par_prefixChoice_expansion`, `hoare78_flagship_complete_algebraic_laws`, `symCollege_deadlocks`, `symDeadlockState_no_enabled_decide`, `asymCollege_deadlockFree`, `checkAsymInvPreserved_eq_true`, `hoare78_flagship_deadlock_and_separation` | L392, L596, L1315, L1307, L1451, L1405, L1564 | `[propext, Classical.choice, Quot.sound]` (`checkAsym*`: `[propext]`) |
| LTS, `Bisim = gfp`, computable `decideBisim` | `HM85LTSAndBisimulationCore` | `LTS`, `Bisim`, `F_bisim`, `bisim_iff_gfp`, `imageFinite_bisim_iff_forall_bisimN`, `FinLTS`, `decideBisim`, `decideBisim_eq_true_iff_bisim` | L48, L94, L98, L113, L290, L301, L559, L565 | `[propext, Classical.choice, Quot.sound]` (`LTS`, `Bisim`, `FinLTS`: `#[]`; `F_bisim`, `decideBisim`: `[propext]`) |
| Hennessy--Milner theorem & `infBranchLTS` sharpness | `HM85ModalLogicAndHennessyMilnerCore` | `HML`, `distinguishFormula` (`nc`), `finDistinguishFormula`, `hm85_bisimN_iff_hml_depth`, `hm85_hennessy_milner_theorem`, `hm85_infinite_branching_counterexample` | L49, L272, L302, L287, L520, L655 | `[propext, Classical.choice, Quot.sound]` (`HML`, `finDistinguishFormula`: `#[]`) |
| Finite CCS `A1`--`A4` completeness & vending separation | `HM85AlgebraicLawsAndDistinguishabilityTheorem` | `Proc`, `HMEq`, `hm85_algebra_sound`, `hm85_algebra_complete`, `hm85_algebra_sound_and_complete`, `hm85_vending_machine_separation`, `hm85_left_distributivity_fails` | L56, L199, L226, L456, L463, L676, L689 | `[propext]` / `[propext, Quot.sound]` |
| Selected Cross-Module Atlas Bridges (excluding `InPolySigma3` wrappers) | 14 `*Atlas` modules | `cr36_grand_atlas_synthesis`, `tait_1967_strong_normalization_grand_atlas_synthesis`, `landin64_grand_atlas_synthesis`, `reynolds_1974_grand_atlas_synthesis`, `milner_1978_grand_atlas_synthesis`, `scott76_data_types_as_lattices_atlas`, `plotkin77_complete_landmark_package`, `huet_1980_grand_atlas_synthesis`, `dijkstra75_guarded_commands_grand_atlas_synthesis`, `cook78_hoare_completeness_grand_atlas_synthesis`, `hm85_bisimulation_modal_logic_atlas`, `reynolds02_bridge_*`, `hoare78_bridge_*`, `cousot77_bridge_*`, plus 11 `[Entailment.Consistent Peano]` bridges | L150--474 | `[propext, Classical.choice, Quot.sound]` (`landin64_grand_atlas_synthesis`: `[propext, Quot.sound]`) |
