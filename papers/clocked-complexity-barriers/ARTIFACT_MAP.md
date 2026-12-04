# Artifact Map for `clocked-complexity-barriers` (v17)

This document maps every numbered Definition, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `841efa7f51b2c97631fc09079163c300ed81a4d1`, Lean `v4.34.0`).

All 179 modules were audited via environment-wide passes of `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` files, with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`). All 179 source files are byte-identical between the pinned commit and the audited build; none of the 175 v16 modules changed between `cd8d1154` and `841efa7f`.

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | NC | `maxHeartbeats` | Direct Mathlib | `.olean` bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `BinarySATCodec{Core,Forward,Reverse,Bridge}` | 4 | 13,561 | 2,670 | 860 | 376 | 2,327 | 343 | 2,670 | 0 | 2 | 0 | 52,508,384 |
| `UniformOMCollapse{Core,Lattice,}` | 3 | 9,410 | 2,003 | 688 | 199 | 1,347 | 656 | 2,003 | 0 | 0 | 0 | 71,411,648 |
| `NearMaxCircuitAndLinearBounds` | 1 | 9,498 | 1,401 | 925 | 413 | 1,321 | 80 | 1,401 | 0 | 0 | 0 | 17,256,896 |
| `UniformEPrMANearMax{VM,Core,Shamir,Check,Kannan,Synth,Bounds}` | 7 | 19,469 | 3,280 | 1,800 | 979 | 2,847 | 433 | 3,279 | 1 | 4 | 0 | 52,680,336 |
| `ClockedAlternation{Core,Hierarchy,Evaluators,PureTables,CookLevin,CookLevinCompiler,SelfReduce,Sigma3,Kannan}` | 9 | 29,921 | 4,801 | 1,907 | 977 | 4,305 | 496 | 4,801 | 0 | 0 | 0 | 97,666,304 |
| `ClockedGST{RefuterCore,TableauEmitter,ListRefuter,Refuter}` | 4 | 10,718 | 2,219 | 1,195 | 554 | 1,628 | 591 | 2,219 | 0 | 4 | 0 | 34,973,120 |
| `MachineAlgebrization{Core,Barrier}` | 2 | 6,934 | 1,627 | 1,118 | 613 | 1,112 | 515 | 1,620 | 7 | 0 | 2 | 27,342,496 |
| `AffineRelativization{Core,Barrier}` + `AffineOracleMachines` | 3 | 7,274 | 962 | 348 | 186 | 699 | 263 | 954 | 8 | 0 | 1 | 19,559,848 |
| `AlgebraicNaturalProofs{Core,Barrier}` | 2 | 3,764 | 874 | 621 | 360 | 603 | 271 | 855 | 19 | 0 | 2 | 8,637,592 |
| *Subtotal (pillars 1--6)* | *35* | *110,549* | *19,837* | *9,462* | *4,657* | *16,189* | *3,648* | *19,802* | *35* | *10* | *5* | *382,036,624* |
| `PippengerFischer{ObliviousTMCore,BlockShiftSimulation,TLogTCircuitTheorem}` + `ObliviousTMCircuitPF79Atlas` | 4 | 3,291 | 1,273 | 1,154 | 537 | 1,093 | 180 | 1,272 | 1 | 0 | 2 | 12,071,592 |
| `RandomSelfReducibility{Core,Atlas}` + `FeigenbaumFortnow{AMProtocolCore,PHCollapseTheorem}` | 4 | 4,478 | 299 | 162 | 43 | 185 | 114 | 294 | 5 | 0 | 1 | 7,821,016 |
| `NisanZuckerman{ExtractorCore,BlockSourcePRG,RLVsSpacePRG}` + `SpaceBoundedPRGNisanZuckermanAtlas` | 4 | 10,229 | 1,090 | 844 | 126 | 575 | 515 | 1,080 | 10 | 0 | 4 | 23,001,472 |
| `Razborov{ApproximationModelCore,SymmetricAndArbitraryBarrier,ApproxBarrierVsMonotoneEscape}` + `MethodOfApproximationsBarrierAtlas` | 4 | 2,327 | 451 | 440 | 56 | 90 | 361 | 448 | 3 | 0 | 3 | 4,457,000 |
| `Razborov{MatrixMeasureCore,MonotoneMatrixRankLB,LinearBarrierTheorem}` + `MatrixRankBarrierAtlas` | 4 | 3,862 | 916 | 851 | 414 | 694 | 222 | 910 | 6 | 4 | 3 | 9,592,568 |
| `Depth3Threshold{CircuitCore,RW93Atlas}` + `NOFThresholdSimulationCore` + `RazborovWigdersonDepth3ThresholdLB` | 4 | 1,645 | 253 | 250 | 89 | 130 | 123 | 252 | 1 | 0 | 0 | 2,825,624 |
| `KrauseWaack{VariationRankCore,SymBottomGateCore,ExpDepth2LowerBounds}` + `VariationRankDepth2ThresholdAtlas` | 4 | 5,414 | 753 | 607 | 161 | 329 | 424 | 746 | 7 | 4 | 3 | 10,816,512 |
| *Subtotal (pillars 7--13)* | *28* | *31,246* | *5,035* | *4,308* | *1,426* | *3,096* | *1,939* | *5,002* | *33* | *8* | *16* | *70,585,784* |
| `OgiwaraWatanabe{LeftSetCore,TreePruningCore,PeqNPTheorem}` + `BoundedTruthTableSparseOW91Atlas` | 4 | 7,268 | 1,208 | 729 | 295 | 885 | 323 | 1,208 | 0 | 3 | 0 | 16,357,464 |
| `ForrelationQuantumQueryCore` + `RazTal{AC0FourierTailCore,OracleSeparationTheorem}` + `OracleSeparationBQPPHAtlas` | 4 | 10,468 | 1,937 | 1,668 | 559 | 1,216 | 721 | 1,894 | 43 | 0 | 3 | 34,438,128 |
| `KvM{OracleCircuitHardnessCore,NWGeneratorForAMCore,AMDerandomizationAndGNICollapse}` + `AMDerandomizationKvM02Atlas` | 4 | 2,238 | 527 | 486 | 233 | 425 | 102 | 524 | 3 | 0 | 1 | 3,750,944 |
| `Williams{BlockRespectingTMCore,CompGraphToTreeEvalCore,SqrtSpaceSimulationTheorem}` + `SqrtSpaceTimeSimulationRW25Atlas` | 4 | 2,151 | 491 | 472 | 180 | 393 | 98 | 486 | 5 | 0 | 2 | 4,972,200 |
| `BRS{NewmanRationalSignCore,PPIntersectionClosureCore,RationalPTFAndMajPPTheorem}` + `PPClosureBeigelReingoldSpielmanAtlas` | 4 | 2,483 | 500 | 488 | 138 | 239 | 261 | 486 | 14 | 0 | 3 | 5,843,144 |
| `FS11{InstanceCompressionCore,ORDistillationCoverCore,CoNPPolyCollapseAndPCPTheorem}` + `InstanceCompressionFS11Atlas` | 4 | 1,600 | 242 | 235 | 75 | 126 | 116 | 239 | 3 | 0 | 3 | 2,320,376 |
| `Williams{AlternatingEliminationCore,InductiveSpeedupCore,CosPi7SATTimeSpaceLB}` + `InductiveTimeSpaceRW06Atlas` | 4 | 1,561 | 250 | 247 | 58 | 77 | 173 | 249 | 1 | 0 | 2 | 5,301,832 |
| `Paturi{MinskyPapertSymCore,MarkovChebyshevDegreeLB,SymmetricApproxDegreeTheorem}` + `SymmetricApproxDegreePaturi92Atlas` | 4 | 6,657 | 747 | 420 | 27 | 275 | 472 | 721 | 26 | 0 | 3 | 18,378,072 |
| `Drucker{MinimaxSymmetricDistCore,StatisticalConcealingCore,ANDDistillationCollapseTheorem}` + `ANDDistillationDrucker15Atlas` | 4 | 1,847 | 230 | 230 | 6 | 35 | 195 | 213 | 17 | 0 | 3 | 2,544,160 |
| *Subtotal (pillars 14--22)* | *36* | *36,273* | *6,132* | *4,975* | *1,571* | *3,671* | *2,461* | *6,020* | *112* | *3* | *20* | *93,906,320* |
| `CKS{AlternatingTMCore,AlternatingTimeVsSpaceCore,APTimeEqPSPACETheorem}` + `AlternationCKS81Atlas` | 4 | 3,519 | 1,173 | 1,059 | 671 | 991 | 182 | 1,167 | 6 | 0 | 3 | 7,717,728 |
| `PPST{BlockComputationDAGCore,Sigma4TimeSpeedupCore,LinearTimeSeparationTheorem}` + `LinearTimeDetVsNondetPPST83Atlas` | 4 | 6,824 | 1,455 | 1,294 | 366 | 1,177 | 278 | 1,446 | 9 | 2 | 0 | 23,179,736 |
| *Subtotal (pillars 23--24)* | *8* | *10,343* | *2,628* | *2,353* | *1,037* | *2,168* | *460* | *2,613* | *15* | *2* | *3* | *30,897,464* |
| `BeigelTarui{ModulusPolyCore,TodaModElimCore,ACCToSymPlusTheorem}` + `ACCSymPlusBeigelTarui94Atlas` | 4 | 6,993 | 991 | 763 | 99 | 449 | 542 | 982 | 9 | 0 | 3 | 12,923,840 |
| `Beigel{PerceptronOrderDegreeCore,AC0PerceptronSwitchingCore,OraclePNPvPPTheorem}` + `PerceptronsPPOracleBeigel94Atlas` | 4 | 3,474 | 765 | 709 | 259 | 431 | 334 | 757 | 8 | 1 | 1 | 7,734,488 |
| `Cai89{AC0ParityCorrelationCore,PHToAC0OracleCore,RandomOraclePSPACEvsPHTheorem}` + `RandomOraclePSPACEvsPHCai89Atlas` | 4 | 2,525 | 827 | 772 | 358 | 614 | 213 | 819 | 8 | 0 | 2 | 5,526,512 |
| `KOS04{PeresHalfspaceNoiseCore,IntersectionSpectralTailCore,HalfspaceLearningAndPTFTheorem}` + `HalfspaceIntersectionsKOS04Atlas` | 4 | 3,619 | 537 | 537 | 32 | 143 | 394 | 513 | 24 | 0 | 3 | 6,231,432 |
| `AllenderGore{UniformACCCore,SymPlusSimulationCore,PermanentUniformLBTheorem}` + `UniformPermanentACC0AG94Atlas` | 4 | 6,475 | 1,799 | 1,423 | 505 | 1,240 | 559 | 1,794 | 5 | 0 | 1 | 18,461,576 |
| `BCKLS14{TransparentRegisterCore,CatalyticTC1CompilerCore,CatalyticSpaceTheorem}` + `CatalyticComputingBCKLS14Atlas` | 4 | 2,897 | 468 | 468 | 198 | 354 | 114 | 462 | 6 | 0 | 3 | 7,378,320 |
| `INW94{SpectralExpanderCore,RecursiveGeneratorCore,ROBPAndNetworkFoolingTheorem}` + `ExpanderSpacePRGINW94Atlas` | 4 | 2,693 | 393 | 393 | 135 | 178 | 215 | 368 | 25 | 0 | 3 | 6,020,088 |
| `AKS87{ExpanderWalkHittingCore,ExpanderChernoffCore,RandomnessEfficientDerandTheorem}` + `ExpanderWalkDerandAKS87Atlas` | 4 | 3,180 | 449 | 434 | 68 | 134 | 315 | 419 | 30 | 0 | 2 | 5,933,384 |
| `BSSV03{EmbeddedRectangleCore,QuadraticFormDiscrepancyCore,SuperlinearTimeSpaceLBTheorem}` + `RandomizedBPTimeSpaceBSSV03Atlas` | 4 | 3,019 | 390 | 390 | 45 | 129 | 261 | 386 | 4 | 0 | 2 | 7,851,840 |
| `Nisan{StochasticMatrixPowerCore,HashAveragingApproximationCore,RLInSCTheorem}` + `SpaceTimeDerandomizationNisan94Atlas` | 4 | 10,454 | 3,219 | 1,212 | 792 | 2,491 | 728 | 3,219 | 0 | 0 | 2 | 49,873,264 |
| `FL93{PublicCoinInteractiveCore,IPToAlternatingSimCore,InteractiveAlternationTheorem}` + `InteractiveAlternationFL93Atlas` | 4 | 6,115 | 980 | 441 | 219 | 571 | 409 | 957 | 23 | 0 | 3 | 13,350,240 |
| `BF99{OneSidedTwoSidedCore,BPPInPRPSeparationCore,ProbabilisticErrorGapTheorem}` + `OneVsTwoSidedErrorBF99Atlas` | 4 | 7,965 | 1,202 | 494 | 372 | 816 | 386 | 1,202 | 0 | 0 | 2 | 15,893,608 |
| `Borodin77{DepthSpaceCore,SavitchMatrixSquareCore,SpaceDepthEquivTheorem}` + `SpaceDepthRelatingBorodin77Atlas` | 4 | 4,321 | 1,085 | 467 | 501 | 1,017 | 68 | 1,085 | 0 | 0 | 4 | 10,085,664 |
| `KW85{ParallelMISCore,SparseHighDegMISCore,DeterministicMISInNCTheorem}` + `ParallelMISKarpWigderson85Atlas` | 4 | 6,728 | 1,342 | 393 | 223 | 722 | 620 | 1,342 | 0 | 3 | 3 | 20,278,312 |
| `Ajtai05{BooleanBPCore,RamseyRectangleCore,NonlinearBPLowerBoundTheorem}` + `BooleanBranchingProgramAjtai05Atlas` | 4 | 6,987 | 902 | 200 | 73 | 373 | 529 | 901 | 1 | 2 | 3 | 19,355,296 |
| `HPV77{ComputationDAGPebbleCore,SublinearPebbleStrategyCore,TimeSpaceSimulationTheorem}` + `TimeVersusSpaceHPV77Atlas` | 4 | 5,014 | 1,143 | 408 | 303 | 619 | 524 | 1,140 | 3 | 0 | 3 | 15,185,048 |
| `Fortune79{SparseCoNPGraphCore,TreePruningCollapseCore,CoSparseImpliesPEqNPTheorem}` + `SparseCompleteSetsFortune79Atlas` | 4 | 3,953 | 1,067 | 460 | 553 | 1,017 | 50 | 1,067 | 0 | 0 | 0 | 6,406,368 |
| `MS72{RegexWithSquaringCore,ExpSpaceTableauEncodingCore,RegexSquaringExpSpaceTheorem}` + `RegexSquaringExpSpaceMS72Atlas` | 4 | 5,073 | 496 | 496 | 259 | 389 | 107 | 494 | 2 | 0 | 3 | 15,387,408 |
| *Subtotal (pillars 25--42)* | *72* | *91,485* | *18,055* | *10,460* | *4,994* | *11,687* | *6,368* | *17,907* | *148* | *6* | *43* | *243,876,688* |
| **Total** | **179** | **279,896** | **51,687** | **31,558** | **13,685** | **36,811** | **14,876** | **51,344** | **343** | **29** | **87** | **821,302,880** |

Totals: 36,811 / 51,687 choice-free (71.2%), 51,344 computable (99.34%), 13,685 zero-axiom (26.5%), 113 / 179 modules fully computable, 821,302,880 bytes (783.26 MiB) of compiled `.olean`. Per-module counts for the 28 v3 modules, 36 v4 modules, 8 v5 modules, 16 v6 modules, 4 v7 modules, 4 v8 modules, 4 v9 modules, 4 v10 modules, 8 v11 modules, 8 v12 modules, 8 v13 modules, 4 v14 modules, 4 v15 modules, 4 v16 modules, and 4 v17 modules:

| Module | LoC | Decls | Exp. | `#[]` | C-Free | Choice | Comp. | NC | `maxHeartbeats` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `PippengerFischerObliviousTMCore` | 1,153 | 440 | 399 | 271 | 429 | 11 | 439 | 1 | -- |
| `PippengerFischerBlockShiftSimulation` | 1,750 | 703 | 641 | 214 | 556 | 147 | 703 | 0 | -- |
| `PippengerFischerTLogTCircuitTheorem` | 193 | 95 | 82 | 51 | 83 | 12 | 95 | 0 | -- |
| `ObliviousTMCircuitPF79Atlas` | 195 | 35 | 32 | 1 | 25 | 10 | 35 | 0 | -- |
| `RandomSelfReducibilityCore` | 1,299 | 109 | 73 | 15 | 53 | 56 | 104 | 5 | -- |
| `FeigenbaumFortnowAMProtocolCore` | 2,073 | 131 | 58 | 19 | 102 | 29 | 131 | 0 | -- |
| `FeigenbaumFortnowPHCollapseTheorem` | 887 | 54 | 26 | 8 | 29 | 25 | 54 | 0 | -- |
| `RandomSelfReducibilityAtlas` | 219 | 5 | 5 | 1 | 1 | 4 | 5 | 0 | -- |
| `NisanZuckermanExtractorCore` | 2,350 | 330 | 251 | 23 | 157 | 173 | 330 | 0 | -- |
| `NisanZuckermanBlockSourcePRG` | 3,500 | 318 | 256 | 67 | 201 | 117 | 318 | 0 | -- |
| `NisanZuckermanRLVsSpacePRG` | 3,447 | 394 | 296 | 33 | 198 | 196 | 384 | 10 | -- |
| `SpaceBoundedPRGNisanZuckermanAtlas` | 932 | 48 | 41 | 3 | 19 | 29 | 48 | 0 | -- |
| `RazborovApproximationModelCore` | 511 | 185 | 179 | 47 | 63 | 122 | 185 | 0 | -- |
| `RazborovSymmetricAndArbitraryBarrier` | 672 | 91 | 91 | 1 | 5 | 86 | 91 | 0 | -- |
| `RazborovApproxBarrierVsMonotoneEscape` | 942 | 155 | 150 | 8 | 22 | 133 | 153 | 2 | -- |
| `MethodOfApproximationsBarrierAtlas` | 202 | 20 | 20 | 0 | 0 | 20 | 19 | 1 | -- |
| `RazborovMatrixMeasureCore` | 1,207 | 468 | 433 | 358 | 413 | 55 | 466 | 2 | 1600000 |
| `RazborovMonotoneMatrixRankLB` | 753 | 118 | 109 | 22 | 79 | 39 | 114 | 4 | 1600000 |
| `RazborovLinearBarrierTheorem` | 1,378 | 264 | 243 | 34 | 202 | 62 | 264 | 0 | 1600000 |
| `MatrixRankBarrierAtlas` | 524 | 66 | 66 | 0 | 0 | 66 | 66 | 0 | 800000 |
| `Depth3ThresholdCircuitCore` | 415 | 128 | 128 | 71 | 89 | 39 | 128 | 0 | -- |
| `NOFThresholdSimulationCore` | 526 | 56 | 53 | 12 | 31 | 25 | 55 | 1 | -- |
| `RazborovWigdersonDepth3ThresholdLB` | 546 | 49 | 49 | 6 | 10 | 39 | 49 | 0 | -- |
| `Depth3ThresholdRW93Atlas` | 158 | 20 | 20 | 0 | 0 | 20 | 20 | 0 | -- |
| `KrauseWaackVariationRankCore` | 1,646 | 214 | 196 | 23 | 62 | 152 | 213 | 1 | 1600000 |
| `KrauseWaackSymBottomGateCore` | 998 | 344 | 329 | 132 | 208 | 136 | 340 | 4 | 1600000 |
| `KrauseWaackExpDepth2LowerBounds` | 2,356 | 188 | 75 | 6 | 59 | 129 | 186 | 2 | 2400000 |
| `VariationRankDepth2ThresholdAtlas` | 414 | 7 | 7 | 0 | 0 | 7 | 7 | 0 | 1600000 |
| `OgiwaraWatanabeLeftSetCore` | 1,197 | 248 | 201 | 77 | 158 | 90 | 248 | 0 | 1600000 |
| `OgiwaraWatanabeTreePruningCore` | 1,869 | 301 | 206 | 71 | 274 | 27 | 301 | 0 | 1600000 |
| `OgiwaraWatanabePeqNPTheorem` | 3,418 | 506 | 309 | 121 | 325 | 181 | 506 | 0 | 1600000 |
| `BoundedTruthTableSparseOW91Atlas` | 784 | 153 | 13 | 26 | 128 | 25 | 153 | 0 | -- |
| `ForrelationQuantumQueryCore` | 3,350 | 367 | 351 | 26 | 91 | 276 | 344 | 23 | -- |
| `RazTalAC0FourierTailCore` | 3,396 | 678 | 589 | 303 | 429 | 249 | 671 | 7 | -- |
| `RazTalOracleSeparationTheorem` | 3,486 | 887 | 723 | 230 | 695 | 192 | 874 | 13 | -- |
| `OracleSeparationBQPPHAtlas` | 236 | 5 | 5 | 0 | 1 | 4 | 5 | 0 | -- |
| `KvMOracleCircuitHardnessCore` | 1,111 | 383 | 348 | 193 | 357 | 26 | 383 | 0 | -- |
| `KvMNWGeneratorForAMCore` | 523 | 52 | 46 | 3 | 14 | 38 | 49 | 3 | -- |
| `KvMAMDerandomizationAndGNICollapse` | 418 | 83 | 83 | 37 | 51 | 32 | 83 | 0 | -- |
| `AMDerandomizationKvM02Atlas` | 186 | 9 | 9 | 0 | 3 | 6 | 9 | 0 | -- |
| `WilliamsBlockRespectingTMCore` | 834 | 265 | 259 | 146 | 236 | 29 | 265 | 0 | -- |
| `WilliamsCompGraphToTreeEvalCore` | 458 | 94 | 85 | 13 | 70 | 24 | 89 | 5 | -- |
| `WilliamsSqrtSpaceSimulationTheorem` | 646 | 116 | 116 | 13 | 77 | 39 | 116 | 0 | -- |
| `SqrtSpaceTimeSimulationRW25Atlas` | 213 | 16 | 12 | 8 | 10 | 6 | 16 | 0 | -- |
| `BRSNewmanRationalSignCore` | 720 | 93 | 93 | 0 | 21 | 72 | 90 | 3 | -- |
| `BRSPPIntersectionClosureCore` | 931 | 218 | 212 | 54 | 88 | 130 | 208 | 10 | -- |
| `BRSRationalPTFAndMajPPTheorem` | 607 | 157 | 151 | 81 | 121 | 36 | 156 | 1 | -- |
| `PPClosureBeigelReingoldSpielmanAtlas` | 225 | 32 | 32 | 3 | 9 | 23 | 32 | 0 | -- |
| `FS11InstanceCompressionCore` | 515 | 101 | 94 | 53 | 88 | 13 | 101 | 0 | -- |
| `FS11ORDistillationCoverCore` | 354 | 34 | 34 | 1 | 7 | 27 | 34 | 0 | -- |
| `FS11CoNPPolyCollapseAndPCPTheorem` | 542 | 85 | 85 | 21 | 30 | 55 | 82 | 3 | -- |
| `InstanceCompressionFS11Atlas` | 189 | 22 | 22 | 0 | 1 | 21 | 22 | 0 | -- |
| `WilliamsAlternatingEliminationCore` | 558 | 70 | 67 | 4 | 20 | 50 | 69 | 1 | -- |
| `WilliamsInductiveSpeedupCore` | 269 | 72 | 72 | 35 | 37 | 35 | 72 | 0 | -- |
| `WilliamsCosPi7SATTimeSpaceLB` | 539 | 100 | 100 | 19 | 20 | 80 | 100 | 0 | -- |
| `InductiveTimeSpaceRW06Atlas` | 195 | 8 | 8 | 0 | 0 | 8 | 8 | 0 | -- |
| `PaturiMinskyPapertSymCore` | 1,668 | 238 | 201 | 17 | 74 | 164 | 225 | 13 | -- |
| `PaturiMarkovChebyshevDegreeLB` | 3,482 | 368 | 154 | 7 | 155 | 213 | 358 | 10 | -- |
| `PaturiSymmetricApproxDegreeTheorem` | 1,075 | 121 | 45 | 1 | 34 | 87 | 118 | 3 | -- |
| `SymmetricApproxDegreePaturi92Atlas` | 432 | 20 | 20 | 2 | 12 | 8 | 20 | 0 | -- |
| `DruckerMinimaxSymmetricDistCore` | 361 | 28 | 28 | 0 | 0 | 28 | 25 | 3 | -- |
| `DruckerStatisticalConcealingCore` | 842 | 100 | 100 | 0 | 26 | 74 | 88 | 12 | -- |
| `DruckerANDDistillationCollapseTheorem` | 443 | 78 | 78 | 6 | 8 | 70 | 76 | 2 | -- |
| `ANDDistillationDrucker15Atlas` | 201 | 24 | 24 | 0 | 1 | 23 | 24 | 0 | -- |
| `CKSAlternatingTMCore` | 842 | 364 | 340 | 277 | 347 | 17 | 364 | 0 | -- |
| `CKSAlternatingTimeVsSpaceCore` | 1,348 | 486 | 448 | 231 | 398 | 88 | 485 | 1 | -- |
| `CKSAPTimeEqPSPACETheorem` | 991 | 255 | 226 | 124 | 194 | 61 | 250 | 5 | -- |
| `AlternationCKS81Atlas` | 338 | 68 | 45 | 39 | 52 | 16 | 68 | 0 | -- |
| `PPSTBlockComputationDAGCore` | 2,442 | 567 | 491 | 198 | 369 | 198 | 558 | 9 | 800000 |
| `PPSTSigma4TimeSpeedupCore` | 3,418 | 757 | 684 | 129 | 690 | 67 | 757 | 0 | 800000 |
| `PPSTLinearTimeSeparationTheorem` | 693 | 126 | 114 | 39 | 118 | 8 | 126 | 0 | -- |
| `LinearTimeDetVsNondetPPST83Atlas` | 271 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | -- |
| `BeigelTaruiModulusPolyCore` | 1,687 | 242 | 192 | 7 | 71 | 171 | 241 | 1 | -- |
| `BeigelTaruiTodaModElimCore` | 3,097 | 476 | 382 | 42 | 209 | 267 | 472 | 4 | -- |
| `BeigelTaruiACCToSymPlusTheorem` | 1,812 | 247 | 163 | 50 | 164 | 83 | 243 | 4 | -- |
| `ACCSymPlusBeigelTarui94Atlas` | 397 | 26 | 26 | 0 | 5 | 21 | 26 | 0 | -- |
| `BeigelPerceptronOrderDegreeCore` | 2,117 | 331 | 301 | 83 | 158 | 173 | 329 | 2 | 1600000 |
| `BeigelAC0PerceptronSwitchingCore` | 711 | 286 | 262 | 160 | 213 | 73 | 285 | 1 | -- |
| `BeigelOraclePNPvPPTheorem` | 452 | 96 | 94 | 15 | 59 | 37 | 91 | 5 | -- |
| `PerceptronsPPOracleBeigel94Atlas` | 194 | 52 | 52 | 1 | 1 | 51 | 52 | 0 | -- |
| `Cai89AC0ParityCorrelationCore` | 699 | 287 | 255 | 175 | 263 | 24 | 287 | 0 | -- |
| `Cai89PHToAC0OracleCore` | 1,064 | 380 | 361 | 171 | 294 | 86 | 380 | 0 | -- |
| `Cai89RandomOraclePSPACEvsPHTheorem` | 564 | 107 | 103 | 9 | 42 | 65 | 99 | 8 | -- |
| `RandomOraclePSPACEvsPHCai89Atlas` | 198 | 53 | 53 | 3 | 15 | 38 | 53 | 0 | -- |
| `KOS04PeresHalfspaceNoiseCore` | 904 | 123 | 123 | 7 | 39 | 84 | 118 | 5 | -- |
| `KOS04IntersectionSpectralTailCore` | 776 | 111 | 111 | 4 | 35 | 76 | 106 | 5 | -- |
| `KOS04HalfspaceLearningAndPTFTheorem` | 1,248 | 189 | 189 | 19 | 64 | 125 | 175 | 14 | -- |
| `HalfspaceIntersectionsKOS04Atlas` | 691 | 114 | 114 | 2 | 5 | 109 | 114 | 0 | -- |
| `AllenderGoreUniformACCCore` | 2,838 | 1,036 | 809 | 415 | 857 | 179 | 1,036 | 0 | -- |
| `AllenderGoreSymPlusSimulationCore` | 2,797 | 723 | 574 | 90 | 369 | 354 | 720 | 3 | -- |
| `AllenderGorePermanentUniformLBTheorem` | 520 | 35 | 35 | 0 | 14 | 21 | 33 | 2 | -- |
| `UniformPermanentACC0AG94Atlas` | 320 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | -- |
| `BCKLS14TransparentRegisterCore` | 740 | 150 | 150 | 80 | 131 | 19 | 150 | 0 | -- |
| `BCKLS14CatalyticTC1CompilerCore` | 1,168 | 196 | 196 | 66 | 130 | 66 | 191 | 5 | -- |
| `BCKLS14CatalyticSpaceTheorem` | 745 | 93 | 93 | 34 | 69 | 24 | 92 | 1 | -- |
| `CatalyticComputingBCKLS14Atlas` | 244 | 29 | 29 | 18 | 24 | 5 | 29 | 0 | -- |
| `INW94SpectralExpanderCore` | 836 | 111 | 111 | 12 | 17 | 94 | 101 | 10 | -- |
| `INW94RecursiveGeneratorCore` | 644 | 124 | 124 | 59 | 73 | 51 | 121 | 3 | -- |
| `INW94ROBPAndNetworkFoolingTheorem` | 595 | 82 | 82 | 32 | 34 | 48 | 72 | 10 | -- |
| `ExpanderSpacePRGINW94Atlas` | 618 | 76 | 76 | 32 | 54 | 22 | 74 | 2 | -- |
| `AKS87ExpanderWalkHittingCore` | 1,123 | 207 | 201 | 24 | 57 | 150 | 195 | 12 | -- |
| `AKS87ExpanderChernoffCore` | 593 | 45 | 45 | 0 | 1 | 44 | 42 | 3 | -- |
| `AKS87RandomnessEfficientDerandTheorem` | 904 | 142 | 133 | 43 | 65 | 77 | 131 | 11 | -- |
| `ExpanderWalkDerandAKS87Atlas` | 560 | 55 | 55 | 1 | 11 | 44 | 51 | 4 | -- |
| `BSSV03EmbeddedRectangleCore` | 1,256 | 201 | 201 | 34 | 61 | 140 | 201 | 0 | -- |
| `BSSV03QuadraticFormDiscrepancyCore` | 652 | 67 | 67 | 0 | 16 | 51 | 66 | 1 | -- |
| `BSSV03SuperlinearTimeSpaceLBTheorem` | 783 | 97 | 97 | 2 | 40 | 57 | 95 | 2 | -- |
| `RandomizedBPTimeSpaceBSSV03Atlas` | 328 | 25 | 25 | 9 | 12 | 13 | 24 | 1 | -- |
| `NisanStochasticMatrixPowerCore` | 3,423 | 1,322 | 764 | 484 | 1,098 | 224 | 1,322 | 0 | -- |
| `NisanHashAveragingApproximationCore` | 3,415 | 933 | 418 | 214 | 679 | 254 | 933 | 0 | -- |
| `NisanRLInSCTheorem` | 3,448 | 959 | 25 | 94 | 714 | 245 | 959 | 0 | -- |
| `SpaceTimeDerandomizationNisan94Atlas` | 168 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | -- |
| `FL93PublicCoinInteractiveCore` | 1,666 | 351 | 199 | 146 | 178 | 173 | 350 | 1 | -- |
| `FL93IPToAlternatingSimCore` | 2,828 | 482 | 195 | 65 | 297 | 185 | 461 | 21 | -- |
| `FL93InteractiveAlternationTheorem` | 1,160 | 137 | 37 | 8 | 96 | 41 | 136 | 1 | -- |
| `InteractiveAlternationFL93Atlas` | 461 | 10 | 10 | 0 | 0 | 10 | 10 | 0 | -- |
| `BF99OneSidedTwoSidedCore` | 2,585 | 604 | 283 | 224 | 479 | 125 | 604 | 0 | -- |
| `BF99BPPInPRPSeparationCore` | 3,183 | 266 | 60 | 53 | 163 | 103 | 266 | 0 | -- |
| `BF99ProbabilisticErrorGapTheorem` | 1,918 | 326 | 145 | 95 | 174 | 152 | 326 | 0 | -- |
| `OneVsTwoSidedErrorBF99Atlas` | 279 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | -- |
| `Borodin77DepthSpaceCore` | 1,396 | 616 | 341 | 366 | 608 | 8 | 616 | 0 | -- |
| `Borodin77SavitchMatrixSquareCore` | 1,163 | 196 | 41 | 45 | 173 | 23 | 196 | 0 | -- |
| `Borodin77SpaceDepthEquivTheorem` | 633 | 102 | 51 | 13 | 79 | 23 | 102 | 0 | -- |
| `SpaceDepthRelatingBorodin77Atlas` | 1,129 | 171 | 34 | 77 | 157 | 14 | 171 | 0 | -- |
| `KW85ParallelMISCore` | 2,250 | 610 | 201 | 164 | 410 | 200 | 610 | 0 | 1600000 |
| `KW85SparseHighDegMISCore` | 1,454 | 241 | 74 | 16 | 114 | 127 | 241 | 0 | 1600000 |
| `KW85DeterministicMISInNCTheorem` | 2,536 | 399 | 51 | 33 | 169 | 230 | 399 | 0 | 2000000 |
| `ParallelMISKarpWigderson85Atlas` | 488 | 92 | 67 | 10 | 29 | 63 | 92 | 0 | -- |
| `Ajtai05BooleanBPCore` | 1,245 | 196 | 109 | 53 | 112 | 84 | 196 | 0 | -- |
| `Ajtai05RamseyRectangleCore` | 2,839 | 302 | 39 | 11 | 125 | 177 | 302 | 0 | 800000 |
| `Ajtai05NonlinearBPLowerBoundTheorem` | 2,506 | 381 | 30 | 9 | 136 | 245 | 380 | 1 | 800000 |
| `BooleanBranchingProgramAjtai05Atlas` | 397 | 23 | 22 | 0 | 0 | 23 | 23 | 0 | -- |
| `HPV77ComputationDAGPebbleCore` | 2,126 | 643 | 300 | 237 | 323 | 320 | 643 | 0 | -- |
| `HPV77SublinearPebbleStrategyCore` | 1,367 | 192 | 37 | 17 | 111 | 81 | 192 | 0 | -- |
| `HPV77TimeSpaceSimulationTheorem` | 1,087 | 229 | 50 | 28 | 153 | 76 | 226 | 3 | -- |
| `TimeVersusSpaceHPV77Atlas` | 434 | 79 | 21 | 21 | 32 | 47 | 79 | 0 | -- |
| `Fortune79SparseCoNPGraphCore` | 1,357 | 574 | 266 | 398 | 557 | 17 | 574 | 0 | -- |
| `Fortune79TreePruningCollapseCore` | 828 | 158 | 43 | 27 | 148 | 10 | 158 | 0 | -- |
| `Fortune79CoSparseImpliesPEqNPTheorem` | 1,451 | 321 | 144 | 126 | 304 | 17 | 321 | 0 | -- |
| `SparseCompleteSetsFortune79Atlas` | 317 | 14 | 7 | 2 | 8 | 6 | 14 | 0 | -- |
| `MS72RegexWithSquaringCore` | 2,314 | 272 | 272 | 165 | 233 | 39 | 272 | 0 | -- |
| `MS72ExpSpaceTableauEncodingCore` | 1,737 | 159 | 159 | 90 | 133 | 26 | 157 | 2 | -- |
| `MS72RegexSquaringExpSpaceTheorem` | 740 | 60 | 60 | 4 | 23 | 37 | 60 | 0 | -- |
| `RegexSquaringExpSpaceMS72Atlas` | 282 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | -- |

Across all 179 modules, all 176 core and theorem modules avoid legacy `InPoly*` abstractions completely (`AvoidBootstrapSpec` in `NearMaxCircuitAndLinearBounds` and the trivial `collapsedWorld` consistency witness in `Fortune79CoSparseImpliesPEqNPTheorem` are excluded); optional legacy `InPoly*` wrappers inside `InteractiveAlternationFL93Atlas` (`fl93_bridge_symmetric_alternation_kannan`, `InPolySigma3` in `fl93_bridge_grand_barrier_synthesis`, `InPolyS2P` in `fl93_interactive_alternation_atlas`), `OneVsTwoSidedErrorBF99Atlas` (`bf99_santhanam_ma1_bridge`, `InPolyMA_Advice1` in `one_vs_two_sided_error_bf99_atlas`), and `RegexSquaringExpSpaceMS72Atlas` (Bridge 4 `ms72_grand_complexity_atlas_bridge` L195 referencing superseded `KannanTheorem.InPolySigma3`) are explicitly excluded from our non-vacuous theorem claims, and none of the 144 v3--v17 modules references the excluded Babai--Fortnow--Nisan--Wigderson modules (covered in companion `average-case-meta-complexity-lean4`). The 343 `noncomputable` declarations (326 exported, 17 private) are:

- **Pillars 1--6 (35):** `UniformEPrMANearMaxBounds` (1: `polyExpPRG_of_hard_table_and_reconstruction` L2308); `MachineAlgebrizationBarrier` (2 exported: `neqSepOracle` L1562, `sepAlgOracle` L2428; 5 private stage helpers `neqStageStep` L1533, `neqStageState` L1555, `sepStageParams` L2138, `sepStageStep` L2392, `sepStageState` L2419); `AffineRelativizationBarrier` (2 exported: `symSepBoolOracle` L1915, `symSepOracle` L1922; 6 private stage helpers `symEvenParams` L860, `symOddParams` L1549, `symSepEvenStep` L1813, `symSepOddStep` L1840, `symSepStageStep` L1865, `symSepStageState` L1909); `AlgebraicNaturalProofsCore` (14 exported: `expToFinsupp` L399, `coeffVec` L423, `polyOfCoeffVec` L428, six `*.toMvPoly` interpreters for `ArithCirc`, `ArithDAG`, `Depth3ProdGate`, `LinearForm`, `Depth3SPS`, and `SetMultilinearCirc`, `partitionMatrix` L2178, `iterPDeriv` L2195, `diagProdPoly` L2513, `blockPartitionMatrix` L2741, `blockInnerProdPoly` L2904; 2 private `linearFormLeftHalf` L2785, `linearFormRightHalf` L2789); `AlgebraicNaturalProofsBarrier` (3: `setMultilinearRank_algNaturalProof` L89, `algNonZeroSet` L292, `algZeroSet` L298).
- **Pillars 7--13 (33):** `PippengerFischerObliviousTMCore` (1: `compileOCP` L793); `RandomSelfReducibilityCore` (5: `polyLineRestriction` L881, private `permLinePoly` L983, `litArith` L1076, `clauseArith` L1080, `threeCNFArith` L1084); `NisanZuckermanRLVsSpacePRG` (10: `nzStagePrime` L2469, `nzStageP` L2488, `nzStageSeedLen` L2505, `nzStage` L2519, `towerSeedLen` L3015, `towerOutLen` L3020, `nzTower` L3042, `nzPRGSeedLen` L3175, `nzPRG` L3180, `detEnumPRG` L3258); `RazborovApproxBarrierVsMonotoneEscape` (2: `unifOn` L262, `upModel` L872); `MethodOfApproximationsBarrierAtlas` (1: `rho` L73); `RazborovMatrixMeasureCore` (2: `maxLitRank` L984, `maxPosLitRank` L990); `RazborovMonotoneMatrixRankLB` (4: `CoverSystem.monoFn` L95, `escapeVarEquiv` L187, `escapeCoverSystem` L243, `monoEscapeFn` L255); `NOFThresholdSimulationCore` (1: `discOf` L234); `KrauseWaackVariationRankCore` (1: `signRank` L227); `KrauseWaackSymBottomGateCore` (4: `Depth2THRSymCircuit.eval` L592, `Depth2THRLitSymCircuit.eval` L609, `Depth2THRNearlySymCircuit.eval` L670, `Depth2THRModCircuit.eval` L700); `KrauseWaackExpDepth2LowerBounds` (2: private `forsterPotential` L348, `disjTHRLitSymCircuit` L2203).
- **Pillars 14--22 (112: 111 exported, 1 private):** `ForrelationQuantumQueryCore` (23: `forrCoordEquiv` L88, `hadamard` L210, `hadamardApply` L248, `forrelationReal` L320, `forrelation` L324, `forrelationSlice` L328, `forrelation2QueryState` L346, `applyH1Control` L388, `applyHnData` L420, `applyControlledHn` L432, `forrelation1QueryState` L459, `forrelation1QueryAcceptProb` L467, `forrelation1QueryRejectProb` L471, `uniformExpect` L737, `forrelation1QueryAlg` L1101, `amplifiedForrelationAlg` L1279, `rtEps` L2042, `rtM` L2045, `rtDelta` L2051, `stepZ` L2262, `stoppedWalk` L2782, `roundPMF` L3213, `forrPMF` L3255); `RazTalAC0FourierTailCore` (7: `fourierCoeff` L170, `fourierL1Level` L287, `multilinearExt` L420, `shiftCoordWeight` L463, `shiftRestrictPMF` L477, `ac0BadSet` L2371, `evalAC0OnForr` L3170); `RazTalOracleSeparationTheorem` (13: `compileRunDT` L316, `compileAlternating` L436, `chosenStageLen` L1009, `chosenStageSlice` L1026, `stageState` L1063, `razTalOracle` L1166, `razTalLang` L1197, `applyHadamard1` L1520, `applyCH0` L1553, `applyElemGate` L1575, `applyElemGates` L1609, `runElemCircuit` L1694, `elemAcceptProb` L1705); `KvMNWGeneratorForAMCore` (3: `lagCoef` L384, `lineCorrect` L388, `mle` L460); `WilliamsCompGraphToTreeEvalCore` (5: `encLabel` L315, `decLabel` L323, `encodeTree` L336, `williamsEval` L392, `williamsAccepts` L444); `BRSNewmanRationalSignCore` (3: `newmanPoly` L396, `brsNum` L400, `brsDen` L404); `BRSPPIntersectionClosureCore` (10: `GapTable.fprod` L315, `GapTable.fsum` L319, `GapTable.polyEvalG` L349, `GapTable.mvEvalG` L375, `GapTable.newmanG` L402, `GapTable.brsAG` L427, `GapTable.brsBG` L431, `GapTable.brsG` L443, `pm` L612, `numTrue` L811); `BRSRationalPTFAndMajPPTheorem` (1: `ltfPoly` L271); `FS11CoNPPolyCollapseAndPCPTheorem` (3: `fs11Advice` L213, `encodeCSP` L418, `pcpCompress` L458); `WilliamsAlternatingEliminationCore` (1: `ladder` L515); `PaturiMinskyPapertSymCore` (13: `approxDeg` L584, `univariateApproxDeg` L588, `exactDeg` L592, `ptfDeg` L606, `multilinearizeMonom` L610, `multilinearize` L673, `fallingPoly` L716, `symmetrizeMv` L915, `symmetrizeUni` L919, `liftUniPoly` L1051, `exactSymPoly` L1096, `exactMultilinearPoly` L1119, `forwardDiffStep` L1252); `PaturiMarkovChebyshevDegreeLB` (10: `gridPt` L89, `circleLift` L393, `cosEval` L2322, `cosMul` L2367, `cosPow` L2401, `toEvenSymPoly` L2423, `fejerCosSum` L2446, `paturiK0` L2794, `paturiM0` L2797, `paturiLowerConst` L2801); `PaturiSymmetricApproxDegreeTheorem` (3: `paturiUpperScale` L118, `paturiUpperConst` L123, private `gridTheta` L198); `DruckerMinimaxSymmetricDistCore` (3: `diracDist` L89, `bil` L113, `concealPayoff` L213); `DruckerStatisticalConcealingCore` (12: `push` L90, `diracChannel` L103, `prodDist` L130, `plantDist` L143, `mixChannel` L153, `tv` L189, `kl` L193, `entropy` L197, `offWeight` L390, `marg` L442, `coordInfo` L541, `condProdWeight` L547); `DruckerANDDistillationCollapseTheorem` (2: `plantCh` L153, `druckerGap` L159).
- **Pillars 23--24 (15, all exported):** `CKSAlternatingTimeVsSpaceCore` (1: `reachSet` L642); `CKSAPTimeEqPSPACETheorem` (5: `idx` L84, `encode` L87, `decode` L90, `encEdge` L112, `encGoal` L118); `PPSTBlockComputationDAGCore` (9: `NonCrossingLayer.prevOpt` L684, `PushdownDAG.toCompDAG` L741, `quotientActivePairs` L777, `leftExcLayer` L1120, `rightExcLayer` L1165, `blockCompGraph` L1282, `blockCompGraphDAG` L1292, `Anc` L1708, `trajPushdownDAG` L1914).
- **Pillars 25--42 (148: 147 exported, 1 private):** `BeigelTaruiModulusPolyCore` (1: `beigelTaruiPoly` L264); `BeigelTaruiTodaModElimCore` (4: `modPrimePowAmpPoly` L214, `absorbModPolyLayer` L445, `collapseModLayerChain` L546, `circuitBadCoins` L1326); `BeigelTaruiACCToSymPlusTheorem` (4: `acc0Defect_to_fasterThanBruteForceSAT` L1569, private `beigelTaruiAmplifyOverPoly` L1646, `beigelTaruiAmplifyModPoly` L1670, `beigelTarui_modPoly_to_admitsSymPlusBatchSAT` L1748); `BeigelPerceptronOrderDegreeCore` (2: `Perceptron.eval` L185, `subsetTerm` L336); `BeigelAC0PerceptronSwitchingCore` (1: `ThrOver.eval` L432); `BeigelOraclePNPvPPTheorem` (5: `chooseLen` L320, `chooseY` L329, `stage` L340, `stageLen` L349, `finalOracle` L403); `Cai89RandomOraclePSPACEvsPHTheorem` (8: `coin` L51, `oracleMeasure` L63, `goodThreshold` L229, `sliceSeq` L237, `cut` L256, `goodCount` L312, plus `DecidablePred` instances `instDecidablePredForallNatBoolCorr` on `Corr` L259 and `instDecidablePredForallNatBoolAllCorr` on `AllCorr` L264); `KOS04PeresHalfspaceNoiseCore` (5: `fourierCoeff` L234, `noiseStab` L388, `noiseSens` L393, `ltf` L531, `ltfStrict` L535); `KOS04IntersectionSpectralTailCore` (5: `thresholdOfHalfspaces` L76, `fourierTail` L132, `fourierLow` L137, `influence` L290, `totalInfluence` L294); `KOS04HalfspaceLearningAndPTFTheorem` (14: `errorRate` L86, `signHyp` L91, `lowDegPoly` L143, `sampleAvg` L174, `empCoeff` L281, `centeredTerm` L286, `newmanP` L696, `newmanNum` L699, `newmanDen` L702, `pmSign` L705, `marginR` L928, `numFn` L992, `denFn` L996, `thresholdPTF` L1036); `AllenderGoreSymPlusSimulationCore` (3 exported: `seedList` L791, `agCtx` L891, `intRoot` L1289); `AllenderGorePermanentUniformLBTheorem` (2 exported: `agCompositeSubexpSize` L76, `agPrimePowSubexpSize` L81); `BCKLS14CatalyticTC1CompilerCore` (5 exported: `thrPoly` L221, `layerCoeff` L729, `layerProg` L733, `compileLayers` L773, `compileTC` L818); `BCKLS14CatalyticSpaceTheorem` (1 exported: `reachSet` L423); `INW94SpectralExpanderCore` (10 exported: `avg` L70, `walk` L181, `density` L376, `edgeDensity` L379, `fhat` L537, `bias` L586, `instFintypeGF2` L770, `instDecEqGF2` L774, `gfFunctional` L788, `cubeExpander` L797); `INW94RecursiveGeneratorCore` (3 exported: `avgMat` L276, `edgeMat` L316, `pairGap` L508); `INW94ROBPAndNetworkFoolingTheorem` (10 exported: `genMat` L62, `uniMat` L67, `genAccept` L168, `uniAccept` L173, `seedEquiv` L250, `concreteTower` L257, `msgEquiv` L463, `procLayer` L467, `ChainNetwork.acceptSet` L481, `acceptingSeedCount` L536); `ExpanderSpacePRGINW94Atlas` (2 exported: `seedBitsEquiv` L146, `inwBitGen` L154); `AKS87ExpanderWalkHittingCore` (12 exported: `avg` L73, `nrm` L178, `walk` L246, `density` L383, `constrProb` L548, `walkProb` L599, `fhat` L800, `bias` L849, `instFintypeGF2` L1035, `instDecEqGF2` L1039, `gfFunctional` L1053, `cubeExpander` L1062); `AKS87ExpanderChernoffCore` (3 exported: `subsetProb` L237, `thresholdProb` L291, `deviationProb` L518); `AKS87RandomnessEfficientDerandTheorem` (11 exported: `ampOrRejectProb` L93, `ampMajErrProb` L188, `unifAccept` L330, `genAccept` L339, `mass` L403, `preMass` L408, `dist` L465, `massDev` L578, `devSum` L583, `tvDist` L588, `detSim` L804); `ExpanderWalkDerandAKS87Atlas` (4 exported: `aksSeedEquiv` L229, `aksBitGen` L235, `seedIndexEquiv` L310, `seedTable` L316); `BSSV03QuadraticFormDiscrepancyCore` (1 exported: `chr` L61); `BSSV03SuperlinearTimeSpaceLBTheorem` (2 exported: `denseGood` L215, `biasPar` L259); `RandomizedBPTimeSpaceBSSV03Atlas` (1 exported: `bilinPsi` L132); `FL93PublicCoinInteractiveCore` (1 exported: `AltTimeSpaceMachine.toAltGridMachine` L1168); `FL93IPToAlternatingSimCore` (21 exported: `lagrange1` L1408, `lagrangeGrid` L1459, `lde` L1483, `lineCoordPoly` L1518, `ldeLinePoly` L1531, `polyMsgEquiv` L1588, `decodePoly` L1594, `encodePoly` L1599, `SumCheckTower.val` L1662, `sepTower` L1681, `sumCheckPred` L1755, `layerLDE` L2021, `wiringAnd` L2026, `wiringOr` L2035, `layerSummand` L2048, `layerTermCoeff` L2156, `layerTermFactor` L2182, `layerSumCheckTower` L2246, `fl93LineCont` L2481, `fl93LayerPred` L2529, `fl93ArithVerifier` L2749); `FL93InteractiveAlternationTheorem` (1 exported: `unlinearizedPoly` L1121); `Ajtai05NonlinearBPLowerBoundTheorem` (1 exported: `subRank` L245); `HPV77TimeSpaceSimulationTheorem` (3 exported: `hpvShiftTrace` L465, `evalCandidateShift` L480, `simSpaceBounded` L538); `MS72ExpSpaceTableauEncodingCore` (2 exported: `nonAcceptRegex` L1279, `nonAcceptPlainRegex` L1635); `BSSV03EmbeddedRectangleCore`, `InteractiveAlternationFL93Atlas`, all four `Nisan94` modules, all four `BF99` modules, all four `Borodin77` modules, all four `KW85` modules, `Ajtai05BooleanBPCore`, `Ajtai05RamseyRectangleCore`, `BooleanBranchingProgramAjtai05Atlas`, `HPV77ComputationDAGPebbleCore`, `HPV77SublinearPebbleStrategyCore`, `TimeVersusSpaceHPV77Atlas`, all four `Fortune79` modules, `MS72RegexWithSquaringCore`, `MS72RegexSquaringExpSpaceTheorem`, and `RegexSquaringExpSpaceMS72Atlas` have `0` `noncomputable` declarations.

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 3 --- Binary-Indexed SAT and Uniform Clocked Oblivious Collapse (`OM`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 3.1 (`satWordBin` $\leftrightarrow$ `satWord` in `P` and `P/poly`) | `PNP/BinarySATCodecCore.lean`, `PNP/BinarySATCodecBridge.lean` | `satWordBin`, `inP_satWordBin_iff_inP_satWord`, `inPPoly_satWordBin_iff_inPPoly_satWord`, `eight_way_not_inP_binary_sat_equivalence` | L834 / L2984, L2991, L3416 | `[propext, Classical.choice, Quot.sound]` |
| Def. 3.2 (Uniform clocked oblivious hierarchy) | `PNP/UniformOMCollapseCore.lean` | `InBM_ONP`, `InBM_OMA`, `InBM_OM`, `InBM_PH` | L121, L163, L188, L324 | `#[]` |
| Thm. 3.3 (Inclusion lattice, `P/poly` ceiling, & ultimate collapse) | `PNP/UniformOMCollapse.lean` | `uniform_bm_om_inclusion_lattice`, `uniform_bm_ultimate_karp_lipton_collapse_to_OM`, `uniform_bm_om_synthesis` | L3269, L2266, L3451 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.4 (Zero-`LEM` constructive window dichotomy) | `PNP/UniformOMCollapse.lean` | `constructive_uniform_bm_om_window_dichotomy` | L3390 | `[propext, Classical.choice, Quot.sound]` |

### Section 4 --- Uniform Clocked `MA/1`, `E^{prMA}`, `Sigma_3^E`, and Kannan Alternation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (Clocked `MA/1` & `E^{prMA}/1` Santhanam lower bounds) | `PNP/UniformEPrMANearMaxSynth.lean` | `santhanam_inBM_ma_advice1_lower_bound`, `santhanam_inBM_expPrMA_advice1_lower_bound` | L2435, L2453 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (`KannanShamirBMRealizable`, easy-PSPACE `E^{prMA}`, `Sigma_3^E` near-max) | `PNP/UniformEPrMANearMaxSynth.lean`, `PNP/UniformEPrMANearMaxBounds.lean` | `kannanShamirBMRealizable_holds`, `easy_pspace_e_prma_near_max_lower_bound_unconditional`, `diagonalHardLang_inBM_sigma3Exp_near_max`, `b2NearMaxHardLang_inBM_sigma3Exp_near_max`, `uniform_eprma_and_exp_hierarchy_synthesis` | L1797, L1804 / L543, L1493, L2363 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (Conditional `B_2` PRG bootstrapping) | `PNP/UniformEPrMANearMaxBounds.lean` | `AvoidDistinguisherReconstruction`, `polyExpPRG_of_hard_table_and_reconstruction`, `near_max_b2_of_firstHard_and_reconstruction` | L2292, L2308, L2341 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.4 (Clocked alternation hierarchy & constructive Kannan ladder) | `PNP/ClockedAlternationSigma3.lean`, `PNP/ClockedAlternationKannan.lean` | `inBM_sigma3_circuit_lower_bound`, `inBM_s2p_kannan_circuit_lower_bound`, `inBM_o2p_kannan_double_neg_dichotomy`, `constructive_inBM_sigma2_kannan_io`, `constructive_inBM_sigma2_advice1_kannan` | L2252 / L1103, L1091, L2359, L2376 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Clocked `BinaryMachine` Gutfreund--Shaltiel--Ta-Shma SAT Refuters

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 5.1 (Clocked list and single-formula GST refuters) | `PNP/ClockedGSTListRefuter.lean`, `PNP/ClockedGSTRefuter.lean` | `gst_clocked_candidate_list_refuter`, `HasClockedSingleGSTRefuter`, `HasClockedListGSTRefuter` | L2865 / L1337, L1350 | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.2 (Nine-way `SAT ∉ P` clocked-refuter equivalences) | `PNP/ClockedGSTRefuter.lean` | `singleGSTRefuterProg_infinitely_often`, `not_inP_satWord_iff_clocked_single_gst_refuter`, `not_inP_satWord_iff_clocked_list_gst_refuter`, `upgraded_not_inP_satWord_equivalence` | L1280, L1399, L1421, L1445 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Machine-Grounded Aaronson--Wigderson Algebrization

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 6.1 (Fixed per-length prime MLE and clocked `AlgOracleMachine`) | `PNP/MachineAlgebrizationCore.lean` | `mleExtFixed`, `AlgOracleMachine`, `InAlgP`, `InAlgNP`, `InAlgCoNP`, `InAlgIP`, `InAlgPPoly` | L155, L487, L680, L687, L695, L711, L1217 | `#[]` |
| Thm. 6.2 (Algebrizing collapse & `NP^O`/`coNP^O` separations) | `PNP/MachineAlgebrizationBarrier.lean` | `machine_algebrizing_collapse_np_eq_p`, `machine_algebrizing_separation_np_not_in_ppoly_tilde`, `machine_algebrizing_separation_np_not_in_p_tilde`, `machine_algebrizing_separation_conp_not_in_ppoly_tilde` | L529, L2451, L2486, L2531 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 (Clocked `AlgOracleMachine` Sumcheck & three-barriers synthesis) | `PNP/MachineAlgebrizationBarrier.lean` | `sumcheck_algOracleMachine_algebrizes`, `machine_three_barriers_grand_synthesis` | L3194, L3394 | `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Symmetric Affine Relativization (`Aydinlioglu--Bach`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 7.1 (Affine oracles, canonical extension, & symmetric classes) | `PNP/AffineRelativizationCore.lean` | `IsAffineOracle`, `affineExt`, `extractBoolOracle`, `affineOracle_eq_affineExt`, `boolOracleAsAlg_not_isAffineOracle`, `affineExt_comp_affineLine_deg_le`, `affineExt_comp_affineMap`, `InSymP`, `InSymNP`, `InSymCoNP`, `InSymPPoly`, `InSymIP` | L81, L92, L97, L146, L175, L542, L1183, L1210, L1216, L1224, L1237, L1243 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Boolean-query machine filter & symmetric subsumption) | `PNP/AffineOracleMachines.lean` | `filterBoolQueryMachine`, `filterBoolQueryMachine_halted_iff`, `affine_relativization_subsumes_bgs_and_aw` | L191, L2478, L2598 | `[propext]` (`filterBoolQueryMachine`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Thm. 7.3 (Symmetric Sumcheck, collapse, dual separations, white-box evasion, & 6-barriers synthesis) | `PNP/AffineRelativizationBarrier.lean` | `sumcheck_holds_for_all_affine_oracles`, `exists_affine_oracle_np_eq_p`, `exists_affine_oracle_np_not_in_p_poly`, `exists_affine_oracle_conp_not_in_np`, `non_affine_whitebox_evades_affine_relativization`, `affine_relativization_six_barriers_synthesis` | L78, L480, L2097, L2111, L2266, L2319 | `[propext, Classical.choice, Quot.sound]` |

### Section 8 --- Coefficient-Space Algebraic Natural Proofs (`Forbes--Shpilka--Volk` / `GKSS`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 8.1 (Monomial indexing, Bird determinant DAG, rank LBs, & naturalization) | `PNP/AlgebraicNaturalProofsCore.lean` | `allBoundedExps`, `monomialDim`, `coeffVec`, `polyOfCoeffVec`, `birdDetDAG`, `setMultilinear_exp_lower_bound`, `homogeneous_depth3_exp_lower_bound`, `rankMethod_is_algebraic_natural_proof` | L82, L132, L423, L428, L1720, L2636, L3089, L3155 | `[propext]` (`allBoundedExps`, `birdDetDAG`); `[propext, Classical.choice, Quot.sound]` (bounds) |
| Thm. 8.2 (Algebraic natural proofs barrier, win--win dichotomy, `ZMod` density, sparse evasion, & 5-barriers synthesis) | `PNP/AlgebraicNaturalProofsBarrier.lean` | `AlgNaturalProof`, `SuccinctHittingSet`, `UniversalHittingSet`, `algebraic_natural_proofs_barrier`, `vp_algebraic_natural_proofs_barrier`, `alg_natural_proof_iff_no_universal_hitting_set`, `alg_natural_proof_or_finite_hitting_set_dichotomy`, `algNaturalProof_dense_over_zmod`, `algNaturalProof_implies_half_coeff_density`, `singleton_diagProd_useful_yet_evades_alg_natural_proof`, `five_barriers_p_vs_np_and_vp_synthesis` | L65, L106, L151, L168, L188, L199, L222, L347, L379, L444, L494 | `[propext, Classical.choice, Quot.sound]` |

### Section 9 --- Pippenger--Fischer Oblivious Simulation and `O(T log T)` Circuits

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Oblivious cell-program compiler and oblivious multi-tape machines | `PNP/PippengerFischerObliviousTMCore.lean` | `MultiTapeTM`, `IsOblivious`, `compileOCP`, `compileOCP_spec`, `obliviousTM_to_linear_size_circuit` | L901, L952, L793, L808, L1133 | `[]` (`MultiTapeTM`); `[propext]` (`IsOblivious`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Block-shift `O(T log T)` simulation | `PNP/PippengerFischerBlockShiftSimulation.lean` | `occInv_step`, `pfProg`, `pfProg_correct`, `pfProg_length_le` | L295, L627, L1669, L1725 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.1 (time-to-size theorem, converse, `P ⊆ P/poly`, atlas) | `PNP/PippengerFischerTLogTCircuitTheorem.lean`, `PNP/ObliviousTMCircuitPF79Atlas.lean` | `pippenger_fischer_oblivious_program_sim`, `pippenger_fischer_time_to_circuit_size`, `pippenger_fischer_time_family`, `tlogt_lt_sq`, `circuit_oblivious_roundtrip`, `encode_length_le`, `multitape_polytime_in_ppoly`, `pippenger_fischer_atlas` | L49, L64, L87, L109, L188, L92, L126, L176 | `[propext, Classical.choice, Quot.sound]` |

### Section 10 --- Feigenbaum--Fortnow Random Self-Reducibility and `PH` Collapse

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| RSR definitions and unconditional witnesses | `PNP/RandomSelfReducibilityCore.lean` | `IsNonAdaptiveRSR`, `IsPolyNonAdaptiveRSR`, `IsUniformMassNonAdaptiveRSR`, `rsrYesCount_eq_of_length_eq`, `inP_isUniformMassNonAdaptiveRSR`, `lengthInvariant_isExactNonAdaptiveRSR`, `parityWord_isUniformMass2RSR`, `low_degree_poly_line_rsr`, `lipton_permanent_rsr`, `arith_threeCNF_rsr`, `qr_zmod_prime_2rsr`, `dlog_cyclic_group_1rsr` | L99, L133, L139, L277, L359, L401, L717, L947, L1014, L1174, L1213, L1261 | `[propext, Classical.choice, Quot.sound]` |
| Chebyshev concentration and clocked AM protocol | `PNP/FeigenbaumFortnowAMProtocolCore.lean` | `chebyshev_bounded_block_tail`, `ffProtocolCheck`, `ffProtocol_soundness_completeness` | L374, L621, L1031 | `[propext]` (`ffProtocolCheck`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Thm. 10.1 (containments, collapse, contrapositive barriers, atlas) | `PNP/FeigenbaumFortnowAMProtocolCore.lean`, `PNP/FeigenbaumFortnowPHCollapseTheorem.lean`, `PNP/RandomSelfReducibilityAtlas.lean` | `feigenbaum_fortnow_rsr_in_AMPoly`, `feigenbaum_fortnow_rsr_in_coNPPoly`, `feigenbaum_fortnow_uniform_mass_in_AM`, `parityWord_neg_in_AM`, `satWord_isNPManyOneComplete`, `inBM_Sigma3_iff_inBM_SigmaP3`, `feigenbaum_fortnow_np_complete_rsr_collapses_ph`, `feigenbaum_fortnow_uniform_mass_collapses_ph_sigma2`, `ph_noncollapse_implies_no_np_complete_rsr`, `sigma3_ne_pi3_implies_satWord_not_rsr`, `random_self_reducibility_grand_atlas` | L1604, L1808, L1832, L2039, L125, L551, L794, L818, L839, L861, L211 | `[propext, Classical.choice, Quot.sound]` |

### Section 11 --- Nisan--Zuckerman Space-Bounded Pseudorandomness

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Finite distributions, TV distance, min-entropy, leftover hash lemma | `PNP/NisanZuckermanExtractorCore.lean` | `Dist`, `tvDist`, `tvDist_mapDist_le`, `minEntropy_conditioning_bounded_side`, `toeplitzHash_isTwoUniversal`, `toeplitzHash_lhl`, `kWisePolyHash_uniform_on_tuples` | L81, L505, L651, L1011, L1499, L1683, L1914 | `[propext, Classical.choice, Quot.sound]` |
| Subsampling, block-source extraction, ROBP recycling | `PNP/NisanZuckermanBlockSourcePRG.lean` | `kWise_subsample_minEntropy`, `nzBlockExtAlgStrong_tvDist`, `ROBP`, `nzBlockAlgRecycling_fools_robp` | L1709, L2128, L2839, L3446 | `[]` (`ROBP`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Thm. 11.1 (composition, Nisan, Nisan--Zuckerman, derandomization, bridges, atlas) | `PNP/NisanZuckermanRLVsSpacePRG.lean`, `PNP/SpaceBoundedPRGNisanZuckermanAtlas.lean` | `robp_compose_fooling_le`, `nisanPRG_fools_robp`, `nisanPRG_explicit_param`, `nzPRG`, `nzPRG_poly_stretch`, `bptisp_linear_randomness_sim`, `rl_linear_randomness_sim`, `nisan_deterministic_space_sim`, `inL_implies_randSpaceStep`, `nzPRG_hits_natural_property`, `rk1Pred_not_in_small_ROBP_if_prg_computable`, `space_bounded_prg_nisan_zuckerman_grand_atlas` | L1048, L1767, L2239, L3180, L3189, L3308, L3329, L3389, L597, L501, L610, L862 | `[propext, Classical.choice, Quot.sound]` |

### Section 12 --- Razborov's Limits of the Method of Approximations

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Approximation models and soundness | `PNP/RazborovApproximationModelCore.lean` | `ApproxModel`, `approx_method_lower_bound`, `approx_method_distributional_lower_bound` | L85, L383, L490 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 12.1 (distributional and covering barriers, monotone escape, atlas) | `PNP/RazborovSymmetricAndArbitraryBarrier.lean`, `PNP/RazborovApproxBarrierVsMonotoneEscape.lean`, `PNP/MethodOfApproximationsBarrierAtlas.lean` | `approxDist_almostSubmodular`, `almostSubmodular_le`, `razborov_1989_distributional_barrier`, `razborov_1989_symmetric_distributional_barrier`, `distCertifies_lt`, `exists_mixed_strategy`, `razborov_1989_method_of_approx_quadratic_barrier`, `exact_model_collapse`, `exists_heavy_error_set`, `monotone_escape`, `monotone_clique_superpoly_vs_nonmonotone_quadratic`, `rho`, `rho_le_size`, `rho_le_quadratic`, `literalModel_meetErr_univ`, `method_of_approximations_barrier_atlas` | L556, L523, L587, L607, L643, L219, L780, L813, L828, L907, L933, L73, L90, L96, L131, L144 | `[propext, Classical.choice, Quot.sound]` |

### Section 13 --- Razborov's Matrix-Rank Barrier

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| KW partitions, rank submodularity, matrix-rank formula bounds | `PNP/RazborovMatrixMeasureCore.lean` | `formula_kw_partition`, `razborov_matrix_rank_submodular`, `razborov_matrix_rank_lb`, `razborov_monotone_matrix_rank_lb`, `razborov_monotone_span_cover_lb` | L421, L847, L1081, L1094, L1161 | `[propext]` (`formula_kw_partition`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Thm. 13.1 (submodular and matrix-rank `4n` barriers, parity tightness, Khrapchenko) | `PNP/RazborovLinearBarrierTheorem.lean` | `razborov_submodular_le_4n`, `razborov_1990_matrix_rank_barrier`, `razborov_barrier_tight_parity_2n`, `khrapchenko_parity_quad_lb`, `khrapchenko_not_submodular` | L470, L581, L936, L1309, L1367 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 13.1 (monotone escape and atlases) | `PNP/RazborovMonotoneMatrixRankLB.lean`, `PNP/MatrixRankBarrierAtlas.lean` | `CoverSystem`, `escapeMat`, `escapeMat_maxPosLitRank_le_one`, `escapeMat_rank_ge`, `monotone_escapes_razborov_4n_barrier_concrete`, `monotone_superpoly_formula_lb_via_matrix_rank`, `monotone_superpoly_span_cover_lb`, `monotone_escape_forces_negated_literal_blowup`, `razborov_matrix_rank_barrier_grand_atlas`, `razborov_matrix_rank_barrier_grand_atlas_with_peano_context` | L77, L145, L344, L481, L510, L643, L671, L696, L424, L435 | `[]` (`CoverSystem`); `[propext, Quot.sound]` (`escapeMat`); `[propext, Classical.choice, Quot.sound]` (rest) |

### Section 14 --- Depth-3 Threshold Circuits (Håstad--Goldmann, Razborov--Wigderson)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Circuit model and `GIP` upper bounds | `PNP/Depth3ThresholdCircuitCore.lean` | `Depth3Circuit`, `gipSymCircuit_computes`, `gipMajCircuit_computes`, `rwFormulaSize_le` | L130, L291, L354, L403 | `[]` (`Depth3Circuit`); `[propext, Quot.sound]` (`rwFormulaSize_le`); `[propext, Classical.choice, Quot.sound]` (rest) |
| NOF simulation, discriminator, small-fan-in bound | `PNP/NOFThresholdSimulationCore.lean` | `and_small_is_nof_cylinder`, `sym_blind_nof_protocol`, `threshold_discriminator`, `thr_sym_blind_gip_lb`, `maj_sym_and_gip_lb` | L127, L175, L316, L428, L486 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 14.1 and Fig. 4 (restriction argument and `N^{Ω(log N)}` bound, atlas) | `PNP/RazborovWigdersonDepth3ThresholdLB.lean`, `PNP/Depth3ThresholdRW93Atlas.lean` | `rwFn_restrictEmbed`, `exists_good_restriction`, `rw_depth3_lb`, `rw_quasipoly_lb`, `rw_quasipoly_lb_log`, `rw_depth3_lb_log_weight`, `depth3_threshold_rw93_grand_atlas` | L109, L377, L413, L454, L535, L64, L136 | `[propext, Classical.choice, Quot.sound]` |

### Section 15 --- Krause--Waack Variation Ranks and Depth-2 Threshold Circuits

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Sign rank, variation rank, Cover--Schläfli counting | `PNP/KrauseWaackVariationRankCore.lean` | `hasSignRank_thr_of_matRank`, `card_vec_seqVariation_le`, `hasSignRank_le_orderVar_add_one`, `cover_schlafli_central_bound`, `cover_schlafli_affine_bound`, `thr_gateCount_lb_of_signRank` | L308, L547, L812, L1170, L1353, L1638 | `[propext, Classical.choice, Quot.sound]` |
| Symmetric, modular, and nearly symmetric bottom-gate compression | `PNP/KrauseWaackSymBottomGateCore.lean` | `symGate_matRank_le`, `modGate_matRank_le`, `kw95_thr_sym_signRank_le`, `kw95_modP_sym_fpRank_le` | L342, L389, L630, L915 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 15.1 (Forster bound, inner-product bound, separations, atlas) | `PNP/KrauseWaackExpDepth2LowerBounds.lean`, `PNP/VariationRankDepth2ThresholdAtlas.lean` | `forster_radial_isotropy`, `forster_signRank_lb`, `ip2Mat_signRank_lb`, `sep_mod2_and2_vs_thr_sym`, `sep_tc0_depth3_vs_thr_sym`, `sep_thr_sym_vs_modP_sym`, `kw95_headline_separations`, `variation_rank_depth2_threshold_grand_atlas` | L1128, L1380, L1972, L2310, L2326, L2344, L314, L352 | `[propext, Classical.choice, Quot.sound]` |

### Section 16 --- Ogiwara--Watanabe Bounded Truth-Table Reductions to Sparse Sets

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Sparse/tally sets, `btt` reductions, left set `leftSatWord` | `PNP/OgiwaraWatanabeLeftSetCore.lean` | `IsSparse`, `IsTally`, `ManyOneReduces`, `BTTReduces`, `BoundedTTReduces`, `DisjunctiveBTTReduces`, `ConjunctiveBTTReduces`, `bvLe`, `bvMid`, `bvSucc`, `leftSatWord` | L73, L78, L152, L193, L198, L202, L208, L450, L492, L580, L1044 | `[propext, Classical.choice, Quot.sound]` |
| Recursive `k`-level tree pruning | `PNP/OgiwaraWatanabeTreePruningCore.lean` | `owPruneToBound`, `owPruneIntervals`, `owPruneIntervals_spec` | L1638, L1802, L1808 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 16.1 (OW91 collapse, Mahaney, Fortune, `P/poly` & GST contrast, atlas) | `PNP/OgiwaraWatanabePeqNPTheorem.lean`, `PNP/BoundedTruthTableSparseOW91Atlas.lean` | `owSatSolver_eq_satWord`, `ogiwara_watanabe_ktt_sparse_implies_inP_satWord`, `ogiwara_watanabe_btt_sparse_implies_p_eq_np`, `ogiwara_watanabe_np_hard_btt_sparse_implies_p_eq_np`, `mahaney_manyOne_sparse_implies_p_eq_np`, `fortune_coManyOne_sparse_implies_p_eq_np`, `mahaney_tally_implies_p_eq_np`, `disjunctive_btt_sparse_implies_p_eq_np`, `conjunctive_btt_sparse_implies_p_eq_np`, `owBound_le_poly`, `isSparse_implies_inPPoly`, `classical_sparse_btt_corollaries`, `gst_refuter_implies_no_btt_sparse_for_sat`, `karp_lipton_vs_ow91_sparse_contrast`, `bounded_truth_table_sparse_ow91_atlas` | L3197, L3293, L3335, L3343, L3353, L3359, L3366, L3373, L3380, L3394 / L660, L694, L726, L740, L768 | `[propext, Classical.choice, Quot.sound]` |

### Section 17 --- Raz--Tal Oracle Separation of `BQP` and `PH`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Quantum Forrelation & discrete truncated walk distribution | `PNP/ForrelationQuantumQueryCore.lean` | `hadamardApply`, `forrelation`, `quantum_forrelation_amplitude_eq`, `forrelation1QueryAlg`, `forrelation1QueryAcceptProb_eq`, `amplifiedForrelationAlg`, `stoppedWalk`, `roundPMF`, `forrPMF` | L248, L324, L359, L1101, L576, L1279, L2782, L3213, L3255 | `[propext, Classical.choice, Quot.sound]` |
| `AC^0` level-2 Fourier tail & fooling Forrelation | `PNP/RazTalAC0FourierTailCore.lean` | `fourierCoeff`, `fourierL1Level`, `ac0_multi_round_switching`, `ac0_fourier_l1_level2_bound`, `raztal_ac0_fooling_forrelation`, `exists_forrelation_promise_counterexample` | L170, L287, L2421, L3019, L3178, L3208 | `[propext, Classical.choice, Quot.sound]` |
| Fig. 6 & Thm. 17.1 (`Primrec`-uniform `InBQPA`, triple non-vacuity, full separation, atlas) | `PNP/RazTalOracleSeparationTheorem.lean`, `PNP/OracleSeparationBQPPHAtlas.lean` | `InPHA`, `compileAlternating`, `razTalOracle`, `razTalLang`, `razTalLang_not_inPHA`, `ElemQuantumCircuit`, `InBQPA`, `inBQPA_nonvacuous_unary`, `inBQPA_nonvacuous`, `elemQuantumCircuit_nonuniform_nonvacuous`, `razTalElemCircuit`, `razTalLang_inBQPA`, `raz_tal_oracle_separation_bqp_not_in_ph`, `raz_tal_oracle_separation_full`, `oracle_separation_bqp_ph_grand_atlas` | L133, L436, L1166, L1197, L1203, L1341, L1732, L1748, L1803, L1882, L2835, L3411, L3475, L3480 / L186 | `[propext, Classical.choice, Quot.sound]` |

### Section 18 --- Klivans--van Melkebeek Derandomization of `AM` via Oracle Circuits

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Oracle circuits, relativized next-bit predictor, `CSAT` simulation | `PNP/KvMOracleCircuitHardnessCore.lean` | `OCircuit`, `compose_eval`, `FoolsOracleCircuits`, `AvgHardForOracle`, `relativized_yao_next_bit_predictor`, `CSAT`, `existential_verifier_is_sat_oracle_circuit`, `sv_circuit_to_sat_oracle_circuit` | L131, L307, L604, L610, L745, L855, L922, L986 | `[propext, Classical.choice, Quot.sound]` |
| Relativized NW generator & local line self-correction | `PNP/KvMNWGeneratorForAMCore.lean` | `relativized_nw_generator_fools_oracle_circuits`, `kvm_nw_prg_security`, `kvm_relativized_lde_and_local_correction` | L340, L352, L513 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 18.1 (`AM`/`MA`/`BPP` derandomization, finite dichotomy, atlas) | `PNP/KvMAMDerandomizationAndGNICollapse.lean`, `PNP/AMDerandomizationKvM02Atlas.lean` | `kvm_sat_oracle_prg_derandomizes_am`, `kvm_exp_oracle_hardness_implies_am_eq_np`, `kvm_am_seed_np_or_small_sat_circuit`, `kvm_circuit_ma_derandomization`, `kvm_prg_derandomizes_bpp`, `kvm_relativized_bpp_and_sigma_k_derand`, `trivial_generator_seed_np`, `kvm_published_companions`, `kvm02_atlas` | L233, L276, L292, L368, L387, L411 / L145, L155, L168 | `[propext, Classical.choice, Quot.sound]` |

### Section 19 --- Williams (2025) Simulating Time in Square-Root Space

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Block-respecting computation graphs & description bits | `PNP/WilliamsBlockRespectingTMCore.lean` | `block_respecting_two_adj`, `compGraph_indeg_le`, `compGraph_acyclic`, `compGraph_bits_le` | L293, L518, L529, L591 | `[propext, Classical.choice, Quot.sound]` |
| Self-verifying `TreeEval` reduction & catalytic evaluation | `PNP/WilliamsCompGraphToTreeEvalCore.lean` | `compGraph_treeEval_sound_and_complete`, `williams_catalytic_root_bit`, `williamsEval_eq`, `williamsAccepts_eq` | L287, L356, L401, L451 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 19.1 (packed/unpacked bounds, HPV comparison, pebbling contrast, atlas) | `PNP/WilliamsSqrtSpaceSimulationTheorem.lean`, `PNP/SqrtSpaceTimeSimulationRW25Atlas.lean` | `williams_time_to_space_tradeoff`, `williams_dtime_subset_sqrt_space`, `williams_sqrt_space_unpacked`, `williams_beats_hpv_t_over_log_t`, `williams_beats_hpv_explicit`, `unpacked_beats_hpv_t_over_log_t`, `williams_treeEval_register_bridge`, `pebbling_williams_tree_linear`, `williams_sqrt_space_atlas`, `identityTM`, `identityTM_williams_nonvacuous` | L374, L458, L478, L560, L567, L578, L606, L633 / L164, L187, L205 | `[propext, Classical.choice, Quot.sound]` |

### Section 20 --- Beigel--Reingold--Spielman `PP` Closure

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Newman rational sign approximation & combiner `brsH` | `PNP/BRSNewmanRationalSignCore.lean` | `brsH`, `newman_ratio`, `brs_err_bound`, `brsH_sign`, `rational_vs_polynomial_sign_separation` | L95, L195, L238, L274, L691 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 20.1 (`GapTable`, `PPWith` closure, PTF composition, Toda amplification, atlas) | `PNP/BRSPPIntersectionClosureCore.lean`, `PNP/BRSRationalPTFAndMajPPTheorem.lean`, `PNP/PPClosureBeigelReingoldSpielmanAtlas.lean` | `CountTable`, `GapTable`, `PPWith`, `ppWith_majority_form`, `pp_threshold`, `pp_compl`, `pp_and_k`, `pp_maj_k`, `pp_boolean_combination`, `pp_inter`, `pp_union`, `IsPTF`, `ptf_threshold_compose`, `and_two_ltf_isPTF`, `depth3_and_sign`, `toda_gap_amplification`, `brs_atlas` | L62, L138, L493, L541, L628, L653, L720, L816, L849, L898, L912 / L74, L162, L308 / L123, L146, L208 | `[propext, Classical.choice, Quot.sound]` |

### Section 21 --- Fortnow--Santhanam Infeasibility of Instance Compression and Succinct PCPs

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Compression definitions & greedy cover | `PNP/FS11InstanceCompressionCore.lean`, `PNP/FS11ORDistillationCoverCore.lean` | `HasPolyORDistillation`, `HasPolyANDDistillation`, `IsCompression`, `IsKernelization`, `IsORComposition`, `greedy_cover`, `greedy_cover_all`, `orDistillation_coNPPoly_certificate` | L233, L238, L424, L436, L442 / L120, L171, L315 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 21.1 (`coNP/poly`, kernels, succinct PCPs, Yap collapse, atlas) | `PNP/FS11CoNPPolyCollapseAndPCPTheorem.lean`, `PNP/InstanceCompressionFS11Atlas.lean` | `hasPolyORDistillation_implies_inCoNPPoly`, `hasPolyANDDistillation_implies_inNPPoly`, `orComposition_compression_implies_inCoNPPoly`, `orComposition_kernel_implies_inCoNPPoly`, `SuccinctPCP`, `succinctPCP_implies_inCoNPPoly`, `satWord_succinctPCP_sigma3_iff_pi3`, `fs11Atlas`, `no_polyORDistillation_satWord`, `no_poly_kernel_satWord`, `no_succinctPCP_satWord`, `advice_collapse_ladder` | L283, L304, L312, L319, L373, L507, L518 / L95, L109, L125, L148, L164 | `[propext, Classical.choice, Quot.sound]` |

### Section 22 --- Williams (2006) Inductive Time--Space Lower Bounds for Satisfiability

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Inductive speedup, divide-and-conquer, Chebyshev ladder | `PNP/WilliamsInductiveSpeedupCore.lean`, `PNP/WilliamsAlternatingEliminationCore.lean` | `AltSystem`, `machine_divide_and_conquer`, `machine_two_level_split`, `fortnow_contradiction`, `not_satInTISP_of_cubic`, `ladder`, `ladder_two`, `ladder_strictMono`, `ladder_tendsto_two` | L110, L208, L221, L240 / L300, L515, L518, L522, L546 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 22.1 (`2 cos(pi/7)` LB, space & `Sigma_2` extensions, `c = 2` barrier, atlas) | `PNP/WilliamsCosPi7SATTimeSpaceLB.lean`, `PNP/InductiveTimeSpaceRW06Atlas.lean` | `sat_not_in_tisp_nine_fifths`, `sat_not_in_tisp_18019`, `sat_not_in_tisp_of_lt_two_cos`, `family_stops_at_two_cos`, `barrierSystem`, `quadratic_barrier`, `space_golden_contradiction`, `sigma2_sat_contradiction`, `both_frameworks_stop_at_two`, `pillar_catalytic_contrast`, `williams_inductive_time_space_atlas` | L62, L67, L74, L100, L193, L215, L390, L488, L535 / L163, L181 | `[propext, Classical.choice, Quot.sound]` |

### Section 23 --- Paturi (1992) Tight Approximate Degree of Symmetric Boolean Functions

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Minsky--Papert symmetrization & exact degree `n` | `PNP/PaturiMinskyPapertSymCore.lean` | `jumpRadius`, `paturiGamma`, `two_mul_jumpMargin_add`, `approxDeg`, `exactDeg`, `ptfDeg`, `minsky_papert_symmetrization`, `approxDeg_eq_univariateApproxDeg`, `exactDeg_or`, `exactDeg_parity` | L304, L309, L314, L584, L592, L606, L930, L1214, L1492, L1528 | `[propext, Classical.choice, Quot.sound]` |
| Bernstein, Markov brothers, Coppersmith--Rivlin lower bound | `PNP/PaturiMarkovChebyshevDegreeLB.lean` | `bernstein_deriv_bound`, `markov_brothers_bound`, `iterated_markov_bound`, `coppersmith_rivlin_discrete_sup_bound`, `paturi_symmetric_lower_bound` | L930, L1029, L1366, L2231, L3467 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 23.1 (Fejér upper bound, tight `Theta`, canonical functions, circuit bridges, atlas) | `PNP/PaturiSymmetricApproxDegreeTheorem.lean`, `PNP/SymmetricApproxDegreePaturi92Atlas.lean` | `paturi_approxDeg_upper_bound`, `paturi_symmetric_approxDeg_theta`, `orBoolFn_approxDeg_theta`, `andBoolFn_approxDeg_theta`, `thresholdBoolFn_approxDeg_theta`, `exactBoolFn_approxDeg_theta`, `majorityBoolFn_approxDeg_theta`, `paturi_approx_vs_threshold_deg_contrast`, `paturi_1992_symmetric_approx_degree_atlas`, `parity_circuit_vs_approx_deg_bridge`, `williams_f2_exact_vs_paturi_real_approx_bridge`, `grand_paturi_circuit_and_prf_frontier_synthesis` | L875, L900, L911, L929, L949, L989, L1021, L1057 / L239, L321, L350, L378 | `[propext, Classical.choice, Quot.sound]` |

### Section 24 --- Drucker (2015) Minimax Statistical Concealing and `AND`-Distillation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Finite channels, `TV^2 <= KL`, mutual-information budget, concealing lemma | `PNP/DruckerStatisticalConcealingCore.lean` | `IsDist`, `IsChannel`, `tv`, `kl`, `entropy`, `tv_sq_le_kl`, `sum_info_le_entropy`, `drucker_concealing_lemma` | L58, L86, L189, L193, L197, L339, L669, L716 | `[propext, Classical.choice, Quot.sound]` |
| Finite von Neumann minimax & universal concealing law `P*` | `PNP/DruckerMinimaxSymmetricDistCore.lean` | `finite_minimax`, `drucker_universal_concealing_dist`, `drucker_universal_concealing_quarter` | L152, L294, L338 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 24.1 (`AND`/`OR` statistical gap, conditional collapse bridge, atlas) | `PNP/DruckerANDDistillationCollapseTheorem.lean`, `PNP/ANDDistillationDrucker15Atlas.lean` | `druckerGap`, `drucker_and_gap_quarter`, `drucker_or_gap_quarter`, `drucker_and_collapse_of_coAM`, `druckerAtlas_holds`, `drucker_det_and_collapse` | L159, L263, L300, L419 / L131, L187 | `[propext, Classical.choice, Quot.sound]` |

### Section 25 --- Chandra--Kozen--Stockmeyer (1981) Alternation and Time--Space Class Identities

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Alternating machines, duality, embeddings, complement closure | `PNP/CKSAlternatingTMCore.lean` | `Mode`, `ATM`, `ATM.eval`, `ATM.Accepts`, `ATM.eval_dual`, `TapeATM`, `ATIME`, `ASPACE`, `dtime_subset_ntime`, `ntime_subset_atime`, `dspace_subset_nspace`, `nspace_subset_aspace`, `atime_compl_iff`, `aspace_compl_iff` | L50, L87, L101, L174, L327, L597, L751, L766, L782, L787, L796, L802, L819, L830 | `[propext]` (`ATM.eval_dual`); `[propext, Classical.choice, Quot.sound]` (class inclusions & complement) |
| Four CKS time--space simulations | `PNP/CKSAlternatingTimeVsSpaceCore.lean` | `dfsEval`, `dfsEval_eq_eval`, `dfs_calls_bound`, `tape_atime_dfs`, `savitchATM`, `savitch_eval_iff`, `nspace_subset_atime_sq`, `accepts_iff_mem_fixpoint`, `tape_aspace_fixpoint`, `LocalTableau`, `tableauATM`, `tableau_eval_iff`, `tableau_space_bound`, `DTM1` | L91, L152, L199, L224, L710, L861, L912, L356, L522, L935, L987, L1001, L1161, L1185 | `[propext, Quot.sound]` (`dfsEval_eq_eval`, `tape_atime_dfs`, `tableau_eval_iff`); `[propext, Classical.choice, Quot.sound]` (Savitch & fixpoint) |
| Thm. 25.1 (Two-way identities, bounded alternation, `TQBF`/`CVP`, published bridges, atlas) | `PNP/CKSAPTimeEqPSPACETheorem.lean`, `PNP/AlternationCKS81Atlas.lean` | `accepts_iff_savitch`, `tape_nspace_savitch`, `aptime_pspace_simulations`, `alogspace_p_simulations`, `apspace_exptime_simulations`, `sigmaATM_eval`, `sigma_in_dspace`, `qbfATM_eval`, `cvpATM_eval`, `qbfWord_eq_qbfATM`, `gqbfATM_eval`, `gqbf_in_dspace`, `bmDTM`, `reach_of_stepNSpace`, `bm_dfs`, `PNeqPSPACE`, `ALogSpaceNeqAPTime`, `cks81_atlas`, `cks81_identities` | L154, L182, L319, L587, L614, L896, L978, L353, L694 / L58, L124, L198, L218, L238, L261, L275, L279, L293, L324 | `[propext]` (`qbfATM_eval`); `[propext, Classical.choice, Quot.sound]` (identities & atlas) |

### Section 26 --- Paul--Pippenger--Szemerédi--Trotter (1983) `DTIME(n) ⊊ NTIME(n)`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Valiant depth reduction, black pebbling, pushdown block graphs, `Σ_4` game | `PNP/PPSTBlockComputationDAGCore.lean` | `CompDAG`, `compDAG_valiant_depth_reduction`, `compDAG_valiant_black_pebbling_ub`, `PushdownDAG`, `noncrossing_quotient_card_le`, `DetMultiTapeTM`, `blockCompGraph_is_pushdownDAG`, `blockCompGraph_phase_determinism`, `IsSegregator`, `HasPushdownSegregator`, `segregator_sigma4_sound_complete` | L64, L157, L367, L716, L806, L901, L1298, L1612, L1781, L1865, L2046 | `[propext, Classical.choice, Quot.sound]` |
| Linear pairing, `logStar` divergence, alternation collapse, padding, `Σ_4` speedup | `PNP/PPSTSigma4TimeSpeedupCore.lean` | `encodePair`, `decodePair`, `InDTIME`, `InNTIME`, `InSigmaTime`, `logStar_unbounded`, `TimeConstructible`, `dtime_eq_ntime_collapses_sigma_k_linear`, `dtime_eq_ntime_collapses_sigma_k`, `padding_dtime_eq_ntime_lifts`, `HasPPSTSigma4Machine`, `ppst_sigma4_time_speedup`, `ppst_sigma4_linear_speedup` | L72, L86, L1903, L2063, L2057, L2255, L2262, L3300, L3320, L3331, L3344, L3369, L3409 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 26.1 (BGW traces, sharp `ω(1)` diagonalization, linear & weakly-superlinear separations, published bridges, atlas) | `PNP/PPSTLinearTimeSeparationTheorem.lean`, `PNP/LinearTimeDetVsNondetPPST83Atlas.lean` | `BGWStep`, `bgwTraceExtract_length`, `bgwTraceValid_iff_accepts`, `HasLinearUniversalNTIME`, `inNTIME_mono_of_id`, `sharp_dtime_hierarchy_of_linear_universal`, `sharp_linear_dtime_hierarchy`, `ppst_1983_dtime_ne_ntime`, `ppst_1983_dtime_ne_ntime_of_logStar_rate`, `dtime_t_eq_ntime_t_collapses_sigma_k_linear`, `ppst_1983_weakly_superlinear_separation`, `ppst_pillar1_dag_and_segregator_game`, `ppst_pillar2_speedup_and_padding_collapse`, `ppst_pillar3_bgw_diagonalization_and_separation`, `ppst_pillar4_published_repo_bridges`, `ppst_1983_four_pillar_atlas` | L62, L147, L261, L349, L375, L488, L570, L585, L609, L642, L667 / L71, L101, L127, L167, L217 | `[propext, Quot.sound]` (`bgwTraceValid_iff_accepts`); `[propext, Classical.choice, Quot.sound]` (separations & atlas) |

### Section 27 --- Beigel--Tarui (1994) `ACC^0[m] ⊆ SYM^+`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Exact degree-`(2k - 1)` modulus-amplifying polynomials & probabilistic gates | `PNP/BeigelTaruiModulusPolyCore.lean` | `beigelTaruiPoly` (NC), `beigelTaruiPoly_natDegree_eq`, `beigelTaruiPoly_l1Norm_le`, `beigelTaruiPoly_modEq_zero`, `beigelTaruiPoly_modEq_one`, `probOrPoly_error_count` | L264, L487, L703, L337, L345, L1548 | `[propext, Classical.choice, Quot.sound]` |
| Prime-power Lucas `MOD_{p^e}`, composite factorization, layer absorption, & Adleman derandomization | `PNP/BeigelTaruiTodaModElimCore.lean` | `prime_pow_dvd_iff_forall_choose`, `modPrimePowPoly`, `primePowerFactors_spec`, `absorbModPolyLayer_spec`, `collapseModLayerChain_eval`, `adleman_multi_trial_derandomize`, `multiACC0_to_symOverPoly`, `multiACC0_primePow_to_symOverPoly` | L76, L140, L247, L473, L554, L807, L2787, L2925 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 27.1 (`ACC^0[m] ⊆ SYM^+`, sharp prime-power, `SYM ∘ ACC^0`, fast-zeta SAT, atlas; legacy `WilliamsComplexitySystem` wrappers excluded) | `PNP/BeigelTaruiACCToSymPlusTheorem.lean`, `PNP/ACCSymPlusBeigelTarui94Atlas.lean` | `symOverPolyToSymPlus`, `beigelTarui_acc0_subset_symPlus`, `beigelTarui_acc0_primePow_subset_symPlus`, `beigelTarui_sym_acc0_subset_symPlus`, `beigelTarui_maj_acc0_subset_symPlus`, `acc0_fastZeta_sat_decider` / `mod6_acc0_in_symPlus`, `ac0_subset_acc0_subset_symPlus`, `parity_ac0_vs_symPlus_separation`, `beigelTarui94_atlas` | L280, L479, L552, L995, L1077, L1446 / L117, L170, L202, L364 | `[propext, Classical.choice, Quot.sound]` |

### Section 28 --- Beigel (1994) Perceptrons, `PP`, and the Polynomial Hierarchy

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Perceptron order = threshold degree, Minsky--Papert `AND_m ∘ OR_{4m^2}`, `PARITY_n`, & `OMB_n` weight-order LB | `PNP/BeigelPerceptronOrderDegreeCore.lean` | `perceptron_iff_hasThresholdDegLe`, `perceptron_iff_intPerceptron`, `minskyPapert_group_symmetrize`, `mpAndOr_perceptron_order_lb`, `parity_exact_perceptron_order`, `omb_order1_weight_lb`, `beigel_omb_intPerceptron_weight_lb` | L409, L540, L734, L1004, L1148, L1597, L2050 | `[propext, Classical.choice, Quot.sound]` |
| `PP^A` machine-to-perceptron compilation, `THR ∘ AC^0`, & `OMB` binary search | `PNP/BeigelAC0PerceptronSwitchingCore.lean` | `ppTree_to_perceptron`, `ppTree_omb_paths_lb`, `ppFuel_to_perceptron`, `ppFuel_omb_paths_lb`, `thrOver_signRep`, `ombSearchTree_outcome` | L214, L242, L401, L410, L437, L660 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 28.1 (Oracle separation `P^{NP^A} ⊄ PP^A`, non-relativizing barrier, & atlas) | `PNP/BeigelOraclePNPvPPTheorem.lean`, `PNP/PerceptronsPPOracleBeigel94Atlas.lean` | `lomb_in_PNP`, `diag_stage`, `beigel_oracle_separation`, `no_relativizing_PNP_in_PP` / `beigel94_atlas` | L95, L196, L422, L444 / L188 | `[propext, Classical.choice, Quot.sound]` |

### Section 29 --- Cai (1989) Random-Oracle Separation of `PSPACE` from `PH`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Average-case `AC^0` parity `≤ 7/8` correlation & formula compiler | `PNP/Cai89AC0ParityCorrelationCore.lean` | `ac0_parity_agreement_bound`, `cai89_ac0_parity_correlation`, `restriction_constant_agreement_half`, `Fml.toCircuit_eval`, `fml_parity_agreement_le` | L64, L112, L169, L646, L686 | `[propext, Classical.choice, Quot.sound]` |
| `Σ_k^{P,A} → AC^0` slice compilation, per-slice error, & `InCounterPSPACEA` | `PNP/Cai89PHToAC0OracleCore.lean` | `oddParityLang`, `SigmaMachine`, `InPHA`, `ph_machine_to_ac0_circuit`, `cai89_single_slice_error`, `oddParityLang_inCounterPSPACE` | L103, L165, L218, L656, L674, L1056 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 29.1 (`Measure.infinitePi` null sets, measure-1 `PSPACE^A ⊄ PH^A`, `P^A`/`NP^A` corollaries, atlas) | `PNP/Cai89RandomOraclePSPACEvsPHTheorem.lean`, `PNP/RandomOraclePSPACEvsPHCai89Atlas.lean` | `oracleMeasure` (NC), `measure_of_dependsBelow`, `measure_allCorr_le`, `measure_machine_decides_null`, `cai89_random_oracle_pspace_neq_ph_ae`, `exists_oracle_pspace_not_subset_ph`, `cai89_random_oracle_p_neq_pspace`, `cai89_random_oracle_np_neq_pspace` / `cai89_four_pillar_atlas`, `cai89_headline` | L63, L125, L442, L467, L496, L519, L548, L557 / L187, L193 | `[propext, Classical.choice, Quot.sound]` |

### Section 30 --- Klivans--O'Donnell--Servedio (2004) Halfspace Intersections, Peres Noise, & PTF Degree

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Boolean Fourier expansion, spectral noise sensitivity, & Peres `NS_ε(h) ≤ √(2ε)` | `PNP/KOS04PeresHalfspaceNoiseCore.lean` | `parseval_signFn`, `noiseSens_eq_fourier_sum`, `noiseSens_comp_le_sum`, `peres_halfspace_noise_sensitivity` | L306, L445, L498, L855 | `[propext, Classical.choice, Quot.sound]` |
| `k`-halfspace Fourier tail `≤ 4k/√d`, total influence `≤ k√n`, & `PARITY`/`MAJ` sharpness | `PNP/KOS04IntersectionSpectralTailCore.lean` | `kos04_k_halfspaces_noise_sensitivity`, `fourierTail_le_four_mul_noiseSens`, `kos04_fourier_tail_concentration`, `kos04_low_degree_weight`, `kos04_k_halfspaces_influence_bound`, `parity_halfspaces_lower_bound_noise`, `majority_noiseSens_tight` | L104, L184, L221, L257, L366, L524, L748 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 30.1 (LMN low-degree PAC learning, `O(k log k log N)` PTF degree, threshold/Fourier bridges, atlas) | `PNP/KOS04HalfspaceLearningAndPTFTheorem.lean`, `PNP/HalfspaceIntersectionsKOS04Atlas.lean` | `lmn_expected_error`, `kos04_low_degree_learning`, `kos04_low_degree_learning_pac`, `kos04_threshold_of_halfspaces_ptf`, `kos04_intersection_ptf_degree`, `parity_not_intersection_of_few_halfspaces` / `gate_fire_noise_sensitivity`, `depth3_parity_lower_bound`, `majLTF_parity_lower_bound`, `halfspace_intersections_kos04_atlas` | L408, L442, L487, L1093, L1186, L1240 / L255, L355, L453, L685 | `[propext, Classical.choice, Quot.sound]` |

### Section 31 --- Allender--Gore (1994) Uniform `ACC^0[m]` Lower Bounds for the Permanent

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| `AGACC0Circuit`, `UniformACC0Family`, `DLOGTIMEUniformACC0`, modulus polynomials, VV hashing, shared-seed majority, & `UniformSymPlusCircuit` | `PNP/AllenderGoreUniformACCCore.lean` | `AGACC0Circuit`, `UniformACC0Family`, `DLOGTIMEUniformACC0`, `PUniformACC0`, `btModAmpPoly`, `modM_iff_exists_prime_elemSym`, `vvPrime_spec`, `shared_seed_majority_exact`, `UniformSymPlusCircuit`, `absorbModPPolyLayer_spec` | L87, L427, L447, L453, L727, L1076, L1147, L1702, L2146, L2327 | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Uniform `ACC^0[m] → SYM^+` compilation, counted evaluation, unconditional DCL/CountPost diagonalizations, Valiant permanent encodings, & 3 explicit bridge records | `PNP/AllenderGoreSymPlusSimulationCore.lean` | `symPlusEvalCounted`, `CompiledUniformSymPlus`, `uniform_acc0_to_uniform_symPlus`, `uniform_acc0_primePow_to_uniform_symPlus`, `agCompositeBounds_polylog`, `agDiagCount_not_in_bm_countPost_eventually`, `agDiagDCL_not_canonical_dcl_uniform`, `nonuniform_acc0_decides_every_unary`, `PermBitLang`, `PermZeroLang`, `PermThresholdLang`, `valiant_tableauDAG_perm_bit_eq`, `valiant_formula_perm_zero_iff`, `valiant_perm_threshold_recovers_sharpCount`, `AGMachineSimulationBridge`, `AGPermToDiagReduction`, `AGCountingDominoBridge` | L82, L1018, L1212, L1254, L1528, L2168, L2412, L2432, L2553, L2562, L2570, L2589, L2643, L2724, L2751, L2773, L2785 | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 31.1 (Sub-exponential evaluation, unconditional DCL/CountPost LBs, bridge-factored Perm/`PP`/`C_=P`/`NTIME(2^n)` LBs, & atlas; legacy `WilliamsComplexitySystem` 5th conjunct of `uniform_vs_nonuniform_acc0_contrast` excluded) | `PNP/AllenderGorePermanentUniformLBTheorem.lean`, `PNP/UniformPermanentACC0AG94Atlas.lean` | `uniformACC0Family_subexp_symPlus_cost_eventually`, `uniformACC0Family_primePow_subexp_symPlus_cost_eventually`, `allender_gore_canonical_dcl_uniform_acc0_lb`, `allender_gore_ntime_2pow_uniform_acc0_lb`, `allender_gore_countPost_uniform_acc0_lb`, `allender_gore_permanent_uniform_acc0_lb`, `canonical_composite_moduli_not_primePow`, `allender_gore_primePow_linear_depth_lb`, `uniform_vs_nonuniform_acc0_contrast` (5th conjunct excluded) / `uniform_permanent_acc0_ag94_atlas` | L95, L147, L233, L252, L265, L336, L371, L384, L484 / L284 | `[propext, Classical.choice, Quot.sound]` |

### Section 32 --- Buhrman--Cleve--Koucký--Loff--Speelman (2014) Catalytic Computing & `TC^1 ⊆ CL`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Reversible ring registers, `Translates` / `ComputesInto`, & `4`-term commutator multiplication | `PNP/BCKLS14TransparentRegisterCore.lean` | `Instr`, `exec_inv_exec`, `Translates`, `ComputesInto`, `compress`, `transparent_mul_compress` | L64, L288, L320, L330, L441, L464 | `#[]` (`Instr`, `Translates`, `ComputesInto`, `compress`); `[propext]` (`exec_inv_exec`); `[propext, Classical.choice, Quot.sound]` (`transparent_mul_compress`) |
| Ben-Or–Cleve formula compilation, Lagrange `thrPoly` over `ZMod p`, & depth-`d` `TC` compiler | `PNP/BCKLS14CatalyticTC1CompilerCore.lean` | `compileFormula`, `compileFormula_computes`, `nc1_to_transparent_prog`, `thrPoly` (NC), `thrPoly_eval`, `compileTC` (NC), `compileTC_correct`, `length_compileTC_le`, `compileTC_usesOnly` | L124, L143, L195, L221, L244, L818, L825, L951, L1130 | `[propext]` (`compileFormula_computes`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Thm. 32.1 (`CatMachine`, `TC^1 ⊆ CL`, `stconnTC`, `NL ⊆ TC^1 ⊆ CL`, `CatProg` bridges, & atlas) | `PNP/BCKLS14CatalyticSpaceTheorem.lean`, `PNP/CatalyticComputingBCKLS14Atlas.lean` | `catStep`, `cleanBits`, `CatMachine`, `CatMachine.time_bound`, `bckls14_tc1_subset_cl`, `bckls14_tc1_cleanBits_log`, `reachSet` (NC), `stconnTC`, `stconnTC_eval`, `bckls14_nl_subset_tc1_subset_cl` / `catRingOf`, `embedProg`, `runCat_embedProg`, `computesInto_catAddsTo`, `benOrCleve_formula_catComputesAndRestores`, `reversibility_bridge`, `tc0_constant_depth_bridge`, `allenderKoucky_smaller_prime_bridge`, `bckls14_four_pillar_atlas` | L83, L189, L219, L265, L317, L338, L423, L514, L596, L702 / L58, L87, L124, L143, L159, L169, L183, L194, L216 | `#[]` / `[propext, Classical.choice, Quot.sound]` |

### Section 33 --- Impagliazzo--Nisan--Wigderson (1994) Expander-Walk Space PRG

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Spectral expanders, EML, Boolean Fourier over `GF(2)^m`, & AGHP Cayley expanders | `PNP/INW94SpectralExpanderCore.lean` | `LabelledGraph`, `InRegular`, `IsSpectral`, `HasMixing`, `expander_mixing_lemma`, `LabelledGraph.pow`, `IsSpectral.pow`, `expander_mixing_sets`, `fhat`, `fourier_inversion`, `parseval`, `cayley`, `cayley_isSpectral`, `aghpGraph`, `aghpVec_bias_le`, `aghpGraph_isSpectral`, `cubeExpander` (NC), `cubeExpander_isSpectral`, `cubeExpander_hasMixing`, `exists_cube_expander_small_lambda` | L176, L186, L191, L197, L232, L321, L341, L388, L537, L544, L567, L582, L628, L666, L749, L757, L797, L806, L812, L819 | `#[]` (`LabelledGraph`, `InRegular`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Layered ROBPs, `RowL1Le`, one-step $L_\infty$ composition lemma, recursive tower `INWTower`, & protocol view | `PNP/INW94RecursiveGeneratorCore.lean` | `Prog`, `run`, `runList`, `transMat`, `RowL1Le`, `IsStochastic`, `inw_one_step_error`, `INWTower`, `inwGen`, `Protocol`, `inw_two_party_protocol` | L162, L165, L173, L205, L226, L230, L330, L411, L426, L445, L633 | `#[]` (`Prog`, `run`, `runList`); `[propext, Classical.choice, Quot.sound]` (`inw_one_step_error`, `inw_two_party_protocol`) |
| Thm. 33.1 (`inwErr_le`, $O(\log^2 n)$ explicit ROBP fooling, `ChainNetwork` fooling, `inwEnumerationRegisterBits`, five live bridges, & atlas) | `PNP/INW94ROBPAndNetworkFoolingTheorem.lean`, `PNP/ExpanderSpacePRGINW94Atlas.lean` | `inwErr`, `inwErr_le`, `inw94_fools_robp_matrix`, `inw94_fools_robp`, `inw94_fools_layered_robp`, `concreteTower` (NC), `inwSeedBits`, `inw94_fools_robp_explicit`, `inwSeedBits_le_sq`, `ChainNetwork`, `ChainNetwork.eval_cut`, `inw94_fools_bounded_comm_network`, `inw94_network_cut_fooled`, `inwEnumerationRegisterBits`, `inw94_rl_deterministic_space_sim`, `inwEnumerationRegisterBits_le_sq` / `inwBitGen` (NC), `inwBitGen_not_distinguished`, `detComm_fooled_by_expander_edge`, `detComm_fooled_by_inw_halves`, `robpTree`, `evalTree_robpTree`, `robp_pebbling_registers`, `wordQBF_eq_foldr_qbfLayer`, `inw94_fools_clause`, `expander_space_prg_inw94_atlas` | L71, L85, L135, L200, L210, L257, L291, L348, L376, L422, L456, L498, L511, L557, L564, L586 / L154, L197, L291, L304, L324, L335, L348, L409, L500, L595 | `#[]` (`ChainNetwork`, `inwSeedBits`, `robpTree`, `wordQBF`); `[propext, Classical.choice, Quot.sound]` (theorems & atlas) |

### Section 34 --- Ajtai--Komlós--Szemerédi (1987) Expander-Walk Derandomization

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Spectral projected-walk operator norm `‖P_B W P_B‖₂ ≤ β + λ(1 - β)`, hitting lemma, & explicit AGHP Cayley expanders | `PNP/AKS87ExpanderWalkHittingCore.lean` | `LabelledGraph`, `IsSpectral`, `aks87_proj_walk_op_norm`, `aks87_expander_walk_hitting`, `cubeExpander` (NC), `cubeExpander_isSpectral`, `cubeExpander_small_lambda`, `aks87_cube_walk_hitting` | L241, L256, L508, L680, L1062, L1071, L1087, L1112 | `#[]` (`LabelledGraph`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Subset-hitting, majority-error, MGF, & one-/two-sided expander Chernoff bounds | `PNP/AKS87ExpanderChernoffCore.lean` | `maskSets`, `aks87_expander_walk_subset_bound`, `aks87_expander_walk_majority_error`, `aks87_expander_walk_mgf`, `aks87_expander_chernoff`, `aks87_expander_two_sided_chernoff` | L58, L259, L353, L382, L483, L527 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 34.1 (Randomness-efficient `RP`/`BPP` amplification, `BlockProgram` `n λ √w` fooling & deterministic simulation, five live bridges, & atlas) | `PNP/AKS87RandomnessEfficientDerandTheorem.lean`, `PNP/ExpanderWalkDerandAKS87Atlas.lean` | `ampOr`, `aks87_rp_amp_general`, `aks87_rp_randomness_efficient_amp`, `aks87_bpp_amp_general`, `aks87_bpp_randomness_efficient_amp`, `aks87_bpp_amp_from_third`, `aks87_walk_fools_block_program`, `aks87_deterministic_logspace_sim`, `aks87_cube_logspace_sim` / `aksBitGen` (NC), `aks87_rp_probEvent`, `walkBitGen_robpFools`, `aksBitGen_not_distinguished`, `aks87_hitting_evalQBFGen`, `aks87_walk_finds_clause_witness`, `aks87_search_sound_of_regularRes`, `expander_walk_derand_aks87_atlas` | L89, L132, L156, L243, L257, L271, L758, L814, L886 / L235, L88, L211, L271, L326, L404, L412, L507 | `CF` (`ampOr`); `[propext, Classical.choice, Quot.sound]` (theorems & atlas) |

### Section 35 --- Beame--Saks--Sun--Vee (2003) Randomized Branching-Program Time--Space Trade-Offs

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| `QBP`, `RandQBP`, Yao averaging, probabilistic block colouring, & `(m, δ)`-embedded rectangle decomposition | `PNP/BSSV03EmbeddedRectangleCore.lean` | `QBP`, `RandQBP`, `exists_det_err_le`, `IsEmbeddedRect`, `IsMPEmbeddedRect`, `cls_isEmbeddedRect`, `exists_good_colouring`, `bssv03_bp_embedded_rect_decomp`, `bssv03_large_nearly_mono_rect` | L86, L156, L177, L226, L237, L475, L931, L1145, L1166 | `#[]` (`QBP`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Complex additive-character Lindsey discrepancy & Cauchy symmetric quadratic-form rectangle bias over `ZMod p` | `PNP/BSSV03QuadraticFormDiscrepancyCore.lean` | `chr` (NC), `lindsey_bound`, `count_dev`, `cauchyMat`, `cauchy_mulVec_injective`, `qform`, `QF`, `bssv03_quad_form_rect_bias`, `bssv03_quad_form_rect_bias_set` | L61, L156, L232, L322, L351, L425, L600, L607, L617 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 35.1 (Superlinear `T > C · n` bounds for `QF` and balanced `QFhalf` under `Sp ≤ n`, explicit `P` witness `qfEval`, DT/communication/read-once/abstract `TimeSpaceSystem ℚ` bridges, & atlas) | `PNP/BSSV03SuperlinearTimeSpaceLBTheorem.lean`, `PNP/RandomizedBPTimeSpaceBSSV03Atlas.lean` | `QFhalf`, `qfEval`, `qfFullBP`, `bssv03_det_err_lb`, `bssv03_rand_err_lb`, `bssv03_rand_err_lb_asymptotic`, `bssv03_quadratic_form_timespace_lb`, `bssv03_balanced_quadratic_form_timespace_lb`, `bssv03_explicit_in_p_vs_bp_lb` / `dtToQBP`, `qbp_of_hasDTDepth`, `bilinPsi` (NC), `bilin_rect_disc`, `bilin_comm_lb`, `IsReadOnce`, `lowSet_eq_univ_of_readOnce`, `sat_dtisp_exponent_ge` (abstract `TimeSpaceSystem ℚ`), `randomized_bp_timespace_bssv03_atlas` | L96, L109, L167, L351, L414, L547, L664, L710, L766 / L74, L118, L132, L141, L180, L240, L243, L255, L280 | `[propext, Quot.sound]` (`qbp_of_hasDTDepth`); `[propext, Classical.choice, Quot.sound]` (lower bounds & atlas) |

### Section 36 --- Nisan (1994) Simultaneous Space--Time Derandomization (`RL ⊆ BPL ⊆ SC²`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Row-`L₁` stochastic-matrix squaring telescope, `RLMachine` / `SCMachine`, `InL ⊆ InRL ⊆ InBPL`, & `SCBlock` structured compiler | `PNP/NisanStochasticMatrixPowerCore.lean` | `rowL1Norm`, `StochMat`, `nisan_matrix_squaring_telescope`, `nisan_subset_accept_error_le`, `RLMachine`, `InRL`, `InBPL`, `inL_subset_inRL`, `inRL_subset_inNL`, `inRL_subset_inBPL`, `SCMachine`, `InSC2`, `scRun_bitSpace_le`, `SCBlock`, `scCompile` | L105, L242, L318, L359, L788, L905, L912, L976, L1046, L2374, L2559, L2649, L2721, L2752, L2784 | `#[]` (`RLMachine`, `SCMachine`, `SCBlock`); `[propext]` (`InSC2`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| `3r`-bit Toeplitz pairwise-independent hash averaging, variance bound, streaming `findGoodToeplitzHash`, & `SCBlock` Toeplitz evaluator | `PNP/NisanHashAveragingApproximationCore.lean` | `PairwiseIndepHash`, `toeplitzPairwiseIndep`, `hash_sq_expect_eq_mat_sq`, `hash_sq_var_le`, `exists_good_nisan_hash`, `findGoodToeplitzHash`, `findGoodToeplitzHash_spec`, `nisan_sc_sim_correct`, `scInitParams_spec`, `scToeplitzHash_spec` | L474, L485, L651, L775, L865, L1150, L1156, L1316, L2734, L3253 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 36.1 (`nisanSCMachine`, `RL ⊆ BPL ⊆ SC²`, Savitch quasipolynomial vs. polynomial separation, `VNL → VNC²` proof translation, & atlas) | `PNP/NisanRLInSCTheorem.lean`, `PNP/SpaceTimeDerandomizationNisan94Atlas.lean` | `nisanSCMachine`, `nisanSCMachine_wf`, `nisan_1994_bpl_and_rl_subset_sc2`, `quasipolynomial_dominates_polynomial`, `nisan94_vs_savitch_and_nisan92_contrast` / `nisan94_vnl_sub_vnc2`, `nisan94_matrix_and_hash_core`, `nisan94_sc2_inclusions`, `nisan94_logspace_witnessing_and_circuit_corollaries`, `nisan94_space_time_derandomization_atlas` | L3150, L3155, L3403, L3430, L3442 / L49, L58, L95, L108, L145 | `[propext]` (`nisanSCMachine`); `[propext, Classical.choice, Quot.sound]` (theorems & atlas) |

### Section 37 --- Fortnow--Lund (1993) Interactive Proofs and Alternating Time--Space Complexity

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Public-coin interactive verifiers, Bellman prover optimality, amplification, & alternating time--space / grid machines | `PNP/FL93PublicCoinInteractiveCore.lean` | `PublicCoinVerifier`, `PublicCoinIPFamily`, `AltTimeSpaceMachine`, `AltGridMachine`, `AltTimeSpaceMachine.toAltGridMachine` (NC) | L307, L940, L1049, L1105, L1168 | `#[]` (`PublicCoinVerifier`, `AltTimeSpaceMachine`, `AltGridMachine`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Exact `IP → ATISP` simulation, low-degree grid LDE, line linearization, & `fl93ArithVerifier` sum-check | `PNP/FL93IPToAlternatingSimCore.lean` | `fl93_ip_to_alternating_exact`, `fl93_ip_to_alternating_sim`, `SumCheckTower.val` (NC), `fl93ArithVerifier` (NC) | L1278, L1322, L1662, L2749 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 37.1 (`ATISP ⊆ IP`, `NC ⊆ IP(poly, log)`, `PSPACE ⊆ IP`, `IP ⊆ ATISP`, `ZMod 61` witness, 3 sharpness counterexamples, & clean bridges; legacy `InPoly*` wrappers excluded) | `PNP/FL93InteractiveAlternationTheorem.lean`, `PNP/InteractiveAlternationFL93Atlas.lean` | `fl93_nc_in_ip_poly_logspace`, `fl93_atisp_subseteq_ip`, `fl93_atisp_space_linear_bound`, `fl93_pspace_in_ip`, `fl93_ip_subseteq_atisp`, `fl93_ip_upper_bound`, `fl93_concrete_qbf_ip_witness`, `fl93_threshold_sharpness`, `fl93_small_prime_identity_cheating_prover`, `fl93_sumcheck_small_prime_soundness_failure`, `unlinearizedPoly` (NC), `fl93_degree_blowup_without_linearization` / `fl93_models_and_amplification_pillar`, `fl93_bidirectional_simulation_pillar`, `fl93_flagship_inclusions_pillar`, `fl93_witness_and_sharpness_pillar`, `fl93_bridge_self_reducible_pspace`, `fl93_bridge_sat_time_space_tradeoff`, `fl93_bridge_am_derandomization_kvm02` | L167, L475, L542, L611, L782, L810, L886, L907, L983, L1049, L1121, L1152 / L97, L135, L167, L230, L289, L343, L367 | `[propext, Classical.choice, Quot.sound]` |

### Section 38 --- Buhrman--Fortnow (1999) One-Sided Versus Two-Sided Probabilistic Error

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Clocked query-tree `ProbOracleMachine` & relativizing basic lattice / Sipser--Gács--Lautemann | `PNP/BF99OneSidedTwoSidedCore.lean` | `ProbOracleMachine`, `ProbOracleMachine.timeBound`, `bf99_basic_lattice` | L923, L940, L2575 | `#[]` (`ProbOracleMachine`); `[propext, Classical.choice, Quot.sound]` (`bf99_basic_lattice`) |
| Relativizing positive inclusions (`BPP ⊆ ZPP^{prRP} ⊆ ZPP^{NP}`, `NP^{BPP} ⊆ NP^{prRP}`) & conditional collapses | `PNP/BF99BPPInPRPSeparationCore.lean` | `bf99_bpp_subset_rp_promise_rp`, `bf99_bpp_subset_corp_promise_rp`, `bf99_bpp_subset_zpp_promise_rp`, `bf99_bpp_subset_zpp_np`, `bf99_p_bpp_subset_zpp_np`, `bf99_np_bpp_subset_np_promise_rp`, `bf99_promise_rp_in_p_implies_bpp_eq_p`, `bf99_promise_rp_in_corp_implies_bpp_eq_zpp`, `bf99_positive_inclusions_summary` | L1995, L2003, L2020, L2157, L2195, L2405, L2894, L3153, L3164 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 38.1 (Stage-diagonalized `BPP^A ⊄ RP^A ∪ coRP^A`, `BPP^B ⊄ P^{RP^B}`, concrete promise-vs.-language gap, & clean Bridges 1--4; Bridge 5 `InPolyMA_Advice1` excluded) | `PNP/BF99ProbabilisticErrorGapTheorem.lean`, `PNP/OneVsTwoSidedErrorBF99Atlas.lean` | `bf99_slice_foil_rp`, `bf99_slice_foil_corp`, `bf99_slice_foil_p_rp`, `bf99_oracle_bpp_not_in_rp_cup_corp`, `bf99_oracle_bpp_not_in_p_rp`, `bf99_concrete_oracle_bpp_not_in_rp_cup_corp`, `bf99_concrete_oracle_bpp_not_in_p_rp`, `bf99_promise_vs_language_rp_gap` / `bf99_clocked_diagonal_bridge`, `bf99_nw_derandomization_bridge`, `bf99_karp_lipton_ph_bridge`, `bf99_easy_witness_capp_bridge` | L462, L516, L764, L1015, L1188, L1864, L1873, L1886 / L88, L106, L136, L162 | `[propext, Classical.choice, Quot.sound]` |

### Section 39 --- Borodin (1977) Space--Depth Equivalence and Parallel Matrix Squaring

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Fan-in-2 De Morgan circuits, space machines, 2-bit DFS stack evaluator, & uniform gate-index register | `PNP/Borodin77DepthSpaceCore.lean` | `BorGate`, `BorCircuit`, `SpaceMachine`, `NSpaceMachine`, `resolveWire`, `dfsStep_eval_wire`, `evalStack_sound_and_maxSpace`, `dfsSpaceMachine`, `borodin77_depth_subseteq_dspace`, `explicitDagWorktapeBits_nc1_log` | L44, L88, L502, L543, L676, L749, L996, L1233, L1329, L1359 | `#[]` (`BorGate`, `BorCircuit`, `SpaceMachine`, `NSpaceMachine`, `resolveWire`, `dfsSpaceMachine`); `[propext, Quot.sound]` (`dfsStep_eval_wire`, `evalStack_sound_and_maxSpace`, `borodin77_depth_subseteq_dspace`) |
| Reflexive matrix squaring, balanced `OR`-trees, `borodinReachCircuit`, & Savitch composition | `PNP/Borodin77SavitchMatrixSquareCore.lean` | `walkLe_two_pow_clog_iff_reachable`, `emitBalancedOr`, `emitBoolMatSq`, `borodinReachCircuit`, `borodin77_matSq_reach_iff`, `borodin77_savitch_machine`, `borodin77_savitch_machine_spec` | L278, L493, L769, L1054, L1136, L1149, L1154 | `#[]` (`emitBalancedOr`, `emitBoolMatSq`, `borodinReachCircuit`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Thm. 39.1 (Space--depth inclusions, Savitch, `NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ DSPACE(log² n)`, `PSPACE ↔ DEPTH(poly)`, `STCONN` / `OR_n` witnesses, & five live bridges) | `PNP/Borodin77SpaceDepthEquivTheorem.lean`, `PNP/SpaceDepthRelatingBorodin77Atlas.lean` | `borodin77_depth_in_dspace`, `borodin77_nspace_in_size_depth_var`, `borodin77_nspace_in_depth_sq`, `borodin77_savitch_from_space_depth`, `borodin77_nc_space_sandwich`, `borodin77_polylog_space_iff_polylog_depth`, `borodin77_pspace_iff_poly_depth`, `stconnCircuit_spec`, `stconn_witness_path4`, `stconn_witness_cycle4Iso`, `stconn_witness_disconn4`, `balancedOrCircuit_spec`, `balancedOrCircuit_beats_naive_tableau` / `balancedBasisForm_in_log_dspace`, `inBoolNC2_to_nc2_and_dspace`, `detF2_in_borodin_dspace_log_sq`, `spaceBounded_config_bitwidth_bridge`, `borodin77_time_space_vs_space_depth_contrast`, `qbf_in_linear_dfs_space_and_pspace_eq_poly_depth`, `parityVec_in_NC1`, `ac0_strictly_below_nc1_and_L` | L174, L222, L247, L317, L377, L325, L351, L426, L454, L463, L483, L555, L593 / L272, L532, L563, L574, L583, L764, L1092, L1115 | `[propext, Classical.choice, Quot.sound]` |

### Section 40 --- Karp--Wigderson (1985) / Luby (1986) Deterministic Parallel `MIS ∈ NC²`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Active subgraphs, `IsMIS`, closed-neighborhood invariant, & fan-in-2 `NC` circuit builder | `PNP/KW85ParallelMISCore.lean` | `IsIndep`, `IsMIS`, `isMIS_iff_maximal_indep`, `removeClosedNbhd`, `dirEdgeFinset_removeClosedNbhd_card`, `isMIS_union_of_removeClosedNbhd`, `KW85BoolGate`, `MultiOutBoolCircuit`, `InNC`, `InNC2`, `emitAndTree`, `emitPopcount` | L216, L224, L253, L301, L338, L397, L408, L444, L464, L473, L959, L1858 | `#[]` (`KW85BoolGate`, `MultiOutBoolCircuit`, `emitAndTree`, `emitPopcount`); `[propext, Classical.choice, Quot.sound]` (theorems) |
| Bertrand prime `kw85Prime`, pairwise-independent `𝔽_q²` hash, good-vertex Bonferroni `1/144` elimination, & `286(log₂ n + 1)` convergence | `PNP/KW85SparseHighDegMISCore.lean` | `kw85Prime`, `kw85Hash`, `kw85Hash_pairwise_card`, `kw85IndepSet`, `kw85IndepSet_isIndepOn`, `kw85IndepSet_survival_card_ge`, `IsGoodVertex`, `sum_deg_goodVertices_ge`, `goodVertex_closedNbhd_card_ge`, `kw85_det_edge_elimination_expectation_rat`, `kw85FindGoodSeed`, `kw85_det_edge_elimination_round`, `kw85RoundBudget`, `kw85_det_mis_rounds_le` | L130, L174, L287, L407, L425, L447, L549, L592, L851, L1113, L1225, L1248, L1353, L1358 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 40.1 (`kw85DetMIS`, explicit `kw85MISCircuit` in `NC²`, `K_{1,k}` `LFMIS` separation, concrete graph witnesses, five cross-domain bridges, & grand atlas) | `PNP/KW85DeterministicMISInNCTheorem.lean`, `PNP/ParallelMISKarpWigderson85Atlas.lean` | `kw85DetMIS`, `kw85_det_mis_correct`, `kw85_det_mis_polylog_rounds`, `kw85MISCircuit`, `kw85MISCircuit_spec`, `kw85_det_mis_in_NC2`, `kw85MISCircuit_outputs_isMIS`, `lfMIS`, `lfMIS_isMIS`, `kw85DetMIS_ne_lfMIS_starGraph`, `kw85DetMIS_completeGraph`, `kw85DetMIS_completeBipartite`, `petersenGraph`, `kw85_concrete_graph_witnesses` / `kw85DetMIS_isIndSet`, `kw85DetMIS_card_le_indNumber`, `kw85DetMIS_certifies_indSetCNF_sat`, `kw85_polyHash_pairwise_uniform`, `kw85_det_edge_elimination_unifDist_expect`, `compileMultiOutWire`, `kw85MISVertexDecision_inBoolNC2`, `parallel_mis_karp_wigderson_85_grand_atlas` | L69, L75, L94, L1706, L1872, L1973, L1986, L2012, L2064, L2283, L2310, L2372, L2492, L2517 / L147, L152, L158, L197, L206, L266, L311, L482 | `[propext, Classical.choice, Quot.sound]` |

### Section 41 --- Ajtai (2005) Nonlinear Time Lower Bounds for Boolean Branching Programs

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Deterministic 2-way `BoolBP`, visibility/uniform-length normalization, segmentation, stem incompatibility, simultaneous substitution, & `EmbeddedRect` | `PNP/Ajtai05BooleanBPCore.lean` | `BoolBP`, `BoolBP.eval`, `BoolBP.IsVisible`, `BoolBP.IsUniformLength`, `BoolBP.normalizeBoolBP`, `BoolBP.normalizeBoolBP_eval`, `checkpoints`, `register`, `core`, `cross`, `varDegree`, `stem_incompatible_of_checkpoints_eq`, `subpartition_density_bound`, `simultaneous_substitution_eval_eq`, `EmbeddedRect` | L75, L126, L135, L141, L418, L423, L457, L468, L474, L480, L490, L787, L950, L1083, L1168 | `#[]` (`BoolBP`); `[propext, Quot.sound]` (`BoolBP.normalizeBoolBP`, `BoolBP.normalizeBoolBP_eval`); `[propext, Classical.choice, Quot.sound]` (substitution & `EmbeddedRect`) |
| Pure-`Nat` binomial tails, BRS `ZMod 2` bilinear non-constancy, Chebyshev core concentration, backward-recursive degree stratification, & embedded-rectangle extraction | `PNP/Ajtai05RamseyRectangleCore.lean` | `choose_le_pow_two`, `card_powerset_card_le`, `ajtai05_bilinear_nonconstant`, `chebyshev_core_lower_bound`, `ajtai05StratA`, `ajtai05StratB`, `ajtai05SizeExpDiv`, `ajtai05MinN`, `ajtai05_exists_stratified_degree`, `ajtai05_embedded_rectangle_extraction` | L234, L262, L391, L726, L943, L951, L967, L973, L1003, L2018 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 41.1 (Multi-scale `ZMod 2` Hankel rigidity, `hankelEval` linear-time exp.-size & superlinear time-space LBs, matching quadratic/linear UBs, five live bridges, & grand atlas) | `PNP/Ajtai05NonlinearBPLowerBoundTheorem.lean`, `PNP/BooleanBranchingProgramAjtai05Atlas.lean` | `ajtai05_sumset_square_sub`, `hankelMatrix`, `subRank` (NC), `ajtai05_hankel_blocks_rank_count`, `ajtai05_exists_rigid_hankel_matrix`, `hankelQuadForm`, `ajtai05_ordered_rect_impossible_for_rigid_hankel`, `ajtai05_hankel_quadform_linear_time_exp_size_lb`, `hankelEval`, `restrictTail_eval`, `ajtai05_linear_time_exp_size_lb`, `ajtai05_superlinear_time_lb_for_poly_size`, `ajtai05_time_space_tradeoff_boolean`, `ajtai05_read_once_exp_size_lb`, `quadHankelBP`, `hankelEval_poly_size_quadratic_time_bp`, `decisionTreeBP`, `hankelEval_linear_time_exp_size_bp` / `ajtai05_regularRes_robp_bridge`, `ajtai05_sat_time_space_bridge`, `ajtai05_sherstov_discrepancy_bridge`, `ajtai05_communication_landscape_gpw_bridge`, `ajtai05_nisan_zuckerman_toeplitz_hankel_bridge`, `Ajtai05BooleanBPAtlasPackage`, `ajtai05_boolean_bp_grand_atlas`, `ajtai05_boolean_bp_headline` | L79, L235, L245, L469, L953, L1391, L1611, L1739, L1765, L1848, L1859, L1906, L2003, L2022, L2075, L2286, L2354, L2420 / L112, L138, L163, L195, L226, L256, L348, L375 | `[propext, Classical.choice, Quot.sound]` |

### Section 42 --- Hopcroft--Paul--Valiant (1977) Time Versus Space via Sublinear DAG Black Pebbling

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Bounded-in-degree DAGs, `PebbleTrace`, memory-bounded evaluation, `BlockTM`, `RelativeShiftTable`, `compDAGOfShift`, & self-verifying `phaseGate` | `PNP/HPV77ComputationDAGPebbleCore.lean` | `BoundedDAG`, `PebbleTrace`, `pebble_by_active_vertices`, `pebble_by_dfs_depth`, `evalAlongTrace_sound`, `BlockTM`, `RelativeShiftTable`, `compDAGOfShift`, `PhaseSummary`, `phaseGate`, `phaseGate_sound_and_complete`, `phaseGate_trueShift_exact`, `phaseGate_valid_implies_true_run` | L57, L623, L814, L907, L1135, L1169, L1461, L1596, L1675, L1746, L1841, L2096, L2117 | `#[]` (`BlockTM`); `[propext, Classical.choice, Quot.sound]` (theorems; `100%` computable) |
| Recursive cut-pebbling dichotomy (`pebble_via_pinned_cut` / `pebble_via_recompute_cut`), `3/4` shrinkage, & unconditional `(256 d² + 1) · n / log₂ n` black-pebbling upper bound | `PNP/HPV77SublinearPebbleStrategyCore.lean` | `pebble_via_pinned_cut`, `pebble_via_recompute_cut`, `hpv77_edge_pebbling_ub`, `hpvVertexConst`, `hpv77_vertex_pebbling_ub_rat`, `hpv77_vertex_pebbling_ub`, `hpv77_pebble_all_outputs`, `hpvRecursionDepth_le` | L224, L347, L955, L1157, L1164, L1198, L1249, L1306 | `[propext, Classical.choice, Quot.sound]` (`100%` computable) |
| Thm. 42.1 (`DTIME(T) ⊆ DSPACE(T / log T)` simulation on `BlockTM`, explicit `hpv77TotalSpaceBits` accounting & strict `< T` savings, concrete DAG/`toggleBlockTM` witnesses, live `PebDAG`/PTC77 tightness, exact Williams 2025 isomorphism, & grand atlas) | `PNP/HPV77TimeSpaceSimulationTheorem.lean`, `PNP/TimeVersusSpaceHPV77Atlas.lean` | `hpvBlockSize`, `hpvPhaseCount`, `hpvPebbleBudget`, `pebblerStackBits`, `hpv77TotalSpaceBits`, `hpvSpaceConst`, `hpv77TotalSpaceBits_le`, `hpv77TotalSpaceBits_le_rat`, `hpvShiftTrace` (NC), `evalCandidateShift` (NC), `simSpaceBounded` (NC), `simSpaceBounded_eq_evalTM`, `hpv77_time_vs_space_simulation`, `chainDAG_pebbling_ub`, `binaryTreeDAG_pebbling_ub`, `pyramidDAG_pebbling_ub`, `hpv77_strict_space_savings`, `toggleBlockTM`, `toggleBlockTM_strict_space_savings` / `pebDAGToBoundedDAG`, `pebTraceToBlackPebTrace`, `pebDAG_hpv77_blackPebblable`, `ptc_hpv77_tight_barrier`, `pebbling_proof_complexity_contrast_bridge`, `blockTMToWilliamsTM`, `blockTMToWilliamsTM_run_eq`, `hpv77_vs_pf79_and_williams25_bridge`, `hpv77_time_space_barrier_landscape`, `time_versus_space_hpv77_atlas` | L55, L58, L185, L194, L199, L208, L374, L433, L465, L480, L538, L545, L569, L605, L687, L936, L1045, L1070, L1078 / L90, L184, L201, L210, L234, L273, L304, L319, L356, L387 | `[propext, Quot.sound]` (`blockTMToWilliamsTM_run_eq`); `[propext, Classical.choice, Quot.sound]` (simulation, witnesses, & atlas; `100%` computable `Atlas`, `0` direct Mathlib imports) |

### Section 43 --- Fortune (1979) Sparse Complete Sets and Direct Breadth-First Tree Pruning

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Sparse/co-sparse/tally sets, `CNFFormula` / `SATTree`, `PolyManyOneRed`, & oracle-free duplicate-label pruning | `PNP/Fortune79SparseCoNPGraphCore.lean` | `PolyBound`, `IsSparse`, `IsPolySparse`, `IsCoSparse`, `IsTally`, `sparse_pigeonhole_exists_false`, `CNFFormula`, `encCNF`, `cnfSize_restrictVar0_le`, `satWordCNF`, `unsatWordCNF`, `SATTree`, `PolyManyOneRed`, `UnsatManyOneRed`, `SatManyOneRed`, `dedupByLabel`, `collision_preserves_sat_iff`, `fortune79_duplicate_label_pruning`, `fortune79_tree_frontier_pruning` | L49, L253, L257, L261, L280, L314, L377, L758, L869, L896, L902, L923, L1041, L1085, L1099, L1190, L1298, L1326, L1343 | `#[]` (structures/defs); `[propext, Quot.sound]` (`collision_preserves_sat_iff`, `fortune79_duplicate_label_pruning`); `[propext, Classical.choice, Quot.sound]` (`fortune79_tree_frontier_pruning`; `100%` computable, `0` Mathlib) |
| Breadth-first expansion, `bound + 1` capped deduplication, `fortuneDecideSAT`, exact step/comparison-work bounds, & level traces | `PNP/Fortune79TreePruningCollapseCore.lean` | `expandFrontier`, `fortune79_unsat_frontier_le_sparse`, `fortune79_tree_unsat_frontier_le_sparse`, `fortune79_overflow_implies_sat`, `dedupByLabelCapped`, `fortune79_frontier_card_le_sparse_plus_one`, `fortuneDecideSAT`, `fortuneDecideSATSteps`, `fortune79_sat_decider_correct`, `fortune79_sat_decider_steps_tight`, `fortune79_sat_decider_poly_steps`, `fortuneDecideSATTotalWork`, `fortune79_sat_decider_total_work_le`, `fortuneTraceLevel`, `fortuneTraceLevel_none_implies_sat` | L46, L116, L138, L159, L212, L241, L380, L384, L514, L572, L584, L667, L717, L738, L768 | `[propext]` (`dedupByLabelCapped`, `fortuneDecideSAT`, `fortuneDecideSATSteps`, `fortuneDecideSATTotalWork`, `fortuneTraceLevel`); `[propext, Quot.sound]` (`fortune79_frontier_card_le_sparse_plus_one`, `fortune79_sat_decider_steps_tight`, `fortune79_sat_decider_poly_steps`, `fortune79_sat_decider_total_work_le`); `[propext, Classical.choice, Quot.sound]` (`fortune79_sat_decider_correct`, `fortuneTraceLevel_none_implies_sat`; `100%` computable, `0` Mathlib) |
| Thm. 43.1 (Concrete `SAT`/co-sparse/tally solvers, abstract `Fortune79ComplexityWorld` collapses [trivial `collapsedWorld` L243 excluded], `DisjunctiveSelfReducible` `SAT`+`3`-Col, concrete 3-var receipts, `2^n` & Mahaney sharpness counterexamples, & 5 live cross-stack bridges) | `PNP/Fortune79CoSparseImpliesPEqNPTheorem.lean`, `PNP/SparseCompleteSetsFortune79Atlas.lean` | `fortuneStepPoly`, `fortuneSatPolyDecider`, `fortune79_unsat_sparse_implies_poly_sat_solver`, `fortune79_sat_cosparse_implies_poly_sat_solver`, `fortuneSatWordDecider`, `fortuneSatWordDecider_eq_satWordCNF`, `PolyCNFDeciderCert`, `Fortune79ComplexityWorld`, `fortune79_sparse_conp_hard_implies_p_eq_np`, `fortune79_cosparse_np_hard_implies_p_eq_np`, `fortune79_no_sparse_conp_hard_of_p_ne_np`, `fortune79_no_cosparse_np_hard_of_p_ne_np`, `fortune79_tally_concrete_sat_solver`, `fortune79_tally_np_or_conp_hard_implies_p_eq_np`, `DisjunctiveSelfReducible`, `fortune79_self_reducible_collapse`, `satDSR`, `threeColoringDSR`, `witnessSat3_execution_receipt`, `witnessUnsat3_execution_receipt`, `sparsity_essential_exponential_frontier`, `sat_sparse_overflow_ambiguous_vs_fortune` / `bridge_fortune_iff_ow_isSparse`, `bridge_fortune_ow_leftset_core`, `bridge_fortune_vs_ow91_pruning_frontier`, `bridge_fortune_vs_karp_lipton_collapse`, `bridge_fortune_disjunctive_vs_qbf_self_reducibility`, `bridge_fortune_sparse_barrier_in_grand_synthesis`, `sparse_complete_sets_fortune79_atlas` | L55, L90, L102, L122, L135, L146, L179, L197, L309, L331, L343, L351, L362, L379, L397, L682, L714, L909, L998, L1017, L1329, L1429 / L100, L119, L142, L182, L221, L252, L274 | `#[]` (`PolyCNFDeciderCert`, `DisjunctiveSelfReducible`); `[propext]` (`bridge_fortune_iff_ow_isSparse`); `[propext, Quot.sound]` (`satDSR`, `threeColoringDSR`, `witnessSat3_execution_receipt`, `witnessUnsat3_execution_receipt`); `[propext, Classical.choice, Quot.sound]` (solvers, collapses, counterexamples, & atlas; `100%` computable, `0` Mathlib) |

### Section 44 --- Meyer--Stockmeyer (1972) Regular Expressions with Squaring and `EXPSPACE`-Completeness

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| `RegExp` vs. `SqRegex` syntax, `expandSq`, exponential `k + 1`-vs.-`2^k` succinctness, Thompson `EpsNFA` compilation, finite-horizon counterexample, & Savitch stack-space upper bounds | `PNP/MS72RegexWithSquaringCore.lean` | `RegExp`, `SqRegex`, `RegExp.lang`, `SqRegex.lang`, `RegExp.size`, `SqRegex.size`, `expandSq`, `iterSquare`, `ms72_iterated_square_size_and_lang`, `ms72_iterSquare_succinctness_gap`, `toNFA`, `toNFA_numStates_le`, `toNFA_accepts_iff`, `nfa_nonuniv_iff_short_counterexample`, `savitchUnivCheck`, `savitchEquivCheck`, `ms72_plain_regex_univ_in_pspace`, `ms72_sqregex_univ_in_expspace`, `ms72_sqregex_equiv_in_expspace` | L275, L285, L296, L305, L315, L324, L369, L426, L433, L910, L1105, L1114, L1704, L1997, L2101, L2179, L2233, L2255, L2280 | `#[]` (`RegExp`, `SqRegex`, `expandSq`); `[propext, Quot.sound]` (`ms72_iterated_square_size_and_lang`, `toNFA`, `toNFA_numStates_le`); `[propext, Classical.choice, Quot.sound]` (`ms72_iterSquare_succinctness_gap`, `toNFA_accepts_iff`, `nfa_nonuniv_iff_short_counterexample`, Savitch upper bounds; `100%` computable) |
| Fixed-width `ExpSpaceTM`, 3-cell local transition window, defect characterization, & polynomial-size `SqRegex`/`RegExp` compilers | `PNP/MS72ExpSpaceTableauEncodingCore.lean` | `ExpSpaceTM`, `ExpSpaceTM.trace_shift_eq_localNext`, `ms72_not_accepts_iff_all_strings_defective`, `nonAcceptRegexWith`, `nonAcceptRegex` (`NC`), `ms72_nonAcceptRegex_univ_iff_not_accepts`, `ms72_nonAcceptRegex_size_le`, `nonAcceptPlainRegex` (`NC`), `ms72_nonAcceptPlainRegex_univ_iff_not_accepts`, `ms72_nonAcceptPlainRegex_size_le` | L61, L250, L656, L1220, L1279, L1287, L1296, L1635, L1642, L1660 | `#[]` (`ExpSpaceTM`); `[propext]` (`nonAcceptRegexWith`, computable); `[propext, Quot.sound]` (`trace_shift_eq_localNext`); `[propext, Classical.choice, Quot.sound]` (defect characterization & compiler bounds; `nonAcceptRegex` and `nonAcceptPlainRegex` `noncomputable`) |
| Thm. 44.1 (`EXPSPACE`-completeness of `SqRegex`, `PSPACE`-completeness of `RegExp`, unconditional `2^n` dominance & `k = 2` witnesses, conditional `UniversalSpaceSim` separation, & clean Bridges 1--3 + 5-pillar atlas [Bridge 4 `ms72_grand_complexity_atlas_bridge` L191--221 strictly excluded for L195 `InPolySigma3`]) | `PNP/MS72RegexSquaringExpSpaceTheorem.lean`, `PNP/RegexSquaringExpSpaceMS72Atlas.lean` | `HaltingSpaceDecider`, `haltingSpaceDecider_compl`, `InExpSpace`, `InPSpace`, `ms72_sqregex_univ_expspace_hard`, `ms72_sqregex_univ_expspace_complete`, `ms72_sqregex_equiv_expspace_complete`, `ms72_plain_regex_univ_pspace_hard`, `ms72_plain_regex_univ_pspace_complete`, `ms72_plain_regex_equiv_pspace_complete`, `poly_eventually_lt_two_pow`, `UniversalSpaceSim`, `space_hierarchy_pspace_ne_expspace`, `ms72_sqregex_univ_outside_pspace`, `ms72_concrete_flipFirstBit_k2_witness`, `ms72_concrete_moveRight_k2_witness`, `ms72_concrete_exponential_compression` / `ms72_pspace_qbf_vs_expspace_sqregex_bridge`, `ms72_expspace_vs_sat_timespace_bridge`, `ms72_tableau_vs_oblivious_circuit_bridge`, `meyer_stockmeyer_1972_atlas` | L81, L143, L161, L169, L253, L296, L312, L379, L423, L438, L499, L540, L563, L575, L665, L711, L733 / L84, L128, L165, L231 | `[propext, Quot.sound]` (`HaltingSpaceDecider`); `[propext, Classical.choice, Quot.sound]` (completeness, witnesses, conditional separation, Bridges 1--3, & 5-pillar atlas; `100%` computable, `0` Mathlib in atlas) |

*Authored by an AI agent acting on joshlf's behalf.*
