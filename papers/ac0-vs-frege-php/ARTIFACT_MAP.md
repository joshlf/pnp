# Artifact Map for `ac0-vs-frege-php`

> *Authored by an AI agent acting on joshlf's behalf.*

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `66613c5a`, Lean `v4.34.0`).

All declarations were audited via `Lean.collectAxioms` and `Lean.isNoncomputable` with zero `sorry`s, zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`), `57,516/70,306` (`81.81%`) choice-free declarations, `1,021.33 MiB` of compiled `.olean` artifacts, and `70,098/70,306` (`99.70%`) computable definitions (including `100.0%` of 156 of the 192 modules: `54/60` baseline modules—all `36` core/weak-PHP modules, all `7` Buss–Thapen modules, all `4` weak-PHP resolution modules, all `5` AGP monotone `MLK`/`MEF` modules, and `2/4` BKZ modules—`27/32` Pillar 13–20 modules—all `20` across AMO15, Pitassi–Urquhart95, Buss93, Krajíček01, and Cook–Morioka05, plus `3/4` SBI04, `3/4` Håstad21, and `1/4` BIKPRS96—`11/16` Pillar 21–24 modules—all `4` across Jeřábek09/BG09 Deep Inference, `2/4` PRST16, `3/4` BKZ15-II, and `2/4` Razborov15—`18/20` Pillar 25–29 modules—all `12` across Krajíček94, Krajíček05 Structured PHP, and Krajíček04 dWPHP, plus `3/4` ABE02 and `3/4` HG91—`23/36` Pillar 30–38 modules—all `4` across Håstad14, all `4` across CSV84, all `4` across Zwick91, `3/4` BBP95, `3/4` GHR92, `2/4` KS04, `1/4` RS10, `1/4` BT88, and `1/4` BS94—and `23/28` Pillar 39–45 modules—all `4` across Smolensky93, all `4` across HRST17, all `4` across ABO84, all `4` across BIS90, `3/4` Nisan91, `3/4` AW85, and `1/4` Boppana97). All `208` (`0.30%`) `noncomputable` declarations across all 192 modules occur in nineteen pillars:
- **Onto/Bijective PHP (`28`):**
  - `PNP/OntoAndBijectivePHPCore.lean` (`18`: `6` public algebraic lifters/constructors `nsProof_lift_subset`, `pcProof_lift_subset`, `algPCRProof_lift_subset`, `nsProof_graphBijectivePHP`, `pcProof_graphBijectivePHP`, `ontoFPHPAxioms_ns_linear`, plus `12` private `GraphPCTrace`/`pcTraceEmit*` helpers);
  - `PNP/GraphBijectivePHPExpanderResLB.lean` (`3`: private `monoOfFinset`, `mlExp`, `mlMapDomain`);
  - `PNP/BIKPPWBijectivePHPAC0FregeLB.lean` (`1`: public `bijPrefixExt_nsProof`);
  - `PNP/PigeonholeVariantsAndTFNPAtlas.lean` (`6`: private `pcrMulChainPat`, `pcrDeriveProdMulXSubXPat`, `pcrDerivePrefixSumAuxPat`, `pcrDeriveSumSubOnePat`, `pcrAccumRowsPat`, `pcrAccumColsPat`).
- **BKZ Modular Counting Collapse (`6`):**
  - `PNP/BKZModularApproximateCountingCore.lean` (`4`: public `Fintype` instances `fintypeCircuitSeed`, `instFintypeCircuitSeed`, `fintypeCircuitSeedList`, `instFintypeCircuitSeedList`);
  - `PNP/BKZTodaCollapseBoundedArith.lean` (`2`: public Mathlib `Polynomial ℤ` definitions `todaStepPoly`, `todaPoly`).
- **SBI04 Small-Restriction Switching (`5`):**
  - `PNP/SBISmallRestrictionCore.lean` (`5`: `greedyDisjoint`, `consistentPart`, `termCodes`, `greedyAux`, `cnt`).
- **Håstad21 Grid Tseitin (`3`):**
  - `PNP/HastadGridTseitinSwitchingCore.lean` (`3`: `routingClauseDerivation`, `trailRouting_ac0Frege_pullback`, `routing_ac0Frege_pullback`).
- **BIKPRS96 Algebraic Modular Counting (`25`):**
  - `PNP/BIKPRSModularCountingNSBasisCore.lean` (`8`: `boolIdealDegSubmodule`, `countIdealDegSubmodule`, `ModQSpecDesign.toBIKPPDesign`, `countQPolySystem`, `multilinReduce`, `modQDesign_zero`, `sqfreeExponent`, private `countNSCombSubmodule`);
  - `PNP/BIKPRSCrossModulusDesignLowerBound.lean` (`12`: `clusterUnliftEdge`, `clusterPullbackHom`, `charZero_modQDesign`, `SymmetricModQDesign.toMatchingDesign`, `modQDesign_of_symmetric`, `symmetricModQDesign_of_choose_ne_zero`, `clusterPullbackVar`, `clusterPullbackModQDesign`, `lucas_symmetric_modQDesign`, `clusterPullback_pcProof`, `clusterLiftEdge`, private `clusterPullbackPCStep`);
  - `PNP/BIKPRSAC0ModPFregeTranslationBridge.lean` (`5`: `blockRefineHom`, `blockRefineVar`, `blocksRefiningEdge`, `blockRefineChunkEdge`, private `finsetIndicatorExp`).
- **PRST16 Expander Switching & Tseitin (`5`):**
  - `PNP/PRSTExpanderSwitchingLemmaCore.lean` (`3`: `badWitness`, `badRecord`, `encodeBad`);
  - `PNP/PRSTPolylogFregeTseitinLB.lean` (`2`: `overlay_ac0Frege_pullback`, `overlay_ac0Frege_pullback_fix`).
- **BKZ15 Modular Counting Collapse II (`1`):**
  - `PNP/BKZBoundedDepthModPCollapse.lean` (`1`: `bkz_compile_seeded_depth3_refutation` using `Fintype.equivFin`).
- **Razborov15 PRG `Res(k)` & `PCR` (`3`):**
  - `PNP/RazborovPRGClosureOperatorCore.lean` (`2`: `closure`, `colClosure`);
  - `PNP/RazborovPRGResKLowerBound.lean` (`1`: `closureFamily`).
- **ABE02 `Res(2)` Bottleneck Bounds (`3`):**
  - `PNP/ABERes2BottleneckCore.lean` (`3`: `abeCore` [L444], `abeMatch` [L448], `abeCover` [L452]).
- **HG91 Small-Depth Threshold Circuits (`1`):**
  - `PNP/HG91NOFAndCliqueThresholdLB.lean` (`1`: `cliqueAndGate` [L591]).
- **BBP95 Hard Examples for Frege (`3`):**
  - `PNP/BBPOddtownMatrixAndFranklBarrier.lean` (`3`: `renamingPush` [L100], `renamingERReduction` [L125], `oddtownHypsDerived` [L249]).
- **KS04 DNF PTF & Learning (`10`):**
  - `PNP/KS04ChebyshevAndDecisionListPTFCore.lean` (`4`: `cheb` [L702], `chebArg` [L752], `chebTermPoly` [L756], `chebDNFPoly` [L760]);
  - `PNP/KS04DNFLearningAndSharpnessTheorem.lean` (`6`: `ptfClass` [L120], `posSet` [L125], `ptfFamily` [L130], `ptfVCDim` [L217], `sampleProb` [L266], `lpHyp` [L451]).
- **RS10 Sign-Rank of `AC⁰` (`10`):**
  - `PNP/RS10ForsterSignRankCore.lean` (`3`: `signRank` [L160], `ThrOfRects.eval` [L276], private `forsterRatio` [L1037]);
  - `PNP/RS10SmoothDualMPPolyCore.lean` (`6`: `sliceCard` [L1074], `mpGoodFrac` [L1412], `mpSliceDist` [L1728], `mpBaseDual` [L1752], `mpPointwiseDual` [L2518], `rs10SmoothDual` [L2987]);
  - `PNP/RS10AC0SignRankLowerBoundTheorem.lean` (`1`: `ThrOfAnds.eval` [L447]).
- **BT88 Finite Monoids & `NC¹` Trichotomy (`69`):**
  - `PNP/BT88MonoidProgramCore.lean` (`18`: `17` public finite-monoid division, codec, pattern-matching, and `NC¹` tree helpers `MonoidDiv.trans` [L322], `MonoidDiv.ofInjectiveHom` [L380], `MonoidProgram.liftDiv` [L449], `divides_wreath_right` [L744], `divides_prod_wreath` [L753], `MonoidDiv.wreath` [L763], `encElem` [L923], `decElem` [L943], `decodeBlocks` [L986], `wordProblemAt` [L992], `matchingPatterns` [L1829], `blockMatchMulti` [L2051], `blockMatchLayer` [L2168], `nc1ProdTree`, plus instances `instFintypeMulOpposite`, `instFintypeElemOfDecidableEq`, `instGroupElem`, and `1` private `monoidSubgroupOfTwoSidedTrans` [L553]);
  - `PNP/BT88AperiodicMonoidAC0Equiv.lean` (`43`: `19` public `IteratedU2` division and Krohn–Rhodes holonomy/cascade definitions `u1_divides_u2` [L415], `finPiU2_divides_iteratedU2` [L473], `resetMonoid_divides_finPiU2` [L487], `resetMonoid_divides_iteratedU2` [L521], `monoidDiv_subgroup`, `krReachSet` [L1573], `krRank` [L1579], `krKey` [L1602], `krRepsSorted` [L1710], `stabPermHom` [L1787], `holonomyGrp_divides` [L1839], plus `8` `HolonomyGrp`/`CascadeAcc`/`Ch` instances, and `24` private `compileGateToIteratedU2` and Krohn–Rhodes subset-chain helpers);
  - `PNP/BT88SolvableMonoidACC0Equiv.lean` (`8`: `3` public `kaloujnineKrasner_div` [L1479], `instFintypeSolvAccMonoid`, `instDecidableEqSolvAccMonoid`, plus `5` private `solvAccFiniteData` [L312], `compileGateToSolvAcc` [L610], `compileGateToSolvAcc._unary`, `zpowersEquivZModOrder` [L1812], `barrCompileGen` [L2403]).
- **GHR92 Majority vs. Weighted Threshold Gates (`4`):**
  - `PNP/GHRWeightBoundMurogaCore.lean` (`4`: public real-threshold evaluators and polytope row vector `RealLTF.eval` [L115], `LayeredRealTC.evalWires` [L642], `RealThreshCircuit.eval` [L659], `constraintRowReal` [L1179]).
- **BS94 Complex Modular Polynomials & Counting Lower Bounds (`11`):**
  - `PNP/BS94ComplexModPolyCore.lean` (`5`: public `mvPolyToMultilinear` [L143], `modRoot` [L374], `complexExpEval` [L485], `intComplexExpEval` [L490], `mobiusInterpolateComplex` [L551]);
  - `PNP/BS94PrimePowerAndCompositeDegreeCore.lean` (`4`: `1` public `primePowZeroIndPoly` [L158], plus `3` private `Finset.toList` helpers `allSubsetsList'` [L61], `expandPolyMonoList` [L64], `expandPolyBoolList` [L68]);
  - `PNP/BS94ModCircuitLowerBoundTheorem.lean` (`2`: public `expBias` [L66], `ModAndCircuit.ofPoly` [L956]).
- **Boppana97 Average Sensitivity of $\mathrm{AC}^0$ (`17`):**
  - `PNP/Boppana97AverageSensitivityCore.lean` (`10`: public `coordInf` [L96], `avgSens` [L101], `fourierCoeff` [L367], `derivCoord` [L453], `fourierTailWeight` [L533], `fourierTailWeightGe` [L538], `disagreeProb` [L655], `coordPMF` [L738], `restrictPMF` [L756], `DTree.avgDepth` [L1203]);
  - `PNP/Boppana97DNFInfluenceBoundCore.lean` (`1`: public `acceptProb` [L255]);
  - `PNP/Boppana97AC0AvgSensTheorem.lean` (`6`: public `allBoolAssigns` [L2475], `parityWireList` [L2489], `parityStageBase` [L2563], `parityStageStep` [L2862], `parityStageRec` [L3286], `parityAC0Circuit` [L3334]).
- **Nisan91 Unconditional $\mathrm{AC}^0$ PRGs (`1`):**
  - `PNP/Nisan91AC0DesignCore.lean` (`1`: public Mathlib `Polynomial (ZMod q)` wrapper `toZModPoly` [L204]; `Nisan91ParityHardnessPRGCore`, `Nisan91AC0UnconditionalPRGTheorem`, and `AC0PseudorandomBitsNisan91Atlas` are `100%` computable).
- **AW85 Uniform Subexponential $\mathrm{AC}^0$ Derandomization (`3`):**
  - `PNP/AW85KWiseRestrictionCore.lean` (`3`: public proof-only Mathlib `GF(2^r)` field-isomorphism wrappers `vecToPoly` [L452], `monicPoly` [L456], `toAdjoin` [L891]; `AW85IteratedSimplificationCore`, `AW85SubexpAC0DerandTheorem`, and `UniformAC0DerandAjtaiWigderson85Atlas` are `100%` computable, and all executable generators and deciders are `100%` computable).

**Explicit Named Hypotheses:** Conditional results isolate unproved steps as explicit `Prop` parameters (zero axioms):
- `PNP/RazRazborovWPHPDAGResLB.lean`: `RazborovCoreBound c` (L224) isolates Razborov's (*TCS* 2003) `2^(n / (c * (log₂ |U| + 1)²))` bound on relativized `fwphpOn U n` (also reused by `dagRes_strictly_qp_below_rLogVar_of_razborovCore` in `KrajicekRLogWPHPUpperBounds.lean`, L873).
- `PNP/BKZFlatAC0ModPFregeCollapse.lean`: `BKZQuasipolyGateRealizability p d` (L1542) isolates the BKZ (2015, §§5–6) propositional gate-witness internalization step for deterministic unextended flat depth-`3` `AC⁰[p]`-Frege collapse (contrasted with the unconditional $< 1/2$-error seeded compilation into `bkzSeededDepth3System p hp` in `BKZBoundedDepthModPCollapse.lean`).
- `PNP/BIKPRSAC0ModPFregeTranslationBridge.lean`: `BIKPRSSwitchingTranslation p` (`AC0CountKEval`, L408) isolates the switching compilation from arbitrary constant-depth `AC⁰_d`-Frege + `Count_p` proofs to `IS01TreeRefutation p`; unconditional `¬ PSimulates` holds on `is01TreeRefutationSystem p`.
- `PNP/KrajicekWPHPBoundedArithAndSeparations.lean`: `PWConstResKTranslation` (L516), `PWRLogStrictPHPTranslation`, `PWRLogStrictRelWPHPTranslation`, and `PWGrowingKRelWPHP2nTranslation` isolate scoped Paris–Wilkie `Res(k)`/`R(log)` translation hypotheses.
- `PNP/KrajicekDepthDVsDPlusOneSeparation.lean`: `ParisWilkieQuasipolyLKBridge` (L697) isolates the quasipolynomial Paris–Wilkie translation witness in `exp_lk_lb_implies_unprovable_under_pw_bridge` (L722).
- `PNP/KrajicekPullbackAndIterability.lean`: `IsIterable` (L987) and `DomSetIterSimulation` (L1146) isolate the iterability and simulation hypotheses transferring generator hardness to `domSetGenCNF` (`hard_domset_of_iterable_map`, L1214).
- `PNP/KrajicekDWPHPCircuitLBAndHardness.lean`: `HasSTWitnessing` (L127) isolates Student–Teacher witnessing for concrete propositional proof systems (`circuit_lb_unprovable_of_pseudoSurjective`, L191; contrasted with unconditional `apc1_hard_truth_table_witnessing`, L228).
- `PNP/ProbabilisticAC0AjtaiBenOr84Atlas.lean`: **Excluded legacy conjunct & Peano companion:** Conjunct `(6)` (L985–991) of `probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis` (L900) exports superseded `KannanTheorem.InPolySigma3` at L988 and is strictly excluded from our non-vacuous claims (only clean Conjuncts `(1)–(5)` and the individual core/theorem/bridge declarations are claimed); `[Entailment.Consistent Peano]` is isolated strictly on optional `abo84_grand_barrier_companion` (L1013).
- `PNP/UniformAC0DerandAjtaiWigderson85Atlas.lean`: **Isolated Peano capstone:** `[FFL.Entailment.Consistent Peano]` is isolated strictly on the optional capstone `uniform_ac0_derand_ajtai_wigderson85_atlas` (L1073–1074) solely for its Grand-Barrier conjunct; all core, flagship theorem, and individual bridge claims are completely Peano-free.

---

## Module Summary (Audited Metrics at `66613c5a`)

| Lean Module | LoC | Total Decls | Exported | `#[]` Zero-Axiom | Choice-Free | Uses `Classical.choice` | Computable | NC |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `PNP/ParisWilkieAC0FregeCore.lean` | 2,830 | 1,213 | 953 | 863 | 1,213 | 0 | 1,213 | 0 |
| `PNP/ParisWilkieAC0FregeIndependence.lean` | 3,098 | 1,284 | 538 | 202 | 1,284 | 0 | 1,284 | 0 |
| `PNP/AC0FregePHPSwitchingCore.lean` | 3,498 | 598 | 405 | 233 | 540 | 58 | 598 | 0 |
| `PNP/AC0FregePHPKEval.lean` | 2,282 | 371 | 214 | 94 | 313 | 58 | 371 | 0 |
| `PNP/AC0FregePHPLowerBound.lean` | 963 | 264 | 76 | 24 | 187 | 77 | 264 | 0 |
| `PNP/BussFregePHPCountingCore.lean` | 2,499 | 789 | 739 | 273 | 789 | 0 | 789 | 0 |
| `PNP/BussFregePHPPolyProof.lean` | 1,368 | 342 | 329 | 36 | 338 | 4 | 342 | 0 |
| `PNP/AC0FregeTseitinCore.lean` | 3,138 | 619 | 446 | 112 | 583 | 36 | 619 | 0 |
| `PNP/AC0FregeTseitinSeparations.lean` | 3,372 | 1,375 | 171 | 102 | 1,209 | 166 | 1,375 | 0 |
| `PNP/ModularFregeCore.lean` | 3,189 | 1,199 | 839 | 412 | 1,139 | 60 | 1,199 | 0 |
| `PNP/ModularFregeTranslation.lean` | 3,123 | 732 | 419 | 53 | 637 | 95 | 732 | 0 |
| `PNP/ModularFregeParisWilkie.lean` | 2,906 | 718 | 406 | 197 | 611 | 107 | 718 | 0 |
| `PNP/ModularFregeRefutations.lean` | 3,180 | 511 | 207 | 98 | 393 | 118 | 511 | 0 |
| `PNP/ModularFregeSeparations.lean` | 2,684 | 983 | 612 | 74 | 875 | 108 | 983 | 0 |
| `PNP/ModularFregeXorFlatCore.lean` | 3,011 | 1,111 | 739 | 151 | 963 | 148 | 1,111 | 0 |
| `PNP/ModularFregeGridRefutation.lean` | 2,704 | 1,163 | 131 | 144 | 1,096 | 67 | 1,163 | 0 |
| `PNP/ModularFregeGridAssembly.lean` | 2,091 | 678 | 32 | 30 | 654 | 24 | 678 | 0 |
| `PNP/ModularFregeHierarchy.lean` | 1,556 | 358 | 80 | 50 | 253 | 105 | 358 | 0 |
| `PNP/SipserDepthTautologiesCore.lean` | 3,045 | 498 | 389 | 55 | 458 | 40 | 498 | 0 |
| `PNP/SipserDepthPHPUpperBound.lean` | 1,838 | 315 | 195 | 42 | 290 | 25 | 315 | 0 |
| `PNP/AC0FregeMultiSwitchingCore.lean` | 450 | 105 | 64 | 11 | 88 | 17 | 105 | 0 |
| `PNP/AC0FregeDepthHierarchyLB.lean` | 573 | 122 | 57 | 4 | 112 | 10 | 122 | 0 |
| `PNP/AC0FregeDepthHierarchyAtlas.lean` | 366 | 29 | 22 | 2 | 26 | 3 | 29 | 0 |
| `PNP/CompositeModulusPolynomialCore.lean` | 1,238 | 146 | 108 | 9 | 58 | 88 | 146 | 0 |
| `PNP/BBR94Mod6DegreeUpperBound.lean` | 1,137 | 148 | 95 | 14 | 80 | 68 | 148 | 0 |
| `PNP/CompositeModularFregeAndV0m.lean` | 3,429 | 781 | 192 | 69 | 745 | 36 | 781 | 0 |
| `PNP/PrimeVsCompositeACC0BarrierAtlas.lean` | 354 | 4 | 4 | 0 | 0 | 4 | 4 | 0 |
| **Subtotal (Core 27 Modules)** | **59,922** | **16,456** | **8,462** | **3,354** | **14,934** | **1,522** | **16,456** | **0** |
| `PNP/WeakPigeonholeCompositionCore.lean` | 3,241 | 607 | 417 | 154 | 563 | 44 | 607 | 0 |
| `PNP/ParisWilkieWoodsHalvingCore.lean` | 2,982 | 484 | 443 | 49 | 370 | 114 | 484 | 0 |
| `PNP/ParisWilkieWoodsHalvingCompiler.lean` | 2,783 | 598 | 444 | 76 | 449 | 149 | 598 | 0 |
| `PNP/QuasiPolyAC0FregeAndResPolylogWPHPCore.lean` | 2,923 | 654 | 165 | 59 | 415 | 239 | 654 | 0 |
| `PNP/KrajicekResKWPHPExpanderCore.lean` | 1,854 | 300 | 222 | 94 | 270 | 30 | 300 | 0 |
| `PNP/KrajicekResKWPHPLowerBoundCore.lean` | 2,152 | 167 | 82 | 29 | 133 | 34 | 167 | 0 |
| `PNP/KrajicekResKWPHPSwitchCore.lean` | 3,488 | 404 | 42 | 154 | 329 | 75 | 404 | 0 |
| `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean` | 649 | 118 | 69 | 16 | 105 | 13 | 118 | 0 |
| `PNP/PigeonholeSurplusPhaseTransitionAtlas.lean` | 368 | 8 | 8 | 0 | 3 | 5 | 8 | 0 |
| **Subtotal (Weak-PHP Phase Transition: 9 Modules)** | **20,440** | **3,340** | **1,892** | **631** | **2,637** | **703** | **3,340** | **0** |
| `PNP/OntoAndBijectivePHPCore.lean` | 3,499 | 704 | 201 | 129 | 331 | 373 | 686 | 18 |
| `PNP/GraphBijectivePHPExpanderResLB.lean` | 2,631 | 266 | 165 | 41 | 189 | 77 | 263 | 3 |
| `PNP/BIKPPWBijectivePHPAC0FregeLB.lean` | 3,099 | 882 | 162 | 106 | 758 | 124 | 881 | 1 |
| `PNP/PigeonholeVariantsAndTFNPAtlas.lean` | 1,519 | 291 | 53 | 21 | 44 | 247 | 285 | 6 |
| **Subtotal (Onto/Bijective/Graph PHP: 4 Modules)** | **10,748** | **2,143** | **581** | **297** | **1,322** | **821** | **2,115** | **28** |
| `PNP/DeletionAndSubstitutionRedundancyCore.lean` | 1,514 | 425 | 395 | 254 | 411 | 14 | 425 | 0 |
| `PNP/BussThapenBitPHPSPRProofs.lean` | 1,565 | 220 | 213 | 66 | 209 | 11 | 220 | 0 |
| `PNP/BussThapenPRToSPRDiscrepancy.lean` | 1,076 | 221 | 192 | 107 | 220 | 1 | 221 | 0 |
| `PNP/BussThapenDPRToDRATCore.lean` | 1,928 | 343 | 319 | 116 | 327 | 16 | 343 | 0 |
| `PNP/BussThapenDeletionCollapseAndPolyProofs.lean` | 163 | 23 | 23 | 0 | 13 | 10 | 23 | 0 |
| `PNP/BussThapenRATNoDeletionLowerBound.lean` | 1,538 | 192 | 183 | 4 | 75 | 117 | 192 | 0 |
| `PNP/InterferenceDeletionAndSRAtlas.lean` | 207 | 25 | 25 | 0 | 3 | 22 | 25 | 0 |
| **Subtotal (Buss–Thapen BitPHP Deletion/SR: 7 Modules)** | **7,991** | **1,449** | **1,350** | **547** | **1,258** | **191** | **1,449** | **0** |
| `PNP/WeakPigeonholeResArbitraryMCore.lean` | 1,425 | 227 | 227 | 28 | 199 | 28 | 227 | 0 |
| `PNP/RazborovPseudoWidthWPHPCore.lean` | 802 | 131 | 118 | 33 | 103 | 28 | 131 | 0 |
| `PNP/RazRazborovWPHPDAGResLB.lean` | 292 | 44 | 44 | 0 | 34 | 10 | 44 | 0 |
| `PNP/WeakPigeonholeResolutionAtlas.lean` | 140 | 3 | 3 | 0 | 0 | 3 | 3 | 0 |
| **Subtotal (Raz–Razborov WPHP Resolution: 4 Modules)** | **2,659** | **405** | **392** | **61** | **336** | **69** | **405** | **0** |
| `PNP/MonotoneSequentMLKCore.lean` | 3,301 | 1,519 | 1,343 | 948 | 1,479 | 40 | 1,519 | 0 |
| `PNP/BatcherMonotoneThresholdProofs.lean` | 2,956 | 538 | 421 | 80 | 490 | 48 | 538 | 0 |
| `PNP/MEFMonotoneThresholdCircuits.lean` | 1,890 | 315 | 263 | 19 | 292 | 23 | 315 | 0 |
| `PNP/AGPMonotoneSimulationOfLK.lean` | 2,709 | 522 | 266 | 157 | 459 | 63 | 522 | 0 |
| `PNP/MonotoneVsNonMonotoneProofsAtlas.lean` | 1,091 | 143 | 96 | 9 | 128 | 15 | 143 | 0 |
| **Subtotal (AGP Monotone `MLK`/`MEF`: 5 Modules)** | **11,947** | **3,037** | **2,389** | **1,213** | **2,848** | **189** | **3,037** | **0** |
| `PNP/BKZModularApproximateCountingCore.lean` | 2,039 | 294 | 275 | 45 | 156 | 138 | 290 | 4 |
| `PNP/BKZTodaCollapseBoundedArith.lean` | 947 | 139 | 122 | 51 | 77 | 62 | 137 | 2 |
| `PNP/BKZFlatAC0ModPFregeCollapse.lean` | 1,714 | 450 | 180 | 122 | 434 | 16 | 450 | 0 |
| `PNP/ModularCountingCollapseAtlas.lean` | 447 | 6 | 6 | 0 | 1 | 5 | 6 | 0 |
| **Subtotal (BKZ Modular Counting Collapse: 4 Modules)** | **5,147** | **889** | **583** | **218** | **668** | **221** | **883** | **6** |
| **Baseline Subtotal (60 Modules)** | **118,854** | **27,719** | **15,649** | **6,321** | **24,003** | **3,716** | **27,685** | **34** |
| `PNP/RelativizedWPHPRestingCore.lean` | 1,340 | 250 | 221 | 93 | 235 | 15 | 250 | 0 |
| `PNP/AMORelWPHPSwitchingLemma.lean` | 3,314 | 422 | 302 | 151 | 327 | 95 | 422 | 0 |
| `PNP/AMORelWPHPDNFRefutationLB.lean` | 1,896 | 200 | 136 | 57 | 166 | 34 | 200 | 0 |
| `PNP/RelativizedWPHPDNFAtlas.lean` | 271 | 6 | 6 | 0 | 1 | 5 | 6 | 0 |
| **Subtotal (AMO15 Relativized `WPHP` `Res(k)`: 4 Modules)** | **6,821** | **878** | **665** | **301** | **729** | **149** | **878** | **0** |
| `PNP/SBISmallRestrictionCore.lean` | 772 | 165 | 165 | 45 | 69 | 96 | 160 | 5 |
| `PNP/SBISmallRestrictionSwitchingLemma.lean` | 470 | 81 | 64 | 40 | 64 | 17 | 81 | 0 |
| `PNP/SBIKDNFResolutionLowerBounds.lean` | 1,244 | 227 | 201 | 61 | 166 | 61 | 227 | 0 |
| `PNP/SmallRestrictionSwitchingAtlas.lean` | 175 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| **Subtotal (SBI04 Small-Restriction `k`-DNF Switching: 4 Modules)** | **2,661** | **478** | **435** | **146** | **299** | **179** | **473** | **5** |
| `PNP/GridTseitinBlockAndKTreeCore.lean` | 635 | 133 | 133 | 25 | 126 | 7 | 133 | 0 |
| `PNP/HastadGridTseitinSwitchingCore.lean` | 1,084 | 260 | 254 | 80 | 238 | 22 | 257 | 3 |
| `PNP/HastadGridTseitinLowerBound.lean` | 709 | 244 | 244 | 3 | 217 | 27 | 244 | 0 |
| `PNP/GridTseitinAC0FregeAtlas.lean` | 125 | 3 | 3 | 0 | 1 | 2 | 3 | 0 |
| **Subtotal (Håstad21 Grid Tseitin `AC⁰_d`-Frege: 4 Modules)** | **2,553** | **640** | **634** | **108** | **582** | **58** | **637** | **3** |
| `PNP/BIKPRSModularCountingNSBasisCore.lean` | 939 | 120 | 88 | 0 | 8 | 112 | 112 | 8 |
| `PNP/BIKPRSCrossModulusDesignLowerBound.lean` | 993 | 115 | 99 | 2 | 44 | 71 | 103 | 12 |
| `PNP/BIKPRSAC0ModPFregeTranslationBridge.lean` | 1,200 | 161 | 108 | 18 | 60 | 101 | 156 | 5 |
| `PNP/AlgebraicModularCountingBIKPRSAtlas.lean` | 396 | 6 | 6 | 0 | 1 | 5 | 6 | 0 |
| **Subtotal (BIKPRS96 Algebraic Modular Counting: 4 Modules)** | **3,528** | **402** | **301** | **20** | **113** | **289** | **377** | **25** |
| `PNP/HajosCalculusCore.lean` | 2,943 | 839 | 563 | 95 | 824 | 15 | 839 | 0 |
| `PNP/ExtendedFregeSimulatesHajos.lean` | 3,246 | 2,109 | 985 | 379 | 1,966 | 143 | 2,109 | 0 |
| `PNP/HajosSimulatesExtendedFrege.lean` | 3,039 | 1,161 | 585 | 93 | 1,136 | 25 | 1,161 | 0 |
| `PNP/GraphColoringAndHajosEFAtlas.lean` | 1,486 | 782 | 113 | 139 | 730 | 52 | 782 | 0 |
| **Subtotal (Pitassi–Urquhart95 Hajós `≡_p ER ≡_p EF`: 4 Modules)** | **10,714** | **4,891** | **2,246** | **706** | **4,656** | **235** | **4,891** | **0** |
| `PNP/TreeContractionAndRakeCompressCore.lean` | 1,258 | 565 | 539 | 386 | 562 | 3 | 565 | 0 |
| `PNP/BussTreeContractionFormulaEval.lean` | 1,564 | 288 | 256 | 77 | 267 | 21 | 288 | 0 |
| `PNP/BussBalancedFormulaAndFregeBridge.lean` | 1,789 | 413 | 249 | 55 | 362 | 51 | 413 | 0 |
| `PNP/TreeContractionAndBFVPAtlas.lean` | 334 | 4 | 4 | 0 | 1 | 3 | 4 | 0 |
| **Subtotal (Buss93 Parallel Tree Contraction & `BFVP ∈ NC¹`: 4 Modules)** | **4,945** | **1,270** | **1,048** | **518** | **1,192** | **78** | **1,270** | **0** |
| `PNP/KrajicekRLogAndWPHPCore.lean` | 1,158 | 230 | 168 | 38 | 201 | 29 | 230 | 0 |
| `PNP/KrajicekRLogWPHPUpperBounds.lean` | 938 | 231 | 152 | 57 | 208 | 23 | 231 | 0 |
| `PNP/KrajicekWPHPBoundedArithAndSeparations.lean` | 615 | 80 | 51 | 0 | 65 | 15 | 80 | 0 |
| `PNP/WeakPigeonholeRLogAtlas.lean` | 314 | 8 | 8 | 0 | 1 | 7 | 8 | 0 |
| **Subtotal (Krajíček01 `R(log)` `WPHP` & Separations: 4 Modules)** | **3,025** | **549** | **379** | **95** | **475** | **74** | **549** | **0** |
| `PNP/CookMoriokaTreeRecVNC1Core.lean` | 2,797 | 977 | 549 | 375 | 775 | 202 | 977 | 0 |
| `PNP/CookMoriokaVNC1FregeTranslation.lean` | 1,223 | 352 | 146 | 107 | 312 | 40 | 352 | 0 |
| `PNP/CookMoriokaVNC1HierarchyAndWitness.lean` | 919 | 73 | 51 | 9 | 56 | 17 | 73 | 0 |
| `PNP/VNC1AndQuantifiedPropAtlas.lean` | 138 | 3 | 3 | 0 | 0 | 3 | 3 | 0 |
| **Subtotal (Cook–Morioka05 `VNC¹`, `TreeRec`, & `G_0 ≡_p Frege`: 4 Modules)** | **5,077** | **1,405** | **749** | **491** | **1,143** | **262** | **1,405** | **0** |
| **Subtotal (Pillars 13–20: 32 Modules)** | **39,324** | **10,513** | **6,457** | **2,385** | **9,189** | **1,324** | **10,480** | **33** |
| `PNP/ExpanderRestrictionAndTseitinCore.lean` | 346 | 40 | 40 | 13 | 37 | 3 | 40 | 0 |
| `PNP/PRSTExpanderSwitchingLemmaCore.lean` | 1,129 | 257 | 236 | 130 | 190 | 67 | 254 | 3 |
| `PNP/PRSTPolylogFregeTseitinLB.lean` | 822 | 111 | 111 | 3 | 69 | 42 | 109 | 2 |
| `PNP/ExpanderSwitchingFregeAtlas.lean` | 163 | 11 | 11 | 0 | 5 | 6 | 11 | 0 |
| **Subtotal (PRST16 Expander Switching & Tseitin: 4 Modules)** | **2,460** | **419** | **398** | **146** | **301** | **118** | **414** | **5** |
| `PNP/DeepInferenceCalculusOfStructuresCore.lean` | 2,890 | 1,532 | 1,369 | 723 | 1,515 | 17 | 1,532 | 0 |
| `PNP/BruscoliGuglielmiSKSEquivFrege.lean` | 2,879 | 873 | 370 | 249 | 792 | 81 | 873 | 0 |
| `PNP/JerabekCutFreeKSQuasiPolySim.lean` | 3,499 | 982 | 624 | 164 | 909 | 73 | 982 | 0 |
| `PNP/DeepInferenceProofComplexityAtlas.lean` | 1,337 | 259 | 84 | 13 | 235 | 24 | 259 | 0 |
| **Subtotal (Jeřábek09 / BG09 Deep Inference: 4 Modules)** | **10,605** | **3,646** | **2,447** | **1,149** | **3,451** | **195** | **3,646** | **0** |
| `PNP/BKZModularCountingAxiomsCore.lean` | 3,482 | 488 | 239 | 90 | 254 | 234 | 488 | 0 |
| `PNP/BKZBoundedDepthModPCollapse.lean` | 2,590 | 345 | 149 | 16 | 260 | 85 | 344 | 1 |
| `PNP/BKZBoundedArithmeticV0ModPCollapse.lean` | 637 | 45 | 41 | 0 | 24 | 21 | 45 | 0 |
| `PNP/ModularCountingCollapseBKZAtlas.lean` | 259 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| **Subtotal (BKZ15 Modular Counting Collapse II: 4 Modules)** | **6,968** | **883** | **434** | **106** | **538** | **345** | **882** | **1** |
| `PNP/RazborovPRGClosureOperatorCore.lean` | 612 | 79 | 79 | 3 | 10 | 69 | 77 | 2 |
| `PNP/RazborovPRGResKLowerBound.lean` | 549 | 93 | 88 | 17 | 63 | 30 | 92 | 1 |
| `PNP/RazborovPRGPCRLowerBound.lean` | 255 | 18 | 18 | 0 | 8 | 10 | 18 | 0 |
| `PNP/PRGHardForResKAndPCRAtlas.lean` | 148 | 10 | 10 | 0 | 3 | 7 | 10 | 0 |
| **Subtotal (Razborov15 PRG `Res(k)` & `PCR`: 4 Modules)** | **1,564** | **200** | **195** | **20** | **84** | **116** | **197** | **3** |
| **Subtotal (Pillars 21–24: 16 Modules)** | **21,597** | **5,148** | **3,474** | **1,421** | **4,374** | **774** | **5,139** | **9** |
| `PNP/BoundedDepthSequentLKCore.lean` | 3,494 | 1,259 | 741 | 591 | 1,174 | 85 | 1,259 | 0 |
| `PNP/KrajicekSipserAndDepthHierarchyCore.lean` | 1,756 | 265 | 132 | 60 | 224 | 41 | 265 | 0 |
| `PNP/KrajicekDepthDVsDPlusOneSeparation.lean` | 814 | 116 | 75 | 0 | 80 | 36 | 116 | 0 |
| `PNP/ConstantDepthProofHierarchyAtlas.lean` | 341 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| **Subtotal (Krajíček94 `LK_d` Depth Hierarchy: 4 Modules)** | **6,405** | **1,645** | **953** | **651** | **1,478** | **167** | **1,645** | **0** |
| `PNP/ABERes2BottleneckCore.lean` | 655 | 100 | 97 | 22 | 48 | 52 | 97 | 3 |
| `PNP/ABERes2RandomAndExpanderLB.lean` | 392 | 48 | 48 | 0 | 34 | 14 | 48 | 0 |
| `PNP/ABERes2WeakPHPLowerBound.lean` | 291 | 24 | 24 | 0 | 5 | 19 | 24 | 0 |
| `PNP/Res2BottleneckLowerBoundsAtlas.lean` | 209 | 6 | 6 | 0 | 0 | 6 | 6 | 0 |
| **Subtotal (ABE02 `Res(2)` Bottleneck Bounds: 4 Modules)** | **1,547** | **178** | **175** | **22** | **87** | **91** | **175** | **3** |
| `PNP/StructuredPHPCore.lean` | 1,783 | 379 | 311 | 155 | 327 | 52 | 379 | 0 |
| `PNP/KrajicekPullbackAndIterability.lean` | 1,333 | 249 | 167 | 34 | 177 | 72 | 249 | 0 |
| `PNP/KrajicekImplicitRamseyHardness.lean` | 2,896 | 452 | 283 | 77 | 356 | 96 | 452 | 0 |
| `PNP/StructuredPHPAndHardTautologiesAtlas.lean` | 418 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| **Subtotal (Krajíček05 Structured PHP & Implicit: 4 Modules)** | **6,430** | **1,085** | **766** | **266** | **860** | **225** | **1,085** | **0** |
| `PNP/KrajicekPseudoSurjectiveCore.lean` | 756 | 209 | 205 | 142 | 152 | 57 | 209 | 0 |
| `PNP/KrajicekDWPHPStudentTeacherEngine.lean` | 441 | 61 | 61 | 11 | 47 | 14 | 61 | 0 |
| `PNP/KrajicekDWPHPCircuitLBAndHardness.lean` | 340 | 28 | 28 | 0 | 17 | 11 | 28 | 0 |
| `PNP/DualWeakPHPAndPseudoSurjectivityAtlas.lean` | 208 | 10 | 10 | 0 | 0 | 10 | 10 | 0 |
| **Subtotal (Krajíček04 dWPHP & Pseudo-Surjectivity: 4 Modules)** | **1,745** | **308** | **304** | **153** | **216** | **92** | **308** | **0** |
| `PNP/HG91SmallDepthThresholdCore.lean` | 1,230 | 290 | 290 | 133 | 170 | 120 | 290 | 0 |
| `PNP/HG91NOFAndCliqueThresholdLB.lean` | 850 | 119 | 111 | 9 | 75 | 44 | 118 | 1 |
| `PNP/HG91Depth3ThresholdSeparation.lean` | 2,546 | 395 | 221 | 50 | 219 | 176 | 395 | 0 |
| `PNP/SmallDepthThresholdHG91Atlas.lean` | 463 | 20 | 20 | 0 | 1 | 19 | 20 | 0 |
| **Subtotal (HG91 Small-Depth Threshold Circuits: 4 Modules)** | **5,089** | **824** | **642** | **192** | **465** | **359** | **823** | **1** |
| `PNP/BBPCombinatorialTautologiesCore.lean` | 3,346 | 812 | 786 | 87 | 653 | 159 | 812 | 0 |
| `PNP/BBPBondyAndKruskalKatonaFregeUB.lean` | 3,478 | 1,566 | 889 | 28 | 1,266 | 300 | 1,566 | 0 |
| `PNP/BBPOddtownMatrixAndFranklBarrier.lean` | 1,427 | 356 | 216 | 69 | 277 | 79 | 353 | 3 |
| `PNP/HardExamplesForFregeAtlas.lean` | 466 | 6 | 6 | 0 | 0 | 6 | 6 | 0 |
| **Subtotal (BBP95 Hard Examples for Frege: 4 Modules)** | **8,717** | **2,740** | **1,897** | **184** | **2,196** | **544** | **2,737** | **3** |
| `PNP/KS04ChebyshevAndDecisionListPTFCore.lean` | 885 | 165 | 159 | 58 | 73 | 92 | 161 | 4 |
| `PNP/KS04DNFPtFDegreeNOneThirdCore.lean` | 561 | 62 | 62 | 4 | 17 | 45 | 62 | 0 |
| `PNP/KS04DNFLearningAndSharpnessTheorem.lean` | 645 | 90 | 90 | 1 | 12 | 78 | 84 | 6 |
| `PNP/DNFLearningPTFKS04Atlas.lean` | 424 | 44 | 44 | 5 | 24 | 20 | 44 | 0 |
| **Subtotal (KS04 DNF PTF & Learning: 4 Modules)** | **2,515** | **361** | **355** | **68** | **126** | **235** | **351** | **10** |
| `PNP/RS10ForsterSignRankCore.lean` | 2,825 | 206 | 94 | 29 | 67 | 139 | 203 | 3 |
| `PNP/RS10SmoothDualMPPolyCore.lean` | 3,213 | 394 | 332 | 9 | 253 | 141 | 388 | 6 |
| `PNP/RS10AC0SignRankLowerBoundTheorem.lean` | 965 | 96 | 70 | 6 | 38 | 58 | 95 | 1 |
| `PNP/SignRankAC0RazborovSherstov10Atlas.lean` | 246 | 51 | 51 | 0 | 0 | 51 | 51 | 0 |
| **Subtotal (RS10 Sign-Rank of `AC⁰`: 4 Modules)** | **7,249** | **747** | **547** | **44** | **358** | **389** | **737** | **10** |
| `PNP/Hastad14CommonDecisionTreeCore.lean` | 3,217 | 841 | 710 | 503 | 690 | 151 | 841 | 0 |
| `PNP/Hastad14CircuitCollapseCore.lean` | 2,766 | 599 | 467 | 324 | 506 | 93 | 599 | 0 |
| `PNP/Hastad14OptimalParityCorrelationTheorem.lean` | 2,812 | 353 | 267 | 124 | 258 | 95 | 353 | 0 |
| `PNP/ParityCorrelationHastad14Atlas.lean` | 1,060 | 88 | 26 | 17 | 76 | 12 | 88 | 0 |
| **Subtotal (Håstad14 Optimal `AC⁰` Parity Correlation: 4 Modules)** | **9,855** | **1,881** | **1,470** | **968** | **1,530** | **351** | **1,881** | **0** |
| `PNP/BT88MonoidProgramCore.lean` | 3,479 | 656 | 440 | 214 | 479 | 177 | 638 | 18 |
| `PNP/BT88AperiodicMonoidAC0Equiv.lean` | 3,442 | 745 | 319 | 205 | 400 | 345 | 702 | 43 |
| `PNP/BT88SolvableMonoidACC0Equiv.lean` | 2,685 | 408 | 160 | 99 | 253 | 155 | 400 | 8 |
| `PNP/FiniteMonoidsNC1BT88Atlas.lean` | 345 | 10 | 10 | 0 | 1 | 9 | 10 | 0 |
| **Subtotal (BT88 Finite Monoids & `NC¹` Trichotomy: 4 Modules)** | **9,951** | **1,819** | **929** | **518** | **1,133** | **686** | **1,750** | **69** |
| `PNP/GHRWeightBoundMurogaCore.lean` | 2,228 | 548 | 516 | 193 | 276 | 272 | 544 | 4 |
| `PNP/GHRWeightedToUnweightedMajCore.lean` | 2,691 | 295 | 295 | 10 | 74 | 221 | 295 | 0 |
| `PNP/GHRThresholdDepthHierarchyTheorem.lean` | 3,003 | 514 | 307 | 136 | 295 | 219 | 514 | 0 |
| `PNP/WeightedVsMajorityThresholdGHR92Atlas.lean` | 322 | 22 | 22 | 0 | 0 | 22 | 22 | 0 |
| **Subtotal (GHR92 Majority vs. Weighted Thresholds: 4 Modules)** | **8,244** | **1,379** | **1,140** | **339** | **645** | **734** | **1,375** | **4** |
| `PNP/CSV84AC0ReducibilityCore.lean` | 2,010 | 518 | 477 | 194 | 375 | 143 | 518 | 0 |
| `PNP/CSV84CarrySaveMajorityEquivCore.lean` | 2,707 | 348 | 323 | 8 | 110 | 238 | 348 | 0 |
| `PNP/CSV84CompleteAC0HierarchyTheorem.lean` | 1,091 | 189 | 103 | 36 | 84 | 105 | 189 | 0 |
| `PNP/ConstantDepthReducibilityCSV84Atlas.lean` | 1,001 | 114 | 40 | 4 | 41 | 73 | 114 | 0 |
| **Subtotal (CSV84 Constant-Depth Reducibility: 4 Modules)** | **6,809** | **1,169** | **943** | **242** | **610** | **559** | **1,169** | **0** |
| `PNP/BS94ComplexModPolyCore.lean` | 727 | 78 | 78 | 3 | 27 | 51 | 73 | 5 |
| `PNP/BS94PrimePowerAndCompositeDegreeCore.lean` | 1,619 | 117 | 94 | 1 | 20 | 97 | 113 | 4 |
| `PNP/BS94ModCircuitLowerBoundTheorem.lean` | 2,125 | 179 | 148 | 2 | 80 | 99 | 177 | 2 |
| `PNP/ComplexModPolyBarringtonStraubing94Atlas.lean` | 249 | 4 | 4 | 0 | 0 | 4 | 4 | 0 |
| **Subtotal (BS94 Complex Mod Polynomials & Counting: 4 Modules)** | **4,720** | **378** | **324** | **6** | **127** | **251** | **367** | **11** |
| `PNP/Zwick91UnateBasisGateElimCore.lean` | 2,730 | 463 | 134 | 76 | 429 | 34 | 463 | 0 |
| `PNP/Zwick91Mod3AndThresholdCaseCore.lean` | 3,375 | 541 | 29 | 14 | 467 | 74 | 541 | 0 |
| `PNP/Zwick91FourNCircuitLowerBoundTheorem.lean` | 1,194 | 262 | 70 | 69 | 215 | 47 | 262 | 0 |
| `PNP/SymmetricCircuitLBZwick91Atlas.lean` | 225 | 6 | 6 | 0 | 1 | 5 | 6 | 0 |
| **Subtotal (Zwick91 `4n - 9` `U_2` Circuit LB: 4 Modules)** | **7,524** | **1,272** | **239** | **159** | **1,112** | **160** | **1,272** | **0** |
| `PNP/Boppana97AverageSensitivityCore.lean` | 1,409 | 242 | 121 | 116 | 151 | 91 | 232 | 10 |
| `PNP/Boppana97DNFInfluenceBoundCore.lean` | 3,186 | 477 | 229 | 220 | 331 | 146 | 476 | 1 |
| `PNP/Boppana97AC0AvgSensTheorem.lean` | 3,408 | 459 | 131 | 135 | 312 | 147 | 453 | 6 |
| `PNP/AC0AverageSensitivityBoppana97Atlas.lean` | 1,443 | 157 | 48 | 34 | 121 | 36 | 157 | 0 |
| **Subtotal (Boppana97 `AC⁰` Average Sensitivity: 4 Modules)** | **9,446** | **1,335** | **529** | **505** | **915** | **420** | **1,318** | **17** |
| `PNP/Smol93HilbertDimensionCore.lean` | 832 | 128 | 63 | 5 | 40 | 88 | 128 | 0 |
| `PNP/Smol93ExactModAndMajDegreeCore.lean` | 1,169 | 127 | 61 | 4 | 19 | 108 | 127 | 0 |
| `PNP/Smol93AC0pLinearAlgebraLBTheorem.lean` | 1,247 | 286 | 92 | 5 | 232 | 54 | 286 | 0 |
| `PNP/PolynomialDimensionSmolensky93Atlas.lean` | 452 | 22 | 13 | 1 | 9 | 13 | 22 | 0 |
| **Subtotal (Smolensky93 Hilbert Polynomial Dimension: 4 Modules)** | **3,700** | **563** | **229** | **15** | **300** | **263** | **563** | **0** |
| `PNP/HRST17SipserFunctionCore.lean` | 2,003 | 351 | 140 | 166 | 220 | 131 | 351 | 0 |
| `PNP/HRST17ProjectionSwitchingCore.lean` | 3,493 | 348 | 134 | 176 | 249 | 99 | 348 | 0 |
| `PNP/HRST17AverageCaseDepthHierarchyTheorem.lean` | 3,494 | 443 | 113 | 157 | 284 | 159 | 443 | 0 |
| `PNP/AC0DepthHierarchyHRST17Atlas.lean` | 1,279 | 208 | 28 | 26 | 183 | 25 | 208 | 0 |
| **Subtotal (HRST17 Average-Case `AC⁰` Depth Hierarchy: 4 Modules)** | **10,269** | **1,350** | **415** | **525** | **936** | **414** | **1,350** | **0** |
| `PNP/Nisan91AC0DesignCore.lean` | 1,328 | 205 | 102 | 42 | 117 | 88 | 204 | 1 |
| `PNP/Nisan91ParityHardnessPRGCore.lean` | 2,555 | 522 | 174 | 244 | 433 | 89 | 522 | 0 |
| `PNP/Nisan91AC0UnconditionalPRGTheorem.lean` | 756 | 84 | 33 | 8 | 44 | 40 | 84 | 0 |
| `PNP/AC0PseudorandomBitsNisan91Atlas.lean` | 1,123 | 84 | 27 | 15 | 60 | 24 | 84 | 0 |
| **Subtotal (Nisan91 Unconditional `AC⁰` PRG: 4 Modules)** | **5,762** | **895** | **336** | **309** | **654** | **241** | **894** | **1** |
| `PNP/ABO84ProbAC0CircuitCore.lean` | 1,640 | 402 | 375 | 177 | 346 | 56 | 402 | 0 |
| `PNP/ABO84DepthAmplificationCore.lean` | 1,094 | 52 | 47 | 1 | 20 | 32 | 52 | 0 |
| `PNP/ABO84RandomizedAC0CollapseTheorem.lean` | 3,116 | 458 | 366 | 68 | 347 | 111 | 458 | 0 |
| `PNP/ProbabilisticAC0AjtaiBenOr84Atlas.lean` | 1,038 | 63 | 46 | 12 | 49 | 14 | 63 | 0 |
| **Subtotal (ABO84 Probabilistic `AC⁰` Collapse: 4 Modules)** | **6,888** | **975** | **834** | **258** | **762** | **213** | **975** | **0** |
| `PNP/AW85KWiseRestrictionCore.lean` | 2,912 | 602 | 499 | 222 | 388 | 214 | 599 | 3 |
| `PNP/AW85IteratedSimplificationCore.lean` | 3,380 | 759 | 681 | 412 | 657 | 102 | 759 | 0 |
| `PNP/AW85SubexpAC0DerandTheorem.lean` | 926 | 130 | 125 | 50 | 95 | 35 | 130 | 0 |
| `PNP/UniformAC0DerandAjtaiWigderson85Atlas.lean` | 1,164 | 166 | 125 | 74 | 155 | 11 | 166 | 0 |
| **Subtotal (AW85 Uniform `AC⁰` Derandomization: 4 Modules)** | **8,382** | **1,657** | **1,430** | **758** | **1,295** | **362** | **1,654** | **3** |
| `PNP/BIS90DlogtimeUniformityCore.lean` | 3,497 | 1,226 | 1,035 | 639 | 1,157 | 69 | 1,226 | 0 |
| `PNP/BIS90FirstOrderBitLogicCore.lean` | 3,469 | 1,875 | 1,609 | 1,075 | 1,818 | 57 | 1,875 | 0 |
| `PNP/BIS90AC0FOBitEquivalenceTheorem.lean` | 3,496 | 882 | 366 | 201 | 818 | 64 | 882 | 0 |
| `PNP/UniformityWithinNC1BIS90Atlas.lean` | 1,050 | 382 | 209 | 148 | 352 | 30 | 382 | 0 |
| **Subtotal (BIS90 `DLOGTIME`-Uniformity Within `NC¹`: 4 Modules)** | **11,512** | **4,365** | **3,219** | **2,063** | **4,145** | **220** | **4,365** | **0** |
| **Subtotal (Pillars 25–45: 84 Modules)** | **142,759** | **26,926** | **17,676** | **8,245** | **19,950** | **6,976** | **26,794** | **132** |
| **Grand Total (192 Modules)** | **322,534** | **70,306** | **43,256** | **18,372** | **57,516** | **12,790** | **70,098** | **208** |

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 2 --- Proof Systems and Propositional Syntax

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 2.1 (`AC⁰`-Frege `PK_d` & `PK`) | `PNP/ParisWilkieAC0FregeCore.lean`, `PNP/BussFregePHPCountingCore.lean` | `AC0Sequent`, `AC0FregeStep`, `AC0FregeDerivation`, `ac0PKFregeSystem`, `FregeDerivation`, `FregeRefutation`, `pkFregeSystem`, `ac0Frege_refutation_sound`, `frege_refutation_sound`, `ac0Frege_embeds_in_frege` | L1811, L1873, L2255, L2309 / L99, L127, L210 | `[propext, Quot.sound]` |
| Def. 2.2 (`p`-simulation) | `PNP/BussFregePHPPolyProof.lean` | `PSimulates`, `cnfSize`, `treeResSystem` | L826, L795, L831 | `#[]` / `[propext, Quot.sound]` |
| §2.2 ($\mathrm{Res}(k)$, $\mathrm{Res}(\mathrm{polylog}\,n)$, & `wphpSurplusCNF`) | `PNP/ResKCoreAndHierarchy.lean`, `PNP/WeakPigeonholeCompositionCore.lean`, `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean` | `ResKProof`, `resKSystem`, `wphpSurplusCNF`, `wphpSurplusCNF_unsat`, `wphpSurplusCNF_succ_eq_phpCNF`, `resPolylogSystem`, `resLogSystem` | L455, L509 (`ResKCore`) / L116, L120, L144 (`WeakPigeonhole`) / L67, L74 (`QuasiPoly...`) | `#[]` (`wphpSurplusCNF`) / `[propext, Quot.sound]` |

### Section 3 --- Two-Sorted Bounded Arithmetic and the Paris–Wilkie Translation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 ($\Sigma^B_0$ and $\Sigma^B_0[2]$ formulas) | `PNP/ParisWilkieAC0FregeCore.lean` | `NumTerm`, `SigmaB0Form`, `satSigmaB0`, `SigmaB0Mod2Form`, `satSigmaB0Mod2`, `substNum`, `satSigmaB0_substNum`, `substStr`, `satSigmaB0_substStr` | L100, L235, L261, L673, L701 | `#[]` / `[propext, Quot.sound]` |
| Thm. 3.2 (Paris–Wilkie $\Sigma^B_0 \to \mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeCore.lean` | `pwTranslate`, `pwNoXorToAC0Circuit`, `paris_wilkie_sigmaB0_to_ac0` | L760, L1548, L1577 | `[propext, Quot.sound]` |
| Cor. 3.3 ($V^0 \subsetneq V^0[2]$ definability) | `PNP/ParisWilkieAC0FregeCore.lean` | `v0_sigmaB0_cannot_define_parity`, `v0_mod2_defines_parity`, `v0_strictly_weaker_than_v0_mod2_definability` | L1714, L1734, L1751 | `[propext, Quot.sound]` |
| Thm. 3.4 (Paris–Wilkie proof translation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `V0Proof`, `v0Proof_sound`, `compileV0Proof`, `paris_wilkie_v0_proof_to_ac0_frege`, `ac0_frege_superpoly_lb_implies_v0_unprovable` | L73, L168, L2144, L2158, L2245 | `[propext, Quot.sound]` |
| Thm. 3.5 ($V^0$ $\Sigma^B_1$ witnessing in $\mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `V0SigmaB1Proof`, `extractV0Witness`, `v0_sigma11_witnessing_in_ac0` | L2453, L2868, L2881 | `[propext, Quot.sound]` |
| Cor. 3.6 ($V^0 \subsetneq V^0[2]$ provability separation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `isParityPrefixForm`, `v0_cannot_prove_parity_comprehension`, `v0_mod2_witnesses_parity_prefix`, `v0_strictly_weaker_than_v0_mod2` | L2916, L2971, L3017, L3077 | `[propext, Quot.sound]` |

### Section 4 --- PHP-Switching Lemma, $k$-Evaluations, and Ajtai's $V^0 \nvdash \mathrm{PHP}$

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (PHP-Switching Lemma) | `PNP/AC0FregePHPSwitchingCore.lean` | `PMatch`, `allMatchings_card_step`, `PHPTree`, `canonPHPTree`, `StepCode`, `decodeBad`, `php_switching_lemma`, `exists_good_matching_for_family` | L65, L1180, L1239, L2010, L2378, L2541, L3323, L3438 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 ($k$-evaluation soundness) | `PNP/AC0FregePHPKEval.lean` | `exists_good_extension_for_family`, `kevalTree`, `towerUp_le_pow`, `iterated_php_switching_collapse`, `keval_sound_for_ac0Frege` | L871, L1214, L1345, L1500, L2202 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (Exponential & superpoly $\mathrm{AC}^0$-Frege $\mathrm{PHP}_n$ LB) | `PNP/AC0FregePHPLowerBound.lean` | `natRoot`, `ac0_frege_php_exponential_lower_bound`, `ac0_frege_php_superpoly_lower_bound` | L89, L138, L176 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.4 (Ajtai $V^0 \nvdash \mathrm{PHP}$) | `PNP/AC0FregePHPLowerBound.lean` | `phpSigmaB0Form`, `phpSigmaB0Form_true_standard`, `v0_php_derivation_to_phpCNF_refutation`, `v0_cannot_prove_php` | L234, L239, L775, L880 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Buss's Polynomial-Size Frege Refutation and Separations

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Lem. 5.1 (Hybrid counting invariants) | `PNP/BussFregePHPCountingCore.lean`, `PNP/BussFregePHPPolyProof.lean` | `BForm`, `Derives`, `derives_of_valid`, `countBits_size_le`, `frege_count_inc_single_bit`, `frege_php_col_sum_le_n`, `frege_php_row_sum_ge_n_add_1` | L220, L389, L1064, L1508, L1976 / L551, L559 | `[propext, Quot.sound]` |
| Thm. 5.2 (Buss polynomial-size Frege $\mathrm{PHP}_n$ proof) | `PNP/BussFregePHPPolyProof.lean` | `buss_frege_php_poly_proof` | L786 | `[propext, Quot.sound]` |
| Thm. 5.3 & Fig. 2 (Simulations & separations) | `PNP/BussFregePHPPolyProof.lean` | `frege_p_simulates_ac0_frege`, `frege_p_simulates_dagRes`, `frege_strictly_stronger_than_treeRes`, `frege_strictly_stronger_than_ac0_frege`, `dagRes_cannot_p_simulate_frege_of_php_lower_bound`, `buss_frege_php_unconditional_separation_synthesis` | L837, L1101, L1254, L1298, L1317, L1359 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Tseitin Separations, Modular $\mathrm{AC}^0[p]$-Frege, and the Constant-Depth Hierarchy

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 6.1 (Ben-Sasson $\mathrm{AC}^0$-Frege Tseitin LB & $\mathrm{AC}^0\text{-Frege} \subsetneq_p \mathrm{AC}^0[2]\text{-Frege}$) | `PNP/AC0FregeTseitinCore.lean`, `PNP/AC0FregeTseitinSeparations.lean` | `benSassonGraph`, `benSassonGraph_degree_le_three`, `ac0Frege_tseitin_exponential_lower_bound`, `ac0Frege_tseitin_hilbert_lower_bound`, `ac02Frege_strictly_p_dominates_ac0Frege`, `ac02_vs_ac0_tseitin_separation` | L1960, L2600 / L1622, L3036, L3330, L3351 | `benSassonGraph`: `[propext, Quot.sound]`; separations: `[propext, Classical.choice, Quot.sound]` |
| Def. 6.2 ($\mathrm{AC}^0[p]$-Frege & soundness) | `PNP/ModularFregeCore.lean` | `AC0ModPFregeDerivation`, `ac0ModPFrege_sound`, `ac0ModPFrege_refutation_sound`, `ac0ModPFregeSystem` | L787, L814, L831, L842 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.2 ($\mathrm{DAGRes} \subsetneq_p \mathrm{AC}^0\text{-Frege}$, $V^0[p] \to \mathrm{AC}^0[p]\text{-Frege}$, & $p \ne q$ reflection) | `PNP/ModularFregeXorFlatCore.lean`, `PNP/ModularFregeGridRefutation.lean`, `PNP/ModularFregeGridAssembly.lean`, `PNP/ModularFregeTranslation.lean`, `PNP/ModularFregeParisWilkie.lean`, `PNP/ModularFregeRefutations.lean`, `PNP/ModularFregeSeparations.lean`, `PNP/ModularFregeHierarchy.lean` | `modPGateExtTrace`, `modPGateExtDeriv`, `v0ModP_translates_to_ac0ModPFrege`, `ac0ModP_lower_bound_implies_v0ModP_unprovable`, `v0ModP_modQ_reflection_and_incomparability`, `modP_modQ_pairwise_incomparability`, `dagRes_cannot_p_simulate_ac0PKFrege`, `ac0PKFrege_strictly_p_dominates_dagRes`, `master_constant_depth_propositional_hierarchy` | L611, L647 (`ParisWilkie`) / L2490, L2515, L2616, L2652 (`Separations`) / L1223, L1265, L1501 (`Hierarchy`) | `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Strict Infinite Depth-by-Depth Hierarchy Inside $\mathrm{AC}^0$-Frege

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 7.1 & Fig. 3 (Sipser formulas, $B$-ary exact-counting trees, & budgeted derivability) | `PNP/SipserDepthTautologiesCore.lean` | `sipserFormula`, `baryCount`, `AC0DerivesL`, `baryCount_exclusivity`, `baryCount_inc_single_leaf`, `baryCount_all_false`, `baryCount_active_true` | L193, L382, L773, L2127, L2305, L2584, L2697 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Subexponential $B$-ary PHP upper bound & linear-size `depthSepCNF`) | `PNP/SipserDepthPHPUpperBound.lean` | `ac0Frege_php_depth_subexp_ub`, `sepTargetDepth`, `lt_sepTargetDepth`, `depthSepCNF`, `depthSepCNF_unsat`, `depthSepCNF_size_poly`, `ac0Frege_depthSepCNF_poly_ub`, `ac0Frege_depthSepCNF_pk_ub` | L1050, L1590, L1594, L1686, L1690, L1721, L1776, L1830 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.3 (Depth-$0$ emptiness, exact-depth padding pullback, & infinite strict $\mathrm{AC}^0_d$-Frege depth chain) | `PNP/AC0FregeMultiSwitchingCore.lean`, `PNP/AC0FregeDepthHierarchyLB.lean` | `ac0Frege_depth_zero_empty`, `ac0PKFregeSystem_p_simulates_of_le`, `strict_p_separation_of_depth_tradeoff`, `ac0Frege_pad_pullback`, `ac0Frege_php_keval_contradiction`, `ac0Frege_depthSepCNF_pullback_lb`, `ac0Frege_depthSepCNF_superpoly_lb`, `ac0Frege_not_p_simulates_higher_depth`, `ac0Frege_php_not_p_simulates_higher_depth`, `ac0Frege_strict_depth_separation`, `depthChain`, `ac0Frege_infinite_strict_depth_chain`, `ac0Frege_strictly_increasing_hierarchy`, `no_fixed_depth_simulates_ac0Frege` | L106, L164, L178, L340, L433, L442 (`MultiSwitchingCore`) / L340, L363, L374, L515, L526, L543, L550, L563 (`DepthHierarchyLB`) | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.4 & Fig. 4 (Prover--Liar depth calibration, $V^0$ bridge, & grand atlas) | `PNP/AC0FregeDepthHierarchyAtlas.lean` | `depthSepCNF_prover_liar_depth_separation`, `v0_paris_wilkie_depth_calibration`, `ac0Frege_depth_hierarchy_grand_atlas` | L122, L256, L294 | `[propext, Classical.choice, Quot.sound]` |

### Section 8 --- Composite-Modulus Degree Collapse, BBR94, and $\mathrm{AC}^0[m]$-Frege Barriers

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 8.1 (`ZModMLPoly`, weak/strong reps, & `IsElemSymPoly`) | `PNP/CompositeModulusPolynomialCore.lean`, `PNP/BBR94Mod6DegreeUpperBound.lean` | `ZModMLPoly`, `ZModMLPoly.degree`, `WeakRepMod`, `StrongRepMod`, `IsElemSymPoly` | L66, L75, L179, L184 / L895 | `ZModMLPoly`: `[propext, Quot.sound]`; predicates: `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.2 (Universal strong-degree wall & prime/prime-power weak walls) | `PNP/CompositeModulusPolynomialCore.lean` | `multilinear_mobius_inversion`, `orStrongPoly`, `strongRep_or_deg_eq_n`, `weakRep_or_mod2_deg_eq_n`, `lucas_choose_add_primePow_sub_one`, `or_weakRep_prime_deg_ceil_lower_bound`, `or_weakRep_prime_deg_tight_upper_bound`, `or_weakRep_primePow_deg_linear`, `prime_and_primePow_or_degree_walls` | L298, L377, L488, L509, L655, L816, L878, L1140, L1222 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.3 (BBR94 $O(n^{1/r})$ collapse, symmetric $\Omega(n^{1/r})$ LB, & asymptotic gaps) | `PNP/BBR94Mod6DegreeUpperBound.lean` | `bbr94LucasProdPoly_eq_primePowDivPoly`, `natFloorRoot`, `bbr94GeneralPoly`, `bbr94_general_r_primes_weakRep`, `bbr94Mod6Poly`, `bbr94_weakRep_or_mod6_sqrt_deg`, `bbr94_weakRep_or_mod30_cubeRoot_deg`, `bbr94_symmetric_weakRep_lower_bound`, `primePow_vs_mod6_strict_degree_separation`, `mod6_vs_mod30_strict_degree_separation` | L265, L319, L554, L704, L753, L766, L880, L917, L1026, L1065 | `#[]` (defs) / `[propext, Classical.choice, Quot.sound]` (thms) |
| Thm. 8.4 ($\mathbb{Z}/6\mathbb{Z}$ Smolensky breakdown & $\mathsf{SYM}^+$ bridge) | `PNP/BBR94Mod6DegreeUpperBound.lean`, `PNP/PrimeVsCompositeACC0BarrierAtlas.lean` | `zmod6_smolensky_obstruction_witnesses`, `or_degree_dichotomy_atlas`, `smolensky_breakdown_and_acc0_bridge_atlas` | L1116 / L88, L139 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.5 & Fig. 5 (Composite $\mathrm{AC}^0[m]$-Frege, $V^0[m]$, & grand atlas) | `PNP/CompositeModularFregeAndV0m.lean`, `PNP/PrimeVsCompositeACC0BarrierAtlas.lean` | `ac0ModM_sound`, `translateModKToModM`, `ac0ModM_circuit_simulates_divisor`, `ac0ModP_strictly_below_ac0ModPQ_circuits`, `ac0ModM_p_simulates_divisor`, `ac0Mod6_strictly_p_dominates_ac0PKFrege`, `ac0Mod6_poly_refutes_mod2_and_mod3`, `sigmaB0ModKToModM`, `v0ModM_witnesses_modK_prefix`, `v0ModP_strictly_below_v0ModPQ`, `v0Mod2_and_v0Mod3_strictly_below_v0Mod6`, `tc0_frege_p_simulates_ac0ModM`, `frege_p_simulates_ac0ModM`, `ac0ModP_interpolant_barrier_against_ac0ModPQ`, `complete_modular_frege_and_v0m_atlas`, `prime_vs_composite_acc0_barrier_atlas` | L74, L129, L359, L391, L1770, L1799, L1825, L1859, L2054, L2070, L2099, L3323, L3429, L3440 / L217, L306 | `#[]` (`sigmaB0ModKToModM`) / `[propext, Quot.sound]` (`translateModKToModM`, `ac0ModM_circuit_simulates_divisor`) / `[propext, Classical.choice, Quot.sound]` |

### Section 9 --- Weak Pigeonhole Phase Transitions and Fixed-$k$ $\mathrm{Res}(k)$ Barriers

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 9.1 (`wphpSurplusCNF`, relation doubling, & substitution) | `PNP/WeakPigeonholeCompositionCore.lean`, `PNP/ParisWilkieWoodsHalvingCore.lean` | `wphpSurplusCNF`, `composeWPHPStep`, `stepDoublePosDNFRel`, `stepDoublePosDNFRel_totality_resK`, `stepDoublePosDNFRel_injectivity_resK`, `resKProof_wphp_mono`, `ac0Frege_wphp_mono`, `iterDoubleDomain`, `iterDoubleRel`, `ac0_iterDouble_all`, `iterDoubleSqRel`, `pwwSubst`, `ac0_iterDouble_subst_hyps` | L116, L637, L3072, L3098, L3126, L442, L1977 (`WeakPigeonhole`) / L1725, L1738, L1853, L2097, L2102, L2140 (`HalvingCore`) | `#[]` (`wphpSurplusCNF`, `composeWPHPStep`) / `[propext, Quot.sound]` (`mono`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.2 (Quasi-polynomial $\mathrm{WPHP}_{n^2, n}$ & $\mathrm{WPHP}_{2n, n}$ upper bounds) | `PNP/ParisWilkieWoodsHalvingCompiler.lean`, `PNP/QuasiPolyAC0FregeAndResPolylogWPHPCore.lean`, `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean` | `pww_wphpSq_resLog`, `pww_wphpSq_depth1`, `substAC0Derivation`, `pww_wphp2n_quasipoly_ac0Frege`, `wphp2n_resPolylog_refutation`, `mpw_wphp2n_quasipoly_ac0Frege`, `mpw_wphpSq_quasipoly_ac0Frege`, `mpw_wphp2n_quasipoly_resPolylog`, `mpw_wphp2n_resPolylogSystem`, `mpw_wphpSq_resLog`, `mpw_wphpSq_resLogSystem` | L1652, L1872, L2340, L2425 (`Compiler`) / L2669 (`WPHPCore`) / L95, L115, L135, L142, L161, L168 (`WPHP`) | `[propext, Quot.sound]` (`substAC0Derivation`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.3 (Sparse bipartite expander & `GoodHoleOutcome` width LB) | `PNP/KrajicekResKWPHPExpanderCore.lean`, `PNP/KrajicekResKWPHPLowerBoundCore.lean` | `krD`, `SparseWPHPGraph`, `exists_sparseWPHPGraph`, `holeSpace`, `holeRes`, `GoodHoleOutcome`, `exists_good_hole_and_switch_aux`, `holeSubSpace_fubini`, `wphp_goodHole_dagRes_width_lower_bound` | L779, L784, L1291 (`ExpanderCore`) / L92, L112, L375, L622, L1080, L2146 (`LowerBoundCore`) | `[propext, Quot.sound]` (`SparseWPHPGraph`, `holeSpace`, `GoodHoleOutcome`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.4 (Krajíček $2^{\lfloor\sqrt{n}\rfloor}$ fixed-$k$ $\mathrm{Res}(k)$ LB on $\mathrm{WPHP}_{2n, n}$) | `PNP/KrajicekResKWPHPSwitchCore.lean`, `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean` | `HoleInjective`, `wphp_injDt_height_to_dagRes_width`, `krajicek_resK_wphp_lower_bound_core`, `krajicek_resK_wphp_lower_bound`, `krajicek_resK_wphp_beats_exp_polylog`, `krajicek_resK_wphp_super_quasipoly` | L64, L3063, L3275 (`SwitchCore`) / L189, L196, L276 (`WPHP`) | `#[]` (`HoleInjective`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.5 (Strict $\mathrm{Res}(k) \subsetneq_p \mathrm{Res}(\mathrm{polylog}\,n)$ & semantic barriers) | `PNP/QuasiPolyAC0FregeAndResPolylogWPHP.lean`, `PNP/ParallelKtAndWeakProofBarrier.lean` | `resK_p_simulated_by_resPolylog`, `resK_not_p_simulates_resPolylog`, `resK_const_strictly_p_dominated_by_resPolylog`, `weakPhp_semantic_size_lower_bound`, `weakPhp_semantic_clause_width_lower_bound` | L466, L539, L645 (`WPHP`) / L2215, L2577 (`ParallelKt...`) | `[propext, Quot.sound]` (`p_sim`, `weakPhp_semantic_*`) / `[propext, Classical.choice, Quot.sound]` (`not_p_sim`, `strict`) |
| Thm. 9.6 & Fig. 6 (Pigeonhole surplus phase-transition grand atlas) | `PNP/PigeonholeSurplusPhaseTransitionAtlas.lean` | `strict_php_matches_surplus_one`, `strict_php_regime_atlas`, `weak_wphp_quasipoly_collapse_and_resK_separation`, `bounded_arith_tfnp_wphp_bridge`, `pigeonhole_surplus_phase_transition_atlas` | L89, L99, L149, L193, L301 | `[propext, Quot.sound]` (`strict_php_matches_surplus_one`) / `[propext, Classical.choice, Quot.sound]` |

### Section 10 --- Onto, Bijective, and Expander Graph Pigeonhole Taxonomy & All-Field Incomparability

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 10.1 (4-tier PHP hierarchy & `BipartitePHPGraph`) | `PNP/OntoAndBijectivePHPCore.lean` | `fphpCNF`, `ontoPHPCNF`, `bijectivePHPCNF`, `cnf_unsat_of_subset`, `BipartitePHPGraph`, `graphBijectivePHPCNF`, `graphBijectivePHPCNF_unsat` | L63, L68, L73, L108, L743, L978, L1001 | `#[]` (`BipartitePHPGraph`, `graphBijectivePHPCNF`) / `[propext, Quot.sound]` |
| Thm. 10.2 (All-ring algebraic collapse & dense `CP`/`LinearIPS`/`PCR` bounds) | `PNP/OntoAndBijectivePHPCore.lean`, `PNP/PigeonholeVariantsAndTFNPAtlas.lean` | `nsProof_graphBijectivePHP`, `pcProof_graphBijectivePHP`, `ontoFPHPAxioms_ns_linear`, `graphBijectivePHPCNF_ns_and_pc_collapse`, `cp_refutes_bijectivePHPCNF_cubic`, `linearIPS_refutes_bijectivePHPCNF_quartic`, `pcr_refutes_bijectivePHPCNF_poly` | L1561, L2926, L3013, L3122, L3149, L3300 (`Core`) / L959 (`Atlas`) | `[propext, Quot.sound]` (`cp_refutes_*`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 10.3 (Explicit `Δ ≤ 10` expander, BSW `2^{Ω(n)}` `DAGRes` LB, & `DAGRes ⋈_p {NS_F, AlgNS_F, PC_F}`) | `PNP/GraphBijectivePHPExpanderResLB.lean` | `HasStaircaseSpine`, `staircaseMatchAssign`, `explicitExpanderBipartiteGraph`, `explicitExpanderGraphPHP_dagRes_exp_lb`, `explicitExpanderGraphPHP_ns_pc_collapse`, `wideDisjCNF`, `wideDisjCNF_dagRes_linear`, `dagRes_cannot_p_simulate_algebraic_all_fields`, `dagRes_vs_ns_incomparable_all_fields`, `dagRes_vs_algNS_incomparable_all_fields`, `dagRes_vs_pc_incomparable_all_fields`, `graphBijectivePHP_expander_res_lb_synthesis` | L83, L90, L1357, L1526, L1618, L1687, L1795, L2512, L2544, L2570, L2588, L2609 | `#[]` (`HasStaircaseSpine`, `wideDisjCNF`) / `[propext]` (`explicitExpanderBipartiteGraph`) / `[propext, Quot.sound]` (`wideDisjCNF_dagRes_linear`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 10.4 (BIKPPW `AC⁰_d`-Frege LB, `bijPrefixExtCNF`, & `AC⁰_d-Frege ⋈_p {NS_F, AlgNS_F, PC_F}`) | `PNP/BIKPPWBijectivePHPAC0FregeLB.lean`, `PNP/PigeonholeVariantsAndTFNPAtlas.lean` | `bijectivePHP_ac0Frege_exp_lb`, `bijPrefixExtCNF`, `bijPrefixExt_nsProof`, `bijPrefixExt_algebraic_poly_all_rings`, `bijPrefixExtCNF_ac0Frege_exp_lb`, `ac0PKFrege_cannot_p_simulate_pcr_all_fields`, `ac0PKFrege_vs_ns_incomparable_all_fields`, `ac0PKFrege_vs_algNS_incomparable_all_fields`, `ac0PKFrege_vs_pc_incomparable_all_fields`, `bikppw_bijective_php_ac0_frege_lb_synthesis`, `fphpCNF_ac0Frege_exp_lb`, `ontoPHPCNF_ac0Frege_exp_lb`, `phpCNF_ac0Frege_exp_lb` | L282, L434, L827, L1118, L2796, L3009, L3039, L3047, L3056, L3067 (`BIKPPW`) / L1048, L1057, L1065 (`Atlas`) | `[propext, Quot.sound]` (`bijPrefixExtCNF`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 10.5 & Fig. 7 (`QueryTFNP` placement `BijectivePigeon ∈ PPA ∩ PPP` & grand atlas) | `PNP/PigeonholeVariantsAndTFNPAtlas.lean` | `fourTierPigeonholeLattice`, `bijectivePigeonProblem`, `bijectivePigeon_in_ppa`, `bijectivePigeon_in_ppp`, `pigeon_vs_bijectivePigeon_separation`, `pigeonhole_ns_degree_tfnp_dichotomy`, `pigeonhole_variants_proof_and_tfnp_grand_atlas` | L1076, L1223, L1244, L1359, L1399, L1415, L1459 | `[propext, Classical.choice, Quot.sound]` |

### Section 11 --- Clause-Deletion & Substitution-Redundancy Proof Systems Without New Variables on `BitPHP`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 11.1 (`LitSubst`, `SRStep`, `DelProof`, 8 no-new-var systems, & `bitPHPCNF`) | `PNP/DeletionAndSubstitutionRedundancyCore.lean`, `PNP/BussThapenBitPHPSPRProofs.lean` | `LitSubst`, `eval_reduceCNFSubst_eq_composeAssign`, `SRStep`, `srStep_preserves_sat`, `DelProof`, `delProof_sound`, `deletion_substitution_embedding_chains`, `bitPHPCNF`, `bitPHPCNF_unsat`, `occursInCNF_bitPHPCNF`, `bitPHP_genuine_srStep` | L95, L210, L260, L291, L607, L647, L1168, L1350, L1420, L1494 (`Core`) / L1557 (`SPRProofs`) | `#[]` (`LitSubst`, `SRStep`, `DelProof`) / `[propext, Quot.sound]` (`eval_*`, `srStep_preserves_sat`, `delProof_sound`, `bitPHPCNF`, `occursInCNF_bitPHPCNF`, `bitPHP_genuine_srStep`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 11.2 (Deletion collapse `DRAT⁻ ≡_p DSPR⁻ ≡_p DPR⁻` & bounded-discrepancy `PR⁻ → SPR⁻`) | `PNP/BussThapenDPRToDRATCore.lean`, `PNP/BussThapenPRToSPRDiscrepancy.lean`, `PNP/BussThapenDeletionCollapseAndPolyProofs.lean` | `dprToDrat`, `dprToDrat_size`, `drat_p_simulates_dpr`, `drat_dspr_dpr_p_equivalent`, `prLineDiscrepancy`, `prProofToSPRProof`, `prProof_to_sprProof_discrepancy`, `pr_to_spr_bounded_discrepancy` | L1894, L1914 (`DPRToDRAT`) / L403, L994, L1032 (`Discrepancy`) / L68, L73, L88 (`Collapse`) | `#[]` (`prLineDiscrepancy`) / `[propext, Quot.sound]` (`prProofToSPRProof`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 11.3 (`bitPHPCNF m` poly `SPR⁻`/`SR⁻`/`DRAT⁻` UBs vs. `2^{2^m / 96}` `RAT⁻`/`DRAT⁻`-no-axiom-del/`DAGRes` LBs) | `PNP/BussThapenBitPHPSPRProofs.lean`, `PNP/BussThapenDeletionCollapseAndPolyProofs.lean`, `PNP/BussThapenRATNoDeletionLowerBound.lean`, `PNP/InterferenceDeletionAndSRAtlas.lean` | `bitPHPSPRProof`, `bitPHPCNF_poly_sprNoDel`, `bitPHPCNF_poly_srNoDel`, `bitPHPCNF_poly_dratNoNewVars`, `MatchGood`, `ratProof_bitPHP_pigeonWidth_lb`, `bitPHPCNF_ratNoDel_exp_lb`, `bitPHPCNF_dratNoAxiomDel_exp_lb`, `bitPHPCNF_dagRes_exp_lb` | L1172, L1305, L1328 (`SPRProofs`) / L158 (`Collapse`) / L164, L840, L1221, L1437 (`RATLB`) / L67 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |
| Thm. 11.4 & Fig. 8 (Strict separations `RAT⁻ ⊊_p {SPR⁻, PR⁻, SR⁻, DRAT⁻}`, `DAGRes ⊊_p {SPR⁻, PR⁻}`, & grand atlas) | `PNP/BussThapenRATNoDeletionLowerBound.lean`, `PNP/InterferenceDeletionAndSRAtlas.lean` | `ratNoDel_strictly_p_dominated_by_sprNoDel`, `ratNoDel_strictly_p_dominated_by_dratNoNewVars`, `ratNoDel_strictly_p_dominated_by_prNoDel`, `ratNoDel_strictly_p_dominated_by_srNoDel`, `ratNoDel_strictly_p_dominated_by_deletion_systems`, `dagRes_strictly_p_dominated_by_sprNoDel`, `dagRes_strictly_p_dominated_by_prNoDel`, `with_new_variables_collapse`, `buss_thapen_interference_deletion_sr_grand_atlas` | L1493, L1499, L1505, L1512, L1519 (`RATLB`) / L78, L84, L101, L186 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 12 --- Weak Pigeonhole Principles in Resolution Across Arbitrary Pigeon Counts

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 12.1 (Arbitrary-$m$ `TreeRes` LB, Buss–Pitassi `DAGRes` UB, `TreeRes ⊊_p DAGRes`, & $m \le 2n$ `DAGRes` LB) | `PNP/WeakPigeonholeResArbitraryMCore.lean`, `PNP/RazRazborovWPHPDAGResLB.lean` | `wphpCNF`, `fwphpCNF`, `treeRes_fwphp_arbitrary_m_lb`, `treeRes_wphp_arbitrary_m_lb`, `bpK`, `bpL`, `bpPigeons`, `buss_pitassi_wphp_dagRes_ub_param`, `buss_pitassi_wphp_subexp_dagRes_ub`, `wphp_dagRes_subexp_lb_le2n`, `dagRes_vs_ac0Frege_resPolylog_wphp2n`, `treeRes_vs_dagRes_large_m_separation`, `treeRes_vs_dagRes_large_m_separation_fwphp` | L54, L69, L580, L591, L1296, L1300, L1304, L1273, L1364 (`Core`) / L102, L173, L196, L207 (`DAGResLB`) | `[propext, Classical.choice, Quot.sound]` |
| Thm. 12.2 (Pigeon-width engine, pruning, explicit `RazborovCoreBound`, conditional $2^{\Omega(n^{1/3})}$ LB, & atlas) | `PNP/RazborovPseudoWidthWPHPCore.lean`, `PNP/RazRazborovWPHPDAGResLB.lean`, `PNP/WeakPigeonholeResolutionAtlas.lean` | `CritSat`, `dagRes_exists_medium_clause`, `pigeonWidth`, `pigeonWidth_of_minimal`, `fwphp_dagRes_pigeonWidth_lb`, `fwphpOn`, `fwphp_dagRes_prune`, `razborov_pigeon_width_engine`, `survivors_length`, `survivors_le_of_hole_width`, `RazborovCoreBound`, `razborov_m_independent_of_core`, `raz_razborov_wphp_dagRes_exp_lb`, `dagRes_vs_resLog_wphpSq_of_core`, `weak_pigeonhole_resolution_atlas`, `weak_pigeonhole_resolution_atlas_of_core`, `weak_pigeonhole_resolution_and_frege_atlas` | L98, L286, L316, L463, L511, L569, L639, L690, L748, L771 (`PseudoWidth`) / L224, L235, L263, L285 (`DAGResLB`) / L66, L102, L120 (`Atlas`) | `[propext]` (`RazborovCoreBound`) / `[propext, Quot.sound]` (`survivors_le_of_hole_width`) / `[propext, Classical.choice, Quot.sound]` |

### Section 13 --- Monotone Simulations of Classical Sequent Calculus (`MLK`) and Extended Frege (`MEF`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 13.1 (`MLK`/`LK`/`MEF`/`EF`, Batcher sorting, `divConqTH`, & `MEF` threshold circuits) | `PNP/MonotoneSequentMLKCore.lean`, `PNP/BatcherMonotoneThresholdProofs.lean`, `PNP/MEFMonotoneThresholdCircuits.lean` | `MonoForm`, `ClassicalForm`, `MLKProof`, `mlk_sound`, `LKProof`, `lk_sound`, `MEFProof`, `mef_sound`, `EFSeqProof`, `efSeq_sound`, `pkFrege_to_lk`, `phpMonotoneSequent`, `batcherBitonicMerge`, `batcherBitonicSort`, `batcherSort_out_iff_card_ge`, `divConqTH`, `divConqTHDel`, `eval_divConqTHOf_iff`, `size_divConqTHOf_le`, `mlk_th_zero`, `mlk_th_gt`, `mlk_th_mono`, `mlk_slice_duality_pos`, `mlk_slice_duality_neg`, `mlk_slice_partition_complete`, `treeAllDefs`, `punctPathDefs`, `mefTHDefs`, `mefTH`, `mefTHWidth`, `mef_slice_duality_pos`, `mef_slice_duality_neg_any`, `mef_slice_partition_complete` | L70, L80, L860, L1057, L1234, L1447, L1811, L1828, L1932, L1949, L2815, L2971 (`MLKCore`) / L619, L629, L1158, L1221, L1225, L1254, L1307, L1489, L1514, L1768, L2394, L2810, L2876 (`Batcher`) / L216, L547, L572, L741, L750, L1484, L1780, L1825 (`MEF`) | `[propext, Quot.sound]` (`mlk_sound`, `mef_sound`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 13.2 & Fig. 9 (AGP `LK ≤_{qp} MLK`, `EF ≤_p MEF`, monotone `PHP_n`, barrier equivalences, & grand atlas) | `PNP/AGPMonotoneSimulationOfLK.lean`, `PNP/MonotoneVsNonMonotoneProofsAtlas.lean` | `dualTrans`, `sliceTrans`, `eval_sliceTrans_on_slice`, `lkDeriv_to_mlk_on_slice`, `lk_quasipoly_simulated_by_mlk`, `lk_quasipoly_simulated_by_mlk_log2`, `ef_poly_simulated_by_mef`, `php_buss_lk_poly_proof`, `php_mlk_quasipoly_proof`, `php_mef_poly_proof`, `mlk_superquasipoly_lb_iff_lk_superquasipoly_lb`, `mef_superpoly_lb_iff_ef_superpoly_lb`, `atserias_galesi_pudlak_mlk_grand_atlas` | L49, L76, L277, L1216, L1400, L1491, L2597 (`AGP`) / L465, L652, L753, L967, L1013, L1034 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 14 --- Modular Counting Collapse in Bounded Arithmetic and Flat $\mathrm{AC}^0[p]$-Frege (`BKZ`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 14.1 (`V⁰(p) + sWPHP`, `APC₁` approx.\ counting, `𝔽_p` hashing, VV isolation, pointwise Smolensky, & Toda collapse) | `PNP/BKZModularApproximateCountingCore.lean`, `PNP/BKZTodaCollapseBoundedArith.lean`, `PNP/ModularCountingCollapseAtlas.lean` | `bkzSWPHPForm`, `BKZArithProof`, `bkzArith_sound`, `bkzArith_consistent`, `bkz_modP_approxCard_exists`, `bkz_sWPHP_refutes_overcount`, `bkz_sWPHP_stretch_amplification`, `bkz_or_hash_exact_false_neg`, `bkz_vv_isolation_modP`, `bkz_pointwise_smolensky_prob`, `bkz_exact_seed_on_finite_domain`, `todaStepPoly`, `todaPoly`, `todaPoly_natDegree_le`, `bkz_toda_sum_modP_amplification`, `polyToFlatModPCircuit`, `bkz_nested_modP_collapse`, `bkz_sigmaB0ModP_prob_flat_collapse`, `bkz_toda_existential_to_modP_collapse`, `bkz_toda_universal_to_modP_collapse`, `bkz_toda_bounded_arith_synthesis`, `pillar1_bkz_approx_counting_and_hashing`, `pillar2_bkz_toda_bounded_arith_collapse` | L249, L381, L408, L471, L513, L526, L540, L679, L904, L1432, L1917 (`Core`) / L70, L89, L94, L175, L422, L574, L729, L825, L874, L911 (`Toda`) / L98, L159 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |
| Thm. 14.2 & Fig. 10 (Flat depth-`3` compiler, explicit `BKZQuasipolyGateRealizability`, `Count_m^N` boundary, prime-vs-composite dichotomy, & grand atlas) | `PNP/BKZFlatAC0ModPFregeCollapse.lean`, `PNP/ModularCountingCollapseAtlas.lean` | `IsFlatDepth2ModP`, `IsFlatDepth3ModP`, `flatAC0ModPFregeSystem`, `QuasiPSimulates`, `LocalFlatGateWitnesses`, `bkz_compile_to_flat_depth3_refutation`, `bkz_proof_formulas_quasipoly_flat`, `BKZQuasipolyGateRealizability`, `bkz_quasipoly_depth_collapse`, `bkz_paris_wilkie_v0ModP_bridge`, `bkz_depth2_algNS_boundary`, `bkz_depth3_lb_equivalence`, `pillar3_bkz_flat_frege_collapse_and_lb_equiv`, `pillar4_prime_vs_composite_collapse_dichotomy`, `modular_counting_collapse_grand_atlas` | L140, L179, L213, L241, L380, L1316, L1446, L1542, L1555, L1585, L1610, L1650 (`Flat`) / L227, L308, L365 (`Atlas`) | `[propext]` (`BKZQuasipolyGateRealizability`) / `[propext, Quot.sound]` (`bkz_compile_to_flat_depth3_refutation`) / `[propext, Classical.choice, Quot.sound]` |

### Section 15 --- Atserias–Müller–Oliva Relativized `WPHP` in `Res(k)` (`AMO15`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 15.1 (Resting-layer core, AMO `k`-DNF switching, shallow-DT adversary, growing-`k` / all-`k` `Res(k)` LBs, & Atlas) | `PNP/RelativizedWPHPRestingCore.lean`, `PNP/AMORelWPHPSwitchingLemma.lean`, `PNP/AMORelWPHPDNFRefutationLB.lean`, `PNP/RelativizedWPHPDNFAtlas.lean` | `relWPHPCNF`, `relWPHPCNF_unsat_iff`, `amoCanonical`, `amo_kdNf_switching_lemma`, `amo_resK_to_shallow_tree`, `amo_resK_to_narrow_dagRes`, `amo_shallow_dt_refutation_lb`, `amo_relWPHP_resK_exp_lb`, `amo_relWPHP_resK_const_k_exp_lb`, `amo_strictRelWPHP_resK_all_k_exp_lb`, `relativized_wphp_dnf_grand_atlas` | L270, L528, L1175 (`Core`) / L3082, L3150, L3216 (`Switch`) / L1045, L1629, L1670, L1737 (`LB`) / L235 (`Atlas`) | `[propext, Quot.sound]` (`relWPHPCNF`, `amoCanonical`) / `[propext, Classical.choice, Quot.sound]` |

### Section 16 --- Segerlind–Buss–Impagliazzo Small-Restriction $k$-DNF Switching (`SBI04`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 16.1 (`SBIRegular`, covering number, `sbi_switching_lemma`, lifted Ord/Tseitin `2^{√n-2}` `Res(k)` LBs, & Atlas) | `PNP/SBISmallRestrictionCore.lean`, `PNP/SBISmallRestrictionSwitchingLemma.lean`, `PNP/SBIKDNFResolutionLowerBounds.lean`, `PNP/SmallRestrictionSwitchingAtlas.lean` | `SBIRegular`, `bernoulliRes`, `bernoulli_sbiRegular`, `sbi_covering_number_lemma`, `sbi_switching_lemma`, `sbiHeight_lt`, `sbi_resK_to_narrow_dagRes`, `sbi_resK_lifted_ord_exp_lb_sqrt`, `sbi_resK_tseitin_exp_lb_sqrt`, `sbi_resK_not_p_simulates`, `dense_restriction_spoils_blocks`, `small_restriction_switching_grand_atlas` | L152, L510, L656, L420 (`Core`) / L344, L368, L461 (`Switch`) / L856, L1233, L934, L1024 (`LB`) / L153 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 17 --- Håstad Torus Grid Tseitin $\mathrm{AC}^0_d$-Frege Lower Bounds (`Håstad21`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 17.1 (Torus isoperimetry, coarsening, trail-routing pullback, `2^{N^{1/5^{d+5}}}` `AC⁰_d`-Frege LB, `AC⁰[2]`/`SP` UBs, & Atlas) | `PNP/GridTseitinBlockAndKTreeCore.lean`, `PNP/HastadGridTseitinSwitchingCore.lean`, `PNP/HastadGridTseitinLowerBound.lean`, `PNP/GridTseitinAC0FregeAtlas.lean` | `torus2D`, `grid2DTseitinCNF`, `torus2D_expansion`, `torus_coarsened_charge_odd`, `routing_ac0Frege_pullback`, `trailRouting_ac0Frege_pullback`, `grid2DTseitin_dagRes_width_lb`, `grid2DTseitin_treeRes_size_lb`, `grid2DTseitin_ac0Frege_lower_bound`, `grid2DTseitin_ac02_poly_refutation`, `grid2DTseitin_sp_quasipoly`, `torus_kConsistency`, `gridTseitin_ac0Frege_grand_atlas` | L242, L288, L440, L629 (`Core`) / L729, L978 (`Switch`) / L61, L69, L590, L649, L683 (`LB`) / L52, L67 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 18 --- BIKPRS Algebraic Modular Counting & $\mathrm{AC}^0[p]$-Frege Bridge (`BIKPRS96`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 18.1 (`Count_q` basis & duality, Lucas/char-`0`/cluster `ModQDesign`, `Ω(N/q²)` `NS`/`PC` LBs, `IS01Tree`/`Count_6` contrast, & Atlas) | `PNP/BIKPRSModularCountingNSBasisCore.lean`, `PNP/BIKPRSCrossModulusDesignLowerBound.lean`, `PNP/BIKPRSAC0ModPFregeTranslationBridge.lean`, `PNP/AlgebraicModularCountingBIKPRSAtlas.lean` | `countQPolySystem`, `countQ_unsat_iff_not_dvd`, `bikprs_complete_design_duality`, `ns_countP_exact_deg_one_over_charP`, `lucas_symmetric_modQDesign`, `charZero_modQDesign`, `clusterPullbackModQDesign`, `bikprs_ns_countQ_degree_lb`, `bikprs_prime_field_ns_incomparable`, `BIKPRSSwitchingTranslation`, `bikprs_is01_tree_countQ_lb`, `bikprs_unconditional_cross_modulus_non_simulation_atlas`, `bikprs_count6_mod2_vs_mod3_contrast`, `algebraic_modular_counting_bikprs_atlas` | L70, L161, L854, L913 (`Basis`) / L219, L230, L541, L760, L969 (`Design`) / L408, L430, L610, L1165 (`Bridge`) / L319 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 19 --- Pitassi–Urquhart Hajós Calculus $\equiv_p \mathrm{ER} \equiv_p \mathrm{EF}$ (`Pitassi–Urquhart95`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 19.1 (Hajós soundness/completeness, `Hajós ≡_p ER ≡_p EF`, `DAGFrege` simulation, DH non-interpolation barrier, & Atlas) | `PNP/HajosCalculusCore.lean`, `PNP/ExtendedFregeSimulatesHajos.lean`, `PNP/HajosSimulatesExtendedFrege.lean`, `PNP/GraphColoringAndHajosEFAtlas.lean` | `HajosGraph`, `HajosDAGProof`, `hajos_sound_and_complete`, `threeColorCNF`, `hajosToER`, `er_p_simulates_hajos`, `ef_p_simulates_hajos`, `hajosCNFSystem`, `hajos_p_simulates_er`, `hajos_p_simulates_ef`, `er_p_simulates_dagFrege`, `hajos_non_interpolation_barrier`, `graph_coloring_and_hajos_ef_grand_atlas` | L86, L766, L2690, L2733 (`Core`) / L3181, L3187, L3234 (`EFSimHajos`) / L2974, L3013, L3018 (`HajosSimEF`) / L1174, L1366, L1470 (`Atlas`) | `[propext, Quot.sound]` (core/compilers) / `[propext, Classical.choice, Quot.sound]` |

### Section 20 --- Buss Parallel Tree Contraction, $\mathrm{BFVP} \in \mathrm{NC}^1$, & Formula Balancing (`Buss93`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 20.1 (`RAKE`+`COMPRESS` `3/4` shrink, `O(log N)`/`O(N)` `BFVP` circuits, `balanceFormula`, Frege & `VNC¹` bridge, & Atlas) | `PNP/TreeContractionAndRakeCompressCore.lean`, `PNP/BussTreeContractionFormulaEval.lean`, `PNP/BussBalancedFormulaAndFregeBridge.lean`, `PNP/TreeContractionAndBFVPAtlas.lean` | `LinearSummary`, `rakeCompress_eval_eq`, `rakeCompress_size_shrink`, `rakeCompress_terminates_log`, `rakeCompressTotalWork_le`, `evalByTreeContraction`, `treeContractionToNC1Circuit`, `bfvp_in_nc1_via_tree_contraction`, `balanceFormula`, `frege_proves_balanceFormula_iff`, `logDepthFrege_p_simulates_via_balanceFormula`, `vnc1_proof_translates_to_treeContraction_frege`, `buss93_tree_contraction_bfvp_grand_atlas` | L80, L648, L971, L1031, L1198 (`Core`) / L79, L1355, L1506 (`Eval`) / L170, L905, L1528, L1715 (`Bridge`) / L223 (`Atlas`) | `#[]` / `[propext, Quot.sound]` (core) / `[propext, Classical.choice, Quot.sound]` |

### Section 21 --- Krajíček $R(\log)$ `WPHP` Upper Bounds & Quasipolynomial Separations (`Krajíček01`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 21.1 (`rLogSizeSystem`/`rLogVarSystem`, tournament `WPHP^{n²}_n`/`WPHP^{2n}_n` UBs, `DAGRes ⊊_{qp} R(log) ⊊_{qp} TC⁰`-Frege, cond.\ `RazborovCoreBound`, & Atlas) | `PNP/KrajicekRLogAndWPHPCore.lean`, `PNP/KrajicekRLogWPHPUpperBounds.lean`, `PNP/KrajicekWPHPBoundedArithAndSeparations.lean`, `PNP/WeakPigeonholeRLogAtlas.lean` | `rLogSize_sound`, `rLogVarSystem`, `rLogSizeSystem`, `resK_wphp_variant_diamond`, `buildTournamentTree`, `krajicek_wphpSq_rLogVar_ub`, `krajicek_expRootWphp_rLog_sublinear_ub`, `krajicek_wphp2n_rLogSize_ub`, `dagRes_strictly_qp_below_rLogVar_of_razborovCore`, `full_rLog_qp_separation_chain`, `ba_unconditional_wphp_and_hierarchy_bridge`, `PWConstResKTranslation`, `weak_pigeonhole_rLog_conditional_wphpSq_separation`, `weak_pigeonhole_rLog_grand_atlas` | L119, L123, L135, L1042 (`Core`) / L121, L253, L406, L483, L873 (`UB`) / L470, L494, L516 (`Sep`) / L256, L268 (`Atlas`) | `[propext, Quot.sound]` (`rLogSize_sound`) / `[propext, Classical.choice, Quot.sound]` |

### Section 22 --- Cook–Morioka $VNC^1$, $\mathrm{TreeRec}$, & $G_0 \equiv_p \mathrm{Frege}$ (`Cook–Morioka05`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 22.1 (`TreeRec` core, `VNC¹ ↔ Frege / NC¹-Frege / G_0` translation & reflection, `NC¹`/`ALOGTIME` witnessing, 10-tier chain, & Atlas) | `PNP/CookMoriokaTreeRecVNC1Core.lean`, `PNP/CookMoriokaVNC1FregeTranslation.lean`, `PNP/CookMoriokaVNC1HierarchyAndWitness.lean`, `PNP/VNC1AndQuantifiedPropAtlas.lean` | `treeEvalTrace_exists_unique`, `v0_proves_treeRec_unique`, `VNC1TreeRecProof`, `vnc1_derives_treeRec`, `vnc1TreeRec_to_vnc1`, `nc1_closed_under_ac0_comp`, `propTranslate`, `g0OfDAGFrege`, `cook_morioka_vnc1_frege_correspondence`, `g0_superpoly_lb_implies_vnc1_unprovable`, `uniform_treeRec_fn_witnessed_and_definable`, `vnc1_bfvp_and_nc1_completeness`, `v0_strictly_below_v0ModP_strictly_below_vnc1`, `cook_morioka_second_order_chain`, `vnc1_and_quantified_prop_grand_atlas` | L179, L1057, L1280, L2054, L2131, L2785 (`Core`) / L80, L878, L1168, L1143 (`Trans`) / L286, L365, L790, L836 (`Witness`) / L124 (`Atlas`) | `[propext, Quot.sound]` (core) / `[propext, Classical.choice, Quot.sound]` |

### Section 23 --- PRST16 Expander Switching, Tseitin Lower Bounds, & Super-Constant Depth

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 23.1 (`EdgeRestriction` & `CutExpansion`, Razborov-encoding $R_\ell$ edge switching `prst_switching_lemma`, degree-$\le 25$ `prstExpander m` `AC⁰`-Frege Tseitin LBs, super-constant depth $\Theta(\log \log n)$ separation, `AC⁰[2]`/`DAGRes` contrast, degeneracy threshold, & Atlas) | `PNP/ExpanderRestrictionAndTseitinCore.lean`, `PNP/PRSTExpanderSwitchingLemmaCore.lean`, `PNP/PRSTPolylogFregeTseitinLB.lean`, `PNP/ExpanderSwitchingFregeAtlas.lean` | `EdgeRestriction`, `restrictGraph`, `tseitin_restrict_eq`, `restricted_tseitin_unsat`, `CutExpansion`, `expansion_survives_restriction`, `shallow_tree_consistent_with_tseitin`, `restricted_shallow_tree_lb`, `RSpace`, `badSet`, `encodeBad`, `prst_switching_lemma`, `prst_switching_lemma_pw`, `prst_multi_switching_lemma`, `expander_survives_restriction`, `overlayGraph`, `overlay_ac0Frege_pullback`, `overlay_ac0Frege_pullback_fix`, `mgtGraph_cutExpansion`, `prstExpander`, `prstExpander_degree_le`, `prst_ac0_frege_tseitin_lb`, `prst_ac0_frege_tseitin_lb_vertices`, `prst_ac0_frege_tseitin_lb_anyCharge`, `prst_superconstant_depth_lb`, `prst_ac02_poly_refutation`, `prst_ac02_vs_ac0Frege_separation`, `prst_dagRes_width_lb`, `prst_expander_edge_switching`, `prst_bound_degenerates`, `expander_switching_frege_prst16_grand_atlas` | L55, L179, L218, L243, L253, L295, L323, L336 (`Core`) / L778, L793, L853, L1027, L1047, L1072, L1119 (`Switch`) / L89, L240, L578, L337, L389, L406, L439, L466, L597, L662, L728, L753, L769, L812 (`LB`) / L132, L154 (`Atlas`) | `#[]` (`EdgeRestriction`, `restrictGraph`, `CutExpansion`) / `[propext, Quot.sound]` (`tseitin_restrict_eq`, `overlayGraph`, `prst_bound_degenerates`) / `[propext, Classical.choice, Quot.sound]` |

### Section 24 --- Deep Inference `SKS ≡_p Frege` & Cut-Free `KS⁺` Quasipolynomial Simulation (`Bruscoli–Guglielmi09` & `Jeřábek09`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 24.1 (`KSForm`, `KSCtx`, `CoSFrag`, `CoSDeriv`, cut-free `KS`, `KS⁺ = KS + ac↑`, cut-free `SKS`, & full `SKS`) | `PNP/DeepInferenceCalculusOfStructuresCore.lean` | `KSForm`, `KSCtx`, `CoSFrag`, `CoSDeriv`, `ks_sound`, `ksPlus_sound`, `cutFreeSKS_sound`, `sks_sound`, `ks_complete`, `sks_to_ks_pruned_normal_form` | L56, L343, L504, L690, L895, L899, L903, L908, L1918, L2774 | `#[]` (`KSForm`, `KSCtx`, `CoSFrag`) / `[propext, Quot.sound]` (soundness) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 24.2 (`SKS ≡_p Frege`, `LK ≤_p SKS`, threshold-formula `KS⁺` quasipolynomial elimination of `ai↑`/`aw↑`, `cutFreeLK ⊊_{qp} KS⁺` on `PHP_n`, & Atlas) | `PNP/BruscoliGuglielmiSKSEquivFrege.lean`, `PNP/JerabekCutFreeKSQuasiPolySim.lean`, `PNP/DeepInferenceProofComplexityAtlas.lean` | `bFormToKS`, `ksToBForm`, `sks_p_simulates_dagFrege`, `sks_p_simulates_lk`, `dagFrege_p_simulates_sks`, `treeFrege_p_simulates_sks`, `bruscoli_guglielmi_sks_p_equiv_frege`, `ksTH`, `ksPlus_th_shift`, `ksPlus_th_extract`, `ksPlus_th_insert`, `jerabek_ksPlus_quasipoly_simulates_sks`, `jerabek_ksPlus_quasipoly_simulates_dagFrege`, `jerabek_ksPlus_quasipoly_simulates_lk`, `php_ksPlus_quasipoly_proof`, `lkProofIsCutFree`, `cutFreeLK_php_to_ac0Frege`, `cutFreeLK_php_exponential_lower_bound`, `cutFreeLK_php_super_quasipoly_lower_bound`, `cutFreeLK_exp_separated_from_cutFreeKSPlus`, `deep_inference_proof_complexity_atlas` | L64, L152, L1129, L2214, L2773, L2831, L2862 (`BG`) / L361, L1081, L1644, L1935, L3069, L3416, L3440, L3465 (`Jerabek`) / L87, L964, L1088, L1222, L1246, L1284 (`Atlas`) | `#[]` (`bFormToKS`, `ksToBForm`, `ksTH`) / `[propext, Quot.sound]` (`lkProofIsCutFree`) / `[propext, Classical.choice, Quot.sound]` |

### Section 25 --- Prime-Power & Radical Counting Collapse & Unconditional Seeded Depth-3 Collapse (`BKZ15` Part II)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 25.1 (Carry-suffix `ac0ModPk_p_equiv_ac0ModP` & `ac0ModM_p_equiv_ac0ModRad`, CRT `Count_m` principles, Fermat indicators & unconditional seeded depth-`3` `bkzSeededDepth3System` collapse `bkz_unconditional_depth3_quasipoly_collapse`, lower-bound transfer, Krajíček contrast, bounded-arithmetic `V⁰[m] = V⁰[rad(m)]`, & Atlas) | `PNP/BKZModularCountingAxiomsCore.lean`, `PNP/BKZBoundedDepthModPCollapse.lean`, `PNP/BKZBoundedArithmeticV0ModPCollapse.lean`, `PNP/ModularCountingCollapseBKZAtlas.lean` | `sqfreeRad`, `mod_eq_iff_forall_prime_pow`, `mod_primePow_iff_lucas_choose`, `lucasPrimePowGate`, `ac0ModM_p_simulates_sq`, `ac0ModPk_p_equiv_ac0ModP`, `ac0ModM_p_equiv_ac0ModRad`, `count_pk_reduces_to_count_p`, `count_composite_crt_equiv_primes`, `sigmaB0ModPowToMod`, `sigmaB0ModMToRad`, `fermatIndicatorPoly`, `modP_fermat_nonzero_equiv_deriv`, `BKZSeededDepth3Refutation`, `bkzSeededDepth3_sound`, `bkzSeededDepth3System`, `bkz_compile_seeded_depth3_refutation`, `bkz_unconditional_depth3_quasipoly_collapse`, `bkz_prime_power_unconditional_depth3_collapse`, `bkz_seeded_depth3_lb_implies_all_depths`, `bkz_collapse_vs_krajicek_hierarchy_contrast`, `v0ModPow_sigmaB1_witnessing_in_ac0Mod`, `v0ModM_sigmaB1_witnessing_in_ac0ModRad`, `v0ModPow_equiv_v0Mod`, `v0ModM_equiv_v0ModRad`, `v0ModPrimePow_pairwise_incomparable`, `v0ModPrimePow_strictly_below_v0ModPQ`, `v0ModPk_sigmaB0_collapses_to_flat_modP`, `bkz_modular_counting_landscape_contrast`, `bkz_modular_counting_collapse_grand_atlas` | L80, L180, L249, L725, L2893, L3082, L3093, L3110, L3140, L3435, L3450 (`Core`) / L93, L641, L873, L886, L912, L2224, L2466, L2516, L2532, L2567 (`Depth3`) / L182, L208, L232, L262, L423, L458, L514, L582 (`V0`) / L249 (`Atlas`) | `[propext, Quot.sound]` (`lucasPrimePowGate`, `sigmaB0ModPowToMod`, `modP_fermat_nonzero_equiv_deriv`) / `[propext, Classical.choice, Quot.sound]` |

### Section 26 --- PRG Closure Operator & Simultaneous `Res(k)` / `PCR` Hardness (`Razborov15`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 26.1 (Razborov `closure` / `colClosure`, `small_subsystem_sat`, `ClosureConsistent` `tauCNF` width LB, XOR-lifted `liftedTau` `Res(k)` $2^{\sqrt{n/1208}-2}$ LB, `(2 : F) ≠ 0` `PCR_F` $2^{n/C}$ LB & `ZMod 2` break, `n(K+1) > 2n` no-stretch fact, simultaneous hardness, & Atlas) | `PNP/RazborovPRGClosureOperatorCore.lean`, `PNP/RazborovPRGResKLowerBound.lean`, `PNP/RazborovPRGPCRLowerBound.lean`, `PNP/PRGHardForResKAndPCRAtlas.lean` | `IsExpander`, `explicitNWGenGraph_isExpander`, `closure`, `colClosure`, `colClosure_idem`, `closure_card_le`, `closure_extend`, `small_subsystem_sat`, `ClosureConsistent`, `ClosureConsistent.forth`, `closureFamily`, `tauCNF_width_ge_half`, `liftedTau`, `liftedTau_unsat_iff`, `liftedTau_resK_lb`, `explicit_liftedTau_resK_exp_lb`, `liftXor_pcr_project`, `liftedTau_xor_pc_pcr_deg_lb`, `explicit_liftedTau_xor_pcr_exp_lb`, `explicit_liftedTau_xor_dagRes_exp_lb`, `explicit_liftedTau_simultaneous_hardness`, `base_xor_pc_f2_const_deg`, `liftedTau_vars_exceed_outputs`, `explicit_tauCNF_closure_width_lb`, `prg_hard_for_resK_and_pcr_grand_atlas` | L140, L182, L223, L255, L285, L446, L575, L601 (`Core`) / L111, L181, L216, L276, L438, L444, L466, L492 (`ResK`) / L113, L139, L160, L184, L209, L243, L251 (`PCR`) / L63, L140 (`Atlas`) | `[propext, Quot.sound]` (`liftedTau`) / `[propext, Classical.choice, Quot.sound]` |

### Section 27 --- Bounded-Depth Sequent Calculus `LK_d` & Exact Consecutive Separations (`Krajíček94`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 27.1 (`lkSystem`, `LK_0 ≡_p DAGRes`, `LK_d ≡_p PK_d` ($d \ge 1$), `LK_0 ⊊_p LK_1` on 3-CNFs, infinitely many exact consecutive `+1` CNF separations, exact relativized `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)`, `ParisWilkieQuasipolyLKBridge`, & Atlas) | `PNP/BoundedDepthSequentLKCore.lean`, `PNP/KrajicekSipserAndDepthHierarchyCore.lean`, `PNP/KrajicekDepthDVsDPlusOneSeparation.lean`, `PNP/ConstantDepthProofHierarchyAtlas.lean` | `lkRefutation_sound`, `lkSystem`, `lkRefutation_restrict`, `lk_p_equiv_ac0PKFrege`, `lk0_p_equiv_dagRes`, `lkSipser_one_not_depth_zero`, `lkSipserTautology_derivable`, `krajicekLevel0CNF_lk1_poly_ub`, `krajicekDepthCNF_lkSystem_poly_ub`, `lk0_strictly_below_lk1`, `lk_strict_depth_separation`, `lk_infinitely_many_exact_d_vs_d_plus_one`, `ac0Frege_infinitely_many_exact_d_vs_d_plus_one`, `relativized_buss_exact_level_hierarchy`, `ParisWilkieQuasipolyLKBridge`, `exp_lk_lb_implies_unprovable_under_pw_bridge`, `krajicek_constant_depth_proof_hierarchy_atlas` | L1000, L1011, L1803, L3489 (`Core`) / L1424, L1483, L1560, L1634, L1733 (`Sipser`) / L229, L242, L626, L636, L672, L697, L722 (`Sep`) / L294 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 28 --- Bottleneck Counting & `Res(2)` Lower Bounds (`ABE02`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 28.1 (Abstract `AbeGood` bottleneck engine `abe_res2_bottleneck_lower_bound`, Bernoulli narrowing, library-derived `Res(2)` LBs on Tseitin/`phpCNF`/`WPHP`/relativized `WPHP`, random 3-CNF `DAGRes` contrast, `Res(2) ≱_p CP`, `Res(2) ⊊_p Res(polylog n)`, & Atlas) | `PNP/ABERes2BottleneckCore.lean`, `PNP/ABERes2RandomAndExpanderLB.lean`, `PNP/ABERes2WeakPHPLowerBound.lean`, `PNP/Res2BottleneckLowerBoundsAtlas.lean` | `abeCore`, `abeMatch`, `abeCover`, `AbeGood`, `abe_res2_bottleneck_lower_bound`, `res2_bernoulli_narrow_reduction`, `res2_benSasson_tseitin_exp_lb`, `res2_torus_tseitin_lb`, `res2_lifted_expander_tseitin_lb`, `random_3cnf_dagRes_contrast`, `abe_random_3cnf_route`, `res2_php_exp_lb`, `treeRes2_php_exp_lb`, `cp_vs_res2_php`, `res2_not_p_simulates_cp`, `res2_wphp_exp_lb`, `res2_strictly_below_resPolylog`, `res2_relWPHP_exp_lb`, `res2_bottleneck_lower_bounds_grand_atlas` | L444, L448, L452, L457, L563, L616 (`Core`) / L244, L288, L307, L332, L347 (`ExpLB`) / L87, L93, L106, L124, L146, L178, L194 (`WPHP`) / L178 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 29 --- Structured PHP, Pullbacks, Iterability, & Implicit Ramsey Proofs (`Krajíček05`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 29.1 (Tournament dominating sets, Ramsey bounds, Erdős paradoxical tournaments, pullback collisions, `IsIterable` / `DomSetIterSimulation` transfer to `domSetGenCNF`, poly implicit Ramsey proofs, unconditional `domSetCNF` `TreeRes`/`DAGRes` bounds, & Atlas) | `PNP/StructuredPHPCore.lean`, `PNP/KrajicekPullbackAndIterability.lean`, `PNP/KrajicekImplicitRamseyHardness.lean`, `PNP/StructuredPHPAndHardTautologiesAtlas.lean` | `tournament_domset_exists`, `ramsey_homog_exists`, `erdos_paradoxical_tournament_exists`, `domSetCNF_unsat`, `domSetCNF_sat_paradoxical`, `ramseyExpCNF_unsat`, `pullback_witness_forces_collision`, `wphp_collision_reduces_to_ramsey`, `dwphp_nonimage_reduces_to_domset`, `treeIterTauCNF_unsat_iff`, `IsIterable`, `domSetGenCNF`, `DomSetIterSimulation`, `hard_domset_of_iterable_map`, `kingExpTournament_implicit_cert`, `implicit_proves_diagRamsey_poly`, `strong_iterability_from_implicit_iterability`, `domSetCNF_exp_treeRes_lb`, `domSetCNF_exp_dagRes_width_lb`, `krajicek_structured_php_grand_atlas` | L659, L755, L1127, L1564, L1592, L1780 (`Core`) / L108, L322, L350, L969, L987, L1130, L1146, L1214 (`Pullback`) / L1636, L1822, L2025, L2752, L2847 (`Implicit`) / L353 (`Atlas`) | `[propext, Quot.sound]` (`pullback_witness_forces_collision`) / `[propext, Classical.choice, Quot.sound]` |

### Section 30 --- Dual Weak PHP, Pseudo-Surjective Generators, & Student–Teacher Witnessing (`Krajíček04`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 30.1 (Half-space counting, PRG-to-pseudo-surjectivity, 1-round const. & point-test counterexamples, KPT Student–Teacher engine, `ttGenBits`, `HasSTWitnessing` & unconditional `APC₁` witnessing, NW range-oracle reconstruction, & Atlas) | `PNP/KrajicekPseudoSurjectiveCore.lean`, `PNP/KrajicekDWPHPStudentTeacherEngine.lean`, `PNP/KrajicekDWPHPCircuitLBAndHardness.lean`, `PNP/DualWeakPHPAndPseudoSurjectivityAtlas.lean` | `card_tauTautologies_ge_half`, `IsPseudoSurjective`, `not_isPseudoSurjective_of_const`, `prg_implies_pseudoSurjective`, `not_secure_of_avoidTests`, `kptWins_iff_winsIn`, `krajicek_dwphp_kpt_witnessing`, `nonOutput_ttGenBits_iff_hard`, `truthTable_generator_is_dwphp`, `HasSTWitnessing`, `hardFor_iff_pseudoSurjective_certified`, `circuit_lb_unprovable_of_pseudoSurjective`, `apc1_hard_truth_table_witnessing`, `nw_nonOutput_point_distinguisher`, `nw_range_oracle_reconstruction`, `nw_student_yields_oracle_predictor`, `dual_weak_php_pseudo_surjectivity_grand_atlas` | L175, L404, L428, L698, L718 (`Core`) / L132, L304, L337, L421 (`ST`) / L127, L173, L191, L228, L291, L301, L316 (`LB`) / L193 (`Atlas`) | `#[]` (`not_isPseudoSurjective_of_const`) / `[propext, Quot.sound]` (`hardFor_iff_pseudoSurjective_certified`) / `[propext, Classical.choice, Quot.sound]` |

### Section 31 --- Small-Depth Threshold Circuits & Multiparty NOF Discrepancy (`HG91`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 31.1 (NOF cylinder-intersection protocols, $2^{n/(k\cdot 4^k)}$ `GIP` & `Parity-k-Clique` LBs in `MAJ ∘ SYM ∘ ARB_{k-1}`, strict bottom-fan-in hierarchy, arbitrary real-weight `THR ∘ ARB_{k-1}`, depth-2/3 `IP₂`/`GIP₃`/`CMP_n` separations, monotone depth-2/3 clique & `s-t` connectivity LBs, & Atlas) | `PNP/HG91SmallDepthThresholdCore.lean`, `PNP/HG91NOFAndCliqueThresholdLB.lean`, `PNP/HG91Depth3ThresholdSeparation.lean`, `PNP/SmallDepthThresholdHG91Atlas.lean` | `smallGate_blindTo_and_cylinder`, `hg91_midGate_nof_protocol`, `hg91_thr_sym_arb_gip_lb`, `hg91_maj_sym_arb_gip_lb`, `thr_and_unbounded_gip_lb`, `real_thr_arb_small_cannot_compute_gip`, `hg91_thm1_gip_exp_lb`, `hg91_thm1_growing_k_exp_lb`, `hg91_thm2_parityKClique_exp_lb`, `cliqueAndGate`, `parityKClique_upper_bound`, `hg91_thm3_bottom_fanin_strict_hierarchy`, `hg91_thm4_ip2_depth2_vs_depth3_sep`, `hg91_thm4_gip3_sep`, `cmpFn_single_ltf_exp_weight_lb`, `cmpFn_depth3_maj_maj_arb2_ub`, `real_mono_thr_and_kclique_exp_lb`, `real_mono_thr_and_layeredSTConn_exp_lb`, `monoDepth3CompiledSize`, `hg91_thm5_mono_depth3_clique_exp_lb`, `hg91_thm5_mono_depth3_clique_superpoly`, `hg91_thm5_mono_depth3_const_k_clique_lb`, `hg91_vs_rw93_fanin_tradeoff`, `small_depth_threshold_hg91_grand_atlas` | L154, L191, L298, L316, L523, L812 (`Core`) / L179, L218, L566, L591, L620, L783 (`NOF`) / L126, L158, L295, L747, L1431, L1589, L2449, L2492, L2505, L2527 (`Depth3`) / L159, L418 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 32 --- Hard Examples for Frege Systems (`BBP95`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 32.1 (Bondy, Oddtown, Local LYM, Sperner, Kruskal–Katona, & Sauer–Shelah–Frankl encodings, poly `TC⁰`-Frege/Frege proofs of Bondy, Local LYM, Sperner, & Frankl $k=1$, ER Oddtown refutation, $\mathrm{NC}^2$-Frege / $\mathrm{EF}$ determinant barrier, open frontiers, & Atlas) | `PNP/BBPCombinatorialTautologiesCore.lean`, `PNP/BBPBondyAndKruskalKatonaFregeUB.lean`, `PNP/BBPOddtownMatrixAndFranklBarrier.lean`, `PNP/HardExamplesForFregeAtlas.lean` | `bondy_theorem`, `bondyCNF`, `bondyCNF_sat_iff`, `bondyCNF_unsat`, `oddtown_theorem`, `oddtownCNF`, `oddtownCNF_sat_iff`, `oddtownCNF_unsat`, `local_lym_shadow_le`, `bbp_sperner_theorem`, `bbp_kruskal_katona`, `localLymShadowCNF_unsat`, `spernerAntichainCNF_unsat`, `sauer_shelah_frankl_theorem`, `frankl_vc2_lex_witness`, `franklVC_CNF_unsat`, `tc0Frege_proves_bondy_poly`, `frege_proves_bondy_poly`, `hilbertFrege_proves_bondy_poly`, `tc0Frege_proves_localLym_poly`, `frege_proves_localLym_poly`, `tc0Frege_proves_sperner_poly`, `frege_proves_sperner_poly`, `er_refutes_oddtown_poly`, `detF2_quasipoly_pform`, `nc2_pef_no_exp_ef_frege_separation`, `bbp_matrix_barrier_synthesis`, `tc0Frege_proves_frankl_vc1_poly`, `frege_proves_frankl_vc1_poly`, `OddtownFregeOpenFrontier`, `FranklFregeOpenFrontier`, `oddtown_hard_example_profile`, `bbp95_combinatorial_tautologies_pillar`, `bbp95_bondy_localLym_sperner_frege_ub_pillar`, `bbp95_oddtown_matrix_frankl_barrier_pillar`, `bbp95_published_proof_complexity_context_pillar`, `bbp95_open_frontiers`, `hard_examples_for_frege_grand_atlas` | L460, L618, L702, L967, L1021, L1080, L1300, L1413, L1427, L1435, L1443, L1682, L1898, L1996, L2029, L2277 (`Core`) / L1727, L1782, L1790, L2860, L2872, L3463, L3473 (`UB`) / L151, L574, L1102, L1146, L1367, L1378, L1393, L1400, L1412 (`Barrier`) / L139, L188, L227, L296, L358, L378 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 33 --- Polynomial Threshold Functions & Learning DNF in $O(n^{1/3}\log s)$ Degree (`KS04`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 33.1 (Decision-list & Chebyshev $O(\sqrt{n})$ PTFs, $O(n^{1/3}\log s)$ DNF PTF degree bound, $\binom{n}{\le d}+1$ VC dimension, LP consistency & PAC sample complexity, Minsky–Papert $\Theta(n^{1/3})$ sharpness, `AC⁰` DNF & `HG91` bridge, & Atlas) | `PNP/KS04ChebyshevAndDecisionListPTFCore.lean`, `PNP/KS04DNFPtFDegreeNOneThirdCore.lean`, `PNP/KS04DNFLearningAndSharpnessTheorem.lean`, `PNP/DNFLearningPTFKS04Atlas.lean` | `IsPTF`, `decisionList_to_ptf`, `extendedDecisionList_to_ptf`, `chebyshev_T_growth`, `chebyshev_bounded_width_dnf_ptf`, `chebyshev_dnf_ptf_sqrt_n`, `ks04_dnf_ptf_degree_cube_root`, `ks04_dnf_ptf_degree_one_third`, `ks04_polysize_dnf_ptf_degree`, `ks04_dnf_ptf_degree_regimes`, `numFeatures_le`, `ptfVCDim_le`, `LPFeasible`, `lp_learner_pac`, `ks04_dnf_pac_learning`, `ks04_dnf_pac_explicit`, `mpDNF`, `mp_dnf_ptf_degree_lb`, `mp_dnf_ptf_degree_ub`, `ks04_sharpness`, `ac0DNF_toDNF_eval`, `ac0_dnf_ptf_degree`, `ltfGate_isPTF`, `gate_fire_isPTF`, `midGate_isPTF`, `ks04_dnf_learning_atlas` | L79, L655, L686, L724, L827, L869 (`Cheb`) / L405, L504, L536, L555 (`Deg`) / L90, L220, L419, L506, L532, L547, L574, L621, L629, L640 (`Learn`) / L127, L150, L181, L234, L297, L418 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 34 --- Sign-Rank of $\mathrm{AC}^0$, Unbounded-Error Communication, & Threshold Circuits (`RS10`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 34.1 (Forster radial isotropic position, Vandermonde perturbation, Paturi–Simon `UPP^{cc}` equivalence, RS10 Thm. 2.1, smooth deg-`(m/2-1)` Minsky–Papert dual off `2m(16/27)^{m²}` exception set, depth-3 linear-size `AC⁰` family `rs10AC0Circuit m` on `262212·m³` bits, `2^{m/4} = 2^{Ω(N^{1/3})}` sign-rank, `AC⁰ ⊄ UPP^{cc}`, `THR ∘ Rect_s`/`THR ∘ AND`/`MAJ ∘ LTF` LBs, `IP_n ∉ AC⁰` vs. `MP_m ∈ AC⁰_3` contrast, concrete `m ∈ {2,8,16,40}` witnesses, & Atlas) | `PNP/RS10ForsterSignRankCore.lean`, `PNP/RS10SmoothDualMPPolyCore.lean`, `PNP/RS10AC0SignRankLowerBoundTheorem.lean`, `PNP/SignRankAC0RazborovSherstov10Atlas.lean` | `signRank`, `signRank_le_iff`, `thrOfRects_signRank_le`, `paturi_simon_exact_equivalence`, `forster_radial_isotropic_position`, `vandermonde_general_position_perturbation`, `rs10_theorem_2_1_signRank_lb`, `forster_spectral_signRank_lb`, `hadamard_ip_signRank_lb`, `mpAC0Circuit_spec`, `rs10LiftedAC0Circuit_spec`, `mpBadInputs_card_le`, `mpBaseDual_isThresholdDual`, `rs10SmoothDual_spec`, `rs10_lifted_smooth_dual_package`, `rs10InputBits_eq`, `rs10AC0Circuit_depth3_linear_size`, `rs10_theorem_1_1_ac0_signRank_lb`, `rs10_theorem_1_1_pow2_lb`, `rs10_sherstov_patternMatrix_bridge`, `rs10_ac0_upp_lower_bound`, `rs10_ac0_upp_linear_in_m`, `rs10_ac0_not_in_polylog_upp`, `rs10_thr_of_rects_exp_lb`, `rs10_thr_of_ands_exp_lb`, `rs10_depth2_maj_ltf_exp_lb`, `ip2Word_not_in_AC0`, `rs10_ip_vs_mp_regime_contrast`, `sign_rank_ac0_razborov_sherstov10_atlas`, `rs10_published_cross_module_bridges`, `rs10_concrete_m2`, `rs10_concrete_m8`, `rs10_concrete_m16`, `rs10_concrete_m40` | L160, L169, L288, L952, L1765, L2247, L2704, L2801 (`Forster`) / L291, L638, L1298, L1937, L2998, L3144 (`Smooth`) / L81, L108, L220, L289, L298, L331, L340, L361, L424, L514, L612, L906, L945 (`Thm`) / L122, L166, L180, L200, L222, L232 (`Atlas`) | `[propext, Quot.sound]` (`mpAC0Circuit_spec`) / `[propext, Classical.choice, Quot.sound]` |

### Section 35 --- Optimal $\mathrm{AC}^0$ Parity Correlation & Multi-Switching (`Håstad14`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 35.1 (Exact `ℚ` product restrictions `Restr n`, Razborov 3-level canonical multi-switching `hastad14_multi_switching_lemma`, composed depth-`d` `AC⁰` collapse `hastad14_depth_d_collapse`, optimal `2^{-Ω(n / (log S)^{d-1})}` parity correlation `hastad14_ac0_parity_correlation_bound` & `2^{Ω(n^{1/(d-1)})}` size LB, matching depth-`d` `AC⁰` upper bounds `parity_ac0_matching_upper_bound`, factor-`2` dual-rail `ac0CircuitToAC0Dag` compiler onto `mod3`-free `AC0ParityLowerBound.AC0Circuit`s, & Atlas) | `PNP/Hastad14CommonDecisionTreeCore.lean`, `PNP/Hastad14CircuitCollapseCore.lean`, `PNP/Hastad14OptimalParityCorrelationTheorem.lean`, `PNP/ParityCorrelationHastad14Atlas.lean` | `restrWeight`, `sum_restrWeight`, `canonCommonPDT`, `canonCommonPDT_isCommonPDT`, `hastad14_multi_switching_lemma`, `hastad14_multi_switching_exp_bound`, `hastad14_single_switching_exp_bound`, `iterCompRestr_weight_eq`, `binomial_stars_lower_tail`, `dt_parity_corr_zero`, `ac0DagToKBottom_spec`, `collapseKBottomDag_spec`, `kBottomDag_depth_d_collapse`, `hastad14_depth_d_collapse`, `hastad14Exp`, `hastad14_ac0_parity_correlation_bound`, `hastad14_ac0_parity_correlation_exp_bound`, `hastad14_depth2_dnf_parity_corr`, `hastad14_ac0_parity_advantage_size_lb`, `hastad14_ac0_parity_size_lb`, `parity_ac0_exact_upper_bound`, `parity_ac0_matching_correlation_upper_bound`, `parity_ac0_matching_upper_bound`, `ac0CircuitToAC0Dag`, `ac0CircuitToAC0Dag_spec`, `hastad14_on_live_ac0Circuit`, `hastad14_live_ac0Circuit_size_lb`, `hastad14_vs_razborov_smolensky_bridge`, `hastad14_vs_php_multiswitching_bridge`, `hastad14_vs_tc0_frontier_bridge`, `hastad14_vs_natural_proofs_barrier_bridge`, `parity_correlation_hastad14_atlas` | L381, L413, L1732, L1831, L2857, L3077, L3175 (`CommonDT`) / L166, L380, L1125, L1532, L1771, L2440, L2738 (`Collapse`) / L55, L81, L193, L503, L540, L595, L2077, L2483, L2799 (`Thm`) / L122, L691, L749, L770, L795, L832, L869, L903, L953 (`Atlas`) | `#[]` (`hastad14Exp`) / `[propext, Classical.choice, Quot.sound]` |

### Section 36 --- Finite Monoids and the Fine Structure of $\mathrm{NC}^1$ (`BT88`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 36.1 (Finite-monoid programs `MonoidProgram` & division `MonoidDiv`, wreath-product layering `wordProblemComputable_wreath` & `NC¹` evaluation `polyMonoidComputes_inNC1`, Schützenberger group-free equivalence & unconditional Krohn–Rhodes cascade `krCascade_divides` proving `AC⁰ ↔ AperiodicMonoid` `bt88_ac0_aperiodic_equiv`, Kaloujnine–Krasner division `kaloujnineKrasner_div` proving `ACC⁰ ↔ SolvableMonoid` `bt88_acc0_solvable_equiv`, `A₅` & arbitrary non-solvable `NC¹` completeness `nc1_equiv_polyMonoid_of_nonSolvable`, three-level trichotomy `bt88_three_level_trichotomy`, & Atlas) | `PNP/BT88MonoidProgramCore.lean`, `PNP/BT88AperiodicMonoidAC0Equiv.lean`, `PNP/BT88SolvableMonoidACC0Equiv.lean`, `PNP/FiniteMonoidsNC1BT88Atlas.lean` | `MonoidProgram`, `PolyMonoidComputes`, `MonoidDiv`, `polyMonoidComputes_of_divides`, `exists_subgroup_surj_of_divides_group`, `InACC0Cond`, `polyMonoidComputes_inACC0Cond_of_wordProblem`, `wordProblemComputable_wreath`, `polyMonoidComputes_inNC1`, `wordProblemAt_inNC1`, `AperiodicMonoid`, `aperiodic_iff_trivial_subgroups`, `aperiodic_iff_no_nontrivial_group_divides`, `aperiodic_wreath`, `InPureAC0`, `inPureAC0_implies_polyMonoid_iteratedU2`, `krCascade_divides`, `wordProblemComputable_aperiodic`, `bt88_ac0_aperiodic_equiv`, `inPureAC0_not_parity`, `aperiodic_not_computes_parity`, `SolvableMonoid`, `aperiodic_implies_solvable`, `acc0_implies_solvableMonoid`, `kaloujnineKrasner_div`, `wordProblemComputable_zmod`, `wordProblemComputable_solvable`, `bt88_acc0_solvable_equiv`, `barrCompile`, `nc1_equiv_polyMonoid_a5`, `nc1_equiv_polyMonoid_of_nonSolvable`, `bt88_three_level_trichotomy`, `finite_monoid_complexity_dichotomy`, `finite_monoid_wordProblem_trichotomy`, `bt88_algebraic_hierarchy_separations`, `bt88_prime_vs_composite_acc0_bridge`, `finite_monoids_nc1_bt88_atlas` | L113, L131, L296, L506, L605, L1079, L1618, L2556, L3364, L3397 (`Core`) / L68, L144, L201, L255, L1008, L1497, L3210, L3306, L3343, L3370, L3376 (`Aper`) / L58, L87, L1461, L1479, L1566, L1955, L2016, L2174, L2362, L2680 (`Solv`) / L97, L124, L140, L191, L229, L300 (`Atlas`) | `#[]` (`MonoidProgram`, `barrCompile`) / `[propext, Classical.choice, Quot.sound]` |

### Section 37 --- Majority Gates vs. General Weighted Threshold Gates (`GHR92`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 37.1 (Hadamard determinant inequality `hadamard_det_sq_le`, Muroga $2^{O(n\log n)}$ integer weight bound `muroga_theorem`, strict $\widehat{\mathrm{LT}}_1 \subsetneq \mathrm{LT}_1$ on `comparisonWord` `hat_lt1_strict_subset_lt1`, signed-binary carry-window CRT packing proving $\mathrm{LT}_1 \subseteq \widehat{\mathrm{LT}}_2$ `lt1_subset_hat_lt2` & $\widehat{\mathrm{LT}}_1 \circ \mathrm{LT}_1 \subseteq \widehat{\mathrm{LT}}_2$, quadratic $2n^2+1$-gate comparison witness `comparison_in_hat_lt2_quadratic`, top-down $\mathrm{LT}_{d+1} \subseteq \widehat{\mathrm{LT}}_{d+2}$ `lt_d_subset_hat_lt_d_succ`, four-way $\mathrm{TC}^0$ weight invariance `tc0_weight_invariance_iff`, weighted/unweighted discriminator lemmas & $2^{\Omega(n)}$ $\mathrm{MAJ}\circ\mathrm{AND}$ $\mathrm{IP}_2$ LB `ip2_unweighted_maj_and_exp_lb`, & Atlas) | `PNP/GHRWeightBoundMurogaCore.lean`, `PNP/GHRWeightedToUnweightedMajCore.lean`, `PNP/GHRThresholdDepthHierarchyTheorem.lean`, `PNP/WeightedVsMajorityThresholdGHR92Atlas.lean` | `RealLTF`, `UnweightedMajGate`, `hadamard_det_sq_le`, `muroga_theorem`, `comparison_ltf_weight_ge`, `hat_lt1_strict_subset_lt1`, `exists_distinct_primes_gt_bound`, `exists_unique_carry_window`, `lt1_subset_hat_lt2`, `hat_lt1_comp_lt1_subset_hat_lt2`, `comparison_in_hat_lt2_quadratic`, `comparisonWord_in_hat_lt2`, `ghr_top_down_collapse_poly`, `ghr_realThreshCircuit_collapse`, `lt_d_subset_hat_lt_d_succ`, `inHatLTd_iff_inUnweightedMajDepth`, `tc0_weight_invariance_iff`, `weighted_maj_discriminator_lemma`, `unweighted_maj_discriminator_lemma`, `ip2_maj_and_weight_exp_lb`, `ip2_unweighted_maj_and_exp_lb`, `ip2_unweighted_maj_andk_exp_lb`, `weighted_vs_majority_threshold_ghr92_atlas` | L100, L245, L1903, L2222 (`Muroga`) / L87, L490, L2151, L2455 (`MajCore`) / L621, L780, L890, L994, L2275, L2293, L2432, L2646, L2966, L2978 (`Thm`) / L272 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 38 --- Constant-Depth Reducibility and the Arithmetic Equivalence Web (`CSV84`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 38.1 (Oracle circuits `AC0OracleCircuit` & transitive `AC0Reduces`/`AC0Equiv`, depth-$\le 5$ carry-lookahead `ADD_2 ∈ AC⁰` `csv84_binary_addition_in_ac0`, `MOD_p ≤_{AC⁰} MAJ`, carry-save `ITER_ADD ≤_{AC⁰} COUNT`, bit-packing `COUNT ≤_{AC⁰} MULT` `csv84_bitpacking_extract`, seven-way equivalence $\mathrm{MAJ} \equiv_{\mathrm{AC}^0} \mathrm{TH} \equiv_{\mathrm{AC}^0} \mathrm{EXACT} \equiv_{\mathrm{AC}^0} \mathrm{SORT} \equiv_{\mathrm{AC}^0} \mathrm{COUNT} \equiv_{\mathrm{AC}^0} \mathrm{ITER\_ADD} \equiv_{\mathrm{AC}^0} \mathrm{MULT}$ `csv84_majority_equivalence_web`, strict hierarchy $\mathrm{AC}^0 \subsetneq \mathrm{AC}^0(\mathrm{PARITY}) \subsetneq \mathrm{AC}^0(\mathrm{MAJ}) \subseteq \mathrm{TC}^0$ `csv84_complete_ac0_hierarchy_theorem` & `csv84_ac0Maj_implies_inTC0`, & Atlas) | `PNP/CSV84AC0ReducibilityCore.lean`, `PNP/CSV84CarrySaveMajorityEquivCore.lean`, `PNP/CSV84CompleteAC0HierarchyTheorem.lean`, `PNP/ConstantDepthReducibilityCSV84Atlas.lean` | `BoolFnFamily`, `AC0OracleCircuit`, `csv84_binary_addition_in_ac0`, `csv84_parity_reduces_to_maj`, `csv84_modP_reduces_to_maj`, `csv84_maj_equiv_th`, `csv84_sort_equiv_th`, `csv84_iterAdd_reduces_to_count`, `csv84_mult_reduces_to_iterAdd`, `csv84_bitpacking_extract`, `csv84_count_reduces_to_mult`, `csv84_mult_equiv_maj`, `csv84_majority_equivalence_web`, `compileToAC0Circuit_spec`, `csv84_strict_ac0_lt_ac0_parity`, `csv84_maj_not_reduces_to_modP`, `csv84_modQ_not_reduces_to_modP`, `csv84_add2_vs_mult_separation`, `csv84_complete_ac0_hierarchy_theorem`, `compileMajToTC0Circuit_spec`, `csv84_ac0Maj_implies_inTC0`, `csv84_carry_save_bridges_second_order_arith`, `constant_depth_reducibility_csv84_atlas` | L61, L298, L1742, L2000, L2006 (`Core`) / L322, L406, L1467, L2010, L2307, L2462, L2682, L2690 (`CSA`) / L558, L639, L963, L981, L1040, L1059 (`Thm`) / L779, L818, L884, L950 (`Atlas`) | `#[]` (`BoolFnFamily`, `AC0OracleCircuit`) / `[propext, Classical.choice, Quot.sound]` |

### Section 39 --- Complex Polynomials and Circuit Lower Bounds for Modular Counting (`BS94`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 39.1 (Complex root-of-unity equivalence `weakModPolyRep_iff_complexExpModRep`, prime $\lceil n/(p-1)\rceil$ & prime-power $\lceil n/(p^k-1)\rceil$ linear $\Omega(n)$ degree walls `bs94_prime_power_and_degree_lb`, Lucas `primePowZeroIndPoly` & coprime factor elimination `eliminate_primePow_factor`, composite $m=6$ $\Omega(\log n)$ `bs94_mod6_or_log_degree_lb` & general $r$-prime $\Omega_m((\log n)^{1/(r-1)})$ `bs94_composite_mod_degree_lb` vs. BBR94 $O(n^{1/r})$, Weyl-differencing bias `expBias_nonconstant_degree_bound`, $2^{\Omega_{p,k}(n)}$ $\mathrm{MOD}_{p^k}\circ\mathrm{AND}$ LB on $\mathrm{MOD}_q$ `bs94_mod_pk_and_mod_q_exp_size_lb`, & Atlas) | `PNP/BS94ComplexModPolyCore.lean`, `PNP/BS94PrimePowerAndCompositeDegreeCore.lean`, `PNP/BS94ModCircuitLowerBoundTheorem.lean`, `PNP/ComplexModPolyBarringtonStraubing94Atlas.lean` | `mvPolyToMultilinear`, `modRoot`, `weakModPolyRep_iff_complexExpModRep`, `bs94_prime_mod_or_and_degree_lb`, `bs94_prime_power_and_degree_lb`, `primePowZeroIndPoly`, `simultaneous_zero_primePow_polys`, `eliminate_primePow_factor`, `bs94_mod6_or_log_degree_lb`, `bs94_composite_mod_degree_lb`, `bs94_primePow_vs_composite_separation`, `expBias`, `expBias_weyl_step`, `expBias_linear_norm_bound`, `expBias_nonconstant_degree_bound`, `ModAndCircuit`, `ModAndCircuit.computes_iff_polyRep`, `bs94_mod_p_k_and_circuit_lb`, `bs94_composite_mod_m_and_circuit_lb`, `bs94_mod_pk_and_mod_q_exp_size_lb`, `complex_mod_poly_barrington_straubing94_atlas` | L143, L374, L518, L664, L697 (`Core`) / L158, L245, L1034, L1252, L1493, L1602 (`Deg`) / L66, L371, L507, L539, L785, L899, L1040, L1081, L1661 (`Thm`) / L204 (`Atlas`) | `#[]` (`ModAndCircuit`) / `[propext, Classical.choice, Quot.sound]` |

### Section 40 --- Unate-Basis Gate Elimination and $4n - 9$ Circuit Lower Bounds (`Zwick91`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 40.1 (Unate dyadic basis `U_2`, `ZwickSpectrum` admissible symmetric class, `lexMin_topGate_no_triangle`, `4n - 9` `U_2` lower bound `zwick91_four_n_lower_bound` / `zwick91_general_symmetric_four_n_lower_bound` / `zwick91_bit1Sum_four_n_lower_bound`, `> 3n` for `n ≥ 10` `zwick91_beats_blum_3n`, sharp `n = 3` `maj3U2Circuit_spec`, `MOD_3^r` `≤ 6n` `U_2` / `≤ 4n` `B_2` & `PARITY_n` exact `3n - 3` `U_2`, & Atlas) | `PNP/Zwick91UnateBasisGateElimCore.lean`, `PNP/Zwick91Mod3AndThresholdCaseCore.lean`, `PNP/Zwick91FourNCircuitLowerBoundTheorem.lean`, `PNP/SymmetricCircuitLBZwick91Atlas.lean` | `U2Circuit`, `symFn`, `mod3Fn`, `ZwickSpectrum`, `zwickPotential`, `zwick91_potential_four_n_lower_bound`, `zwick91_four_n_lower_bound`, `zwick91_beats_blum_3n`, `zwick91_general_symmetric_four_n_lower_bound`, `zwick91_bit1Sum_four_n_lower_bound`, `maj3U2Circuit_spec`, `u2_parity_exact_complexity`, `zwick91_mod3_strictly_harder_than_parity_over_u2`, `mod3_u2_linear_tightness`, `mod3B2Circuit_spec`, `symmetric_circuit_lb_zwick91_atlas` | L294, L378, L382, L478, L715 (`Core`) / L3331 (`Case`) / L52, L60, L76, L88, L140, L407, L417, L884, L1086 (`Thm`) / L189 (`Atlas`) | `#[]` (`U2Circuit`) / `[propext, Classical.choice, Quot.sound]` |

### Section 41 --- Average Sensitivity of Bounded-Depth $\mathrm{AC}^0$ Circuits (`Boppana97`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 41.1 (Parseval influence `avgSens_eq_fourier_weight`, `R_p` scaling `avgSens_random_restriction`, sharp width-`w` & size-`s` DNF bounds, Håstad `R_p` switching `hastad_switching_lemma_rp`, `TopAC0` bound `topAC0_avgSens_le`, `(896(log₂ s + 1))^{d-1}` bound `boppana97_ac0_avgSens_bound`, `PARITY`/`MAJ` size LBs & `L₂` Fourier tails, `Tribes`/`parityAC0Circuit` sharpness, five live bridges, & Grand Atlas) | `PNP/Boppana97AverageSensitivityCore.lean`, `PNP/Boppana97DNFInfluenceBoundCore.lean`, `PNP/Boppana97AC0AvgSensTheorem.lean`, `PNP/AC0AverageSensitivityBoppana97Atlas.lean` | `avgSens_eq_sum_inf`, `parseval_identity`, `avgSens_eq_fourier_weight`, `fourierTailWeight_le_avgSens_div`, `avgSens_random_restriction`, `DTree.avgSens_le_avgDepth`, `boppana97_width_w_dnf_charging`, `boppana97_width_w_cnf_avgSens_le_w`, `boppana97_width_w_dnf_avgSens_le_w`, `boppana97_size_s_dnf_avgSens_le_log`, `hastad_switching_lemma_rp`, `topAC0_avgSens_le`, `boppana97_ac0_avgSens_bound`, `boppana97_parity_ac0_size_lb`, `boppana97_majority_ac0_exp_size_lb`, `boppana97_fourier_tail_corollary`, `tribesDNF_spec`, `parityAC0Circuit`, `ac0ToDeMorgan_spec`, `boppana_fourierCoeff_eq_razTal`, `boppana97_grand_atlas` | L159, L430, L516, L578, L957, L1269 (`Core`) / L280, L667, L806, L1200, L1914, L3043 (`DNF`) / L1527, L1601, L1917, L1956, L2002, L3334 (`Thm`) / L806, L919, L1401 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 42 --- Universal Hilbert-Function Polynomial Dimension and $\mathrm{AC}^0[p]$ Bounds (`Smolensky93`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 42.1 (Universal multilinear Hilbert dimension `finrank_polyLe` & `smol93_hilbert_error_lemma`, characteristic-independent `MAJ_n` degree/error bound `smol93_maj_universal_field_approx_lb` over every field `F`, `AdjoinRoot` & `(q - 2)`-bit shift-padded coprime `MOD_q` bound `smol93_mod_q_approx_lb_over_fp`, Razborov–Smolensky `AC0pDagCircuit` & live `AC0ModPCircuit` `2^{Ω_p(n^{1/(2h)})}` LBs, sharp `MAJ_3` (`𝔽_2` vs. `ℚ`) & `PARITY_n` contrasts, `majLTFGate`, `ZMod 6` zero-divisor barrier, & Master Atlas) | `PNP/Smol93HilbertDimensionCore.lean`, `PNP/Smol93ExactModAndMajDegreeCore.lean`, `PNP/Smol93AC0pLinearAlgebraLBTheorem.lean`, `PNP/PolynomialDimensionSmolensky93Atlas.lean` | `monomialFun_linearIndependent`, `finrank_funcSpace`, `finrank_polyLe`, `smol93_hilbert_error_lemma`, `smol93_polyLe_surjective_res_bound`, `lowerLayer_interpolation`, `upperLayer_interpolation`, `smol93_maj_agree_and_error_bound`, `smol93_maj_exact_degree_lb`, `smol93_rootChar_approx_lb`, `exists_nontrivial_root_of_unity_ext`, `smol93_maj_universal_field_approx_lb`, `smol93_mod_q_approx_lb_over_fp`, `ac0pDag_razborov_smolensky_approx`, `smol93_prob_poly_to_ac0p_circuit_lb`, `smol93_maj_not_in_poly_size_ac0p`, `smol93_modQ_not_in_poly_size_ac0p`, `smol93_maj3_exact_deg2_over_f2`, `smol93_maj3_exact_deg3_over_rat`, `smol93_parity_deg1_collapse_over_f2`, `smol93_maj_exp_lb_for_ac0ModPCircuit`, `smol93_maj_not_in_ac0ModPCircuit`, `majLTFGate`, `zmod6_has_zero_divisors`, `polynomial_dimension_smolensky93_master_atlas` | L180, L346, L352, L751, L826 (`Hilb`) / L198, L246, L311, L366, L571, L722 (`Deg`) / L68, L94, L716, L900, L973, L1018, L1087, L1146, L1214 (`Thm`) / L192, L242, L315, L389, L419 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 43 --- Average-Case $\mathrm{AC}^0$ Depth Hierarchy via Block-Preserving Projections (`HRST17`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 43.1 (Calibrated balanced depth-`d` Sipser `hrst17Sipser_balanced`, `BlockProj` exact rational coupling `multiProj_exact_coupling` & second-moment bounds `blockProj_condProb_moments`, unified projection switching `hrst17_projection_switching_lemma` / `hrst17_unified_projection_switching`, multi-layer contraction `hrst17_secondMoment_contraction` & iterative collapse `hrst17_iterative_collapse`, `1/2 + (20m + d) · 2^{-h}` average-case & worst-case depth separations on `LayeredAC0` and dual-rail-unwound pure `AC0Circuit` DAGs, & Grand Atlas) | `PNP/HRST17SipserFunctionCore.lean`, `PNP/HRST17ProjectionSwitchingCore.lean`, `PNP/HRST17AverageCaseDepthHierarchyTheorem.lean`, `PNP/AC0DepthHierarchyHRST17Atlas.lean` | `calibratedFanIn`, `hrst17Sipser`, `sipser_in_ac0_depth_d`, `hrst17Sipser_balanced`, `dt_allTrue_agree_le`, `dt_anyTrue_agree_le`, `tribes_vs_depth1_avg_sep`, `BlockProj`, `blockProj_exact_coupling`, `multiProj_exact_coupling`, `blockProj_condProb_moments`, `hrst17_projection_switching_lemma`, `hrst17_unified_projection_switching`, `hrst17_family_projection_switching`, `hrst17_secondMoment_contraction`, `hrst17_iterative_collapse`, `hrst17_depth_d_vs_d_minus_1_avg_sep`, `hrst17_worst_case_depth_hierarchy`, `isPureAC0`, `sipserToAC0Circuit_spec`, `ac0CircuitToLayered_spec`, `hrst17_live_ac0circuit_avg_sep`, `hrst17_live_ac0circuit_worst_case_sep`, `ac0_depth_hierarchy_hrst17_atlas` | L547, L1060, L1066, L1075, L1212, L1285, L1538 (`Sipser`) / L534, L820, L1124, L1213, L3325, L3377, L3447 (`Switch`) / L2013, L2878, L3082, L3466 (`Thm`) / L99, L520, L1104, L1150, L1174, L1213 (`Atlas`) | `[propext, Classical.choice, Quot.sound]` |

### Section 44 --- Unconditional Pseudorandom Generators for $\mathrm{AC}^0$ (`Nisan91`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 44.1 (Algebraic polynomial-graph designs `NisanDesign`/`polyDesign` & `card_inter_polyGraphSet_le`, Yao hybrid-to-predictor `yao_hybrid_next_bit_predictor`, formula-collapse `O_d((log(S·m/ε))^{2d+2})` `nisan91_unconditional_ac0_prg` & DAG-circuit `O_d((log(S·m/ε))^{2d+6})` `nisan91_unconditional_ac0_prg_circuit_route` PRGs, quasipolynomial `AC⁰`-`BPP` derandomization `nisan91_ac0_derandomization_quasipoly` / `nisan91_ac0_bpp_derandomization`, concrete `concreteDesign7` / `concreteDesign11` (`121 → 1,331`) & `depth1_or_fooled_by_log_seed`, exact `1/2`-advantage `AC⁰[2]` `PARITY` break `ac0_mod2_breaks_nisanAC0PRG` / `ac0_mod2_breaks_concreteDesign11`, four live bridges to `HardnessVsRandomnessNW` / `IsPureAC0` `AC0Circuit` / `NisanZuckermanExtractorCore.Dist` / `NaturalProofsBarrier`, & Grand Atlas) | `PNP/Nisan91AC0DesignCore.lean`, `PNP/Nisan91ParityHardnessPRGCore.lean`, `PNP/Nisan91AC0UnconditionalPRGTheorem.lean`, `PNP/AC0PseudorandomBitsNisan91Atlas.lean` | `NisanDesign`, `toZModPoly` (sole `nc`), `card_inter_polyGraphSet_le`, `polyDesign`, `nisanAC0PRG`, `yao_hybrid_next_bit_predictor`, `nisan91_distinguisher_to_ac0_parity_approx`, `nisan91_distinguisher_to_ac0Formula_parity_approx`, `ac0Formula_parity_avg_hardness`, `nisan91_ac0_parity_avg_hardness`, `nisan91_ac0_parity_exp_inapprox`, `nisan91_design_fools_ac0`, `nisan91_design_fools_ac0_circuit_route`, `nisan91_unconditional_ac0_prg`, `nisan91_unconditional_ac0_prg_rat`, `nisan91_unconditional_ac0_prg_circuit_route`, `nisan91_unconditional_ac0_prg_polylog_m`, `nisan91_ac0_derandomization_quasipoly`, `nisan91_ac0_bpp_derandomization`, `concreteDesign7_spec`, `concreteDesign11_spec`, `depth1_or_fooled_by_log_seed`, `ac0_mod2_breaks_nisanAC0PRG`, `ac0_mod2_breaks_concreteDesign11`, `nisan91_unconditional_nw_ac0_prg`, `IsPureAC0`, `compilePublishedAC0_spec`, `nisan91_fools_published_ac0Circuit`, `nisan91_fools_ac0_in_nzDist`, `nisan91_vs_nisan_zuckerman_prg_contrast`, `nisan91_prg_hits_ac0_natural_property`, `ac0_pseudorandom_bits_nisan91_grand_atlas` | L64, L204, L255, L318, L563, L1160 (`Design`) / L1414, L2033, L2392, L2500, L2525 (`ParityPRG`) / L78, L114, L198, L248, L279, L344, L426, L440, L475, L487, L554, L698, L746 (`Thm`) / L200, L235, L728, L752, L845, L864, L893, L1055 (`Atlas`) | `[propext, Quot.sound]` (`NisanDesign`) / `[propext, Classical.choice, Quot.sound]` |

### Section 45 --- Probabilistic Constant-Depth Circuits and $\mathrm{RAC}^0 = \mathrm{AC}^0$ (`ABO84`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 45.1 (Probabilistic circuits `AC0Circ`/`ProbAC0`/`accProb`/`repOR`/`repAND`, `+1`/`+3`/`+5`-depth amplification `abo84_{one_sided,const_gap,poly_gap}_amplification`, Adleman union-bound derandomization `abo84_derandomize_promise`, full collapse `abo84_rac0_eq_ac0`, depth-`≤ 7` `O_γ(n^5)` `abo84_approx_majority_in_ac0` & `abo84_polylog_threshold_in_ac0`, exact `MAJ ∉ AC⁰` & `1/(4m)`-gap amplification impossibility, concrete `approxMaj8Witness` & `AND_4(OR_3)` witnesses, exact bidirectional `inAC0_iff_published_pure_ac0`, & four clean Peano-free bridges [strictly excluding Conjunct `(6)` L985–991 of `probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis` referencing L988 `InPolySigma3`, and isolating `[Entailment.Consistent Peano]` strictly on optional `abo84_grand_barrier_companion` L1013]) | `PNP/ABO84ProbAC0CircuitCore.lean`, `PNP/ABO84DepthAmplificationCore.lean`, `PNP/ABO84RandomizedAC0CollapseTheorem.lean`, `PNP/ProbabilisticAC0AjtaiBenOr84Atlas.lean` | `AC0Circ`, `AC0Circ.fixCoins`, `ProbAC0`, `accProb`, `TwoSidedErr`, `PromiseTwoSidedErr`, `repOR`, `repAND`, `accProb_repAND`, `accProb_repOR` / `oneSidedAmp`, `abo84_one_sided_amplification`, `gapShiftToThreeQuarters`, `ampThreeQuarter`, `abo84_const_gap_amplification`, `abo84_poly_gap_amplification`, `abo84_derandomize_promise`, `abo84_derandomize_via_union_bound` / `InAC0`, `InBPPAC0`, `InRPAC0`, `InRAC0Gap`, `InMultGapRAC0`, `InLogGapRAC0`, `abo84_rac0_eq_ac0`, `abo84_approx_majority_in_ac0`, `abo84_polylog_threshold_in_ac0`, `exact_maj_not_in_ac0`, `abo84_approx_maj_vs_exact_maj_separation`, `abo84_inverse_n_additive_gap_around_half_impossible`, `abo84_and4_or3_witness`, `approxMaj8Witness`, `approxMaj8Witness_spec`, `abo84_single_layer_or_and_impossibility` / `IsPurePublishedCircuit`, `InPublishedPureAC0`, `compilePublishedToABO84`, `inAC0_iff_published_pure_ac0`, `abo84_approx_maj_in_published_pure_ac0`, `abo84_ac0_parity_bridge`, `abo84_threshold_tc0_frontier_bridge`, `accProb_eq_nw_acceptCount`, `abo84_nw_derandomization_bridge`, `accProb_eq_nz_probEvent`, `abo84_nz_extractor_bridge` | L264, L759, L1198, L1207, L1318, L1323, L1397, L1401, L1551, L1582 (`Core`) / L202, L248, L345, L517, L723, L764, L973, L1077 (`Amp`) / L71, L79, L88, L98, L108, L120, L532, L1122, L1573, L2759, L2774, L2793, L2929, L2942, L2966, L3011 (`Thm`) / L98, L103, L140, L567, L611, L655, L694, L734, L753, L793, L834 (`Atlas`) | `#[]` (`AC0Circ`, `ProbAC0`, `repOR`, `repAND`, `approxMaj8Witness`) / `[propext, Classical.choice, Quot.sound]` (`100%` computable across all 4 modules; Conjunct `(6)` L988 excluded; Peano isolated strictly on optional L1013) |

### Section 46 --- Uniform Subexponential $\mathrm{AC}^0$ Derandomization (`AW85`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 46.1 (Computable prime-field & `GF(2^r)` `k`-wise generators `polyKWiseGen`/`findIrredTail`/`polyKWiseBoolGen`/`polyKWiseBlockHash`, shallow-DT fooling `kWise_fools_shallow_dt`, `B`-block `k`-wise `R_{1/B}` restrictions `awBlockRestrict_isKWiseRestrict` & hybrid `awBlockPRG_hybrid_step`, iterated `k`-wise DNF/stage collapse `aw85_kwise_dnf_simplify`/`aw85_kwise_stage_simplify`/`mergeZeroWidthStage_props`, explicit `n^{1/m}`-seed `AC⁰` PRG `aw85PRG`/`aw85_sublinear_seed_ac0_prg`, zero-advice `DTIME(2^{O(n^{1/m})})`/`DSPACE(O(n^{1/m}))` `BPP-AC⁰` derandomization `aw85DerandDecide`/`aw85_uniform_subexp_ac0_derand`, concrete `ZMod 5`/`ZMod 7`/`GF(2^r)` witnesses, `(n - 1)`-wise `PARITY` sharpness `aw85_kwise_fails_parity`, pure `AC0Circuit` compilation `aw85_fools_pure_AC0Circuit`, Raz–Tal Fourier `L₁` bound `aw85_stage_collapse_fourier_l1_bound`, `TV ≥ 1/2` vs.\ `AC⁰` pseudorandomness `aw85_statistically_far_yet_ac0_pseudorandom`, & NW contrast [all core, theorem, & individual bridge claims Peano-free; `[FFL.Entailment.Consistent Peano]` isolated strictly on optional capstone `uniform_ac0_derand_ajtai_wigderson85_atlas` L1073–1074]) | `PNP/AW85KWiseRestrictionCore.lean`, `PNP/AW85IteratedSimplificationCore.lean`, `PNP/AW85SubexpAC0DerandTheorem.lean`, `PNP/UniformAC0DerandAjtaiWigderson85Atlas.lean` | `IsKWiseUniform`, `polyKWiseGen`, `polyKWiseGen_isKWiseUniform`, `vecToPoly` (`nc`), `monicPoly` (`nc`), `findIrredTail`, `monicPoly_findIrredTail_irreducible`, `toAdjoin` (`nc`), `gf2PolyEval_kWiseUniform`, `polyKWiseBoolGen`, `polyKWiseBoolGen_isKWiseUniform`, `polyKWiseBlockHash`, `polyKWiseBlockHash_isKWiseUniform`, `kWise_fools_shallow_dt`, `IsKWiseRestrict`, `awBlockRestrict_isKWiseRestrict`, `awBlockPRG_hybrid_step` / `AWAC0`, `AWStageCirc`, `compileAWAC0_props`, `kWiseRestrict_disjoint_terms_miss_le`, `kWiseRestrict_live_tail_le`, `aw85_kwise_dnf_simplify`, `aw85_kwise_stage_simplify`, `mergeZeroWidthStage`, `mergeZeroWidthStage_props`, `iterPRGDist`, `iterPRGDist_isKWiseUniform`, `aw85SeedLen`, `aw85PRG`, `aw85PRGDist`, `aw85SeedLen_pow_le`, `aw85_iterated_ac0_prg` / `aw85_sublinear_seed_ac0_prg`, `aw85_sublinear_seed_strictly_shorter`, `IsBPPAC0Family`, `aw85DerandDecide`, `AW85DerandResources`, `aw85DerandResources`, `aw85_uniform_subexp_ac0_derand`, `witness_k2_zmod5_exact_zero_error`, `witness_k3_zmod7_exact_zero_error`, `witness_k2_bool_gf2_exact`, `evenParityDist`, `evenParityDist_isKWiseUniform`, `aw85_kwise_fails_parity` / `compilePureAC0ToAW`, `compileAWToAC0`, `compileAWToAC0_isPure`, `aw85_fools_pure_AC0Circuit`, `aw85_parity_equivalence_and_lower_bound_contrast`, `aw85_stage_collapse_fourier_l1_bound`, `aw85_vs_nw_unconditional_conditional_contrast`, `aw85_statistically_far_yet_ac0_pseudorandom`, `uniform_ac0_derand_ajtai_wigderson85_atlas` | L94, L411, L425, L452, L456, L830, L834, L891, L1327, L1492, L1500, L1527, L1537, L1771, L1829, L1846, L2101 (`Core`) / L203, L260, L419, L795, L1174, L1438, L1799, L1960, L2078, L2378, L2446, L2695, L2700, L2704, L2805, L2953 (`Iter`) / L62, L71, L264, L288, L292, L304, L362, L490, L556, L641, L796, L814, L916 (`Thm`) / L250, L729, L737, L765, L819, L897, L930, L1012, L1073 (`Atlas`) | `#[]` (`AWAC0`, `AWStageCirc`) / `[propext]` (`compilePureAC0ToAW`) / `[propext, Quot.sound]` (`compileAWAC0_props`, `compileAWToAC0_isPure`) / `[propext, Classical.choice, Quot.sound]` (`3/4` modules `100%` computable; `3` proof-only `nc` helpers; Peano isolated strictly on optional L1073–1074) |

### Section 47 --- $\mathrm{DLOGTIME}$-Uniformity Within $\mathrm{NC}^1$ (`BIS90`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 47.1 (`DlogtimeMachine` / `InDlogtimePred`, `BISCircuit` Direct Connection Language `L_DC`, `NC1Circuit` Ruzzo–BIS Extended Connection Language `L_EC`, first-order word logics `FO[<, Bit]` / `FOM` / `FO + MOD_m` with explicit `foPlus_def` / `foTimes_def`, unified logic-to-circuit and `DLOGTIME → FO[<, Bit]` simulation proving exact `AC⁰ = FO[<, Bit]`, `TC⁰ = FOM`, `AC⁰[m] = FO + MOD_m`, `S₅` commutator `Perm5.s5_commutator_is5Cycle` and `4^d` `S₅` BP reduction `bis90_nc1_reduces_to_s5_word_product`, strict separations `FO[<] ⊊ FO[<, Bit] ⊊ FOM`, `FO[<, Bit] ⊊ FO + MOD_2`, `FO + MOD_2 ⊈ FO + MOD_3` via `OrdMatch`/`ef_evalFOOrder` and `compileBISToAC0Circuit`, concrete witnesses `ALL_ONES`/`EXISTS_ADJ_11`/`EVEN_LEN`/`MAJ`/`PARITY`, four Peano-free cross-frontier bridges, & Grand Atlas) | `PNP/BIS90DlogtimeUniformityCore.lean`, `PNP/BIS90FirstOrderBitLogicCore.lean`, `PNP/BIS90AC0FOBitEquivalenceTheorem.lean`, `PNP/UniformityWithinNC1BIS90Atlas.lean` | `bitPred`, `DlogtimeMachine`, `InDlogtimePred`, `bitPred_inDlogtime`, `eqPred_inDlogtime`, `ltPred_inDlogtime`, `BISCircuit`, `BISCircuit.IsAC0`, `BISCircuit.IsAC0Mod`, `BISCircuit.IsTC0`, `IsDlogtimeUniformFamily`, `InDlogtimeAC0`, `InDlogtimeAC0Mod`, `InDlogtimeTC0`, `NC1Circuit`, `extendedConnPath`, `IsDlogtimeUniformNC1`, `InDlogtimeNC1` / `FOForm`, `FOMForm`, `FOModForm`, `InFOBit`, `InFOM`, `InFOMod`, `FOArithDef`, `foPlus_def`, `foTimes_def`, `foBit_subset_dlogtimeAC0`, `foM_subset_dlogtimeTC0`, `foMod_subset_dlogtimeAC0Mod` / `dlogtimePredGe2_in_foBit`, `bis90_dlogtimeAC0_iff_foBit`, `bis90_dlogtimeTC0_iff_foM`, `bis90_dlogtimeAC0Mod_iff_foMod`, `parityWordLang`, `parityWordLang_in_foMod2`, `parityWordLang_in_foM`, `Perm5`, `Perm5.s5_commutator_is5Cycle`, `S5BranchingProgram`, `barrington_nc1_to_s5bp`, `bis90_nc1_reduces_to_s5_word_product` / `compileBISToAC0Circuit`, `parityWordLang_not_in_dlogtimeAC0Mod3`, `parityWordLang_not_in_dlogtimeAC0`, `parityWordLang_not_in_foBit`, `foBit_strict_subset_foM`, `foBit_strict_subset_foMod2`, `foMod2_not_subset_foMod3`, `allOnesLang_in_foBit`, `existsAdj11Lang_in_foBit`, `majWordLang_in_foM`, `evenLenLang_in_foBit`, `FOOrderForm`, `InFOOrder`, `OrdMatch`, `ef_evalFOOrder`, `evenLenLang_not_in_foOrder`, `foOrder_strict_subset_foBit`, `bis90_foM_threshold_frontier_bridge`, `bis90_foMod_williams_acc0_bridge`, `bis90_nc1_formula_balancing_bridge`, `bis90_grand_barrier_synthesis_bridge`, `bis90_uniformity_within_nc1_grand_atlas` | L51, L972, L1092, L1637, L1738, L1881, L2310, L2468, L2474, L2481, L2538, L2570, L2576, L2582, L2605, L2684, L2714, L2730 (`Core`) / L98, L113, L129, L383, L386, L389, L529, L739, L1956, L3387, L3415, L3442 (`Logic`) / L2083, L3066, L3084, L3117, L3124, L3146, L3153, L3242, L3319, L3354, L3397, L3475 (`Thm`) / L135, L456, L496, L503, L507, L511, L515, L535, L539, L558, L582, L601, L639, L659, L841, L913, L937, L945, L961, L978, L997, L1015 (`Atlas`) | `#[]` (`BISCircuit`, `FOForm`, `FOMForm`, `FOModForm`, `Perm5`, `FOOrderForm`) / `[propext, Quot.sound]` (`Perm5.s5_commutator_is5Cycle`) / `[propext, Classical.choice, Quot.sound]` (`100%` computable across all 4 modules; `0` `nc`; `0/4` `maxHeartbeats`; `0/4` direct Mathlib; `0` Peano) |
