# Artifact Map for `feasible-interpolation-and-dh-barrier-lean4`

This index maps every claim, theorem, and definition in `main.tex` (v7) to its exact verified Lean 4 declaration in `https://github.com/joshlf/pnp` (Lean `v4.34.0`, pinned commit `c69c6ec772befad91175262e2567bf33ff9799e4` with zero source differences across all 76 modules). All declarations compile with `autoImplicit = false`, `warningAsError = true`, `0` `sorry`, and `0` custom axioms as verified in a single-pass `Lean.collectAxioms` audit over `env.header.moduleData` (`loadExts := true`) and `!Lean.isNoncomputable` (total `.olean` footprint: `429,621,656` bytes [`409.72` MiB], comprising `414,148,568` bytes for Parts 1–12 plus `15,473,088` bytes [`14.76` MiB] for Part 13; `28/76` modules with elevated `maxHeartbeats`, `0/5` in Part 13). Modules marked `Comp. P7`, `Comp. P8`, `Comp. SA`, or `Comp. IPC` are credited to companion manuscripts (`papers/resolution-automatability-np-hard/`, `papers/tree-vs-dag-proof-complexity/`, `papers/semi-algebraic-proof-complexity-lean4/`, and `papers/intuitionistic-vs-classical-frege-lean4/`) and integrated here for cross-system interpolation synthesis.

## 1. Module Inventory Summary (76 Modules, `168,852` LoC, `31,008` Declarations)

| Module (`PNP/*.lean`) | Lines | Decls | Exported | `#[]` | Choice-Free | Uses Choice | Comp. | Noncomp. | `maxHeartbeats` | Role |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `BoundedDepthFregeAndInterpolation` | 4,011 | 1,198 | 959 | 628 | 1,198 | 0 | 1,198 | 0 | `1,600,000` | P1, New |
| `PudlakRealMonotoneCore` | 2,494 | 408 | 194 | 113 | 358 | 50 | 408 | 0 | `1,600,000` | P1, New |
| `PudlakCuttingPlanesLowerBound` | 1,449 | 162 | 140 | 1 | 88 | 74 | 162 | 0 | `1,600,000` | P1, New |
| **Part 1 Subtotal (3 modules)** | **7,954** | **1,768** | **1,293** | **742** | **1,644** | **124** | **1,768** | **0** | **3/3** | **Positive Interp & CP Core** |
| `CuttingPlanesWordArith` | 3,010 | 471 | 188 | 96 | 350 | 121 | 471 | 0 | default | P2, Comp. P7 |
| `CuttingPlanesVerifierCore` | 3,055 | 417 | 208 | 154 | 261 | 156 | 415 | 2 | default | P2, Comp. P7 |
| `CuttingPlanesAutomatabilityHardness` | 3,500 | 443 | 143 | 60 | 335 | 108 | 443 | 0 | default | P2, Comp. P7 |
| **Part 2 Subtotal (3 modules)** | **9,565** | **1,331** | **539** | **310** | **946** | **385** | **1,329** | **2** | **0/3** | **CP Automatability** |
| `OBDDProofSystemCore` | 3,491 | 807 | 578 | 313 | 784 | 23 | 807 | 0 | `1,600,000` | P3, Comp. P8 |
| `OBDDFeasibleInterpolation` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 | `1,600,000` | P3, Comp. P8 |
| `OBDDUnaryCCRefutation` | 3,275 | 734 | 229 | 51 | 438 | 296 | 734 | 0 | `1,600,000` | P3, Comp. P8 |
| `OBDDReorderingSeparations` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 | `1,600,000` | P3, Comp. P8 |
| **Part 3 Subtotal (4 modules)** | **13,482** | **2,544** | **983** | **536** | **1,804** | **740** | **2,543** | **1** | **4/4** | **OBDD Interp & Reorder** |
| `StabbingPlanesCore` | 3,223 | 989 | 564 | 331 | 934 | 55 | 989 | 0 | `1,600,000` | P4, New |
| `StabbingPlanesTseitinAndPHP` | 3,265 | 653 | 266 | 43 | 326 | 327 | 653 | 0 | default | P4, New |
| `StabbingPlanesLowerBounds` | 3,273 | 442 | 300 | 110 | 320 | 122 | 442 | 0 | `1,600,000` | P4, New |
| **Part 4 Subtotal (3 modules)** | **9,761** | **2,084** | **1,130** | **484** | **1,580** | **504** | **2,084** | **0** | **2/3** | **Stabbing Planes** |
| `BonetPitassiRazModExpCore` | 3,499 | 859 | 677 | 261 | 859 | 0 | 859 | 0 | `1,600,000` | P5, New |
| `BonetPitassiRazCRTModExp` | 3,437 | 655 | 594 | 61 | 655 | 0 | 655 | 0 | default | P5, New |
| `BonetPitassiRazModExpProof` | 3,496 | 635 | 548 | 45 | 635 | 0 | 635 | 0 | default | P5, New |
| `BonetPitassiRazNumberTheoryCRT` | 3,494 | 761 | 614 | 94 | 761 | 0 | 761 | 0 | default | P5, New |
| `BonetPitassiRazModExpCRT` | 3,444 | 565 | 340 | 24 | 565 | 0 | 565 | 0 | default | P5, New |
| `BonetPitassiRazSmallPrimes` | 2,954 | 762 | 536 | 209 | 762 | 0 | 762 | 0 | default | P5, New |
| `BonetPitassiRazCRTPow` | 3,392 | 627 | 370 | 44 | 627 | 0 | 627 | 0 | default | P5, New |
| `BonetPitassiRazCRTRecon` | 2,611 | 574 | 183 | 54 | 574 | 0 | 574 | 0 | default | P5, New |
| `BonetPitassiRazModExpLaws` | 3,235 | 639 | 518 | 112 | 639 | 0 | 639 | 0 | default | P5, New |
| `BonetPitassiRazModExpAdd` | 3,498 | 261 | 182 | 48 | 261 | 0 | 261 | 0 | default | P5, New |
| `BonetPitassiRazRepSqProof` | 3,500 | 337 | 177 | 35 | 337 | 0 | 337 | 0 | default | P5, New |
| `BonetPitassiRazFregeBarrier` | 3,500 | 658 | 160 | 117 | 585 | 73 | 657 | 1 | `200,000` | P5, New |
| **Part 5 Subtotal (12 modules)** | **40,060** | **7,333** | **4,899** | **1,104** | **7,260** | **73** | **7,332** | **1** | **2/12** | **NC¹/Tree/DAG DH Barrier** |
| `MonotoneUnsatCertificateCore` | 1,575 | 205 | 94 | 36 | 193 | 12 | 204 | 1 | `1,600,000` | P6, New |
| `BitPigeonholeCPLowerBound` | 2,942 | 336 | 191 | 19 | 179 | 157 | 326 | 10 | `2,400,000` | P6, New |
| `PKFregeToFregeCompiler` | 2,796 | 892 | 8 | 92 | 471 | 421 | 892 | 0 | `1,200,000` | P6, New |
| `UnaryVsBinaryPigeonholeDichotomy` | 2,190 | 511 | 63 | 20 | 268 | 243 | 510 | 1 | `2,400,000` | P6, New |
| `SemanticVsSyntacticCuttingPlanes` | 3,332 | 744 | 438 | 224 | 546 | 198 | 744 | 0 | `1,600,000` | P6, New |
| `SemanticVsSyntacticCPSeparation` | 3,496 | 662 | 165 | 95 | 528 | 134 | 658 | 4 | `1,600,000` | P6, New |
| `FHL16SeparationAndKSemCP` | 2,613 | 661 | 149 | 85 | 576 | 85 | 659 | 2 | `1,600,000` | P6, New |
| **Part 6 Subtotal (7 modules)** | **18,944** | **4,011** | **1,108** | **571** | **2,761** | **1,250** | **3,993** | **18** | **7/7** | **Non-Split BPHP & SemCP** |
| `PolyTimeTransducerBridge` | 2,426 | 304 | 53 | 57 | 252 | 52 | 304 | 0 | default | P7, New |
| `DisjointNPPairsCore` | 1,577 | 278 | 92 | 57 | 186 | 92 | 278 | 0 | default | P7, New |
| `CanonicalPairsAndOptimalSystems` | 1,339 | 217 | 84 | 82 | 137 | 80 | 217 | 0 | default | P7, New |
| `CanonicalPairsInterpolationBridge` | 1,655 | 319 | 130 | 95 | 272 | 47 | 319 | 0 | default | P7, New |
| `PudlakFiniteConsistencyBounds` | 132 | 13 | 12 | 1 | 8 | 5 | 13 | 0 | default | P7, New |
| `DisjNPAndFiniteConsistencyAtlas` | 208 | 3 | 3 | 0 | 0 | 3 | 3 | 0 | default | P7, New |
| **Part 7 Subtotal (6 modules)** | **7,337** | **1,134** | **374** | **292** | **855** | **279** | **1,134** | **0** | **0/6** | **DisjNP, Canonical Pairs & FinCon** |
| `CuttingPlanesRealInterpolationCore` | 2,457 | 330 | 163 | 31 | 225 | 105 | 330 | 0 | `1,600,000` | P8, New |
| `BrokenMosquitoScreenRealLB` | 3,244 | 305 | 117 | 5 | 136 | 169 | 298 | 7 | `1,600,000` | P8, New |
| `HrubesPudlakRandomCNFCPLB` | 3,486 | 427 | 338 | 29 | 167 | 260 | 407 | 20 | default | P8, New |
| `CuttingPlanesRealInterpolationAtlas` | 312 | 58 | 58 | 1 | 12 | 46 | 58 | 0 | default | P8, New |
| **Part 8 Subtotal (4 modules)** | **9,499** | **1,120** | **676** | **66** | **540** | **580** | **1,093** | **27** | **2/4** | **UnsatCert, BMS & Random SAT** |
| `KrajicekCommInterpolationCore` | 914 | 343 | 277 | 218 | 343 | 0 | 343 | 0 | default | P9, New |
| `KrajicekResAndCPCommInterp` | 1,823 | 395 | 340 | 101 | 344 | 51 | 395 | 0 | default | P9, New |
| `KrajicekS22IndependenceBridge` | 812 | 224 | 193 | 2 | 197 | 27 | 224 | 0 | default | P9, New |
| `KrajicekCommInterpolationAtlas` | 156 | 26 | 26 | 0 | 23 | 3 | 26 | 0 | default | P9, Prim. |
| `Krajicek97CommInterpCore` | 2,997 | 839 | 683 | 528 | 802 | 37 | 839 | 0 | default | P9, New |
| `Krajicek97MonotoneFeasInterpCore` | 3,470 | 649 | 399 | 220 | 473 | 176 | 646 | 3 | default | P9, New |
| `Krajicek97SemanticProofLBTheorem` | 840 | 137 | 124 | 35 | 115 | 22 | 137 | 0 | default | P9, New |
| `FeasibleInterpolationKrajicek97Atlas` | 335 | 23 | 23 | 0 | 0 | 23 | 23 | 0 | default | P9, New |
| `DiscretelyOrderedModulesCore` | 1,710 | 333 | 328 | 158 | 275 | 58 | 333 | 0 | `1,200,000` | P9, Comp. SA |
| `KrajicekDOMToCPTranslation` | 1,264 | 617 | 500 | 407 | 584 | 33 | 617 | 0 | `1,200,000` | P9, Comp. SA |
| `KrajicekDOMInterpolationAndIndependence` | 468 | 80 | 74 | 3 | 47 | 33 | 80 | 0 | `1,200,000` | P9, Comp. SA |
| `CuttingPlanesFirstOrderDOMAtlas` | 333 | 54 | 54 | 1 | 5 | 49 | 54 | 0 | `1,200,000` | P9, Comp. SA |
| **Part 9 Subtotal (12 modules)** | **15,122** | **3,720** | **3,021** | **1,673** | **3,208** | **512** | **3,717** | **3** | **4/12** | **Krajíček Comm, Semantic & DOM** |
| `FPPRRandomThetaLogNCNFCore` | 394 | 68 | 68 | 12 | 23 | 45 | 67 | 1 | default | P10, Comp. SA |
| `FPPRMonotoneRealCircuitInterpolationCore` | 675 | 104 | 101 | 13 | 39 | 65 | 104 | 0 | default | P10, Comp. SA |
| `FPPRRandomCNFCuttingPlanesLB` | 392 | 46 | 46 | 1 | 22 | 24 | 45 | 1 | default | P10, Comp. SA |
| `RandomCNFCuttingPlanesFPPRAtlas` | 206 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | default | P10, Comp. SA |
| **Part 10 Subtotal (4 modules)** | **1,667** | **223** | **220** | **26** | **84** | **139** | **221** | **2** | **0/4** | **FPPR17 Random-CNF CP/SemCP** |
| `PudlakSgallSpanProgramCore` | 1,901 | 322 | 281 | 127 | 229 | 93 | 310 | 12 | `1,600,000` | P11, New |
| `PudlakSgallNSInterpolationTheorem` | 3,310 | 287 | 275 | 5 | 76 | 211 | 268 | 19 | `1,600,000` | P11, New |
| `PudlakSgallPCInterpolationAndBounds` | 2,096 | 255 | 199 | 7 | 53 | 202 | 246 | 9 | default | P11, New |
| `AlgebraicProofInterpolationAtlas` | 414 | 59 | 59 | 0 | 1 | 58 | 59 | 0 | default | P11, New |
| `DisjunctionFreeMonotoneInterpolation` | 3,346 | 519 | 117 | 189 | 459 | 60 | 519 | 0 | default | P11, Comp. IPC |
| `ModalMonotoneFeasibleInterpolation` | 1,746 | 284 | 67 | 125 | 254 | 30 | 284 | 0 | `1,600,000` | P11, Comp. IPC |
| **Part 11 Subtotal (6 modules)** | **12,813** | **1,726** | **998** | **453** | **1,072** | **654** | **1,686** | **40** | **3/6** | **Algebraic NS/PC & IPC/Modal** |
| `LSAndLSPlusDAGProofCore` | 2,933 | 484 | 247 | 130 | 246 | 238 | 484 | 0 | `1,600,000` | P12, New |
| `LSPlusSemidefiniteCore` | 1,963 | 453 | 202 | 132 | 249 | 204 | 453 | 0 | default | P12, New |
| `PudlakDashLSFeasibleInterpolation` | 3,489 | 428 | 95 | 47 | 237 | 191 | 428 | 0 | default | P12, New |
| `DashLSPlusSDPInterpolation` | 3,462 | 270 | 82 | 28 | 173 | 97 | 270 | 0 | default | P12, New |
| `LovaszThetaSDPInterpolation` | 2,699 | 341 | 191 | 12 | 228 | 113 | 341 | 0 | default | P12, New |
| `LSPlusExponentialSizeLowerBounds` | 607 | 55 | 34 | 1 | 17 | 38 | 55 | 0 | default | P12, New |
| `SemiDefiniteInterpolationHorizonAtlas` | 386 | 4 | 4 | 0 | 0 | 4 | 4 | 0 | default | P12, New |
| **Part 12 Subtotal (7 modules)** | **15,539** | **2,035** | **855** | **350** | **1,150** | **885** | **2,035** | **0** | **1/7** | **LS/LS+ & Lovász ϑ SDP** |
| `Craig57PropSequentCore` | 1,735 | 485 | 394 | 324 | 477 | 8 | 485 | 0 | default | P13, New |
| `Craig57SequentAndCutFreeCore` | 2,110 | 766 | 697 | 531 | 673 | 93 | 762 | 4 | default | P13, New |
| `Craig57MaeharaInterpolationCore` | 1,566 | 298 | 52 | 56 | 99 | 199 | 298 | 0 | default | P13, New |
| `Craig57BethDefinabilityAndSharpnessTheorem` | 981 | 322 | 295 | 232 | 286 | 36 | 321 | 1 | default | P13, New |
| `CraigInterpolationBeth57Atlas` | 717 | 108 | 71 | 65 | 97 | 11 | 108 | 0 | default | P13, New |
| **Part 13 Subtotal (5 modules)** | **7,109** | **1,979** | **1,509** | **1,208** | **1,632** | **347** | **1,974** | **5** | **0/5** | **Classical Craig, Maehara, & Beth** |
| **Primary-Owned Total (59 modules)** | **135,271** | **25,023** | **14,723** | **6,060** | **20,078** | **4,945** | **24,929** | **94** | **19/59** | **Primary Modules** |
| **Credited Companions (17 modules)** | **33,581** | **5,985** | **2,882** | **1,755** | **4,458** | **1,527** | **5,980** | **5** | **9/17** | **Comp. P7/P8/SA/IPC** |
| **Grand Total (76 modules)** | **168,852** | **31,008** | **17,605** | **7,815** | **24,536** | **6,472** | **30,909** | **99** | **28/76** | **59 Primary + 17 Comp.** |

### Complete `noncomputable` Inventory (`99` Declarations Across `76` Modules; `58/76` Modules `100%` Computable)

- **Parts 1–8 (`49` declarations):**
  - Part 2 (`2`): `cpSystem` (`CuttingPlanesVerifierCore.lean:2298`), `cpVerifier` (`CuttingPlanesVerifierCore.lean:2333`).
  - Part 3 (`1`): private `pullbackOrderFromEmb` (`OBDDReorderingSeparations.lean:834`).
  - Part 5 (`1`): private `dhWitnessFin` (`BonetPitassiRazFregeBarrier.lean:672`).
  - Part 6 (`18`): `projWireMapHP9` (`MonotoneUnsatCertificateCore.lean:465`); `graphComp`, `graphComps`, `graphRank`, `graphClosure`, `GraphApprox.evalMono`, `GraphApprox.evalComp`, `combineGraphApprox`, `truncateRank`, private `approxPotential`, private `pluckOneStep` (`BitPigeonholeCPLowerBound.lean`); private `bphpInjectivityDeriv` (`UnaryVsBinaryPigeonholeDichotomy.lean:1225`); private `collectLookup`, `fhl16_lemma10_F_to_S`, `fhl16_lemma10_F_to_S_sem`, `fhl16_lemma10_S_to_F` (`SemanticVsSyntacticCPSeparation.lean`); private `fhl16SplitEquivS`, `splitFHL16T` (`FHL16SeparationAndKSemCP.lean`).
  - Part 7 (`0`): 100% computable.
  - Part 8 (`27`): 7 private helpers in `BrokenMosquitoScreenRealLB.lean` (`bmsGraphComp` L997, `bmsGraphComps` L1002, `bmsInjAssigns` L1104, `bmsMonoBlockAssigns` L1113, `bmsWireApprox` L1728, `bmsApproxPotential` L2246, `bmsPluckOneStep` L2249) and 20 classical `Fintype`/finite-set helpers in `HrubesPudlakRandomCNFCPLB.lean` (`instFintypeLit` L75, `satKCNFs` L239, `plantedKCNFs` L421, `kClauseVars0` L737, `kClauseVars1` L742, `isBalancedKClause` L759, `isBad0KClause` L764, `isBad1KClause` L769, `hpGoodIndices` L774, `hpGoodCNF` L778, `clauseVarsSet` L790, `hpCollidingClauses` L1118, `hpBadA` L1278, `hpBad0Assigns` L1741, `hpBad1Assigns` L1753, `hpBadB0` L1765, `hpBadB1` L1775, `hpBadC0` L2226, `hpBadC1` L2236, `hpAllBadKCNFs` L2720).
- **Part 9 (`3`):** `resolveLeafTree` (`Krajicek97MonotoneFeasInterpCore.lean:1064`), `dispatchByLeaves` (`Krajicek97MonotoneFeasInterpCore.lean:1122`), `detCommProtoToMonoFormula` (`Krajicek97MonotoneFeasInterpCore.lean:3340`); the remaining 11 modules in Part 9 are 100% computable.
- **Part 10 (`2`):** `canonicalUnsatCert` (`FPPRRandomThetaLogNCNFCore.lean:183`), `fpprExceptional` (`FPPRRandomCNFCuttingPlanesLB.lean:302`).
- **Part 11 (`40`):**
  - `PudlakSgallSpanProgramCore.lean` (`12`): `spEvalBool` (L138), `quotientCoordMap` (L401), `spQuotientAlwaysActive` (L458), `mspQuotientAlwaysActive` (L524), `spComplement` (L565), `mspDual` (L680), `spOrCore` (L982), `spOr` (L1253), `mspOr` (L1291), `compileBoolFormulaToSP` (L1374), `compileMonoFormulaToMSP` (L1410), `spCompressCols` (L1552).
  - `PudlakSgallNSInterpolationTheorem.lean` (`19`): `evalPartialPQ` (L259), `evalPartialPR` (L269), `restrictToR` (L387), `splitCNFToPolySystem` (L406), `projP` (L519), `projQ` (L523), `projR` (L527), `combinePQR` (L532), `evalMonoBool` (L554), `nsPartA` (L720), `nsPartB` (L732), `nsPartP` (L744), `monoDeg` (L1009), `headVar` (L1013), `peelMono` (L1017), `peelPrefixes` (L1060) and compiler-generated `peelPrefixes._unary`, `pVarOccurrences` (L1121), `flipSwapPoly` (L2167).
  - `PudlakSgallPCInterpolationAndBounds.lean` (`9`): `pcLinesRMonos` (L117), `pcRMonos` (L122), `pcAmbientSubspace` (L226), `pcBaseSubspace` (L288), `pcClosureStep` (L298), `pcClosureIter` (L306), `maxAxPolySize` (L731), `maxAxPolyDeg` (L736), `cliqueColorSplitSys` (L1371).
  - `AlgebraicProofInterpolationAtlas`, `DisjunctionFreeMonotoneInterpolation`, `ModalMonotoneFeasibleInterpolation` (`0`): 100% computable.
- **Part 12 (`0`):** 100% computable across all 7 modules.
- **Part 13 (`5`):** `evalTerm` (`Craig57SequentAndCutFreeCore.lean:670`), `eval` (`Craig57SequentAndCutFreeCore.lean:676`), `schutteStep` (`Craig57SequentAndCutFreeCore.lean:1447`), `schutteSeq` (`Craig57SequentAndCutFreeCore.lean:1488`), and `evalEq` (`Craig57BethDefinabilityAndSharpnessTheorem.lean:517`); `Craig57PropSequentCore`, `Craig57MaeharaInterpolationCore`, and `CraigInterpolationBeth57Atlas` are `100%` computable.

Line counts use Python `splitlines()`. Re-auditing all 71 baseline modules over full `env.header.moduleData.constNames` at `c69c6ec` yields exact agreement with `v6` across every count, alongside all 5 Part 13 modules.

---

## 2. Declaration Correspondence Table

### Part 1 (Positive Interpolation & Cutting Planes Core, `7,954` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Split CNF representation | `SplitCNF` | `BoundedDepthFregeAndInterpolation` | L127 | Yes | `#[]` |
| Constructive DAG-Res interpolation ($\le 3\pi + 1$) | `dagRes_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L1546 | Yes | `[propext, Quot.sound]` |
| Monotone DAG-Res interpolation ($\le 2\pi + 1$) | `dagRes_monotone_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L1600 | Yes | `[propext, Quot.sound]` |
| Cutting Planes proof structure & soundness | `CPProof`, `cuttingPlanes_sound` | `BoundedDepthFregeAndInterpolation` | L1906, L2028 | Yes | `[propext, Quot.sound]` |
| Explicit $O(n^3)$ `PHP` CP refutation | `php_cuttingPlanes_poly_refutation` | `BoundedDepthFregeAndInterpolation` | L2614 | Yes | `[propext, Quot.sound]` |
| CP vs TreeRes separation on `PHP` | `cuttingPlanes_exponentially_separates_from_treeRes_on_php` | `BoundedDepthFregeAndInterpolation` | L2718 | Yes | `[propext, Quot.sound]` |
| Proof systems & feasible interpolation spec | `fregeSystem`, `AdmitsFeasibleInterpolation`, `dagRes_admits_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L2941, L2948, L2962 | Yes | `[propext, Quot.sound]` |
| Circuit-pair Tseitin split compiler | `circuitPairToSplitCNF` | `BoundedDepthFregeAndInterpolation` | L3425 | Yes | `[propext, Quot.sound]` |
| Lower-bound transfer via FI | `feasible_interpolation_transfers_circuit_lower_bound` | `BoundedDepthFregeAndInterpolation` | L3830 | Yes | `[propext, Quot.sound]` |
| Commitment pairs & FI blocking | `CryptoCommitmentPair`, `prf_or_hard_disjoint_pair_blocks_feasible_interpolation` | `BoundedDepthFregeAndInterpolation` | L3880, L3921 | Yes | `[propext, Quot.sound]` |
| Interpolation, CP, & Frege/KPT synthesis | `h10_chokepoint3_interpolation_cp_and_frege_barrier` | `BoundedDepthFregeAndInterpolation` | L3950 | Yes | `[propext, Quot.sound]` |
| Rational Boolean cast & monotone real circuit | `boolToRat`, `MonotoneRealCircuit` | `PudlakRealMonotoneCore` | L77, L196 | Yes | `#[]` |
| Pudlák monotone real interpolation for CP | `cp_extracts_monotone_real_interpolant` | `PudlakRealMonotoneCore` | L1450 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Polynomial `CP` simulation of `DAGRes` | `cp_p_simulates_dagRes` | `PudlakRealMonotoneCore` | L2407 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Approximator & plucking chain core | `evalMax`, `RealApprox`, `RealPluckChain` | `PudlakCuttingPlanesLowerBound` | L76, L181, L227 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Monotone real `Clique–Coloring` lower bound | `monotone_real_circuit_clique_coloring_exp_lb` | `PudlakCuttingPlanesLowerBound` | L1053 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cutting Planes $2^{\Omega(n^{1/8})}$ `Clique–Coloring` LB | `cutting_planes_clique_coloring_exp_lower_bound` | `PudlakCuttingPlanesLowerBound` | L1337 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cutting Planes superpolynomial `Clique–Coloring` LB | `cutting_planes_clique_coloring_superpoly_lower_bound` | `PudlakCuttingPlanesLowerBound` | L1362 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Pudlák Cutting Planes unified synthesis | `pudlak_cutting_planes_synthesis` | `PudlakCuttingPlanesLowerBound` | L1418 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 2 (Cutting Planes Automatability, `9,565` LoC, Companion `P7`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Canonical binary arithmetic (`CorePolyTimeFn`) | `encodeNatB`, `encodeIntB`, `isCanonIntB`, `addIntB`, `mulIntB` | `CuttingPlanesWordArith` | L174, L1352, L1366, L1484, L1494 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Multiplication-only division check & soundness | `checkDivStepW_sound`, `checkCPProofWord_sound` | `CuttingPlanesVerifierCore` | L1387, L2222 | Yes | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| Clocked Cook–Reckhow CP verifier | `cpSystem`, `cpVerifier` | `CuttingPlanesVerifierCore` | L2298, L2333 | No | `[propext, Classical.choice, Quot.sound]` |
| CNF-tagged soundness & DAG extraction | `cpVerifier_accepts_cnf_sound`, `cpVerifier_of_dagResProof`, `cp_extracts_triangleDAG`, `cp_extracts_simplexDAG` | `CuttingPlanesVerifierCore` | L2349, L2492, L2836, L2996 | Yes | `[propext, Classical.choice, Quot.sound]` |
| GKMP word reduction & $\mathsf{NP}$-hardness of automating CP | `gkmpReductionW`, `automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard` | `CuttingPlanesAutomatabilityHardness` | L2701, L3353, L3461 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unified CP & Resolution automatability atlas | `cp_and_resolution_automatability_atlas` | `CuttingPlanesAutomatabilityHardness` | L3471 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 3 (OBDD Feasible Interpolation & Reordering Barriers, `13,482` LoC, Companion `P8`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| OBDD systems, soundness, & swap chains | `adjSwapChain`, `obddReorder_sound`, `obddProj_sound`, `obddConj_sound` | `OBDDProofSystemCore` | L1927, L2357–L2376 | Yes | `[propext, Quot.sound]` |
| `DAGRes` simulation & `gridTseitinCNF` exp separation | `obddProj_p_simulates_dagRes`, `parityConstraintOBDD_spec`, `obddProj_exponentially_separates_from_dagRes` | `OBDDProofSystemCore` | L2518, L2788, L3464 | Yes | `[propext, Quot.sound]` |
| `(10, 4)` OBDD feasible interpolation under `XBeforeY` | `obddProj_feasible_interpolation`, `obddProj_admits_feasible_interpolation` | `OBDDFeasibleInterpolation` | L3081, L3134 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Monotone OBDD feasible interpolation & `Clique–Coloring` | `obddProj_monotone_feasible_interpolation`, `obddProj_clique_coloring_exp_lower_bound` | `OBDDFeasibleInterpolation` | L3157, L3192 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cyclic matching & fixed-order unary `Clique–Coloring` | `shiftMatch_exp_lower_bound_vs_linear_reorder`, `unaryCC_obddProj_exp_lower_bound`, `unaryCC_vertexOrder_obddConj_poly_refutation` | `OBDDUnaryCCRefutation` | L478, L1001, L3270 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BIKS `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` separation | `biksReorderSepCNF`, `obddProj_biksReorderSep_exp_lower_bound`, `obddReorder_exponentially_separates_from_fixedOrder` | `OBDDReorderingSeparations` | L460, L889, L3389 | Yes | `[propext, Classical.choice, Quot.sound]` |
| OBDD proof-complexity grand synthesis | `obdd_proof_complexity_grand_synthesis` | `OBDDReorderingSeparations` | L3413 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 4 (Stabbing Planes Geometric Horizon, `9,761` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Farkas leaf certs, SP metrics, & choice-free soundness | `FarkasCert`, `spSize`, `spProofSize`, `spLeaves`, `spDepth`, `spUnarySize`, `sp_sound` | `StabbingPlanesCore` | L299, L440–L468, L493 | Yes | `[propext, Quot.sound]` |
| SP proof systems & `DAG-CP` / `DAGRes` simulations | `spSystem`, `unarySPSystem`, `sp_p_simulates_dagCP`, `sp_p_simulates_dagRes` | `StabbingPlanesCore` | L502, L508, L709, L718 | Yes | `[propext, Quot.sound]` |
| Linear equivalence `SP ≡_p Tree-R(CP)` | `treeRCPSystem`, `sp_equiv_treeRCP` | `StabbingPlanesCore` | L956, L1515 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Constant-depth `TC⁰`-Frege `p`-simulates `Unary-SP` | `tc0Frege_p_simulates_unarySP`, `frege_p_simulates_unarySP` | `StabbingPlanesCore` | L3213, L3220 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Balanced binary-search `PHP_n` ($O(n^3)$ size, $O(\log n)$ depth) | `FarkasDeriv`, `spBinarySearch`, `sp_refutes_php_poly` | `StabbingPlanesTseitinAndPHP` | L73, L698, L1435 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Quasipolynomial & cutwidth-polynomial `Tseitin` refutations | `sp_refutes_tseitin_quasipoly`, `sp_refutes_tseitin_cutwidth_poly` | `StabbingPlanesTseitinAndPHP` | L2074, L2714 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Strict separations `TreeRes, DAGRes ⊊_p SP` & `DAGRes ≰_p Unary-SP` | `dagRes_cannot_p_simulate_unarySP`, `dagRes_strictly_p_dominated_by_sp`, `treeRes_cannot_p_simulate_sp` | `StabbingPlanesTseitinAndPHP` | L3161, L3220, L3237 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BFIKPPR Lemma 17 real-communication extraction | `sp_extracts_realProtocol`, `sp_extracts_clause_search_realProtocol` | `StabbingPlanesLowerBounds` | L353, L682 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-separated monotone real circuit extraction & `Clique–Coloring` | `IsSplitSeparatedTree`, `sp_split_extracts_monotone_real_circuit`, `sp_split_clique_coloring_lb` | `StabbingPlanesLowerBounds` | L835, L1561, L2416 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Half-integral midpoint cube bounds (`allCubeCNF`, `unsatParityCNF`) | `sp_allCube_exp_size_and_depth_lb`, `sp_unsatParity_exp_size_and_depth_lb` | `StabbingPlanesLowerBounds` | L2709, L2717 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Superlinear `CG`-rank ($\Omega(n^2)$) vs `SP`-depth ($O(n)$) gap | `sp_vs_cg_rank_separation` | `StabbingPlanesLowerBounds` | L3114 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 11-conjunct Stabbing Planes grand atlas | `stabbing_planes_grand_atlas` | `StabbingPlanesLowerBounds` | L3236 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 5 (`NC¹`-Frege / `TreeFrege` / `DAGFrege` Diffie–Hellman Barrier, `40,060` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Additive DAG MP, Kalmár completeness, 3-to-2 CSA forest | `dagMP`, `fderives_kalmar`, `csa32W`, `CSAForest` | `BonetPitassiRazModExpCore` | L42, L665, L1970, L2062 | Yes | `[propext, Quot.sound]` |
| 4-to-2 CSA, `sumVecsW`, left multiplication distributivity | `frege_csa42W_eq`, `frege_mulVecW_distribL`, `frege_vec_decomp` | `BonetPitassiRazCRTModExp` | L316, L2768, L3275 | Yes | `[propext, Quot.sound]` |
| Complete $\mathbb{Z}/2^W\mathbb{Z}$ ring, order, & `ZeroAbove` | `frege_mulVecW_comm`, `frege_mulVecW_assoc`, `frege_subVecW_add`, `frege_zeroAbove_mulVecW` | `BonetPitassiRazModExpProof` | L837, L1660, L2355, L3153 | Yes | `[propext, Quot.sound]` |
| Euclidean uniqueness, `selectVec`, & `FModEq` | `frege_euclid_unique`, `frege_selectVec_hit`, `divConst`, `FModEq`, `fmodeq_unique_lt` | `BonetPitassiRazNumberTheoryCRT` | L762, L1762, L3038, L3379, L3455 | Yes | `[propext, Quot.sound]` |
| Exact branchless `NC¹` constant division & congruence calculus | `frege_divConst_spec`, `fmodeq_add`, `fmodeq_mul`, `fmodeq_reset`, `frege_div_of_fmodeq_zero` | `BonetPitassiRazModExpCRT` | L2042, L2387, L2683, L3102, L3312 | Yes | `[propext, Quot.sound]` |
| Small primes, primitive roots, discrete logs, & cancellation | `smallPrimes_spec`, `primRoot_spec`, `dlog_spec`, `dlog_mul`, `frege_coprime_cancel_mod` | `BonetPitassiRazSmallPrimes` | L1289, L2319, L2384, L2462, L2865 | Yes | `[propext, Quot.sound]` |
| Iterated small-prime product via discrete log | `prodModPrime`, `frege_prodModPrime_lt`, `frege_prodModPrime_nil` | `BonetPitassiRazCRTPow` | L1680, L2807, L3137 | Yes | `[propext, Quot.sound]` |
| Lagrange CRT reconstruction in single derivation | `crtReconstruct`, `frege_crtReconstruct_spec` | `BonetPitassiRazCRTRecon` | L1804, L2594 | Yes | `[propext, Quot.sound]` |
| CRT uniqueness & modular product `modProdConst` | `frege_crt_unique`, `frege_intProdConst_spec`, `frege_modProdConst_spec` | `BonetPitassiRazModExpLaws` | L1352, L2177, L3003 | Yes | `[propext, Quot.sound]` |
| Modular exponentiation laws `0, 1, ≡, +` | `frege_modExpConst_lt`, `_congr`, `_zero`, `_one`, `_add` | `BonetPitassiRazModExpAdd` | L795, L808, L1179, L1537, L3461 | Yes | `[propext, Quot.sound]` |
| Uniform poly bounds & power-of-power commutativity | `IsPolyBound`, `frege_proves_modPow_comm` | `BonetPitassiRazRepSqProof` | L42, L3444 | Yes | `[propext, Quot.sound]` |
| Raw DH formula unsatisfiability in DAG Frege | `dhPrivSize`, `frege_proves_dh_formula_unsat` | `BonetPitassiRazFregeBarrier` | L70, L362 | Yes | `[propext, Quot.sound]` |
| DH split CNF & exact/unsat characterization | `dhSplitCNF`, `dh_split_characterization`, `dh_split_unsat` | `BonetPitassiRazFregeBarrier` | L1546, L1677, L1698 | Yes | `[propext, Classical.choice, Quot.sound]`* |
| Poly-size `dhSplitCNF` refutations (`DAGFrege`, `TreeFrege`, `NC¹`-Frege) | `frege_proves_dh_split_poly_size`, `treeFrege_proves_dh_split_poly_size`, `nc1_frege_proves_dh_split_poly_size` | `BonetPitassiRazFregeBarrier` | L3105, L3239, L3275 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Worst-case DH bit hardness & generic FI break | `DiffieHellmanBitComputableInPPoly`, `DiffieHellmanBitHardness`, `dh_poly_refutation_and_interpolation_breaks_dh` | `BonetPitassiRazFregeBarrier` | L3351, L3357, L3382 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Theorems 2a, 2b, 2c (`DAGFrege`, `TreeFrege`, `NC¹`-Frege barriers) | `bonet_pitassi_raz_frege_non_interpolation_barrier`, `_treeFrege_`, `_nc1_frege_` | `BonetPitassiRazFregeBarrier` | L3419, L3431, L3444 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 5-conjunct Feasible Interpolation Horizon Synthesis | `feasible_interpolation_horizon_grand_synthesis` | `BonetPitassiRazFregeBarrier` | L3467 | Yes | `[propext, Classical.choice, Quot.sound]` |

*\*Note: `dhSplitCNF` itself uses `[propext, Quot.sound]`; `dh_split_characterization` and `dh_split_unsat` enter `[propext, Classical.choice, Quot.sound]`.*

### Part 6 (Non-Split `BPHP` Dichotomy & Semantic vs. Syntactic Cutting Planes, `18,944` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| `(Γ₀, Γ₁)` & unconditional `X₀, X₁` certificates | `IsRealGammaCertificate`, `IsRealUnsatCertificate`, `isRealGammaCertificate_iff_vecs` | `MonotoneUnsatCertificateCore` | L229, L239, L273 | Yes | `[propext, Classical.choice, Quot.sound]` |
| HP17 Lemma 9 projection to sub-CNF | `unsatCertificate_projection_to_gammaCertificate` | `MonotoneUnsatCertificateCore` | L480 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Bridge-split `CP` lifting & certificate extraction | `cp_nonSplit_to_bridge_split`, `cp_extracts_monotone_real_unsat_certificate` | `MonotoneUnsatCertificateCore` | L1429, L1487 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Binary-gate monotone real circuit normalization | `AllBinaryMRC`, `normalizeToBinaryMRC_spec` | `MonotoneUnsatCertificateCore` | L1513, L1555 | Yes | `[propext, Quot.sound]` |
| Weak Bit Pigeonhole formula & unsatisfiability | `bphpCNF`, `bphpCNF_width_le`, `bphp_unsat` | `BitPigeonholeCPLowerBound` | L231, L261, L521 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Graph-chromatic certificate projection | `bphp_unsatCertificate_to_graph_chromatic` | `BitPigeonholeCPLowerBound` | L677 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Spanning-forest rank, closure, & chromatic `2^r` LB | `graphRank`, `graphClosure`, `graph_chromatic_mrc_lower_bound` | `BitPigeonholeCPLowerBound` | L818, L822, L2674 | No / Yes | `[propext, Classical.choice, Quot.sound]` |
| Weak `BPHP` doubly-exponential `MRC` & `CP` LBs | `bphp_monotone_real_certificate_exp_lb`, `bphp_cp_exponential_lower_bound`, `bphp_cp_exponential_lower_bound_with_cnf_upper` | `BitPigeonholeCPLowerBound` | L2824, L2851, L2917 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Gentzen `PK`-Frege to Hilbert `Frege` / `EF` / `ER` compilers | `pkFregeToFrege`, `frege_p_simulates_pkFrege`, `ef_p_simulates_pkFrege`, `er_p_simulates_pkFrege` | `PKFregeToFregeCompiler` | L2620, L2643, L2711, L2793 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unary vs. binary `PHP` dichotomy in Cutting Planes | `cp_unary_poly_vs_binary_exp_php_dichotomy` | `UnaryVsBinaryPigeonholeDichotomy` | L86 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Polynomial `PK`/`Frege`/`EF`/`ER` refutations of `bphpCNF` | `bphp_pkFrege_poly_refutation`, `bphp_frege_poly_refutation`, `bphp_ef_poly_refutation`, `bphp_er_poly_refutation` | `UnaryVsBinaryPigeonholeDichotomy` | L1712, L1932, L1941, L1950 | Yes | `[propext, Classical.choice, Quot.sound]` |
| $O(\log N)$-width `CP* ⊊_p {PK, Frege, EF, ER}` & non-sim. | `cp_cannot_p_simulate_pkFrege`, `unaryCP_strictly_p_dominated_by_frege`, `bphp_log_width_cp_vs_frege_ef_separation` | `UnaryVsBinaryPigeonholeDichotomy` | L2025, L2125, L2152 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `SemCP` soundness & syntactic `CP` simulation | `semanticCPSystem`, `semCP_sound`, `semCP_p_simulates_cp` | `SemanticVsSyntacticCuttingPlanes` | L374, L360, L552 | Yes | `[propext, Quot.sound]` |
| General 2-premise `SemCP` real interp. & `Clique–Coloring` LB | `semCP_extracts_monotone_real_interpolant`, `semCP_clique_coloring_exp_lb`, `semCP_clique_coloring_superpoly_lb` | `SemanticVsSyntacticCuttingPlanes` | L2162, L2191, L2214 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Prop. 7 linear-equation aggregation & `O(m)` `SemCP` proof | `aggLinEq`, `aggLinEq_coeff_and_rhs_bound`, `unsat_linEqs_semCP_linear` | `SemanticVsSyntacticCuttingPlanes` | L2833, L3024, L3265 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Prop. 8 batch/single slack elimination | `prop8_batch_slack_elim`, `prop8_single_slack_elim` | `SemanticVsSyntacticCPSeparation` | L1053, L1150 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Claim 11 interval DP & Lemma 10 `F(A) ↔ S(A)` translations | `fhl16_claim11_sum_le_one`, `fhl16_claim11_pairs_of_sum`, `fhl16_lemma10_F_to_S`, `fhl16_lemma10_F_to_S_sem`, `fhl16_lemma10_S_to_F` | `SemanticVsSyntacticCPSeparation` | L2087, L2277, L3088, L3136, L3477 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| Lemma 9 (`S(A)` `SemCP` UB & `T(A)` exp. LB) | `fhl16_lemma9_S_unsat`, `fhl16_lemma9_S_semCP`, `fhl16_lemma9_S_to_T`, `fhl16_lemma9_T_cliqueColoring_lb` | `FHL16SeparationAndKSemCP` | L403, L479, L693, L1783 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Theorem 12 & strict separation `CP ⊊_p SemCP` | `fhl16_theorem12_separation`, `cp_strictly_p_dominated_by_semCP` | `FHL16SeparationAndKSemCP` | L2078, L2156 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Corollary 13 single-equation `SemCP` vs. `CP` separation | `fhl16_single_equation_cp_exp_lb` | `FHL16SeparationAndKSemCP` | L2297 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `k`-ary `SemCP` hierarchy & FHL16 Open Problems 14–16 | `KSemCPProof`, `kSemCP_sound`, `kSemCP_p_simulates_semCP`, `kSemCP_mono`, `FHL16OpenProblem14`–`16` | `FHL16SeparationAndKSemCP` | L2415, L2475, L2536, L2574, L2592–L2611 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 7 (Disjoint `NP` Pairs, Canonical Pairs, GSZ/GSSZ, & Finite Consistency, `7,337` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Three-way transducer equivalence & Cook–Levin reduction | `bmPolyTimeFn_iff_polyTimeBlockMap`, `corePolyTimeFn_iff_polyTimeBlockMap`, `inBM_NP_cookLevin_reduction` | `PolyTimeTransducerBridge` | L2204, L2209, L2223 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `(DisjNP, ≤_m^pp)` preorder, `join` LUB, & `P/poly` pullback | `DisjNPPair`, `DisjNPReduces`, `inPPoly_comp_corePolyTimeFn`, `disjNP_join_le_iff` | `DisjointNPPairsCore` | L1255, L1270, L915, L1545 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Downward closure of separability & `P=NP` / `NP=coNP` collapses | `isSeparableInP_of_reduces`, `isSeparableInPPoly_of_reduces`, `p_eq_np_implies_all_disjNP_separable`, `np_eq_conp_implies_all_disjNP_np_conp_separable` | `DisjointNPPairsCore` | L1342, L1349, L1396, L1417 | Yes | `[propext, Classical.choice, Quot.sound]` / `[propext]` |
| Razborov canonical pair & simulation functoriality | `canonicalPair`, `optimalSimulates_implies_canonicalPair_reduces`, `pSimulates_implies_canonicalPair_reduces` | `CanonicalPairsAndOptimalSystems` | L247, L267, L285 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Invertible SAT padding & GSZ (*TCS* 2007) universal representation | `padFormulaWord`, `unpadX`, `gssz_canonicalPair_exists`, `gssz_every_disjNP_equiv_canonicalPair` | `CanonicalPairsAndOptimalSystems` | L580, L659, L1303, L1310 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Full `DisjNP`-completeness & weak-autom. collapse for optimal systems | `optimal_proofSystem_implies_complete_for_all_disjNP`, `optimal_weaklyAutomatizable_implies_all_disjNP_separable`, `optimal_ppolySeparator_implies_all_disjNP_ppoly_separable` | `CanonicalPairsAndOptimalSystems` | L1319, L1327, L1334 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Exact `InPPoly ↔ InterpCircuit` & `FI ↔ CanonicalPair` equivalence | `inPPoly_iff_exists_interpCircuit_family`, `feasible_interpolation_iff_canonicalPair_separable`, `dagRes_canonicalPair_polySeparable`, `cuttingPlanes_monotone_separable` | `CanonicalPairsInterpolationBridge` | L759, L987, L1042, L1050 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-restriction lifting & BPR canonical-pair / optimal barrier | `SimulatesSplitRestriction`, `hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation`, `PolyRefutesDHSplit`, `bonet_pitassi_raz_canonicalPair_barrier` | `CanonicalPairsInterpolationBridge` | L1472, L1483, L1508, L1595 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Choice-free Pudlák finite-consistency bounds & speedups | `conSent_not_polyBounded`, `pudlak_finite_incompleteness_lb`, `finite_second_incompleteness`, `reflProof_no_poly_simulation_of_con`, `reflPlusCon_proves_con_short` | `PudlakFiniteConsistencyBounds` | L46, L53, L60, L78, L88 | Yes | `[propext, Quot.sound]` |
| Cook–Reckhow poly-bounded collapse to `NP ∩ coNP`-separability | `polyBounded_proofSystem_implies_np_closed_under_complement`, `polyBounded_implies_all_disjNP_npconp_separable`, `polyBounded_implies_canonicalPair_npconp_separable` | `PudlakFiniteConsistencyBounds` | L105, L113, L120 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 29-conjunct 7-group master atlas & contrapositives | `cook_reckhow_disjnp_finite_consistency_atlas`, `p_eq_np_disjNP_summary`, `hard_disjNP_pair_consequences` | `DisjNPAndFiniteConsistencyAtlas` | L68, L191, L201 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 8 (Clause-Selector `UnsatCert`, Broken Mosquito Screen, & Random $\Theta(\log n)$-CNF `CP` Bounds, `9,499` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Complement-dual real circuits & quantile threshold cuts | `dualMRC`, `dualMRC_spec`, `mrc_gate_threshold_cut`, `mrc_threshold_monotone_bool` | `CuttingPlanesRealInterpolationCore` | L129, L204, L236, L288 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Symmetric `SplitCNF` polarity duality & unified real FI | `SplitCNF.zNegOnlyInB`, `flipDualSplitCNF`, `cp_flipDualSplit`, `cp_to_monotone_real_interpolant` | `CuttingPlanesRealInterpolationCore` | L299, L398, L943, L980 | Yes | `#[]` / `[propext, Quot.sound]` / `+choice` |
| Global clause-selector `UnsatCert` predicates & `CP` extraction | `selectClauses`, `isUnsatSelector_monotone`, `isSatSelector_antitone`, `IsClauseSelectorUnsatCert`, `cp_to_clause_selector_unsatCert` | `CuttingPlanesRealInterpolationCore` | L1077, L1114, L1129, L1139, L1642 | Yes | `#[]` / `[propext, Quot.sound]` / `+choice` |
| Partitioned `(X₀, X₁)` `UnsatCert` & promise projection (`AllBinaryMRC`) | `cp_to_monotone_real_unsatCert`, `hp_unsatCert_subcnf_projection` | `CuttingPlanesRealInterpolationCore` | L1722, L1741 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Generic `[DecidableEq ι]` weighted Erdős–Rado sunflower approximation | `GenRealApprox`, `ValidGenRealApprox`, `GenRealPluckChain`, `exists_genRealPluckChain`, `gen_mrc_approx_circuit` | `CuttingPlanesRealInterpolationCore` | L1764, L1776, L1862, L1979, L2236 | Yes | `[propext, Quot.sound]` / `+choice` |
| Broken Mosquito Screen (`BMS_m`) graphs & disjointness (`m ≥ 3`) | `bmsVertices`, `bmsGoodGraph`, `bmsBadGraph`, `SeparatesBMS`, `bms_disjoint` | `BrokenMosquitoScreenRealLB` | L70, L219, L224, L229, L324 | Yes | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| `BMS_m` split encoding, permutation counting, & $2^{\Omega(m^{1/6})}$ LBs | `bmsSplitCNF`, `card_bmsPerms_containing_le`, `monotone_real_circuit_bms_exp_lb`, `cp_bms_exp_lb` | `BrokenMosquitoScreenRealLB` | L461, L1566, L2898, L3014 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Tightened $2^{\Omega((n/\log^2 n)^{1/6})}$ `Clique–Coloring` `MRC` & `CP` LBs | `monotone_real_circuit_clique_coloring_tight_exp_lb`, `cp_clique_coloring_tight_exp_lb` | `BrokenMosquitoScreenRealLB` | L3088, L3223 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Finite uniform `KCNF` & high-probability unsatisfiability | `KClause`, `KCNF`, `satKCNFs`, `random_kcnf_whp_unsat` | `HrubesPudlakRandomCNFCPLB` | L63, L66, L239, L275 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| Random-vs-planted `MRC` indistinguishability & quasipoly LB | `kcnfUniversalTable`, `plantedKCNFs`, `hp_random_vs_planted_monotone_real_lb`, `hp_random_vs_planted_quasipoly_size_lb` | `HrubesPudlakRandomCNFCPLB` | L405, L421, L614, L657 | Yes / No | `[propext]` / `+choice, Quot.sound` |
| Random $\Theta(\log n)$-CNF typical events & $2^{\Omega(n^{1/8})}$ `CP` LB | `hpParamL`–`hpParamP`, `hpGoodCNF`, `HrubesPudlakGoodKCNF`, `card_not_hrubesPudlakGoodKCNF_le`, `hp_gamma_mrc_exp_lb`, `hp_unsatCert_of_goodKCNF`, `hrubes_pudlak_random_kcnf_cp_exp_lb` | `HrubesPudlakRandomCNFCPLB` | L695–L713, L778, L2715, L2826, L2923, L3343, L3432 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| 4-package real-interpolation, `BMS`, & random-SAT grand atlas | `cp_real_interpolation_package`, `monotone_real_and_cp_explicit_lb_package`, `hrubes_pudlak_random_cnf_lb_package`, `cp_space_lifting_and_stabbing_planes_bridge_package`, `cutting_planes_real_interpolation_and_random_sat_atlas` | `CuttingPlanesRealInterpolationAtlas` | L257, L265, L273, L284, L305 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 9 (Krajíček Communication Protocols, General Semantic Proofs, & First-Order `DOM`, `15,122` LoC; 8 Primary + 4 Companion `SA`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| DAG/tree communication protocols & local correctness | `DAGCommInterpProto`, `TreeCommInterpProto`, `exec_solves_monoKW` | `KrajicekCommInterpolationCore` | L198, L636, L297 | Yes | `#[]` / `[propext, Quot.sound]` |
| Krajíček Thm. 3.1 monotone, general, & tree formula compilation | `dagCommProto_monotoneCircuit_size_le`, `krajicek_monotone_interpolation`, `krajicek_general_interpolation`, `krajicek_tree_monotone_interpolation` | `KrajicekCommInterpolationCore` | L626, L883, L894, L905 | Yes | `[propext, Quot.sound]` |
| Communication interpolation for `DAGRes`, `TreeRes`, & `CP*` | `krajicek_dagRes_comm_interp`, `krajicek_dagRes_comm_interp_general`, `krajicek_treeRes_comm_interp`, `krajicek_cpStar_comm_interp` | `KrajicekResAndCPCommInterp` | L534, L561, L642, L1789 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `Clique–Coloring` LBs (`DAGRes`, `TreeRes`, `CP*`) & real contrast | `krajicek_dagRes_cliqueColoring_exp_lb`, `krajicek_treeRes_cliqueColoring_exp_lb`, `krajicek_cpStar_cliqueColoring_exp_lb`, `cpStar_boolean_vs_cp_real_contrast` | `KrajicekS22IndependenceBridge` | L214, L224, L245, L793 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split $s$–$t$ connectivity formula extraction & quasipoly `TreeRes` LB | `treeRes_stConn_formula`, `krajicek_treeRes_stConn_lb` | `KrajicekS22IndependenceBridge` | L608, L632 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Bounded-arithmetic independence interfaces & comm. atlas | `krajicek_s22_clique_coloring_independence`, `krajicek_quasipoly_clique_coloring_independence`, `krajicek_comm_interpolation_atlas`, `comm_route_matches_direct_dagRes` | `KrajicekS22IndependenceBridge`, `KrajicekCommInterpolationAtlas` | L670, L721, L122, L147 | Yes | `[propext, Classical.choice, Quot.sound]` |
| General DAG/tree semantic proofs & line comm. cost (`Res`, `CP*`, poly) | `SplitPred`, `SemanticProof.sound`, `clauseSemLine_hasCommCost`, `cpLineq_hasCommCost_maxWeight`, `splitPolyIneq_hasCommCost` | `Krajicek97CommInterpCore` | L68, L298, L1364, L1493, L1563 | Yes | `#[]` / `[propext, Quot.sound]` / `+choice` |
| Spira–Brent tree centroid & tree-like semantic interpolation | `semTree_centroid_decomp`, `krajicek_tree_centroid_find_false_axiom`, `krajicek_tree_shared_decision_interp`, `krajicek_tree_monoKW_interp` | `Krajicek97CommInterpCore` | L1866, L2204, L2570, L2951 | Yes | `[propext, Classical.choice, Quot.sound]` |
| `CommDAGProtocol`, general `c`-bit DAG semantic & Batcher bitonic `CP*` | `CommDAGProtocol`, `commDAGProtocol_to_monotoneCircuit`, `krajicek_dagRes_to_commDAG`, `krajicek_general_dag_semantic_to_monotoneCircuit`, `evalBitonicMerge_sorted`, `krajicek_cpStar_monotone_circuit`, `krajicek_tree_semantic_monotone_formula` | `Krajicek97MonotoneFeasInterpCore` | L81, L562, L714, L1256, L2080, L3316, L3436 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Unconditional `2^t` semantic `Clique–Coloring` LBs & abstract independence | `cliqueColoring_clausal_zero_bit_leaf_resolver`, `krajicek97_resolution_clique_coloring_exp_lb`, `krajicek97_cpStar_clique_coloring_exp_lb`, `krajicek97_general_comm_semantic_clique_coloring_exp_lb`, `krajicek97_tree_semantic_clique_coloring_depth_lb`, `krajicek97_bounded_arith_monotone_independence`, `krajicek97_bounded_arith_cannot_prove_clique_coloring` | `Krajicek97SemanticProofLBTheorem` | L174, L215, L244, L275, L325, L655, L712 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Landscape contrast & Krajíček 1997 capstone atlas | `krajicek97_interpolation_landscape_contrast`, `feasible_interpolation_krajicek97_atlas`, `krajicek97_superpoly_lower_bound_summary` | `Krajicek97SemanticProofLBTheorem`, `FeasibleInterpolationKrajicek97Atlas` | L779, L269, L304 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Discretely ordered rings/modules, Shepherdson model, & `CP` soundness | `DiscretelyOrderedRing`, `DOMModule`, `dom_zero_or_one`, `shepherdsonPoly_isDOM`, `shepherdson_t_all_divisible`, `shepherdson_no_sqrt_t`, `cp_sound_in_every_dom` | `DiscretelyOrderedModulesCore` | L84, L409, L649, L1084, L1302, L1326, L1697 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Linear `DOM ↔ CP` translation, `DOM =_p CP`, & Shepherdson sep. | `dom_to_cp_translation`, `domStar_to_cpStar_translation`, `cp_to_dom_embedding`, `dom_complete_for_unsat_cnf`, `dom_propositional_translation`, `dom_p_equiv_cp`, `dom_nonstandard_model_shepherdson` | `KrajicekDOMToCPTranslation` | L858, L866, L929, L949, L1134, L1157, L1239 | Yes | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| `DOM`/`DOM*` interpolation, exp. LBs, $\mathsf{TC}^0$-Frege sim., & atlas | `dom_feasible_real_interpolation`, `domStar_feasible_bool_interpolation`, `dom_clique_coloring_exp_lb`, `dom_bms_exp_lb`, `dom_random_kcnf_exp_lb`, `dom_theory_clique_coloring_independence`, `tc0_frege_p_simulates_unaryDOM`, `cutting_planes_first_order_dom_atlas` | `KrajicekDOMInterpolationAndIndependence`, `CuttingPlanesFirstOrderDOMAtlas` | L109, L129, L227, L270, L283, L367, L430, L294 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 10 (FPPR Random $\Theta(\log n)$-CNF Syntactic & Semantic `CP` Bounds, `1,667` LoC, Companion `SA`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Falsified-clause intersection, Boolean `UnsatCert`, & `CSP-SAT` | `fppr_unsat_iff_split_intersect`, `canonicalUnsatCert`, `fppr_unsat_iff_monotone_sep`, `cspSat_kcnfTable_iff`, `fppr_random_unsat_whp` | `FPPRRandomThetaLogNCNFCore` | L142, L183, L244, L311, L363 | Yes / No | `[propext, Quot.sound]` / `+choice` |
| Semantic `CP` bridge lift, `MRC` extraction, & balanced bottleneck | `fppr_semCP_bridge_lift`, `fppr_semCP_to_monoRealCircuit`, `fppr_cp_to_monoRealCircuit`, `monoReal_approx_step` | `FPPRMonotoneRealCircuitInterpolationCore` | L484, L532, L571, L656 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Typical-formula `MRC` & syntactic/semantic `CP` LBs (`2^{t-1}`) | `fppr_goodKCNF_unsatCert_mrc_lb`, `fppr_goodKCNF_semCP_lb`, `fppr_goodKCNF_cp_lb`, `fpprExceptional`, `fppr_random_theta_log_n_cp_exp_lb` | `FPPRRandomCNFCuttingPlanesLB` | L130, L280, L291, L302, L317 | Yes / No | `[propext, Classical.choice, Quot.sound]` |
| Bounded-coeff. `SP` size–depth trade-off & FPPR grand atlas | `fppr_random_cnf_stabbing_planes_tradeoff`, `fppr_main_theorem_explicit`, `random_cnf_cutting_planes_fppr17_grand_atlas` | `RandomCNFCuttingPlanesFPPRAtlas` | L121, L138, L164 | Yes | `[propext, Classical.choice, Quot.sound]` |

*Scope Note (Part 10): `fppr_goodKCNF_unsatCert_mrc_lb` reuses the Hrubeš–Pudlák sunflower-plucking theorem of `HrubesPudlakRandomCNFCPLB` and does not separately mechanize FPPR's expanding-hypergraph monotone `CSP-SAT` lower bound.*

### Part 11 (Algebraic Span-Program Interpolation & Non-Classical Frege, `12,813` LoC; 4 Primary + 2 Companion `IPC`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Span programs, duality, complementation, & linear formula compilers | `SpanProgram`, `sp_rejects_iff_dual`, `msp_rejects_iff_dual`, `spComplement_spec`, `mspDual_spec`, `compileBoolFormulaToSP_spec`, `compileMonoFormulaToMSP_spec` | `PudlakSgallSpanProgramCore` | L101, L369, L389, L576, L691, L1383, L1420 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Matrix-rank criterion, `SP_{𝔽₂} ⊆ P/poly`, & linear `MOD_p` | `sp_accepts_iff_rank_eq`, `spF2ToGeneralCircuit_spec`, `modPSpanProgram_spec`, `modPDualRailMSP_spec` | `PudlakSgallSpanProgramCore` | L1469, L1645, L1731, L1892 | Yes | `[propext, Classical.choice, Quot.sound]` |
| General, symmetric monotone, & multi-var monotone `NS_F` interp. | `ns_feasible_interpolation_spanProgram`, `IsMonotoneNegB`, `IsMonotonePosA`, `ns_monotone_feasible_interpolation_mSP`, `ns_monotone_multi_feasible_interpolation` | `PudlakSgallNSInterpolationTheorem` | L1154, L1752, L1762, L2690, L2705 | Yes | `[propext, Classical.choice, Quot.sound]` |
| DAG `PC_F` subspace-closure & `TreePC_F` span-program interp. | `pc_subspace_closure_interpolation`, `pcTrackerAccepts_monotone`, `treePC_feasible_interpolation_spanProgram`, `treePC_monotone_feasible_interpolation_mSP` | `PudlakSgallPCInterpolationAndBounds` | L626, L653, L934, L949 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Gál–Razborov rank criterion & all-field $\Omega(m^2)$ `Clique–Coloring` | `msp_rank_criterion`, `ns_monotone_rank_criterion_lb`, `cliqueColor_msp_quadratic_lb`, `cliqueColor_ns_quadratic_lb`, `cliqueColor_treePC_quadratic_lb` | `PudlakSgallPCInterpolationAndBounds` | L1008, L1160, L1702, L1859, L1870 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Conditional `DisjNP` transfers, `mSP_{𝔽₂} ⊈ mP`, & grand atlas | `disjNP_sp_hard_implies_ns_superpoly`, `disjNP_ppoly_hard_implies_ns_f2_superpoly`, `msp_f2_not_subset_mP_and_modP_contrast`, `algebraic_proof_interpolation_grand_atlas` | `PudlakSgallPCInterpolationAndBounds`, `AlgebraicProofInterpolationAtlas` | L1924, L1984, L2051, L407 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Intuitionistic `Π`-closure circuits, feasible disjunction, & `IPC`/`EF` FI | `clPiCircuit_size_le`, `nmIPC_feasible_disjunction`, `nmIPC_monotone_interpolation`, `ipcFrege_monotone_interpolation`, `ipcEF_monotone_interpolation` | `DisjunctionFreeMonotoneInterpolation` | L1056, L2285, L3041, L3301, L3325 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Normal modal Frege (`GL`, `K4`, `K`) monotone FI & disjunction | `modalSplitGoal`, `glFrege_monotone_interpolation`, `k4Frege_monotone_interpolation`, `kFrege_monotone_interpolation`, `glFrege_feasible_disjunction` | `ModalMonotoneFeasibleInterpolation` | L430, L694, L764, L786, L1708 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 12 (Semidefinite Lovász–Schrijver `LS`/`LS₊` & Lovász-$ϑ$ Interpolation, `15,539` LoC, `100%` Computable)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Dynamic `LS₀+Split`, `Pure-LS₀`, `LS`, `LS₊` soundness, sims, & `PHP_n` | `ls0SplitDAGProof_sound`, `cp_embeds_in_ls0SplitDAG`, `dagRes_embeds_in_pureLS0DAG`, `php_pureLS0DAG_poly_size`, `lsPlusDAGProof_sound`, `pureLS0DAG_embeds_in_lsDAG`, `lsDAG_embeds_in_lsPlusDAG`, `lsPlusDAG_to_lsPlusCNF_bounds`, `php_lsPlusDAG_poly_size` | `LSAndLSPlusDAGProofCore`, `LSPlusSemidefiniteCore` | L774, L1031, L2375, L2873, L518, L710, L717, L1292, L1815 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Pudlák–Dash `LS₀` & unrestricted `Pure-LS₀` monotone real FI / `UnsatCert` | `pureLS0DAG_isSplitLocal`, `ls0SplitDAG_to_monotone_real_interpolant`, `pureLS0DAG_to_monotone_real_interpolant`, `ls0SplitDAG_to_monotone_real_unsatCert`, `pureLS0DAG_to_monotone_real_unsatCert` | `PudlakDashLSFeasibleInterpolation` | L784, L2661, L2728, L3442, L3481 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-local semidefinite `LS₊` monotone real interpolation | `IsSplitLocalLSPlusProof`, `lsPlusSplitLocal_to_monotone_real_interpolant` | `DashLSPlusSDPInterpolation` | L324, L3353 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Product-Matrix Gluing & unrestricted $0$/$1$-round `LS`/`LS₊` LP/SDP FI | `MonotoneLPCircuit`, `MonotoneSDPCircuit`, `ls_product_matrix_gluing`, `lsPlus_product_matrix_gluing`, `ls_round0_to_mlp_interpolant`, `lsDAG_round1_to_mlp_interpolant`, `lsPlusDAG_round1_to_msdp_interpolant` | `LovaszThetaSDPInterpolation` | L229, L282, L885, L1045, L2206, L2424, L2457 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Explicit $O(n^2)$ Lovász `ϑ` SDP separation vs. monotone real circuits | `lovaszThetaMSDP`, `lovaszThetaMSDP_separates_clique_coloring`, `lsPlus_msdp_vs_monotone_real_separation`, `lsPlus_msdp_vs_monotone_real_tight_separation` | `LovaszThetaSDPInterpolation`, `LSPlusExponentialSizeLowerBounds` | L2474, L2515, L2684, L523 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unconditional $2^{n^{\Omega(1)}}$ `Clique–Coloring`, `BMS_m`, & random-CNF LBs | `pureLS0DAG_clique_coloring_tight_exp_size_lb`, `lsPlusSplitLocal_clique_coloring_tight_exp_size_lb`, `pureLS0DAG_bms_exp_size_lb`, `lsPlusSplitLocal_bms_exp_size_lb`, `pureLS0DAG_random_cnf_exp_size_lb`, `lsPlus_round1_clique_coloring_and_bms_msdp` | `LSPlusExponentialSizeLowerBounds` | L211, L220, L273, L284, L470, L493 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Semidefinite & lift-and-project interpolation horizon grand atlas | `ls_lsplus_dag_hierarchy_and_round_atlas`, `ls_lsplus_monotone_real_interpolation_atlas`, `ls_lsplus_sdp_and_frege_horizon_atlas`, `ls_lsplus_dag_interpolation_grand_atlas` | `SemiDefiniteInterpolationHorizonAtlas` | L127, L182, L254, L318 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 13 (Classical Craig–Lyndon Interpolation, Maehara Extraction, Beth Definability, & Robinson Joint Consistency, `7,109` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Propositional syntax, polarity, & cut-free calculus | `PropFormula`, `PropValidSeq`, `PropLKCutFree`, `propLKCutFree_sound` | `Craig57PropSequentCore` | L32, L110, L127, L174 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Terminating cut-free propositional proof search & countermodels | `propSearch`, `propSearch_none_countermodel`, `propSearch_complete` | `Craig57PropSequentCore` | L391, L460, L711 | Yes | `[propext, Quot.sound]` |
| Linear-size propositional Maehara–Craig–Lyndon extractor | `propMaeharaInterp`, `propMaeharaInterp_size_le`, `propMaeharaInterp_spec`, `propCraigInterp`, `propCraigInterp_spec` | `Craig57PropSequentCore` | L772, L819, L1663, L1683, L1691 | Yes | `[propext]`–`[propext, Classical.choice, Quot.sound]` |
| Locally nameless FO relational syntax & Tarski semantics | `Term`, `FOLFormula`, `openAt`, `closeAt`, `FOLModel`, `evalTerm`, `eval`, `ValidSeq`, `SemEntails` | `Craig57SequentAndCutFreeCore` | L54, L60, L233, L249, L661, L670, L676, L689, L694 | Yes / No | `#[]` / `[propext, Classical.choice]` |
| Cut-free relational `LK⁻`, `LKWithCut`, renaming, & soundness | `LKCutFree`, `LKWithCut`, `lk_rename_weak`, `lkCutFree_sound`, `lkWithCut_sound` | `Craig57SequentAndCutFreeCore` | L862, L913, L921, L1072, L1268 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Schütte–Tait search completeness, Gentzen cut-elim, & compactness | `schutteStep`, `schutteSeq`, `fol_compactness_and_completeness`, `lkCutFree_complete`, `gentzen_cut_elimination`, `fol_compactness` | `Craig57SequentAndCutFreeCore` | L1447, L1488, L1988, L2053, L2062, L2069 | No / Yes | `[propext, Classical.choice, Quot.sound]` |
| Constructive FO Maehara extraction & Lyndon polarity | `LyndonPolar`, `SharedFVars`, `maeharaExtract`, `maeharaInterp`, `lyndon_polarity_refinement`, `maehara_split_interpolation` | `Craig57MaeharaInterpolationCore` | L129, L136, L1195, L1237, L1248, L1271 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Semantic monotonicity & FO/prop Craig–Lyndon theorems | `eval_signed_monotone`, `propEval_signed_monotone`, `craig57_fol_interpolation_theorem`, `craig57_fol_sentence_interpolation`, `craig57_lyndon_monotone_interpolation`, `craig57_prop_lyndon_monotone_interpolation` | `Craig57MaeharaInterpolationCore` | L1315, L1366, L1437, L1494, L1517, L1545 | Yes | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| Beth definability theorem & full equivalence | `ImplicitlyDefines`, `ExplicitlyDefines`, `craig57_beth_definability_theorem`, `implicitlyDefines_of_explicitlyDefines`, `craig57_beth_definability_iff` | `Craig57BethDefinabilityAndSharpnessTheorem` | L122, L132, L145, L316, L343 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Robinson joint consistency & linear cut-free size bound | `craig57_robinson_joint_consistency`, `craig57_robinson_joint_consistency_syntactic`, `craig57_linear_proof_size_interpolant_bound` | `Craig57BethDefinabilityAndSharpnessTheorem` | L368, L440, L460 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Equality/fragment sharpness & `rfl`/`decide` witnesses | `EQFormula`, `evalEq`, `fol_posEq_and_eqFree_interpolation_failure`, `prop_conjFree_pos_interpolation_failure`, `prop_botFree_interpolation_failure`, `lyndon_positivity_sharpness`, `fragment_interpolation_failure`, `propWitness1_craig_rfl`, `propWitness1_vocab_and_polarity_decide`, `propWitness2_craig_rfl`, `folWitness_maehara_rfl` | `Craig57BethDefinabilityAndSharpnessTheorem` | L492, L517, L674, L758, L803, L822, L841, L884, L893, L920, L961 | Yes / No | `#[]`–`[propext, Classical.choice, Quot.sound]` |
| `SplitCNF`, `DAGRes`, `OBDD`, DFA, `QBF`, & grand synthesis bridges | `cnfToProp`, `splitCNF_craig_lyndon_bridge`, `craig57_dagRes_feasible_interpolation_bridge`, `craig57_obdd_feasible_interpolation_bridge`, `craig57_finite_automata_separation_bridge`, `craig57_qbf_and_finite_search_bridge`, `craig57_grand_barrier_synthesis_bridge` | `CraigInterpolationBeth57Atlas` | L91, L219, L329, L385, L520, L617, L673 | Yes | `#[]` / `[propext, Classical.choice, Quot.sound]` |

*Prior-Art & Scope Note (Part 13):* All five Part 13 modules (`Craig57*`, `CraigInterpolationBeth57Atlas`) omit external formal-methods prior-art references in their headers. Manuscript Sections 1, 13, and 14 explicitly credit `facebookresearch/atlas-lean@ab5bf006` (zero-`sorry` propositional Craig interpolation in `CSLibExt/Logics/Propositional/NaturalDeduction/Interpolation.lean` [265 lines: `exists_interpolant`, `exists_interpolant_cpl`] and McMillan linear-storage resolution feasible interpolation in `CSLibExt/Logics/Propositional/CNF/ResolutionInterpolation.lean` [349 lines: `extract`, `extract_spec`], while leaving `WantedExt/TheoryOfComputation/{FOLCraigInterpolation,FOLBethDefinability,FOLCutElimination}Wanted.lean` as `theorem_wanted`), `cslib-frontier@9df9602d` (zero-`sorry` `Logics/Propositional/Resolution/{Interpolation,Interpolation/{Extraction,MonotoneExtraction,PolyTime}}.lean`), `cameronfreer/infinitary-logic@518a366c` (post-`v7.0.0`, October 20, 2026: arbitrary-language $L_{\omega_1\omega}$ `craig_interpolation` and `lyndon_interpolation`), `SnowBallMacaron/lcs-bench@ebecde8a` (`LCS/CutElim/{Interpolation,Beth,Robinson,Hauptsatz}`, noting `@[attach_debt]`/`sorry` open in `KeyLemma`, `Equality/Craig`, `Beth/{Without,With}Equality`, `Robinson.lean:821`, and `Hauptsatz/Completeness`), `m4lvin/lean4-pdl@77fa7c0f` (`Pdl/Interpolation`, `Pdl/Beth.lean`), `FormalizedFormalLogic/Foundation@175a8c13` (`FirstOrder/LK/Hauptsatz.lean` `hauptsatz`, noting `CutFree.lean` defines `IsCutFree`; `GL/Gentzen/Maehara.lean`), Isabelle/HOL AFP `Propositional_Proof_Systems` (Michaelis & Nipkow), and Ridge's Nominal Isabelle first-order Craig interpolation (`arXiv:cs/0607058`), making zero precedence claims against those libraries and scoping our delta strictly to zero-`sorry` finitary cut-free $\mathsf{LK}^-$ Schütte–Tait completeness, constructive `maeharaExtract` with Lyndon polarity, Beth definability, Robinson joint consistency, linear $\le 2|\pi|$ propositional interpolation, fragment-sharpness counterexamples, and proof-complexity bridges (`SplitCNF`, `DAGRes`, `OBDD`, DFAs, `QBF`).

### Cross-Referenced Support Modules (Imported by Parts 5–8 & 13 / Synthesis)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Frege `CNFProofSystem` wrappers (`DAGFrege`, `TreeFrege`, `NC¹`-Frege) | `dagFregeCNFSystem`, `treeFregeCNFSystem`, `logDepthFregeCNFSystem` | `FregeTreeAndLogDepthEquiv` | L3236, L3242, L3248 | Yes | `[propext, Quot.sound]` |
| Concrete `<EF, WRP>` canonical pair conjunct #5 | `wrp_ef_tfnp_concrete_canon_pair_theorem` | `EFTFNPCanonicalPair` | L2953 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Finitistic proof system & finite consistency base | `FinitisticProofSystem`, `pudlak_con_n_length_lower_bound` | `PudlakFinitisticConsistencyBounds` | imported | Yes | `[propext, Quot.sound]` |
| Krajíček–Pudlák reflection criterion (`EFIsPOptimal ↔ EFProvesAllSoundRfn`) | `ef_p_optimal_iff_ef_proves_all_sound_rfn` | `EFReflectionPrinciple` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| Constant-line-space ($\le 4$) `phpCNF` `CP` vs $\Omega(n^2)$ `Res` total space | `cp_const_line_space_vs_res_quadratic_total_space` | `BonacinaTotalSpaceLowerBounds` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| `TriangleDAG ↔ MonotoneRealCircuit` & `GGKS` lifting grand atlas | `communication_lifting_grand_atlas` | `CommunicationLiftingGrandAtlas` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| Bounded-coeff. `SP` depth simulation by `CP` | `spStar_depth_simulated_by_cp` | `FGIPRTWStabbingToCuttingPlanesSim` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| Tight $\Theta(\log^2 N)$ monotone depth of $s$–$t$ connectivity | `stConn_tight_depth_package` | `MonotoneDepthConnectivityAtlas` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| Exponential $2^{\Omega(n)}$ `PC_F`/`PCR_F` size–degree bounds | `polynomial_calculus_size_degree_grand_atlas` | `PolynomialCalculusSizeDegreeAtlas` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
| `SoS`/`SA` trade-offs & O'Donnell degree-$2$ bit-complexity barrier | `sos_sherali_adams_tradeoff_and_bit_complexity_atlas` | `SoSAndSheraliAdamsAtlas` | imported | Yes | `[propext, Classical.choice, Quot.sound]` |
