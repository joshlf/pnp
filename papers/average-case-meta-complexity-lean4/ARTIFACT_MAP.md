# Artifact Map for Average-Case Complexity, Meta-Complexity, Derandomization, Extractors, $\mathsf{PP}$ Closure, Factoring, Learning, and Unprovability in Lean 4

> **AI Authorship Disclosure:** Portions of this artifact map and its underlying audit scripts were authored by an AI agent acting on Josh Liebow-Feeser's behalf. Every count, line number, axiom list, and computability classification was verified directly against the Lean 4.34.0 kernel over the published `joshlf/pnp` codebase.

- **Repository:** `https://github.com/joshlf/pnp`
- **Verified commit:** `36d3ff16` (`https://github.com/joshlf/pnp/commit/36d3ff164fc578cf879ea12a7e09c86d4fd5788e`)
- **Toolchain:** Lean 4.34.0
- **Totals across 112 modules:** `147,000` lines (`45,116` Pillars 1–9 + `101,884` Pillars 10–29), `20,577` kernel constants (`15,420` exported, `4,670` axiom-free `#[]` [`22.69%`], `12,773` choice-free [`62.07%`], `7,804` Choice [`37.93%`], `20,305` computable [`98.68%`], `272` `noncomputable`, `0` `sorryAx`, `0` custom axioms), `9/112` `maxHeartbeats` (`BogdanovTrevisanBlackBoxBarrier.lean:1344` at `400000`, the 3 non-atlas Cook–Krajíček07 modules at `1600000`, `BIW06SumProductAndAdditiveEnergyCore.lean:85` at `800000`, `OS07MonotoneDTInfluenceCore.lean:56`, `OS07FourierConcentrationDTCore.lean:50`, and `MonotoneDTLearningOS07Atlas.lean:89` at `800000`, and `OS07MonotoneDTLearningTheorem.lean:60` at `1200000`; `0/68` across FR96, BFNW93, Jeřábek16, FK09, OD04, STV01, IK10, FS04, GUV09, IW01, BFS09, MZ13, Zuck07, MOO10, DFKO07, Trev01, and FSW09), `53/112` zero direct `import Mathlib` (`59/112` import targeted Mathlib lemmas directly, with all 4 `BFS09` and all 4 `FSW09` modules, `ProbabilisticHierarchyFS04Atlas`, `UniformDerandIW01Atlas`, `MonotoneDTLearningOS07Atlas`, and `InvariancePrincipleMOO10Atlas` having `0`), `325,859.5 KiB` (`318.22 MiB`) `.olean`s.

## 1. Per-Module Kernel Audit (All 112 Modules)

All counts below are extracted in a single pass directly from the Lean 4.34.0 environment (`env.header.moduleData`, transitive axiom walk, `Lean.isNoncomputable`) after importing the twenty-six capstone atlases (`WorstToAverageMetaComplexityAtlas`, `PowerFromRandomStringsAtlas`, `SparsificationAndFineGrainedETHAtlas`, `CircuitLowerBoundUnprovabilityAtlas`, `PichBoundedArithCircuitLBAtlas`, `FiniteDomainIncompletenessAtlas`, `PPTruthTableClosureFR96Atlas`, `PublishableProofsBFNWAtlas`, `FactoringAndModularRootsAtlas`, `NPInPPolyProvabilityAtlas`, `LearningToLowerBoundsFK09Atlas`, `NPHardnessAmpODonnell04Atlas`, `ListDecodingPRGSTV01Atlas`, `ConstructiveConcentrationIK10Atlas`, `ProbabilisticHierarchyFS04Atlas`, `ParvareshVardyExtractorGUV09Atlas`, `UniformDerandIW01Atlas`, `MultiSourceExtractorBIW06Atlas`, `UnconditionalAdviceBoundsBFS09Atlas`, `PTFPseudorandomnessMZ13Atlas`, `DisperserInapproxZuckerman07Atlas`, `MonotoneDTLearningOS07Atlas`, `InvariancePrincipleMOO10Atlas`, `BoundedFourierTailsDFKO07Atlas`, `ExtractorFromPRGTrevisan01Atlas`, `FixedPolyCircuitBoundsFSW09Atlas`).

| # | Module (`PNP/*.lean`) | LoC | Total | Exported | `#[]` | CF | Choice | Comp | NC | `.olean` (KiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ImpagliazzoFiveWorldsCore.lean` | 3,484 | 569 | 423 | 86 | 270 | 299 | 569 | 0 | 11,926.2 |
| 2 | `ImpagliazzoLevinFiveWorlds.lean` | 3,188 | 262 | 86 | 24 | 121 | 141 | 259 | 3 | 8,655.3 |
| 3 | `BogdanovTrevisanAMDerandCore.lean` | 3,483 | 385 | 100 | 125 | 292 | 93 | 383 | 2 | 6,628.4 |
| 4 | `BogdanovTrevisanReductionCore.lean` | 3,212 | 324 | 160 | 85 | 181 | 143 | 322 | 2 | 7,040.3 |
| 5 | `BogdanovTrevisanMatrixIP2.lean` | 2,394 | 97 | 26 | 1 | 42 | 55 | 97 | 0 | 5,348.4 |
| 6 | `BogdanovTrevisanBlackBoxBarrier.lean` | 2,193 | 171 | 51 | 19 | 108 | 63 | 170 | 1 | 6,357.1 |
| 7 | `HiraharaBerlekampWelchCore.lean` | 2,868 | 359 | 177 | 92 | 281 | 78 | 359 | 0 | 7,263.1 |
| 8 | `HiraharaRSHadamardCodec.lean` | 3,472 | 346 | 246 | 72 | 245 | 101 | 346 | 0 | 6,203.9 |
| 9 | `HiraharaUnivInterpCore.lean` | 2,720 | 377 | 59 | 68 | 304 | 73 | 377 | 0 | 8,547.8 |
| 10 | `HiraharaNonBlackBoxGapKt.lean` | 2,496 | 226 | 67 | 25 | 116 | 110 | 222 | 4 | 6,103.5 |
| 11 | `YapThirdLevelCollapseCore.lean` | 1,839 | 252 | 88 | 74 | 191 | 61 | 252 | 0 | 7,163.2 |
| 12 | `WorstToAverageMetaComplexityAtlas.lean` | 382 | 46 | 29 | 12 | 37 | 9 | 46 | 0 | 608.9 |
| | **Baseline Subtotal (12 modules)** | **31,731** | **3,414** | **1,512** | **683** | **2,188** | **1,226** | **3,402** | **12** | **81,846.2 (79.93 MiB)** |
| 13 | `KolmogorovRandomStringsCore.lean` | 1,126 | 180 | 161 | 5 | 125 | 55 | 176 | 4 | 1,839.2 |
| 14 | `ABKMRGeneratorDistinguisherFromRK.lean` | 1,497 | 225 | 203 | 5 | 170 | 55 | 222 | 3 | 3,404.6 |
| 15 | `ABKMRPSPACEAndNEXPInRK.lean` | 802 | 103 | 97 | 19 | 32 | 71 | 102 | 1 | 1,102.5 |
| 16 | `PowerFromRandomStringsAtlas.lean` | 390 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | 119.5 |
| 17 | `IPZSparsificationCore.lean` | 589 | 128 | 122 | 20 | 34 | 94 | 128 | 0 | 806.0 |
| 18 | `IPZSparsificationLemmaBounds.lean` | 1,137 | 200 | 190 | 11 | 67 | 133 | 200 | 0 | 2,843.6 |
| 19 | `IPZSERFReductionsAndETHSETH.lean` | 1,604 | 397 | 384 | 41 | 206 | 191 | 397 | 0 | 4,014.4 |
| 20 | `SparsificationAndFineGrainedETHAtlas.lean` | 196 | 26 | 26 | 0 | 2 | 24 | 26 | 0 | 181.2 |
| 21 | `RazborovCircuitLowerBoundFormulaCore.lean` | 1,239 | 565 | 481 | 191 | 547 | 18 | 565 | 0 | 6,139.6 |
| 22 | `RazborovPRGToUnprovabilityEngine.lean` | 903 | 104 | 82 | 9 | 84 | 20 | 104 | 0 | 954.8 |
| 23 | `RazborovSplitBAAndNaturalProofsBridge.lean` | 547 | 84 | 65 | 31 | 75 | 9 | 84 | 0 | 851.8 |
| 24 | `CircuitLowerBoundUnprovabilityAtlas.lean` | 201 | 4 | 4 | 0 | 0 | 4 | 4 | 0 | 248.5 |
| 25 | `PichBoundedArithCircuitLBCore.lean` | 934 | 273 | 249 | 107 | 139 | 134 | 258 | 15 | 2,179.6 |
| 26 | `PichV0UnconditionalUnprovability.lean` | 266 | 24 | 24 | 1 | 4 | 20 | 24 | 0 | 463.7 |
| 27 | `PichTNC1FormulaApproxBarrier.lean` | 247 | 18 | 18 | 0 | 1 | 17 | 18 | 0 | 261.9 |
| 28 | `PichBoundedArithCircuitLBAtlas.lean` | 170 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | 518.1 |
| 29 | `FiniteDomainIncompletenessConjecturesCore.lean` | 493 | 94 | 94 | 3 | 7 | 87 | 94 | 0 | 333.7 |
| 30 | `PudlakFiniteConsistencyTower.lean` | 459 | 98 | 96 | 8 | 83 | 15 | 98 | 0 | 435.5 |
| 31 | `PudlakCryptographicAndOracleSeparations.lean` | 403 | 84 | 82 | 0 | 4 | 80 | 82 | 2 | 302.6 |
| 32 | `FiniteDomainIncompletenessAtlas.lean` | 182 | 9 | 9 | 0 | 0 | 9 | 9 | 0 | 126.4 |
| | **Pillars 5–9 Subtotal (20 modules)** | **13,385** | **2,627** | **2,398** | **451** | **1,580** | **1,047** | **2,602** | **25** | **27,127.4 (26.49 MiB)** |
| | **Pillars 1–9 Subtotal (32 modules)** | **45,116** | **6,041** | **3,910** | **1,134** | **3,768** | **2,273** | **6,004** | **37** | **108,973.5 (106.42 MiB)** |
| 33 | `FR96GapPCertificateCore.lean` | 1,687 | 375 | 357 | 125 | 235 | 140 | 366 | 9 | 2,820.4 |
| 34 | `FR96RationalSymPolyClosureCore.lean` | 958 | 78 | 77 | 3 | 23 | 55 | 73 | 5 | 2,409.7 |
| 35 | `FR96PPTruthTableClosureTheorem.lean` | 942 | 214 | 205 | 79 | 144 | 70 | 214 | 0 | 1,882.4 |
| 36 | `PPTruthTableClosureFR96Atlas.lean` | 456 | 49 | 46 | 6 | 11 | 38 | 49 | 0 | 520.1 |
| 37 | `BFNWLowDegreeExtensionCore.lean` | 631 | 92 | 92 | 0 | 19 | 73 | 90 | 2 | 1,237.4 |
| 38 | `BFNWSubexpDerandomizationCore.lean` | 251 | 21 | 21 | 0 | 12 | 9 | 21 | 0 | 254.0 |
| 39 | `BFNWPublishableProofsCollapse.lean` | 526 | 151 | 151 | 26 | 138 | 13 | 151 | 0 | 672.7 |
| 40 | `PublishableProofsBFNWAtlas.lean` | 320 | 16 | 16 | 1 | 5 | 11 | 16 | 0 | 171.6 |
| 41 | `QuadraticResiduesAndCipollaCore.lean` | 1,174 | 267 | 254 | 51 | 177 | 90 | 267 | 0 | 3,168.8 |
| 42 | `JerabekModSqrtToFactoringReduction.lean` | 1,410 | 209 | 198 | 31 | 135 | 74 | 209 | 0 | 2,590.4 |
| 43 | `JerabekAPC1FactoringAndSqrtWitness.lean` | 1,422 | 414 | 400 | 63 | 250 | 164 | 411 | 3 | 4,386.2 |
| 44 | `FactoringAndModularRootsAtlas.lean` | 287 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | 181.4 |
| 45 | `ProofSystemsWithAdviceCore.lean` | 2,253 | 316 | 229 | 73 | 186 | 130 | 316 | 0 | 3,663.8 |
| 46 | `CookKrajicekKPTAdviceCollapse.lean` | 1,250 | 253 | 189 | 57 | 147 | 106 | 253 | 0 | 2,071.8 |
| 47 | `CookKrajicekPHCollapsesFromBA.lean` | 1,668 | 181 | 138 | 41 | 121 | 60 | 181 | 0 | 3,102.3 |
| 48 | `NPInPPolyProvabilityAtlas.lean` | 239 | 4 | 4 | 0 | 0 | 4 | 4 | 0 | 335.3 |
| | **Pillars 10–13 Subtotal (16 modules)** | **15,474** | **2,645** | **2,382** | **556** | **1,603** | **1,042** | **2,626** | **19** | **29,468.2 (28.78 MiB)** |
| 49 | `FK09LearningModelsCore.lean` | 2,096 | 586 | 477 | 231 | 556 | 30 | 586 | 0 | 4,749.4 |
| 50 | `FK09ExactLearningToExpNPTheorem.lean` | 1,928 | 339 | 262 | 131 | 312 | 27 | 339 | 0 | 3,399.0 |
| 51 | `FK09PACLearningAndNaturalProofsCore.lean` | 881 | 115 | 86 | 7 | 95 | 20 | 115 | 0 | 1,828.1 |
| 52 | `LearningToLowerBoundsFK09Atlas.lean` | 310 | 7 | 7 | 1 | 2 | 5 | 7 | 0 | 85.5 |
| | **Pillar 14 Subtotal (FK09, 4 modules)** | **5,215** | **1,047** | **832** | **370** | **965** | **82** | **1,047** | **0** | **10,061.9 (9.83 MiB)** |
| 53 | `OD04NoiseStabilityCore.lean` | 2,496 | 217 | 206 | 11 | 58 | 159 | 207 | 10 | 4,621.5 |
| 54 | `OD04HardcoreAmplificationCore.lean` | 1,898 | 112 | 108 | 6 | 56 | 56 | 108 | 4 | 3,934.7 |
| 55 | `OD04MonotoneNPAmplificationTheorem.lean` | 1,679 | 216 | 176 | 47 | 178 | 38 | 216 | 0 | 3,794.6 |
| 56 | `NPHardnessAmpODonnell04Atlas.lean` | 724 | 14 | 13 | 0 | 2 | 12 | 14 | 0 | 530.3 |
| | **Pillar 15 Subtotal (OD04, 4 modules)** | **6,797** | **559** | **503** | **64** | **294** | **265** | **545** | **14** | **12,881.0 (12.58 MiB)** |
| 57 | `STV01ReedSolomonListDecodingCore.lean` | 2,829 | 489 | 407 | 89 | 305 | 184 | 478 | 11 | 8,623.9 |
| 58 | `STV01ReedMullerLocalListDecCore.lean` | 2,618 | 249 | 232 | 19 | 76 | 173 | 230 | 19 | 5,693.7 |
| 59 | `STV01HardnessAmpAndPRGTheorem.lean` | 3,435 | 405 | 351 | 76 | 219 | 186 | 400 | 5 | 13,247.5 |
| 60 | `ListDecodingPRGSTV01Atlas.lean` | 366 | 13 | 13 | 0 | 7 | 6 | 13 | 0 | 432.6 |
| | **Pillar 16 Subtotal (STV01, 4 modules)** | **9,248** | **1,156** | **1,003** | **184** | **607** | **549** | **1,121** | **35** | **27,997.7 (27.34 MiB)** |
| 61 | `IK10MomentMethodChernoffCore.lean` | 1,348 | 101 | 101 | 0 | 8 | 93 | 95 | 6 | 2,549.4 |
| 62 | `IK10ReadOnceKWiseConcentrationCore.lean` | 899 | 70 | 68 | 1 | 19 | 51 | 69 | 1 | 1,300.8 |
| 63 | `IK10ConstructiveConcentrationTheorem.lean` | 1,457 | 139 | 130 | 14 | 73 | 66 | 133 | 6 | 2,244.9 |
| 64 | `ConstructiveConcentrationIK10Atlas.lean` | 586 | 20 | 20 | 0 | 4 | 16 | 18 | 2 | 663.1 |
| | **Pillar 17 Subtotal (IK10, 4 modules)** | **4,290** | **330** | **319** | **15** | **104** | **226** | **315** | **15** | **6,758.2 (6.60 MiB)** |
| 65 | `FS04ProbabilisticAdviceMachineCore.lean` | 1,327 | 260 | 251 | 118 | 183 | 77 | 260 | 0 | 2,208.6 |
| 66 | `FS04DelayedDiagonalizationCore.lean` | 2,282 | 319 | 301 | 50 | 261 | 58 | 312 | 7 | 4,388.8 |
| 67 | `FS04BPTIMEHierarchyTheorem.lean` | 2,396 | 479 | 405 | 210 | 370 | 109 | 477 | 2 | 5,519.6 |
| 68 | `ProbabilisticHierarchyFS04Atlas.lean` | 405 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | 131.9 |
| | **Pillar 18 Subtotal (FS04, 4 modules)** | **6,410** | **1,063** | **962** | **378** | **814** | **249** | **1,054** | **9** | **12,248.9 (11.96 MiB)** |
| 69 | `GUV09ParvareshVardyCodeCore.lean` | 824 | 80 | 79 | 2 | 18 | 62 | 73 | 7 | 1,244.1 |
| 70 | `GUV09UnbalancedExpanderCore.lean` | 1,117 | 79 | 68 | 0 | 19 | 60 | 79 | 0 | 2,018.6 |
| 71 | `GUV09CondenserAndExtractorTheorem.lean` | 951 | 56 | 56 | 2 | 13 | 43 | 55 | 1 | 1,554.5 |
| 72 | `ParvareshVardyExtractorGUV09Atlas.lean` | 532 | 13 | 13 | 0 | 3 | 10 | 13 | 0 | 642.7 |
| | **Pillar 19 Subtotal (GUV09, 4 modules)** | **3,424** | **228** | **216** | **4** | **53** | **175** | **220** | **8** | **5,459.9 (5.33 MiB)** |
| 73 | `IW01UniformAvgCaseDerandCore.lean` | 1,375 | 177 | 126 | 35 | 150 | 27 | 177 | 0 | 2,178.1 |
| 74 | `IW01DownwardSelfRedLearningCore.lean` | 1,176 | 213 | 197 | 67 | 107 | 106 | 210 | 3 | 2,097.3 |
| 75 | `IW01BPPNeqExpSubexpSimTheorem.lean` | 423 | 72 | 71 | 28 | 62 | 10 | 72 | 0 | 415.3 |
| 76 | `UniformDerandIW01Atlas.lean` | 282 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | 142.7 |
| | **Pillar 20 Subtotal (IW01, 4 modules)** | **3,256** | **468** | **400** | **130** | **319** | **149** | **465** | **3** | **4,833.4 (4.72 MiB)** |
| | **Pillars 16–20 Subtotal (20 modules)** | **26,628** | **3,245** | **2,900** | **711** | **1,897** | **1,348** | **3,175** | **70** | **57,298.2 (55.96 MiB)** |
| 77 | `BIW06SumProductAndAdditiveEnergyCore.lean` | 2,374 | 176 | 174 | 0 | 44 | 132 | 174 | 2 | 5,986.8 |
| 78 | `BIW06ThreeSourceCondenserCore.lean` | 625 | 86 | 83 | 11 | 47 | 39 | 86 | 0 | 1,856.8 |
| 79 | `BIW06FewSourceExtractorTheorem.lean` | 925 | 58 | 55 | 3 | 32 | 26 | 58 | 0 | 2,166.2 |
| 80 | `MultiSourceExtractorBIW06Atlas.lean` | 698 | 32 | 28 | 0 | 15 | 17 | 32 | 0 | 969.3 |
| | **Pillar 21 Subtotal (BIW06, 4 modules)** | **4,622** | **352** | **340** | **14** | **138** | **214** | **350** | **2** | **10,979.0 (10.72 MiB)** |
| 81 | `BFS09AdviceHierarchyCore.lean` | 3,488 | 1,546 | 1,413 | 710 | 1,329 | 217 | 1,546 | 0 | 17,912.3 |
| 82 | `BFS09NExpAndMAExpAdviceLBCore.lean` | 1,720 | 280 | 232 | 53 | 244 | 36 | 280 | 0 | 5,140.7 |
| 83 | `BFS09BPExpAndOracleBarrierTheorem.lean` | 1,025 | 182 | 179 | 38 | 144 | 38 | 182 | 0 | 1,606.8 |
| 84 | `UnconditionalAdviceBoundsBFS09Atlas.lean` | 288 | 7 | 7 | 1 | 1 | 6 | 7 | 0 | 73.2 |
| | **Pillar 22 Subtotal (BFS09, 4 modules)** | **6,521** | **2,015** | **1,831** | **802** | **1,718** | **297** | **2,015** | **0** | **24,733.0 (24.15 MiB)** |
| 85 | `MZ13RegularPTFAndInvarianceCore.lean` | 3,404 | 332 | 304 | 9 | 66 | 266 | 315 | 17 | 7,991.5 |
| 86 | `MZ13DecisionTreeRegularityCore.lean` | 1,604 | 182 | 173 | 38 | 56 | 126 | 175 | 7 | 3,239.5 |
| 87 | `MZ13PRGForPTFTheorem.lean` | 2,804 | 229 | 168 | 18 | 108 | 121 | 215 | 14 | 6,816.0 |
| 88 | `PTFPseudorandomnessMZ13Atlas.lean` | 662 | 31 | 26 | 0 | 8 | 23 | 31 | 0 | 601.9 |
| | **Pillar 23 Subtotal (MZ13, 4 modules)** | **8,474** | **774** | **671** | **65** | **238** | **536** | **736** | **38** | **18,648.8 (18.21 MiB)** |
| 89 | `Zuck07DisperserAndFGLSSCore.lean` | 917 | 130 | 130 | 33 | 55 | 75 | 129 | 1 | 1,379.5 |
| 90 | `Zuck07LinearDegreeCondenserCore.lean` | 1,258 | 135 | 132 | 0 | 48 | 87 | 135 | 0 | 2,697.5 |
| 91 | `Zuck07MaxCliqueInapproxTheorem.lean` | 884 | 112 | 111 | 3 | 7 | 105 | 111 | 1 | 1,533.6 |
| 92 | `DisperserInapproxZuckerman07Atlas.lean` | 656 | 31 | 24 | 2 | 2 | 29 | 25 | 6 | 910.6 |
| | **Pillar 24 Subtotal (Zuck07, 4 modules)** | **3,715** | **408** | **397** | **38** | **112** | **296** | **400** | **8** | **6,521.1 (6.37 MiB)** |
| 93 | `OS07MonotoneDTInfluenceCore.lean` | 1,815 | 356 | 175 | 145 | 236 | 120 | 348 | 8 | 3,875.9 |
| 94 | `OS07FourierConcentrationDTCore.lean` | 814 | 68 | 43 | 14 | 22 | 46 | 61 | 7 | 1,345.3 |
| 95 | `OS07MonotoneDTLearningTheorem.lean` | 1,902 | 408 | 137 | 158 | 258 | 150 | 400 | 8 | 4,635.5 |
| 96 | `MonotoneDTLearningOS07Atlas.lean` | 331 | 63 | 29 | 35 | 43 | 20 | 63 | 0 | 312.8 |
| | **Pillar 25 Subtotal (OS07, 4 modules)** | **4,862** | **895** | **384** | **352** | **559** | **336** | **872** | **23** | **10,169.4 (9.93 MiB)** |
| 97 | `MOO10HypercontractivityInvarianceCore.lean` | 2,692 | 322 | 196 | 1 | 75 | 247 | 305 | 17 | 5,097.2 |
| 98 | `MOO10LowInfluenceGaussianInvarianceCore.lean` | 916 | 64 | 44 | 4 | 16 | 48 | 59 | 5 | 1,270.9 |
| 99 | `MOO10NoiseStabilityInvarianceTheorem.lean` | 1,481 | 84 | 65 | 1 | 12 | 72 | 78 | 6 | 3,324.7 |
| 100 | `InvariancePrincipleMOO10Atlas.lean` | 378 | 31 | 26 | 0 | 0 | 31 | 31 | 0 | 213.0 |
| | **Pillar 26 Subtotal (MOO10, 4 modules)** | **5,467** | **501** | **331** | **6** | **103** | **398** | **473** | **28** | **9,905.9 (9.67 MiB)** |
| 101 | `DFKO07BoundedFourierTailCore.lean` | 1,456 | 161 | 126 | 0 | 24 | 137 | 149 | 12 | 1,824.7 |
| 102 | `DFKO07LowDegreeJuntaApproxCore.lean` | 2,683 | 153 | 83 | 2 | 37 | 116 | 143 | 10 | 4,611.1 |
| 103 | `DFKO07FourierTailJuntaTheorem.lean` | 1,231 | 78 | 41 | 0 | 10 | 68 | 74 | 4 | 2,585.2 |
| 104 | `BoundedFourierTailsDFKO07Atlas.lean` | 561 | 43 | 31 | 2 | 9 | 34 | 43 | 0 | 799.9 |
| | **Pillar 27 Subtotal (DFKO07, 4 modules)** | **5,931** | **435** | **281** | **4** | **80** | **355** | **409** | **26** | **9,820.9 (9.59 MiB)** |
| 105 | `Trev01WeakDesignAndECCCore.lean` | 1,611 | 313 | 101 | 37 | 155 | 158 | 313 | 0 | 4,119.3 |
| 106 | `Trev01ReconstructionLemmaCore.lean` | 1,451 | 116 | 56 | 4 | 34 | 82 | 109 | 7 | 2,753.4 |
| 107 | `Trev01NWExtractorTheorem.lean` | 923 | 75 | 24 | 2 | 33 | 42 | 75 | 0 | 1,889.1 |
| 108 | `ExtractorFromPRGTrevisan01Atlas.lean` | 423 | 17 | 13 | 0 | 3 | 14 | 17 | 0 | 346.6 |
| | **Pillar 28 Subtotal (Trev01, 4 modules)** | **4,408** | **521** | **194** | **43** | **225** | **296** | **514** | **7** | **9,108.4 (8.89 MiB)** |
| 109 | `FSW09FixedPolyCircuitCore.lean` | 2,352 | 732 | 303 | 335 | 703 | 29 | 732 | 0 | 4,710.8 |
| 110 | `FSW09WinWinCircuitCollapseCore.lean` | 611 | 134 | 54 | 8 | 113 | 21 | 134 | 0 | 1,117.9 |
| 111 | `FSW09FixedPolyLowerBoundsTheorem.lean` | 561 | 267 | 101 | 168 | 257 | 10 | 267 | 0 | 1,385.2 |
| 112 | `FixedPolyCircuitBoundsFSW09Atlas.lean` | 246 | 6 | 6 | 0 | 0 | 6 | 6 | 0 | 76.3 |
| | **Pillar 29 Subtotal (FSW09, 4 modules)** | **3,770** | **1,139** | **464** | **511** | **1,073** | **66** | **1,139** | **0** | **7,290.2 (7.12 MiB)** |
| | **Pillars 27–29 Subtotal (12 modules)** | **14,109** | **2,095** | **939** | **558** | **1,378** | **717** | **2,062** | **33** | **26,219.5 (25.60 MiB)** |
| | **Pillars 21–29 Subtotal (36 modules)** | **47,770** | **7,040** | **4,893** | **1,835** | **4,246** | **2,794** | **6,908** | **132** | **107,176.7 (104.66 MiB)** |
| | **Pillars 10–29 Subtotal (80 modules)** | **101,884** | **14,536** | **11,510** | **3,536** | **9,005** | **5,531** | **14,301** | **235** | **216,886.0 (211.80 MiB)** |
| | **Grand Total (112 modules)** | **147,000** | **20,577** | **15,420** | **4,670** | **12,773** | **7,804** | **20,305** | **272** | **325,859.5 (318.22 MiB)** |

## 2. Paper-to-Lean Theorem & Definition Correspondence

Every theorem listed below was audited via `Lean.collectAxioms`; all depend solely on subsets of Lean 4's standard axioms `{propext, Classical.choice, Quot.sound}` (`Std` = all three; `CF` = `{propext, Quot.sound}` without `Classical.choice`), with zero `sorryAx` and zero custom axioms.

### Pillars 1–4 — Impagliazzo Five Worlds, Bogdanov–Trevisan, Yap, and Hirahara (`Sections 2–5`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Def. 2.1 (`DistProblem`, `InDistNP`, `InAvgP`, `InHeurP`, `InHeurBPP`) | `PTimeSampler`, `DistProblem`, `InDistNP`, `InAvgP`, `InHeurP`, `InHeurBPP` | `ImpagliazzoFiveWorldsCore.lean` | 440–531 | — |
| Prop. 2.2 (Inclusion chain) | `inP_implies_inAvgP`, `avgP_subset_heurP`, `heurP_subset_heurBPP` | `ImpagliazzoFiveWorldsCore.lean` | 535, 579, 609 | `Std` |
| Def. 2.3 (`PPTAlg`, `IsOWF`, `ExistsOWF`, `PKCScheme`, `ExistsPKC`) | `PPTAlg`, `IsOWF`, `ExistsOWF`, `PKCScheme`, `ExistsPKC` | `ImpagliazzoFiveWorldsCore.lean` | 723–1014 | — |
| Thm. 3.1 (`ExistsPKC → ExistsOWF`) | `existsPKC_implies_existsOWF` | `ImpagliazzoFiveWorldsCore.lean` | 1710 | `Std` |
| Lem. 3.2 (Discrete $\mathbb{F}_2$ Leftover Hash) | `leftover_hash_l1_bound` | `ImpagliazzoFiveWorldsCore.lean` | 2654 | `Std` |
| Thm. 3.3 (Impagliazzo–Levin hard `DistNP`) | `existsOWF_implies_distNP_not_in_heurBPP` | `ImpagliazzoLevinFiveWorlds.lean` | 2706 | `Std` |
| Cor. 3.4 (Exclusions for `HeurP`/`AvgP`) | `existsOWF_implies_distNP_not_in_heurP`, `existsOWF_implies_distNP_not_in_avgP` | `ImpagliazzoLevinFiveWorlds.lean` | 3068, 3073 | `Std` |
| Def. 3.5 (Five Worlds) | `Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`, `Cryptomania` | `ImpagliazzoLevinFiveWorlds.lean` | 3096–3116 | — |
| Thm. 3.6 (Five Worlds exact partition & characterizations) | `algorithmica_iff_inP_satWord`, `owf_excludes_algorithmica_and_heuristica`, `pessiland_characterization`, `five_worlds_partition_universe` | `ImpagliazzoLevinFiveWorlds.lean` | 3119, 3136, 3143, 3156 | `Std` |
| Def. 4.1 (`InNPPoly`, `InCoNPPoly`, `InCoreAMPoly`, `PrivateIP2`) | `InNPPoly`, `InCoNPPoly`, `InCoreAMPoly`, `PrivateIP2` | `BogdanovTrevisanAMDerandCore.lean` | 79, 89, 1104, 2070 | — |
| Def. 4.2 (Black-box reduction predicates) | `NonAdaptiveBBReduction`, `OneQueryBBReduction`, `QuasiUniformBBReduction`, `JointQuasiUniformBBReduction`, `SmoothNonAdaptiveBBReduction` | `BogdanovTrevisanReductionCore.lean`, `BogdanovTrevisanBlackBoxBarrier.lean` | 72, 93, 138, 1325, 2170 | — |
| Prop. 4.3 (Heavy-hitter elimination) | `bogdanov_trevisan_heavy_hitter_elimination` | `BogdanovTrevisanReductionCore.lean` | 1123 | `Std` |
| Thm. 4.4 (Matrix hiding, Goldwasser–Sipser, Adleman) | `bt_oneQuery_privateIP2`, `bt_jointQuasiUniform_privateIP2`, `ip2Gap_amplify_to_ip2`, `privateIP2_implies_inCoreAMPoly`, `inCoreAMPoly_implies_inNPPoly` | `BogdanovTrevisanMatrixIP2.lean`, `BogdanovTrevisanAMDerandCore.lean`, `BogdanovTrevisanBlackBoxBarrier.lean` | 1810, 1554, 3399, 1347, 1543 | `Std` |
| Thm. 4.5 (Bogdanov–Trevisan smooth barrier) | `bogdanov_trevisan_unconditional_1query`, `bogdanov_trevisan_quasi_uniform_multi_query`, `bogdanov_trevisan_bb_implies_coNP_poly`, `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly` | `BogdanovTrevisanBlackBoxBarrier.lean` | 2158, 2145, 2176, 2186 | `Std` |
| Thm. 4.6 (Clocked Yap third-level PH collapse) | `satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3`, `satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3` | `YapThirdLevelCollapseCore.lean` | 1569, 1828 | `Std` |
| Cor. 4.7 (Combined SAT black-box/PH barrier) | `satWord_no_bb_worst_to_avg_unless_ph_collapse`, `satWord_no_bb_worst_to_avg_under_ph_noncollapse` | `WorstToAverageMetaComplexityAtlas.lean` | 277, 289 | `Std` |
| Thm. 5.1 (Berlekamp–Welch & RS+Hadamard reconstruction) | `rrefMatZ_kernel_spec`, `bwDecodeZ_eq_of_errors_le`, `hadamard_unique_decode`, `bmPolyTimeFn_reconstructWordFromCircuitW`, `reconstructWordFromCircuitW_spec_agree` | `HiraharaBerlekampWelchCore.lean`, `HiraharaRSHadamardCodec.lean` | 2250, 2661, 2986, 3297, 3456 | `Std` |
| Thm. 5.2 (Universal-interpreter `HasBMKtBound` invariance) | `hasBMKtBound_comp_bmPoly` | `HiraharaUnivInterpCore.lean` | 2509 | `Std` |
| Def. 5.3 (`IsAvgPGapBMKtSolver`, `WorstCaseApproxGapBMKtInBPP`) | `IsAvgPGapBMKtSolver`, `inAvgP_bmKt_implies_gapBMKtSolver`, `WorstCaseApproxGapBMKtInBPP` | `HiraharaNonBlackBoxGapKt.lean` | 123, 137, 166 | `Std` |
| Thm. 5.4 (Hirahara white-box `GapBMKt` worst-to-average reduction) | `hasBMKtBound_nwGen_of_hasBMKtBound`, `uniform_acceptCount_gapBMKt_le`, `avgP_gapBMKt_implies_worstCase_approxGapBMKt` | `HiraharaNonBlackBoxGapKt.lean` | 1286, 1679, 2277 | `Std` |
| Cor. 5.5 (Conditional `Pessiland` exclusion) | `pessiland_excluded_under_gapBMKt_owf_bridge`, `pessiland_excluded_implies_other_worlds` | `HiraharaNonBlackBoxGapKt.lean` | 2471, 2486 | `Std` |
| Thm. 5.6 (Explicit `switchedOracle` separation & master atlas) | `switchedOracle`, `oracleTT`, `switchedOracle_agrees_most`, `hirahara_evades_bogdanov_trevisan_non_blackbox`, `hirahara_evades_bogdanov_trevisan`, `impagliazzo_bogdanov_trevisan_hirahara_atlas` | `WorstToAverageMetaComplexityAtlas.lean` | 99, 106, 156, 249, 308, 337 | `Std` |

### Pillars 5–9 — ABKMR '06, IPZ '01, Razborov '95, Pich '15, and Pudlák '17 (`Sections 6–10`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 6.1 (Kolmogorov random sets, invariance, density, immunity) | `decideInRKt_c_iff`, `plainK_mutual_invariance`, `inRK_gap1_density_gt_half`, `rk_is_immune`, `chaitin_incompleteness_ceiling` | `KolmogorovRandomStringsCore.lean` | 307, 515, 818, 1047, 1101 | `Std` (`CF` on `plainK_mutual_invariance`, `rk_is_immune`) |
| Thm. 6.2 (`R_K`/`R_{Kt}` distinguishing, 1-query NW reconstruction, hitting) | `bm_stretching_generator_distinguished_by_rk1`, `abkmr_nw_rk1_oracle_reconstruction`, `hammingBall_bias_card_le`, `rk_c_hits_every_dense_set` | `ABKMRGeneratorDistinguisherFromRK.lean` | 305, 595, 899, 964 | `Std` |
| Thm. 6.3 (`BPP`, `PromiseBPP`, `tvQBF`/`MA` derandomization & OTM interfaces) | `bpp_in_zpp_RK1`, `bpp_in_zpp_RKt1`, `promiseBPP_in_P_RK_half`, `prg_derandomizes_shamirSelfCheck`, `np_rk1_derandomizes_ma_verifier`, `abkmr_pspace_in_p_rk`, `abkmr_nexp_in_np_rk`, `power_from_random_strings_grand_atlas` | `ABKMRPSPACEAndNEXPInRK.lean`, `PowerFromRandomStringsAtlas.lean` | 327, 376, 435, 511, 668, 646, 766, 348 | `Std` |
| Thm. 7.1 (Unconditional IPZ Sparsification Lemma & work bound) | `sparsify_sat_iff`, `ipz_sparsification_lemma`, `ipz_work_bound`, `sparsify_then_split`, `sparsify_total_size` | `IPZSparsificationCore.lean`, `IPZSparsificationLemmaBounds.lean`, `SparsificationAndFineGrainedETHAtlas.lean` | 528, 1051, 1128, 71, 93 | `Std` |
| Thm. 7.2 (SERF closure/transitivity & ETH/SETH consequences in `TimeModel`) | `subExp_of_serf`, `eth_of_seth`, `eth_iff_sparse`, `p_ne_np_of_eth`, `not_subExp_indSet_of_eth`, `eth_consequences`, `sparsificationAtlas` | `IPZSERFReductionsAndETHSETH.lean`, `SparsificationAndFineGrainedETHAtlas.lean` | 340, 1050, 1059, 1075, 1590, 120, 179 | `Std` |
| Thm. 8.1 (`CircuitLB` equivalences, `sWPHP`, & `SplitBAProof` interpolation) | `circuitLB_iff_tau_tautology`, `swphp_ttGen_hard_table_count`, `extractInterpolant_sound`, `extractInterpolant_size_le` | `RazborovCircuitLowerBoundFormulaCore.lean` | 173, 263, 944, 894 | `Std` (`CF` on `swphp_ttGen_hard_table_count`) |
| Thm. 8.2 (PRG-breaking unprovability, natural proofs bridge, & dichotomy) | `kptCandidateRefuterTest_exact_survivor_count`, `uniform_kpt_student_breaks_prg`, `splitBA_cannot_prove_bitSizeLB_under_prf`, `razborov_1995_main_unprovability_theorem`, `splitBA_bitSize_iff_natural_ttFormula_property`, `weak_vs_general_circuit_lb_dichotomy`, `circuit_lower_bound_unprovability_grand_atlas` | `RazborovPRGToUnprovabilityEngine.lean`, `RazborovSplitBAAndNaturalProofsBridge.lean`, `CircuitLowerBoundUnprovabilityAtlas.lean` | 478, 644, 754, 860, 346, 504, 191 | `Std` |
| Thm. 9.1 (Pich NW formula engine & unconditional parity fooling) | `exists_hybrid_gap`, `yaoPred_mass`, `nw_reconstruction_abs`, `agreeMass_parity_small`, `parity_nw_adv_eq_zero`, `exists_stretching_parity_nw` | `PichBoundedArithCircuitLBCore.lean`, `PichV0UnconditionalUnprovability.lean` | 298, 380, 696, 124, 147, 198 | `Std` |
| Thm. 9.2 (`V⁰` unprovability & `VNC¹`/`TNC¹` formula-approximation barrier) | `v0_cannot_prove_witnessed_lb_len0`, `v0_cannot_prove_circuitLB_of_parity_translation`, `no_nc1_witnessing_of_hard`, `vnc1_cannot_prove_circuitLB_of_formulaHard`, `vnc1_cannot_prove_circuitLB_of_parity_translation`, `pich_bounded_arith_circuit_lb_grand_atlas` | `PichV0UnconditionalUnprovability.lean`, `PichTNC1FormulaApproxBarrier.lean`, `PichBoundedArithCircuitLBAtlas.lean` | 215, 242, 177, 222, 123, 153 | `Std` |
| Thm. 10.1 (Pudlák 7-conjecture implication web & `P = NP` collapse) | `pudlak_conjecture_implication_web`, `pudlak_positive_collapse_chain`, `pEqNP_refutes_all_conjectures`, `disj_implies_lower_conjectures` | `FiniteDomainIncompletenessConjecturesCore.lean`, `FiniteDomainIncompletenessAtlas.lean` | 458, 474, 67, 75 | `Std` |
| Thm. 10.2 (Consistency towers, optimality criterion, crypto & `Res(k)` bridges) | `pudlak_finite_incompleteness_tower`, `iterCon_strict_hierarchy`, `optimal_iff_universal_finite_consistency`, `disj_complete_iff_universal_ref_pair`, `owf_implies_hard_disjoint_np_pair`, `owf_optimal_not_weaklyAutomatizable`, `owp_implies_hard_tfnp`, `resK_reflection_incompleteness`, `finite_domain_incompleteness_atlas`, `finite_domain_boundary_atlas` | `PudlakFiniteConsistencyTower.lean`, `PudlakCryptographicAndOracleSeparations.lean`, `FiniteDomainIncompletenessAtlas.lean` | 85, 279, 341, 436, 178, 206, 259, 285, 160, 177 | `Std` (`CF` on `pudlak_finite_incompleteness_tower`, `iterCon_strict_hierarchy`, `optimal_iff_universal_finite_consistency`) |

### Pillars 10–13 — FR96, BFNW93, Jeřábek16, and Cook–Krajíček07 (`Sections 11–14`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 11.1 (`GapFunc` algebra, Newman rational sign indicators, denominator clearing) | `inBinaryPPFamily_iff_inPPFamily`, `newmanSignRat_approx_nine`, `newmanSignRat_approx_three`, `fr96_denominator_clearing_identity`, `fr96CompileDet`, `fr96CompileGap` | `FR96GapPCertificateCore.lean`, `FR96RationalSymPolyClosureCore.lean`, `FR96PPTruthTableClosureTheorem.lean` | 167, 1536, 1564, 328, 516, 756 | `Std` |
| Thm. 11.2 (`P^{PP}_{tt} = PP^{PP}_{tt} = BPP^{PP}_{tt} = PP`, `O(log n)` adaptive, threshold & Toda bridges) | `fr96_p_pp_tt_finite`, `fr96_p_pp_tt_eq_pp_family`, `fr96_pp_pp_tt_eq_pp_family`, `fr96_bpp_pp_tt_eq_pp_family`, `fr96_p_pp_log_adaptive_subset_pp`, `fr96_circuit_over_ltf_compile`, `fr96_threshold_gates_tt_compile`, `fr96_depth3_circuits_tt_compile`, `pp_truth_table_closure_fr96_atlas` | `FR96PPTruthTableClosureTheorem.lean`, `PPTruthTableClosureFR96Atlas.lean` | 186, 201, 239, 286, 793, 874, 185, 267, 404 | `Std` |
| Thm. 12.1 (Multilinear LDE self-correction & subexponential circuit derandomization) | `bfnw_lde_core_summary`, `lde_far_of_worst_case_hard`, `bfnw_subexp_core_summary` | `BFNWLowDegreeExtensionCore.lean`, `BFNWSubexpDerandomizationCore.lean` | 618, 582, 239 | `Std` |
| Thm. 12.2 (Fixed-verifier compilation, dichotomy, concrete `tvQBF` Shamir proofs; excludes vacuous existential `InPolyMA`/`InCircuitMA` wrappers) | `instanceChecker_and_ppoly_implies_ma`, `instanceChecker_and_polySize_implies_ma_poly`, `bfnw_dichotomy`, `tvQBF_publishable_proofs`, `tvQBF_derandomized_publishable_proofs` | `BFNWPublishableProofsCollapse.lean`, `PublishableProofsBFNWAtlas.lean` | 303, 339, 461, 181, 240 | `Std` |
| Thm. 13.1 (Cipolla–Hensel–CRT & two-way `ZPP` `FACT ↔ MODSQRT`) | `euler_criterion_zmod_prime`, `cipolla_sqrt_correct`, `cipolla_two_seed_density_ge_half`, `hensel_lift_mod_prime_pow`, `hensel_lift_mod_two_pow`, `crt_sqrt_from_factorization`, `factoring_zpp_equiv_modSqrt` | `QuadraticResiduesAndCipollaCore.lean`, `JerabekModSqrtToFactoringReduction.lean` | 473, 721, 677, 914, 943, 1057, 1372 | `Std` |
| Thm. 13.2 (Unclocked Jeřábek `APC₁` `dWPHP` witnessing & Blum–Rabin `PV₁` barrier; `blumExtractFactor` at L1292 uses $O(N)$ `List.range N` scan) | `apc1_witnesses_cipolla_nonresidue`, `apc1_witnesses_rabin_factor_split`, `apc1_modSqrt_iff_factoring_witness`, `blum_qr_unique_qr_sqrt`, `blum_rabin_bb_kpt_factors_modulus`, `factoring_and_modular_roots_grand_atlas` | `JerabekAPC1FactoringAndSqrtWitness.lean`, `FactoringAndModularRootsAtlas.lean` | 256, 312, 720, 831, 1417, 277 | `Std` |
| Thm. 14.1 (Advice proof systems, clocked `BH ⊆ P^{NP[log n]} ⊆ P^{NP}`, KPT maximality) | `advice_zero_iff_coNP_eq_NP_and_cookReckhow`, `coNP_subset_NPWithConstAdvice_iff_exists_constAdviceProofSystem`, `coNP_subset_NPWithLogAdvice_iff_exists_logAdviceProofSystem`, `complexity_inclusion_chain`, `exists_maxReachableRound`, `pv_kpt_implies_const_advice_collapse`, `logRound_kpt_implies_log_advice_collapse`, `pv1_kptProof_extracts_sat_student`, `s12_kptProof_extracts_bm_student`, `s22_proof_extracts_fpNP_circuit_witnesser` | `ProofSystemsWithAdviceCore.lean`, `CookKrajicekKPTAdviceCollapse.lean` | 1081, 1098, 1114, 2241, 415, 1036, 1113, 1188, 1209, 1232 | `Std` |
| Thm. 14.2 (Three-tier `PH` collapses, contrapositive unprovability, & Razborov duality) | `pv_kpt_collapses_PH_to_BH`, `s12_logRound_kpt_collapses_PH_to_PNPLog`, `polyRound_kpt_collapses_PH_to_PNPLog`, `s12_oracleFinder_collapses_PH_to_PNPLog`, `s22_oracleFinder_collapses_PH_to_PNP`, `ph_not_in_sigmaP2_rules_out_all_three_tiers`, `cook_krajicek_2007_grand_atlas` | `CookKrajicekPHCollapsesFromBA.lean`, `NPInPPolyProvabilityAtlas.lean` | 623, 1275, 1310, 1514, 1569, 1651, 231 | `Std` |

### Pillar 14 — Fortnow–Klivans (2009) Learning to Circuit Lower Bounds (`Section 15`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Def. 15.1 (`CircuitClass`, `DetMQEQLearner`, `PACMQLearner`) | `CircuitClass`, `inBitSizeClassAt_iff`, `inPPoly_iff_exists_polySizeClass`, `DetMQEQLearner`, `RandMQEQLearner`, `PACMQLearner` | `FK09LearningModelsCore.lean` | 56, 92, 102, 149, 261, 499 | `CF` (`DetMQEQLearner`/`PACMQLearner` `#[]`) |
| Thm. 15.2 (Angluin simulation, Halving, & concrete exact learners) | `detMQEQ_trace_invariance`, `agreeingTuplesCount_eq`, `angluin_eq_simulation_failure_bound`, `halving_eliminates_half`, `halving_eq_bound`, `majority_of_good_hyps_disagree_le`, `parityMQLearner_exact`, `monoConjEQLearner_exact`, `junta_halving_exact_bound` | `FK09LearningModelsCore.lean` | 408, 667, 756, 806, 904, 981, 1564, 2024, 2079 | `CF` (`[propext]`/`[propext, Quot.sound]`; `Std` on `agreeingTuplesCount_eq`, `angluin_eq_simulation_failure_bound`, `parityMQLearner_exact`, `monoConjEQLearner_exact`) |
| Thm. 15.3 (Deterministic `MQ + EQ` & Chebyshev `PAC + MQ` diagonalizations; downward self-reducibility & `FK09ComplexityWorld` Win-Win) | `firstUnqueried_spec`, `fkDiagEQOracle_consistent`, `fk09_det_exact_learning_implies_lower_bound`, `fk09_det_superpoly_not_inPPoly`, `free_variance_eq`, `free_chebyshev_tail`, `pac_subtree_approx_bound`, `pac_fixed_seed_approx8_bound`, `pac_hard_tables_majority`, `fk09_pac_learning_implies_hard_table`, `bottomUpLearn_exact`, `eexp_not_in_pPoly`, `fk09_win_win_exp_np_lower_bound`, `fk09_win_win_bpexp_lower_bound`, `fk09_pspace_dichotomy` | `FK09ExactLearningToExpNPTheorem.lean` | 107, 512, 718, 729, 885, 992, 1143, 1485, 1544, 1622, 1711, 1795, 1837, 1868, 1900 | `Std` (`CF` on `fkDiagEQOracle_consistent`, `eexp_not_in_pPoly`, `fk09_win_win_exp_np_lower_bound`, `fk09_win_win_bpexp_lower_bound`) |
| Thm. 15.4 (Natural properties, single-seed PRF breaking, PRF anti-learning, concrete witnesses, & atlas bridges; unclocked `KannanTheorem.InPolySigma2` and `ObliviousSymmetricKannan.InPolyMA_Advice1` conjuncts excluded) | `pacDistinguisher_useful`, `pacDistinguisher_large`, `pac_learning_yields_natural_property`, `weak_pac_learning_yields_natural_property`, `pacEmpiricalDistinguisher_full_eq`, `pac_single_seed_breaks_prf`, `no_pac_learning_with_prf`, `no_weak_pac_learning_with_prf`, `parity_exact_learning_yields_lower_bound`, `monoConj_exact_learning_yields_lower_bound`, `dictator_halving_yields_lower_bound`, `parity_pac_natural_property`, `pac_learning_plus_prg_yields_hard_truth_table`, `weak_pac_learning_plus_prg_yields_hard_truth_table`, `fk09_karp_lipton_win_win_bridge`, `fk09_hierarchy_and_ikw_bridge`, `learning_to_lower_bounds_fk09_atlas` | `FK09PACLearningAndNaturalProofsCore.lean`, `LearningToLowerBoundsFK09Atlas.lean` | 92, 109, 127, 343, 401, 442, 565, 595, 620, 649, 739, 816, 66, 86, 105, 140, 192 | `Std` (`CF` on `pacDistinguisher_useful`, `fk09_karp_lipton_win_win_bridge`) |

### Pillar 15 — O'Donnell (2004) Hardness Amplification Within `NP` (`Section 16`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 16.1 (Boolean Fourier analysis, noise stability, expected bias, Harris/FKG, Poincaré, & `Tribes ∘ RecMaj3` bounds) | `noiseStab_eq_fourier`, `expBiasSq_eq_noiseStab`, `noiseStab_le_expBias`, `expBias_le_sqrt_noiseStab`, `harris_fkg_monotone`, `poincare_inequality`, `recMaj3_noiseStab_succ`, `tribesRecMaj3`, `tribesRecMaj3_noiseStab_and_expBias_le` | `OD04NoiseStabilityCore.lean` | 829, 1103, 1167, 1156, 672, 535, 2350, 2456, 2469 | `Std` |
| Thm. 16.2 (Hardcore-set direct-product amplification & Yao XOR recovery) | `od04_direct_product_amplification`, `od04_noise_stab_amplification`, `od04_amplification_from_mild_hardness`, `od04_amplification_from_hardcore_set`, `od04_recovers_yao_xor_bound` | `OD04HardcoreAmplificationCore.lean` | 1763, 1817, 1837, 1860, 1883 | `Std` |
| Thm. 16.3 (Monotone `B2Circuit` `NPVerifierSlice` closure, arbitrary `< 1/2` rate & `1/2 - 1/N^{1/3}` amplification within `NP`, `(1-δ)/k` monotone barrier, & `NW`/Natural Proofs bridges) | `NPVerifierSlice`, `InNPFamily`, `monotone_comp_in_NP`, `parity_witness_comp_unsound`, `od04_tribesRecMaj3_amplification`, `od04_hardness_amp_within_np_rate`, `od04_hardness_amp_within_np`, `od04_monotone_combiner_barrier`, `monotone_vs_parity_expBias_separation`, `od04_impagliazzo_hardcore_bridge`, `od04_yao_xor_monotone_contrast_bridge`, `od04_np_amplification_yields_nw_prg`, `od04_np_amplification_derandomizes_bpp`, `od04_natural_proofs_barrier_bridge`, `np_hardness_amp_odonnell04_atlas` | `OD04MonotoneNPAmplificationTheorem.lean`, `NPHardnessAmpODonnell04Atlas.lean` | 894, 906, 948, 1118, 1243, 1290, 1435, 1578, 1640, 94, 151, 346, 424, 518, 591 | `Std` (`CF` on `NPVerifierSlice`, `InNPFamily`) |

### Pillar 16 — Sudan–Trevisan–Vadhan (2001) List-Decoding Pseudorandom Generators (`Section 17`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 17.1 (Sudan weighted bivariate interpolation, Johnson list bound, Gauss–Jordan kernel, formal Hensel lifting, & `FGate` circuit bounds) | `sudan_interpolation_exists`, `sudan_list_size_sqrt_bound`, `johnson_list_size_bound`, `gaussJordanKernel_mulVec_eq_zero`, `henselEvalZero_eq_eval_zero`, `fvc_gaussJordanKernel`, `fvc_henselEvalZero` | `STV01ReedSolomonListDecodingCore.lean` | 408, 503, 657, 948, 1337, 2196, 2494 | `Std` |
| Thm. 17.2 (Affine-line & quadratic-curve Chebyshev bounds, Reed–Muller local list decoding, `FGate` local decoder, & packed `(2^r)^m` subcube LDE) | `line_chebyshev_eps_bound`, `quadCurve_chebyshev_eps_bound`, `stv01_local_list_decode_whp`, `stv01_local_list_decode_all_everywhere`, `stv01_reed_muller_local_list_decoding_theorem`, `fvc_stv01LocalDecoder`, `ldeH`, `eval_ldeH_packCubePoint` | `STV01ReedMullerLocalListDecCore.lean` | 593, 634, 1793, 1945, 2003, 2305, 2516, 2556 | `Std` |
| Thm. 17.3 (Quotient fixing, Goldreich–Levin advice, `FGate → B2Circuit` synthesis, worst-to-average hardness amplification without XOR, Bertrand prime, linear-seed NW design, optimal PRG, `BPP` derandomization, & STV01 atlas) | `goldreich_levin_bit_chebyshev`, `goldreich_levin_exists_fixed_advice`, `quotient_fixing_exists`, `compileFGates_spec`, `stv01_circuit_reconstruction`, `stv01_worst_to_avg_hardness_amp`, `stv01_exists_valid_prime`, `stv01_worst_case_lb_implies_prg`, `stv01_worst_case_lb_derandomizes_bpp`, `exists_linear_seed_nwDesign`, `stv01_exp_circuit_lb_implies_prg`, `stv01_reed_muller_distance_via_schwartz_zippel`, `stv01_subcube_lde_generalizes_bfnw_lde`, `stv01_nw_prg_solves_b2_avoid_from_worst_case`, `stv01_worst_case_hardness_meets_ikw_and_williams`, `stv01_prg_coexists_with_natural_proofs_barrier`, `list_decoding_prg_stv01_atlas` | `STV01HardnessAmpAndPRGTheorem.lean`, `ListDecodingPRGSTV01Atlas.lean` | 506, 759, 1038, 2264, 2982, 3129, 3211, 3289, 3315, 3362, 3408, 72, 91, 154, 194, 234, 278 | `Std` |

### Pillar 17 — Impagliazzo–Kabanets (2010) Constructive Concentration Bounds (`Section 18`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 18.1 (Randomized `k`-subset-product & Bernoulli-coin subset tests, KL-divergence, Pinsker-Hoeffding, & multiplicative Chernoff bounds) | `ik10_kSubset_tail_bound`, `ik10_kSubset_ratio_bound`, `ik10_coin_subset_test_eq`, `ik10_param_tail_bound`, `ik10_chernoff_kl_upper`, `pinsker_two_sq_le_klDiv`, `ik10_hoeffding_upper`, `ik10_chernoff_mult_upper`, `ik10_hoeffding_two_sided` | `IK10MomentMethodChernoffCore.lean` | 456, 569, 639, 738, 784, 842, 984, 1226, 1314 | `Std` |
| Thm. 18.2 (`k`-wise, almost-`k`-wise, `ε`-biased, negatively correlated, & hypergeometric subset-product concentration) | `subsetProd_fourier_expansion`, `ik10_kWise_tail_bound`, `ik10_kWise_exp_two_tail`, `ik10_almostKWise_tail_bound`, `ik10_epsBiased_tail_bound`, `ik10_derandomized_epsBiased_concentration`, `ik10_negCorr_chernoff_kl`, `ik10_negCorr_hoeffding_two_sided`, `hypergeom_isTwoSidedNegativelyCorrelated`, `ik10_hypergeom_chernoff_kl`, `ik10_hypergeom_hoeffding_two_sided` | `IK10ReadOnceKWiseConcentrationCore.lean` | 192, 328, 344, 414, 429, 442, 536, 566, 849, 874, 887 | `Std` |
| Thm. 18.3 (Computable `ℚ` subset-test pessimistic estimator `ik10DetRound`, expander-walk & `ZMod p` polynomial concentration, Hadamard `2`-wise sharpness, & IK10 atlas) | `ik10PessEst`, `ik10DetRound`, `ik10DetRound_good`, `ik10_constructive_good_point_of_kSubset`, `ik10Dist_constructive_good_point`, `ik10_subset_test_fools_threshold`, `ik10_expander_walk_chernoff_kl`, `polyInd_kWiseIndepBool`, `ik10_polyZMod_exp_two_tail`, `hadamard_pairwise_indep`, `pairwise_indep_sharpness_witness`, `ik10_and_nw_condExp_bridge`, `ik10_and_nz_kWise_polynomial_bridge`, `robp_threshold_fooling_bridge`, `nzPRG_threshold_hoeffding_corollary`, `bis_good_graphs_probEvent_compl_le`, `random_kcnf_good_probEvent_compl_le`, `constructive_concentration_ik10_atlas` | `IK10ConstructiveConcentrationTheorem.lean`, `ConstructiveConcentrationIK10Atlas.lean` | 124, 346, 353, 409, 646, 747, 767, 838, 1079, 1312, 1407, 134, 153, 237, 291, 332, 379, 525 | `Std` |

### Pillar 18 — Fortnow–Santhanam (2004) Probabilistic Time Hierarchies (`Section 19`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 19.1 (`ProbAdviceMachine`, `ZPAdviceMachine`, rational MGF majority amplification, `ClockedProbModel`, & `0`-bit semantic obstructions) | `ProbAdviceMachine`, `ZPAdviceMachine`, `mgf_majority_upper_bound`, `majorityAmplify_exp_error`, `ClockedProbModel`, `InBPTIMEAdvice`, `InBPTIME1`, `InRTIME1`, `InPromiseBPTIME`, `InZPTIME1`, `no_direct_universal_diag_preserves_bpp_promise`, `promise_untestable_from_half_coins` | `FS04ProbabilisticAdviceMachineCore.lean` | 214, 369, 645, 939, 965, 1088, 1095, 1110, 1118, 1161, 1253, 1294 | `#[]` (`ProbAdviceMachine`, `ZPAdviceMachine`, `ClockedProbModel`); `Std` (theorems) |
| Thm. 19.2 (Delayed-evaluation linear stages, advice-step diagonalizer, & exponentially spaced binary advice trees for `BPP`, `RP`, and `ZPP`) | `promiseDiagMachine_solves`, `promiseDiag_not_in_lower`, `adviceStepDiag_decidesBPP`, `adviceStepDiag_not_in_lower`, `fs04TreeDiag_decidesBPP`, `fs04TreeDiag_not_in_lower`, `fs04TreeDiagRP_decidesRP`, `fs04TreeDiagRP_not_in_lower`, `fs04TreeDiagZPP_decidesZPP`, `fs04TreeDiagZPP_not_in_lower` | `FS04DelayedDiagonalizationCore.lean`, `FS04BPTIMEHierarchyTheorem.lean` | 234, 241, 465, 587, 1363, 1472, 1742, 1835, 1209, 1298 | `Std` |
| Thm. 19.3 (Zero-hypothesis `_concrete` hierarchies on `concreteProbModel`, parametric `HasFS04Closure` / `HasFS04ZPPClosure` hierarchies, & clocked `ClockedDiagonal`/`bm_ntime_hierarchy` bridges; vacuous `InPoly*` wrappers at `Atlas:287–325, 386–392` and uninhabitable `WilliamsComplexitySystem` conjunct 5 at `Atlas:250–259` strictly excluded) | `FS04ConcreteProg`, `concreteProbModel`, `fs04_bptime_one_bit_hierarchy_concrete`, `fs04_promise_bptime_hierarchy_concrete`, `fs04_bptime_advice_tradeoff_concrete`, `fs04_zero_bit_semantic_obstruction_concrete`, `HasFS04Closure`, `bptime1_pad_step`, `bptime1_translation_collapse`, `fs04_bptime_one_bit_hierarchy`, `fs04_bptime_poly_gap_hierarchy`, `fs04_bptime_general_one_bit_hierarchy`, `fs04_promise_bptime_hierarchy`, `fs04_bptime_advice_tradeoff`, `fs04_rtime_one_bit_hierarchy`, `HasFS04ZPPClosure`, `fs04_zptime_one_bit_hierarchy`, `fs04_rp_zpp_advice_hierarchy`, `fs04_pillar1_probabilistic_machine_core`, `fs04_pillar2_bptime_rtime_zptime_hierarchies`, `fs04_pillar3_deterministic_nondeterministic_time_bridges` (conjuncts 1–4 only) | `FS04BPTIMEHierarchyTheorem.lean`, `ProbabilisticHierarchyFS04Atlas.lean` | 1626, 1879, 1973, 2258, 2311, 2377, 60, 294, 423, 612, 638, 650, 661, 690, 718, 922, 1559, 1611, 108, 164, 229 | `#[]` (`FS04ConcreteProg`), `CF` (`HasFS04ZPPClosure`), `Std` (theorems) |

### Pillar 19 — Guruswami–Umans–Vadhan (2009) Parvaresh–Vardy Extractors (`Section 20`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 20.1 (Algebraic `AdjoinRoot E` Parvaresh–Vardy list-size bounds & concrete `X^2 + 1` witness) | `exists_irreducible_zmod`, `exists_irreducible_galoisField`, `irreducible_X_sq_add_one_zmod3`, `exists_nonzero_interpolating_poly`, `factorOutIrredPow`, `guv09_pv_list_size_lt_of_agreement`, `guv09_pv_full_neighborhood_list_size_lt`, `guv09_pv_list_size_le_h_pow_sub_one` | `GUV09ParvareshVardyCodeCore.lean` | 312, 319, 329, 475, 615, 734, 786, 812 | `Std` (`CF` on `irreducible_X_sq_add_one_zmod3`) |
| Thm. 20.2 (Explicit `(h^m, (1-ε)q)` unbalanced vertex expansion, convex flat-source decomposition, & bidirectional expander–condenser equivalence) | `guv09_pv_isNatVertexExpander`, `guv09_pv_isVertexExpander_exact`, `guv09_pv_isVertexExpander_of_eps`, `guv09_pv_expander_exists_zmod`, `guv09_pv_expander_exists_galoisField`, `guv09_pv_expander_concrete_zmod3`, `exists_flat_source_decomp`, `expander_to_lossless_condenser`, `lossless_condenser_to_expander`, `guv09_expander_iff_flat_lossless_condenser`, `guv09_pv_lossless_condenser` | `GUV09UnbalancedExpanderCore.lean` | 125, 155, 183, 220, 239, 260, 753, 962, 1007, 1060, 1100 | `Std` |
| Thm. 20.3 (Single-step binary PV+LHL condenser/extractor, `(80,8)→(50,18)→10` witness, RTZ seed lower bound, & weak-source `PromiseBPP`/`SearchROBP`/GPW/BIS bridges) | `twoUniversal_isStrongExtractor`, `affineFieldLHL_isStrongExtractor`, `toeplitzLHL_isStrongExtractor`, `condenser_comp_extractor`, `guv09_pv_binary_lossless_condenser`, `guv09_pv_condenser_and_extractor`, `guv09_pv_concrete_binary_witness`, `no_deterministic_extractor`, `rtz_strong_extractor_seed_lower_bound`, `extractor_minEntropy_conservation`, `guv09_extractor_simulates_promise_bpp`, `extractor_fools_searchROBP_clause_test`, `gpw_blockMinEntropy_into_guv_condenser`, `guv09_explicit_vs_probabilistic_expansion_contrast`, `parvaresh_vardy_extractor_guv09_atlas` | `GUV09CondenserAndExtractorTheorem.lean`, `ParvareshVardyExtractorGUV09Atlas.lean` | 275, 416, 430, 492, 591, 651, 704, 728, 808, 894, 301, 337, 176, 364, 421 | `Std` |

### Pillar 20 — Impagliazzo–Wigderson (2001) Uniform Derandomization (`Section 21`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 21.1 (`SamplableDist`, reverse-Markov distinguisher density, uniformized NW predictor-list learning, & independent-trial exponential decay) | `SamplableDist`, `CircuitSampler`, `HeurIoSubexpDerandBPP`, `ioSubexpDerandomizes_implies_heurIoSubexp`, `bpp_avgErr_yields_distinguisher_density`, `yao_expected_prediction_sum`, `nw_uniform_random_coins_predictor_density`, `uniformNWLearnList_mem_spec`, `iw01_uniform_nw_predictor_learning`, `prob_fail_trials_exp_decay` | `IW01UniformAvgCaseDerandCore.lean` | 290, 298, 419, 433, 544, 851, 1085, 1211, 1235, 1338 | `#[]` (`SamplableDist`, `CircuitSampler`); `CF` (`iw01_uniform_nw_predictor_learning`, `yao_expected_prediction_sum`, `nw_uniform_random_coins_predictor_density`); `Std` (`prob_fail_trials_exp_decay`) |
| Thm. 21.2 (Two-stage `11`-way majority `1/(3(n+1))` LDE self-correction, `SelfTest`, `LocalListDecoderSpec`, & bottom-up iterative `BPP` learner) | `DSRFamily`, `qbfTruthTableDSR`, `linearDimDSR`, `lineCorrect_fail_le_one_third`, `card_maj11_bad_le`, `lde_selfCorrect_3d_amplified`, `lde_exact_everywhere_of_close_3d`, `selfTest_rejects_far`, `selfTest_dsr_sound`, `selectPassingCand_sound`, `LocalListDecoderSpec`, `trivialListDecoder_of_exact`, `iw01_bottom_up_dsr_rsr_learner`, `iw01_bottom_up_bpp_error`, `iw01_bottom_up_exp_error` | `IW01DownwardSelfRedLearningCore.lean` | 85, 177, 214, 260, 446, 537, 615, 686, 716, 747, 855, 878, 1003, 1132, 1155 | `#[]` (`DSRFamily`, `LocalListDecoderSpec`); `Std` (theorems) |
| Thm. 21.3 (Concrete `DSR + RSR` non-vacuity, `iw01_pspace_dichotomy`, `IW01ComplexityWorld` `BPP ≠ EXP ⇒ BPP ⊆ Heur-i.o.-SUBEXP`, sharpness, & IW01 atlas) | `linearDim_dsr_rsr_nonvacuous`, `qbf_dsr_rsr_nonvacuous`, `iw01_pspace_dichotomy`, `iw01_pspace_subexp_dichotomy`, `IW01ComplexityWorld`, `iw01_win_win_case_split`, `iw01_bpp_neq_exp_implies_avg_subexp_derand`, `iw01_no_avg_subexp_implies_exp_eq_bpp`, `circuitGroundedIW01World`, `avg_case_strictly_weaker_than_worst_case`, `iw01_uniform_vs_nonuniform_contrast`, `bridge_iw01_nw_prg`, `bridge_iw01_bfnw_lde`, `bridge_iw01_bfnw_subexp`, `bridge_iw01_self_reducible_pspace`, `bridge_iw01_easy_witness_karp_lipton`, `uniform_derand_iw01_atlas` | `IW01BPPNeqExpSubexpSimTheorem.lean`, `UniformDerandIW01Atlas.lean` | 92, 118, 182, 207, 243, 265, 284, 299, 323, 363, 399, 98, 128, 150, 163, 182, 231 | `#[]` (`IW01ComplexityWorld`, `iw01_win_win_case_split`); `CF` (`iw01_bpp_neq_exp_implies_avg_subexp_derand`, `avg_case_strictly_weaker_than_worst_case`); `Std` (atlas & field theorems) |

### Pillar 21 — Barak–Impagliazzo–Wigderson (2006) Seedless Multi-Source Extractors (`Section 22`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 22.1 (Complex DFT Parseval, bilinear `L₂` collision bound, Garaev large-set, Glibichuk–Konyagin four-product covering, & Bourgain–Katz–Tao prime-field sum-product) | `zmodAddChar`, `zmodDFT`, `zmodDFT_parseval`, `zmod_bilinear_l2_collision_bound`, `garaev_sum_product_bound`, `glibichuk_konyagin_four_products_cover_univ`, `glibichuk_konyagin_prod_add_prod_growth`, `biw06_prime_field_sum_product_theorem`, `biw06_max_sum_product_lower_bound` | `BIW06SumProductAndAdditiveEnergyCore.lean` | 396, 516, 526, 724, 1086, 1651, 1729, 1876, 2345 | `Std` |
| Thm. 22.2 (Sharp three-source `X * Y + Z` collision bound, ternary-tree geometric condensing, & flat-support sub-`1/2` sum-product growth) | `biw06_three_source_colProb_sharp`, `biwTreeCondense`, `biwTreeCondense_geom_contraction`, `biw06_flat_support_subhalf_growth` | `BIW06ThreeSourceCondenserCore.lean` | 182, 365, 534, 615 | `#[]` (`biwTreeCondense`); `Std` (theorems) |
| Thm. 22.3 (Chor–Goldreich two-source IP extractor, unconditional three-source & constant-source `1/2 + δ` seedless extractors, 1-source impossibility, & Toeplitz/GPW/NW/`IP_n` bridges) | `chor_goldreich_two_source_ip_extractor`, `chor_goldreich_ip_isTwoSourceExtractor`, `biw06_three_source_extractor`, `biw06_few_source_extractor`, `biw06_constant_rate_above_half_extractor`, `biw06_one_source_extractor_impossible`, `biw06_seed_to_toeplitz_lhl_bridge`, `biw06_gpw_two_source_ip_bridge`, `biw06_tvDist_not_distinguishesWithInvAdv`, `biw06_ip_rectangle_discrepancy_le`, `biw06_ip_monoRectPartition_lb`, `biw06_ip_randComm_oneThird_lb`, `multi_source_extractor_biw06_atlas` | `BIW06FewSourceExtractorTheorem.lean`, `MultiSourceExtractorBIW06Atlas.lean` | 279, 643, 652, 664, 682, 810, 134, 196, 282, 348, 442, 477, 665 | `Std` |

### Pillar 22 — Buhrman–Fortnow–Santhanam (2009) Unconditional Advice Lower Bounds (`Section 23`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 23.1 (`BFS09Prog` machine calculus, deterministic advice hierarchy, `EXP ⊄ P/n^c`, & Zak's `NTIME` hierarchy) | `BFS09Prog`, `evalProg`, `bfs09_dtime_advice_hierarchy`, `bfs09_exp_not_in_p_poly_advice`, `zak_ntime_hierarchy` | `BFS09AdviceHierarchyCore.lean` | 802, 1456, 2924, 2932, 3212 | `#[]` (`BFS09Prog`, `evalProg`); `Std` (theorems) |
| Thm. 23.2 (`SyntacticMeasure` `CEXP ⊄ CP/n^c`, unconditional `NEXP, MAEXP ⊄ NP/n^c, P^{NP[n^c]}/n^c`, win-win split, & `MAEXP ⊄ MA/n^c` under `ExpToMACollapse`) | `SyntacticMeasure`, `bfs09_cexp_not_in_cp_poly_advice`, `bfs09_nexp_not_in_np_poly_advice`, `bfs09_nexp_not_in_pnp_bounded_queries_poly_advice`, `bfs09_maexp_not_in_np_poly_advice`, `bfs09_maexp_not_in_pnp_poly_advice`, `bfs09_maexp_not_in_ma_poly_advice`, `bfs09_maexp_win_win_split` | `BFS09NExpAndMAExpAdviceLBCore.lean` | 701, 734, 749, 1632, 1659, 1665, 1695, 1710 | `#[]` (`SyntacticMeasure`); `Std` (theorems) |
| Thm. 23.3 (Sub-polynomial advice `DTIME ⊄ BPTIME/a(n)`, `BPEXP ⊄ BPP/a(n)` under `ExpInstanceCheckerCollapse`, `bfs09BarrierOracle` `∃ A, NEXP^A → i.o.-NP^A`, & clean core bundles; vacuous `InPolyMA_Advice1`/`InPolySigma2` and uninhabitable `WilliamsComplexitySystem` wrappers at `Atlas:133–142, 160–162, 174–177, 250–266` strictly excluded) | `SubPolyAdvice`, `subPolyAdvice_log2`, `subPolyAdvice_log2_sq`, `dtime_not_in_bptime_subpoly_advice`, `ExpInstanceCheckerCollapse`, `bfs09_bpexp_not_in_bpp_subpoly_advice`, `bfs09_bpexp_win_win_split`, `bfs09BarrierOracle`, `bfs09_relativized_nexp_in_io_np`, `bfs09_word_eq_pnp_word`, `bfs09_unconditional_core_bundle`, `bfs09_four_pillar_win_win_bundle` | `BFS09BPExpAndOracleBarrierTheorem.lean`, `UnconditionalAdviceBoundsBFS09Atlas.lean` | 42, 66, 81, 98, 187, 200, 215, 470, 1021, 61, 70, 100 | `#[]` (`SubPolyAdvice`, `ExpInstanceCheckerCollapse`, `bfs09BarrierOracle`, `bfs09_word_eq_pnp_word`); `Std` (theorems) |

### Pillar 23 — Meka–Zuckerman (2013) Pseudorandom Generators for PTFs (`Section 24`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 24.1 (Bonami `(2,4)`-hypercontractivity, `4`-wise linear & `4d`-wise degree-`d` Lindeberg invariance, unconditional regular linear anti-concentration, & smooth-sandwich PTF fooling) | `bonami_fourth_moment_le`, `PTF`, `Halfspace`, `septicRamp`, `smoothStep`, `lindeberg_block_linForm`, `lindeberg_block_poly_degree_d`, `regular_linForm_anticonc`, `smooth_sandwich_ptf_fooling` | `MZ13RegularPTFAndInvarianceCore.lean` | 753, 845, 857, 1592, 1830, 2172, 2307, 3112, 3306 | `#[]` (`PTF`, `Halfspace`); `Std` (theorems) |
| Thm. 24.2 (Erdős–Littlewood–Offord anti-concentration, critical-index halfspace regularity dichotomy, & degree-`d` DSTW regularity-tree potential decay) | `criticalIndex`, `littlewood_offord_anticonc`, `heavyCoords`, `criticalCutoff`, `halfspace_critical_index_regularity_dichotomy`, `RegTree.leafExpect`, `buildRegTree`, `poly_dstw_regularity_tree` | `MZ13DecisionTreeRegularityCore.lean` | 159, 296, 555, 630, 1180, 1387, 1416, 1538 | `Std` |
| Thm. 24.3 (Explicit `mzPRG` unconditionally fooling all halfspaces & `LTFGate`s, degree-`d` regular PTF fooling, `2`-wise/`3`-wise sharpness, & NW/`TC⁰`/ROBP bridges) | `kWiseBitGen_isKWiseIndep`, `mzSeedLen`, `mzPRG`, `mz13_prg_fools_regular_halfspaces`, `mz13_prg_fools_halfspaces`, `mz13_prg_fools_regular_poly_smooth`, `mz13_prg_fools_regular_ptfs`, `mz13_prg_fools_regular_ptfs_carbery_wright`, `mz13_prg_fools_majority`, `twoWise_fails_to_fool_halfspaces`, `threeWise_fails_to_fool_degree2_ptf`, `mz13_prg_fools_ltfGate`, `ltf_depth1_prg_vs_depth2_weight_barrier`, `depth1_ptf_prg_vs_depth3_tc0_prf_barrier`, `mz13_prg_not_distinguished_nw_halfspace`, `mz13_prg_not_distinguished_nw_ltfGate`, `nisan_zuckerman_robp_vs_meka_zuckerman_ptf_prg`, `ptf_pseudorandomness_mz13_atlas` | `MZ13PRGForPTFTheorem.lean`, `PTFPseudorandomnessMZ13Atlas.lean` | 919, 1029, 1047, 1747, 1861, 2212, 2290, 2321, 2407, 2626, 2750, 174, 185, 211, 346, 372, 418, 600 | `#[]` (`mzSeedLen`); `Std` (theorems) |

### Pillar 24 — Zuckerman (2007) Linear-Degree Dispersers & Max-Clique / Chromatic-Number Inapproximability (`Section 25`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 25.1 (Bipartite `(K, ε)`-dispersers, avoiding-set & one-sided extractor duality, Feige–Kilian clique covering, & FGLSS clique/coloring reductions) | `IsDisperser`, `isDisperser_iff_avoiding`, `isDisperser_iff_isOneSidedExtractor`, `extractor_isDisperser`, `IsProperColoring`, `IsKColorable`, `chromaticNum`, `PCPVerifier`, `zuckermanFGLSSGraph`, `zuck07_disperser_fglss_clique_gap`, `zuckermanColoringGraph`, `zuck07_disperser_chromatic_graph_gap` | `Zuck07DisperserAndFGLSSCore.lean` | 119, 136, 307, 328, 396, 400, 411, 639, 681, 815, 832, 904 | `#[]` (`IsProperColoring`, `IsKColorable`, `PCPVerifier`, `zuckermanFGLSSGraph`, `zuckermanColoringGraph`); `Std` (theorems) |
| Thm. 25.2 (Somewhere-random mixtures, `CondenserChain` composition, existential `O((log N)/ε)` & `O((log N)/u)` dispersers, & explicit `ZMod p` affine dispersers) | `IsSomewhereRandomSource`, `sr_source_mix_hits_event`, `sr_source_mix_support_ge`, `IsCondenser`, `CondenserChain`, `condenser_compose_iter`, `exists_disperser_of_counting_bound`, `zuck07_exists_linear_degree_disperser`, `zuck07_exists_high_error_linear_degree_disperser`, `explicitAffineDisperser`, `explicitAffineDisperserFin`, `affineDisperser_incidence_variance`, `zuck07_explicit_high_rate_disperser`, `zuck07_explicit_half_plus_gamma_disperser`, `zuck07_condenser_chain_to_explicit_disperser` | `Zuck07LinearDegreeCondenserCore.lean` | 95, 108, 149, 199, 365, 389, 490, 607, 732, 809, 818, 891, 1078, 1195, 1210 | `CF` (`explicitAffineDisperser`, `CondenserChain.nil`); `Std` (theorems) |
| Thm. 25.3 (`|V|^{1 - 2γ}` Max-Clique & Chromatic-Number gap amplification over `PCPGapInstance` / `ChromaticGapInstance`, sharpness, & Toeplitz/NW/`SuccinctPCP`/BIS bridges) | `PCPGapInstance`, `zuck07_max_clique_inapprox_of_disperser`, `zuck07_max_clique_gap_amplification`, `zuck07_max_clique_inapprox`, `zuck07_max_clique_concrete_witness`, `ChromaticGapInstance`, `pcpGap_to_chromaticGap`, `zuck07_chromatic_number_gap_amplification`, `zuck07_chromatic_number_inapprox`, `zuck07_trivial_approx_sharpness`, `toeplitzHash_isDisperser`, `disperser_yields_hard_truth_table`, `succinctPCP_disperser_fglss_clique_gap`, `zuck07_worstcase_vs_bis_random_indset_contrast`, `disperser_inapprox_zuckerman07_atlas` | `Zuck07MaxCliqueInapproxTheorem.lean`, `DisperserInapproxZuckerman07Atlas.lean` | 84, 222, 237, 323, 393, 460, 496, 641, 724, 852, 153, 247, 491, 543, 581 | `#[]` (`concreteYesPCPVerifier`, `concreteNoPCPVerifier`); `Std` (theorems) |

### Pillar 25 — O'Donnell–Servedio (2007) Monotone Decision-Tree Influence Bounds & Uniform-Distribution Learning (`Section 26`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---|---|
| Thm. 26.1 (`DecTree`, `simplify`, AM–GM `avgDepth ≤ log₂ s`, monotone `totalInf = ∑ f̂({i})`, & both `√s` and Theorem 2 `√(log₂ s)` influence bounds) | `DecTree`, `DecTree.simplify`, `dt_avgDepth_simplify_le_log2_leafSize`, `os07_monotone_dt_influence_le_two_sqrt_var_size`, `os07_monotone_dt_influence_le_sqrt_size`, `os07_monotone_dt_influence_le_two_sqrt_var_avgDepth`, `os07_monotone_dt_influence_le_sqrt_log2_size` | `OS07MonotoneDTInfluenceCore.lean` | 848, 908, 1394, 1424, 1528, 1719, 1805 | `#[]` (`DecTree`, `DecTree.eval`); `CF` (`DecTree.simplify`); `Std` (theorems) |
| Thm. 26.2 (Fourier `L₂` tail bounds, `L₁(T) ≤ s` & `s²/ε` heavy-coefficient concentration, reverse-order coupling OSSS inequality, & `Var(T)/log₂ s` high-influence variable) | `os07_monotone_dt_fourier_tail_log2`, `os07_monotone_dt_low_degree_approx_log2`, `dt_fourier_l1_le_leafSize`, `dt_heavy_fourier_approx`, `DecTree.coup`, `osss_inequality`, `os07_exists_high_influence_var`, `os07_monotone_exists_large_deg1_fourier` | `OS07FourierConcentrationDTCore.lean` | 199, 218, 312, 435, 469, 728, 770, 795 | `#[]` (`DecTree.coup`); `Std` (theorems) |
| Thm. 26.3 (Quasipolynomial `n^{O(√(log s)/ε)}` Fourier PAC learner & `2^{O((log s)²/ε)}`-leaf top-down OSSS learner under uniform `p = 1/2` [Theorem 1 `poly(n, s)` learner out of scope], `MAJ_{2k+1}`/`MAJ₃^{∘ h}`/`PARITY_n` sharpness, & `QueryDT` / Natural Proofs bridges) | `os07_low_degree_fourier_learner`, `SplitTree`, `os07_top_down_monotone_dt_learner`, `os07_majOdd_tight_sharpness`, `iterMaj3_totalInf`, `DecTree.toQueryDT`, `monotone_dt_query_lifting_bridge`, `monotone_dt_learning_os07_atlas` | `OS07MonotoneDTLearningTheorem.lean`, `MonotoneDTLearningOS07Atlas.lean` | 558, 621, 931, 1320, 1652, 103, 162, 292 | `#[]` (`SplitTree`, `DecTree.toQueryDT`); `Std` (theorems) |

### Pillar 26 — Mossel–O'Donnell–Oleszkiewicz (2010) Non-Linear Invariance Principle & Conditional Majority-Is-Stablest (`Section 27`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---|---|
| Thm. 27.1 (Finite-support `FinRV`/`Ensemble n`, `rademacherRV`/`discreteGauss3RV`/`stdBinomRV` CLT ensembles, general `(2, 4)`-hypercontractivity, & piecewise degree-`9` `C^4` clipping mollifiers) | `FinRV`, `IsStandardRV`, `rademacherRV`, `discreteGauss3RV`, `stdBinomRV`, `moo10_bonami_2_4_hypercontractivity`, `stdBinomRV_hypercontractive`, `smoothClipDistSq`, `smoothClipDistSq_hasTaylorBound4` | `MOO10HypercontractivityInvarianceCore.lean` | 510, 527, 1310, 1361, 1416, 1664, 1829, 2574, 2653 | `Std` |
| Thm. 27.2 (`3`rd-order `O_d(C_3 √τ)` & `4`th-order `O_d(C_4 τ)` non-linear Lindeberg invariance, Rademacher vs. `stdBinom` specialization, & `T_ρ` `[0, 1]`-contraction / truncation) | `hybridEnsemble`, `moo10_lindeberg_invariance_order3`, `moo10_lindeberg_invariance_order4`, `moo10_rademacher_vs_discreteGauss3_order4`, `moo10_rademacher_vs_stdBinom_order4` | `MOO10LowInfluenceGaussianInvarianceCore.lean` | 63, 235, 388, 505, 528 | `Std` |
| Thm. 27.3 (Unconditional MOO10 Noise-Stability Invariance Theorem, `Dictator` vs. `MAJ_3` vs. `PARITY_n` sharpness, conditional `moo10_majority_is_stablest_of_borell` over uninstantiated `BorellGaussianIsoperimetry`, & GKKRW/`TC⁰`/`AC⁰`/NW bridges) | `moo10_clip_distance_invariance_order3`, `moo10_noise_stability_invariance`, `moo10_noise_stability_invariance_stdBinom`, `dictator_strictly_beats_maj3`, `BorellGaussianIsoperimetry`, `moo10_majority_is_stablest_of_borell`, `moo10_majority_is_stablest_balanced_pm_of_borell`, `gkkrw_moo10_hypercontractivity_bridge`, `invariance_principle_moo10_atlas` | `MOO10NoiseStabilityInvarianceTheorem.lean`, `InvariancePrincipleMOO10Atlas.lean` | 493, 838, 940, 1234, 1303, 1321, 1425, 154, 344 | `Std` |

### Pillar 27 — Dinur–Friedgut–Kindler–O'Donnell (2007) Bounded-Function Fourier Tails (`Section 28`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 28.1 (Even-moment `(2, 2m)` hypercontractivity, degree-inductive low-influence large deviations, & bounded dichotomy) | `parseval`, `hypercontractive_degree_le_even`, `hypercontractive_two_to_four`, `condExpect_best_junta`, `dfkoMeanZeroParams`, `small_inf_deg_le_tail_lower_bound`, `dfko07_bounded_dichotomy`, `dfkoTailThreshold_deg_one_ge` | `DFKO07BoundedFourierTailCore.lean`, `DFKO07LowDegreeJuntaApproxCore.lean` | 525, 960, 1010, 1410, 1183, 2331, 2562, 2664 | `Std` |
| Thm. 28.2 (Dimension-free junta approximation, `72^{-(⌈256/δ⌉+2)}` degree-`1` exponential tail, sign-rounded Boolean juntas, & `k · 2^{k-1}` exact degree-`k` juntas) | `dfko07_bounded_tail_implies_junta_approx`, `dfko07_far_from_juntas_tail_lower_bound`, `dfko07_deg1_far_from_juntas_exp_tail`, `dfko07_boolean_tail_to_boolean_junta`, `nisan_szegedy_relevant_vars_le`, `dfko07_exact_degree_k_boolean_is_junta` | `DFKO07FourierTailJuntaTheorem.lean`, `DFKO07LowDegreeJuntaApproxCore.lean` | 111, 167, 180, 262, 329, 298 | `Std` |
| Thm. 28.3 (Unboundedness & `Tribes` sharpness witnesses and five cross-repository Fourier bridges) | `dfko07_boundedness_necessary`, `parityPrefixFn_tightness`, `andBoolFn_top_tail`, `dfko07_low_inf_tribes_tail_witness`, `gkkrw_kkl_vs_dfko07_indicator_bridge`, `raztal_ac0_l1_vs_dfko07_l2_bridge`, `dfko07_tail_implies_low_xor_rank_approx`, `nonnegative_juntas_vs_dfko07_fourier_juntas_bridge`, `ac0_parity_vs_dfko07_full_tail_bridge`, `bounded_fourier_tails_dfko07_grand_atlas` | `DFKO07FourierTailJuntaTheorem.lean`, `BoundedFourierTailsDFKO07Atlas.lean` | 447, 595, 676, 1193, 141, 254, 367, 392, 451, 545 | `Std` |

### Pillar 28 — Trevisan (2001) Nisan–Wigderson Strong Randomness Extractors (`Section 29`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 29.1 (`WeakDesign`, computable RRV weak designs, binary Johnson bound, concatenated RS+Hadamard codes, & advice-compression reconstruction) | `WeakDesign`, `weakDesign_of_isNWDesign`, `rrvWeakDesignTwo`, `rrvWeakDesignEps`, `binary_johnson_bound`, `explicitRSHadamardCode`, `trevisan_reconstruction_lemma`, `trevisan_strong_extractor_of_listDecodable` | `Trev01WeakDesignAndECCCore.lean`, `Trev01ReconstructionLemmaCore.lean` | 172, 209, 803, 836, 945, 1601, 1143, 1196 | `#[]` (`WeakDesign`); `Std` (theorems) |
| Thm. 29.2 (Generic & explicit `O(log²(n/ε))`-seed sublinear strong extractors and concrete non-vacuity witnesses) | `trevisan01_generic_strong_extractor`, `trevisanSeedLen`, `trevisanExplicitExt`, `trevisan01_explicit_poly_seed_extractor`, `trevisan01_explicit_low_loss_extractor`, `trevisan01_explicit_polyNW_extractor`, `trevisan01_concrete_sublinear_witness`, `trevisan01_concrete_polyNW_witness` | `Trev01NWExtractorTheorem.lean` | 84, 149, 200, 212, 266, 319, 539, 560 | `#[]` (`trevisanSeedLen`); `Std` (theorems) |
| Thm. 29.3 (Black-box extractor `↔` PRG equivalence, `d = 0` impossibility, Radhakrishnan–Ta-Shma seed lower bound, & Toeplitz/ROBP/NW/Natural-Proofs bridges) | `blackBoxPRG_to_strong_extractor`, `strong_extractor_implies_few_broken_truth_tables`, `trevisan01_extractor_vs_prg_blackbox_equivalence`, `deterministic_extractor_impossible`, `rts_seed_length_lower_bound`, `rts_seed_length_log_lower_bound`, `blockSource_marginal_trevisan_strong_extract`, `trevisan_explicit_fools_all_robp`, `polyNWDesign_unified_bridge`, `extractor_hits_large_truthTableProperty`, `trevisan01_nw_extractor_atlas_capstone` | `Trev01NWExtractorTheorem.lean`, `ExtractorFromPRGTrevisan01Atlas.lean` | 384, 419, 516, 585, 728, 904, 181, 206, 239, 317, 398 | `Std` |

### Pillar 29 — Fortnow–Santhanam–Williams (2009) Fixed-Polynomial Circuit Bounds (`Section 30`)

| Paper Item | Lean Identifier | Module | Line | Axioms |
|---|---|---|---:|---|
| Thm. 30.1 (Zero-axiom unconditional strict hierarchy `SIZE(n^k) ⊊ SIZE(n^{k+1})`, `SAT` witness-circuit `O(M^{k+1})` synthesis, & fixed-polynomial `Π₂ ↔ Σ₂` Karp–Lipton collapse) | `sat_witness_circuit_size_bound`, `fixed_poly_karp_lipton_pi2_to_sigma2`, `strict_circuit_size_hierarchy`, `fsw09_circuit_size_strict_hierarchy` | `FSW09FixedPolyCircuitCore.lean`, `FSW09WinWinCircuitCollapseCore.lean`, `FSW09FixedPolyLowerBoundsTheorem.lean` | 2255, 2293, 349, 49 | `#[]` (zero axioms!) |
| Thm. 30.2 (Abstract `FSW09ComplexityWorld` win-wins, relativized oracle contrast, & clean Karp–Lipton bridge; vacuous `concreteFSW09World` / `fsw09_concrete_world_instantiation` and all six unclocked `InPoly*` wrappers at `Atlas:81–161, 212–244` strictly excluded) | `FSW09ComplexityWorld`, `fsw09_s2p_and_sigma2_cap_pi2_fixed_poly_lb`, `fsw09_np_fixed_poly_from_uniform_sep`, `fsw09_p_np_vs_ma1_fixed_poly_lb`, `relativized_oracle_counting_lb`, `fsw09_fixed_poly_oracle_contrast`, `bridge_constructive_karp_lipton_and_fsw09` | `FSW09WinWinCircuitCollapseCore.lean`, `FSW09FixedPolyLowerBoundsTheorem.lean`, `FixedPolyCircuitBoundsFSW09Atlas.lean` | 380, 68, 81, 112, 382, 531, 170 | `#[]` (core theorems); `Std` (`bridge_constructive_karp_lipton_and_fsw09`) |

*(67 of 112 modules are 100% computable, including `BIW06ThreeSourceCondenserCore.lean`, `BIW06FewSourceExtractorTheorem.lean`, `MultiSourceExtractorBIW06Atlas.lean`, all four `BFS09` modules, `PTFPseudorandomnessMZ13Atlas.lean`, `Zuck07LinearDegreeCondenserCore.lean`, `MonotoneDTLearningOS07Atlas.lean`, `InvariancePrincipleMOO10Atlas.lean`, `BoundedFourierTailsDFKO07Atlas.lean`, `Trev01WeakDesignAndECCCore.lean`, `Trev01NWExtractorTheorem.lean`, `ExtractorFromPRGTrevisan01Atlas.lean`, and all four `FSW09` modules, bringing the 112-module `noncomputable` total to `272`.)*

## 3. Complete Inventory of the 272 `noncomputable` Declarations

### Baseline 12 Modules (`12` declarations)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 1 | `ImpagliazzoLevinFiveWorlds.lean` | `instDecidableIlGoodTriple` | 322 | `private` | `Classical.propDecidable` for existential preimage predicate `ilGoodTriple` |
| 2 | `ImpagliazzoLevinFiveWorlds.lean` | `ilGoodHitCount` | 451 | public | Counts `(kG, kH, tail₁)` triples via `instDecidableIlGoodTriple` |
| 3 | `ImpagliazzoLevinFiveWorlds.lean` | `ilInvAlg` | 1531 | public | Extracts `(coinC, coinK)` via `.choose` while `run := ilInvRun` is computable |
| 4 | `BogdanovTrevisanAMDerandCore.lean` | `amWitnessSlots` | 1424 | `private` | Packs parallel `AM/poly` witness slots via `Classical.choose` |
| 5 | `BogdanovTrevisanAMDerandCore.lean` | `ip2BestW` | 2121 | public | Selects optimal unbounded `IP[2]` prover response (`argmaxBy`) |
| 6 | `BogdanovTrevisanReductionCore.lean` | `btHonestSlot` | 2916 | public | Honest `IP[2]` prover chooses `NP` witness for YES query via `Classical.choose` |
| 7 | `BogdanovTrevisanReductionCore.lean` | `btHonestW` | 3005 | public | Honest `IP[2]` prover witness vector over matrix queries |
| 8 | `BogdanovTrevisanBlackBoxBarrier.lean` | `gsPackWitness` | 314 | `private` | Goldwasser–Sipser prover packs hashed preimages via `Classical.choose` |
| 9 | `HiraharaNonBlackBoxGapKt.lean` | `nwAmpConst` | 1215 | `private` | `Classical.choose` of constant `cF` from `hasBMKtBound_comp_bmPoly bmPolyTimeFn_nwAmpCoreW` |
| 10 | `HiraharaNonBlackBoxGapKt.lean` | `nwAmpN` | 1224 | public | NW prime lower-bound parameter referencing `nwAmpConst` |
| 11 | `HiraharaNonBlackBoxGapKt.lean` | `nwAmpPrime` | 1228 | public | Prime field order `rsPrime (nwAmpN n s)` referencing `nwAmpN` |
| 12 | `HiraharaNonBlackBoxGapKt.lean` | `nwAmpK` | 1232 | public | XOR repetition count `66 * (bitWidth (nwAmpPrime n s) + 6)` |

### Added 20 Modules (`25` declarations; IPZ and Razborov have `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 13–16 | `KolmogorovRandomStringsCore.lean` | `rkGapBool`, `rkBool`, `rkHalfBool`, `rksGapBool` | 723, 727, 731, 735 | public | Classical Boolean indicators of undecidable `R_{K,c}`, `R_K`, `R_{K,half}`, `R_{KS,c}` (`R_{Kt,c}` uses computable `decideInRKt_c`) |
| 17–19 | `ABKMRGeneratorDistinguisherFromRK.lean` | `rk1FinPred`, `rks1FinPred`, `rkHalfFinPred` | 172, 180, 184 | public | Fixed-length `Fin m → Bool` wrappers over `rkGapBool`, `rksGapBool`, `rkHalfBool` |
| 20 | `ABKMRPSPACEAndNEXPInRK.lean` | `badPrefixesHalf` | 123 | public | Enumerates bad `R_{K,half}` extension prefixes via classical `rkHalfBool` |
| 21–26 | `PichBoundedArithCircuitLBCore.lean` | `hybMass`, `genMass`, `unifMass`, `seedCard`, `adv`, `agreeMass` | 255, 260, 264, 268, 598, 602 | public | Real-valued (`ℝ`) finite probability mass and distinguishing advantage functions |
| 27–33 | `PichBoundedArithCircuitLBCore.lean` | `BFormula.juntaFormula`, `merge`, `mergeEquiv`, `sharedCoords`, `blockFn`, `reconSubst`, `reconFormula` | 218, 446, 482, 503, 524, 546, 553 | public | Finite-set NW coordinate-merging and junta/reconstruction De Morgan formula builders |
| 34–35 | `PichBoundedArithCircuitLBCore.lean` | `polyOf`, `polyDesign` | 718, 757 | public | Mathlib `Polynomial` (`R[X]`) evaluation and polynomial NW design constructors |
| 36–37 | `PudlakCryptographicAndOracleSeparations.lean` | `owfLang`, `owfPair` | 101, 162 | public | Classical membership indicator for `∃ x, F.f x = y ∧ F.B x = b` and derived disjoint `NP` pair |

### Pillars 10–15 (`33` declarations; Cook–Krajíček07, FK09, `OD04MonotoneNPAmplificationTheorem`, and `NPHardnessAmpODonnell04Atlas` have `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 38–46 | `FR96GapPCertificateCore.lean` | `GapFunc.evalPoly`, `newmanBasePoly`, `newmanSqPoly`, `newmanNumPoly`, `newmanDenPoly`, `newmanSignRat`, `newmanInd1`, `newmanInd0`, `newmanInd` | 1012, 1100, 1121, 1144, 1149, 1358, 1362, 1366, 1371 | public | Mathlib `Polynomial ℤ` and rational (`ℚ`) Newman sign/indicator helper definitions |
| 47–51 | `FR96RationalSymPolyClosureCore.lean` | `fr96CommonDen`, `fr96CommonDenTwo`, `fr96RationalEval`, `fr96ClearedGapVal`, `fr96ClearedGapValTwo` | 259, 264, 269, 275, 282 | public | Rational evaluation and common-denominator clearing helpers (all `GapFunc` compilers are computable) |
| 52–53 | `BFNWLowDegreeExtensionCore.lean` | `selFactorPoly`, `linePoly` | 222, 244 | public | Mathlib `(ZMod p)[X]` univariate line-restriction polynomial constructors |
| 54–56 | `JerabekAPC1FactoringAndSqrtWitness.lean` | `standardDWPHPSelector`, `modSqrtWitnessOfFactor`, `oddDivisorWitnessOfModSqrt` | 356, 621, 649 | public | Classical `DWPHPSelector` existence witness and selector-parameterized `MODSQRT ↔ FACT` witnesses |
| 57–66 | `OD04NoiseStabilityCore.lean` | `uniformExpect`, `fourierCoeff`, `influence`, `totalInfluence`, `noiseKernel`, `noiseOp`, `noiseStab`, `restrictedMean`, `expBias`, `expBiasSq` | 130, 319, 461, 465, 715, 719, 723, 934, 939, 944 | public | Real-valued (`ℝ`) Boolean hypercube expectation, Walsh–Fourier coefficients, influences, Bonami–Beckner noise operator/stability, and restriction expected bias |
| 67–70 | `OD04HardcoreAmplificationCore.lean` | `funcBias`, `tupleWeight`, `hybridCorr`, `easyBitWeight` | 688, 702, 760, 1130 | public | Real-valued (`ℝ`) bias, hybrid-coupling tuple weights, correlation, and easy-bit weight sums |

### Pillars 16–20 (`70` declarations; `ListDecodingPRGSTV01Atlas`, `FS04ProbabilisticAdviceMachineCore`, `ProbabilisticHierarchyFS04Atlas`, `GUV09UnbalancedExpanderCore`, `ParvareshVardyExtractorGUV09Atlas`, `IW01UniformAvgCaseDerandCore`, `IW01BPPNeqExpSubexpSimTheorem`, and `UniformDerandIW01Atlas` have `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 71–81 | `STV01ReedSolomonListDecodingCore.lean` | `rsAgreeSet`, `rsAgreeCount`, `bivariateEval`, `polyOfWeightedCoeffs`, `interpEvalMap`, `iterDerivY`, `shiftHom`, `shiftBivariate`, `henselPoly`, `henselEvalZero`, `polyOfGridCoeffs` | 79, 83, 251, 323, 392, 1017, 1170, 1205, 1233, 1329, 2385 | public | Mathlib `F[X]` / `Polynomial F[X]` evaluation, weighted bivariate interpolation, formal `Y`-derivatives, shift homomorphisms, and Hensel lifting polynomials (all `FGate` circuit evaluators and `gaussJordanKernel` are computable) |
| 82–100 | `STV01ReedMullerLocalListDecCore.lean` | `lineRestrict`, `quadCurveRestrict`, `ldeMvPoly`, `polyOfFinCoeffs`, `rsListOnLine`, `stv01ListDisambigDecode`, `scalePoly`, `polyOfExpsListCoeffs`, `sudanLinePoly`, `stv01HenselFromVals`, `stv01HenselLineDecode`, `rmLagrangeWeight`, `rmLineCorrect`, `stv01LocalDecoder`, `STV01OracleDecoder.eval`, `stv01DecoderEval`, `basisBivMonomial`, `subcubeLagrangeFactor`, `ldeH` | 104, 109, 231, 784, 816, 836, 868, 1098, 1112, 1218, 1229, 1610, 1614, 1744, 1993, 2056, 2082, 2508, 2516 | 18 public + 1 `private` (`basisBivMonomial`) | `MvPolynomial` line/curve restrictions, Reed–Muller Hensel/Lagrange local list decoders, and packed `(2^r)^m` subcube low-degree extension `ldeH` |
| 101–105 | `STV01HardnessAmpAndPRGTheorem.lean` | `stv01Enc`, `emitGLBit`, `emitGLOracleReg`, `emitGLOracleReg.go`, `emitAllQueryRegs` | 1026, 2638, 2692, 2695, 2824 | public | `ldeH` concatenated Hadamard encoding and Goldreich–Levin `B2Circuit` wire emitters (`compileFGates` and `majorityZMod` are computable) |
| 106–111 | `IK10MomentMethodChernoffCore.lean` | `unifProbDist`, `diracProbDist`, `mapProbDist`, `probEvent`, `expect`, `klDiv` | 111, 119, 125, 139, 144, 769 | public | Real-valued (`ℝ`) finite probability distributions, expectation, event mass, and binary KL divergence |
| 112 | `IK10ReadOnceKWiseConcentrationCore.lean` | `hypergeomDist` | 752 | public | Uniform `ProbDist (HypergeomSample N n)` over `ℝ` |
| 113–118 | `IK10ConstructiveConcentrationTheorem.lean` | `prefixMatches`, `ik10DistNum`, `ik10DistMass`, `ik10DistPessEst`, `probDistOfRatDist`, `zmodDensity` | 421, 432, 438, 444, 799, 830 | public | Real-valued conditional-distribution pessimistic estimator and `ZMod p` density helpers (whereas `ik10PessEst` at L124 and `ik10DetRound` at L346 over `ℚ` are 100% computable) |
| 119–120 | `ConstructiveConcentrationIK10Atlas.lean` | `edgeSeqUnifDist`, `kcnfUnifDist` | 315, 321 | public | Uniform `ProbDist` wrappers for random edge sequences and random `k`-CNFs |
| 121–127 | `FS04DelayedDiagonalizationCore.lean` | `adviceStepSlice`, `adviceStepAdvice`, `adviceStepLang`, `fs04TreeDiagAdvice`, `fs04TreeDiagLang`, `fs04TreeDiagAdviceRP`, `fs04TreeDiagLangRP` | 400, 434, 441, 1326, 1356, 1706, 1736 | public | Classical non-uniform `1`-bit / `(a+1)`-bit advice functions and target diagonal languages for `BPTIME/1`, `BPTIME/(a+1)`, and `RTIME/1` (all probabilistic machines `promiseDiagMachine`, `adviceStepDiagMachine`, and `fs04TreeDiagMachine` are computable) |
| 128–129 | `FS04BPTIMEHierarchyTheorem.lean` | `fs04TreeDiagAdviceZPP`, `fs04TreeDiagLangZPP` | 889, 917 | public | Classical non-uniform `1`-bit advice and target language for `ZPTIME/1` (all `FS04ConcreteProg` evaluators and `concreteProbModel` are computable) |
| 130–136 | `GUV09ParvareshVardyCodeCore.lean` | `msgToPoly`, `pvCoord`, `pvNeighbor`, `boxToPolyFamily`, `evalPolyFamily`, `substPV`, `liftToAdjoinRoot` | 145, 358, 425, 451, 457, 506, 672 | public | Mathlib `Polynomial F` / `Polynomial (AdjoinRoot E)` Parvaresh–Vardy power-residue coordinates, bivariate interpolation evaluators, and extension-field lifts |
| 137 | `GUV09CondenserAndExtractorTheorem.lean` | `pvBinaryCondenserOfField` | 569 | public | Bitstring wrapper around `pvNeighbor` via `Fintype.equivOfCardEq` over `GaloisField 2 r` (all `GUV09UnbalancedExpanderCore` and `ParvareshVardyExtractorGUV09Atlas` declarations are computable) |
| 138–140 | `IW01DownwardSelfRedLearningCore.lean` | `fieldMajority`, `maj11Field`, `ampFieldCorrect` | 269, 508, 514 | public | Classical `ZMod p` strict-majority selector (`Classical.choose` when a `> k/2` majority exists) and two-stage `11`-way / `2t`-way amplified LDE self-correctors (all `IW01UniformAvgCaseDerandCore`, `IW01BPPNeqExpSubexpSimTheorem`, and `UniformDerandIW01Atlas` declarations are computable) |

### Pillars 21–26 (`99` declarations; `BIW06ThreeSourceCondenserCore`, `BIW06FewSourceExtractorTheorem`, `MultiSourceExtractorBIW06Atlas`, all four `BFS09` modules, `PTFPseudorandomnessMZ13Atlas`, `Zuck07LinearDegreeCondenserCore`, `MonotoneDTLearningOS07Atlas`, and `InvariancePrincipleMOO10Atlas` have `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 141–142 | `BIW06SumProductAndAdditiveEnergyCore.lean` | `zmodAddChar`, `zmodDFT` | 396, 516 | public | Complex additive character `exp(2πi x/p)` and discrete Fourier transform on `ZMod p` (all `BIW06ThreeSourceCondenserCore`, `BIW06FewSourceExtractorTheorem`, and `MultiSourceExtractorBIW06Atlas` declarations are computable) |
| 143–159 | `MZ13RegularPTFAndInvarianceCore.lean` | `PTF.eval`, `Halfspace.eval`, `Halfspace.toPTF`, `septicRamp`, `septicRamp1`, `septicRamp2`, `septicRamp3`, `smoothStep`, `smoothStep1`, `smoothStep2`, `smoothStep3`, `smoothBump`, `smoothBump1`, `smoothBump2`, `smoothBump3`, `smoothStepTest`, `smoothBumpTest` | 852, 872, 881, 1592, 1598, 1604, 1610, 1830, 1834, 1838, 1842, 1890, 1894, 1898, 1902, 1978, 1988 | public | Real-threshold `PTF`/`Halfspace` evaluators (`Classical.dec` on `ℝ`) and piecewise degree-`7` `C^3`-Lipschitz smooth-step / bump test functions |
| 160–166 | `MZ13DecisionTreeRegularityCore.lean` | `sortAbsDescPerm`, `criticalIndex`, `criticalIndexOf`, `heavyCoords`, `criticalCutoff`, `RegTree.leafExpect`, `buildRegTree` | 86, 159, 186, 555, 630, 1387, 1416 | public | Real magnitude-sorting permutation, `Nat.find` critical index, heavy-coordinate sets, critical-index cutoff `K(τ, ε)`, and DSTW regularity-tree constructors |
| 167–180 | `MZ13PRGForPTFTheorem.lean` | `bitsFinEquiv`, `linearBucketHash`, `fintypeGaloisFieldTwo`, `gfEquivFin`, `gfBit`, `seedToPolyEquiv`, `kWiseBitGen`, `mzSeedEquiv`, `mzPRG`, `mzDist`, `mzBucketDist`, `condBucketsResampled`, `mzHalfspaceTau`, `mzHalfspaceHashBits` | 241, 247, 829, 839, 844, 900, 910, 1034, 1047, 1054, 1058, 1369, 1844, 1849 | public | `Fintype.equivOfCardEq` / `GaloisField 2 m` bit-seed bijections, `mzPRG` bucket generator and conditioned bucket distributions, and real-parameterized halfspace cutoffs `τ(ε)` / `t(ε)` (all `PTFPseudorandomnessMZ13Atlas` declarations are computable) |
| 181 | `Zuck07DisperserAndFGLSSCore.lean` | `chromaticNum` | 411 | public | Classical `Nat.find` minimum proper-coloring number on finite `SimpleGraph V` (all `zuckermanFGLSSGraph`, `zuckermanColoringGraph`, and `Zuck07LinearDegreeCondenserCore` declarations are computable) |
| 182 | `Zuck07MaxCliqueInapproxTheorem.lean` | `pcpGap_to_chromaticGap` | 496 | public | Packages clique-coverable `PCPGapInstance` complement graph as a `ChromaticGapInstance` via classical `chromaticNum` |
| 183–188 | `DisperserInapproxZuckerman07Atlas.lean` | `toeplitzEqX`, `toeplitzEqS`, `toeplitzEqY`, `toeplitzStrongBipartite`, `succinctPCP_to_pcpVerifier`, `succinctPCP_to_pcpGapInstance` | 114, 118, 124, 133, 351, 418 | 3 public + 3 `private` (`toeplitzEqX/S/Y`) | `Fintype.equivFin` bit-tuple bijections for Toeplitz strong bipartite dispersers and `SuccinctPCP → PCPGapInstance` adapters |
| 189–196 | `OS07MonotoneDTInfluenceCore.lean` | `unifExpect`, `acceptProb`, `fourierCoeff`, `variance`, `coordInf`, `totalInf`, `DecTree.avgDepth`, `DecTree.revealProb` | 85, 89, 365, 369, 624, 628, 876, 885 | public | Real-valued (`ℝ`) uniform expectations, Fourier coefficients, coordinate/total influences, average path depth, and coordinate reveal probabilities (`DecTree.eval`, `DecTree.simplify`, and `DecTree.restrictTree` are computable) |
| 197–203 | `OS07FourierConcentrationDTCore.lean` | `fourierWeightAbove`, `fourierTrunc`, `signHyp`, `disagreeProb`, `fourierL1`, `heavySet`, `unifExpect2` | 59, 64, 73, 77, 262, 266, 463 | public | Real-valued (`ℝ`) Fourier tail weight, spectral `L₁` norm, heavy-coefficient filter, sign threshold hypothesis, and coupled two-sample expectation (`DecTree.coup` is computable) |
| 204–211 | `OS07MonotoneDTLearningTheorem.lean` | `sampleExpect`, `sampleProb`, `empFourier`, `empHyp`, `SplitTree.toDecTree`, `SplitTree.condVar`, `SplitTree.expandRound`, `SplitTree.runRounds` | 72, 76, 80, 432, 644, 650, 657, 665 | public | Real-valued empirical Fourier sample expectations and top-down OSSS `SplitTree` variance-drop constructors (`SplitTree`, `fullTree`, `iterMaj3Tree`, and `MonotoneDTLearningOS07Atlas` are computable) |
| 212–228 | `MOO10HypercontractivityInvarianceCore.lean` | `rademacherRV`, `rademacherEnsemble`, `discreteGauss3RV`, `discreteGauss3Ensemble`, `stdBinomRV`, `stdBinomEnsemble`, `avgLinearPoly`, `smoothSqPos`, `smoothSqPosD1`, `smoothSqPosD2`, `smoothSqPosD3`, `smoothSqPosD4`, `smoothClipDistSq`, `smoothClipDistSqD1`, `smoothClipDistSqD2`, `smoothClipDistSqD3`, `smoothClipDistSqD4` | 1310, 1321, 1361, 1372, 1416, 1431, 1446, 2324, 2328, 2332, 2336, 2340, 2574, 2578, 2582, 2586, 2590 | public | Real-valued (`ℝ`) Rademacher, `{-√3, 0, +√3}`, and standardized binomial CLT `FinRV` ensembles plus piecewise degree-`9` `C^4` smooth-clipping mollifiers and `1`st–`4`th derivatives |
| 229–233 | `MOO10LowInfluenceGaussianInvarianceCore.lean` | `expectBool`, `fourierCoeff`, `noiseKernel`, `noiseOp`, `noiseStab` | 558, 588, 704, 752, 806 | public | Real-valued (`ℝ`) Boolean hypercube expectation, Fourier coefficients, Bonami–Beckner Markov noise kernel/operator, and noise stability |
| 234–239 | `MOO10NoiseStabilityInvarianceTheorem.lean` | `dictator01`, `maj3PM`, `maj3_01`, `maj3Poly`, `borellBalancedStabPM`, `borellBalancedStab01` | 975, 978, 983, 1076, 1275, 1279 | public | Real-valued `{0, 1}`/`{±1}` Dictator and `MAJ_3` witnesses plus `(2/π) arcsin ρ` Borell Gaussian halfspace stability expressions (`InvariancePrincipleMOO10Atlas` is 100% computable) |

### Pillars 27–29 (`33` declarations; `BoundedFourierTailsDFKO07Atlas`, `Trev01WeakDesignAndECCCore`, `Trev01NWExtractorTheorem`, `ExtractorFromPRGTrevisan01Atlas`, and all four `FSW09` modules have `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 240–251 | `DFKO07BoundedFourierTailCore.lean` | `unifExpect`, `prob`, `l2NormSq`, `l2DistSq`, `variance`, `fourierHat`, `lowDeg`, `fourierTail`, `coordDeriv`, `coordInf`, `totalInf`, `condExpect` | 66, 70, 75, 79, 83, 389, 579, 583, 718, 723, 727, 1249 | public | Real-valued (`ℝ`) uniform hypercube expectation, Fourier coefficients, degree truncation, tails, influences, and conditional expectation |
| 252–261 | `DFKO07LowDegreeJuntaApproxCore.lean` | `heavyCoords`, `relevantCoords`, `subsetSplitEquiv`, `degOneBlocks`, `dfkoMeanZeroParams`, `dfkoNormTheta`, `dfkoNormBeta`, `dfkoJuntaTau`, `dfkoJuntaSize`, `dfkoTailThreshold` | 112, 159, 379, 804, 1183, 1199, 1204, 2341, 2347, 2351 | public | Classical heavy/relevant coordinate sets, subset-split equivalences, and recursive dimension-free DFKO07 tail/junta thresholds |
| 262–265 | `DFKO07FourierTailJuntaTheorem.lean` | `dfkoMainThreshold`, `dfkoMainJuntaSize`, `signRound`, `normLinearSum` | 69, 73, 222, 308 | public | Main DFKO07 thresholds, `{±1}` sign rounder, and normalized linear-sum sharpness witness (`BoundedFourierTailsDFKO07Atlas` is 100% computable) |
| 266–272 | `Trev01ReconstructionLemmaCore.lean` | `designCoordEquiv`, `seedSplitEquiv`, `recombineSeed`, `projectToInter`, `extendFromInter`, `extractAdvice`, `advicePredictorWord` | 965, 977, 984, 1013, 1022, 1088, 1096 | public | Classical `Fintype.equivFin` seed-partition equivalences and next-bit advice predictor maps (`Trev01WeakDesignAndECCCore`, `Trev01NWExtractorTheorem`, `ExtractorFromPRGTrevisan01Atlas`, and all four `FSW09` modules are 100% computable) |
