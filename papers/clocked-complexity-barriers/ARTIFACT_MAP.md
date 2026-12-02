# Artifact Map for `clocked-complexity-barriers` (v3)

This document maps every numbered Definition, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `78b7ac602be5a29e25ec366b43977247794e56bf`, Lean `v4.34.0`).

All 63 modules were audited in a single environment-wide pass of `Lean.collectAxioms` and `!Lean.isNoncomputable` over prebuilt `.olean` files (`loadExts := true`), with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`). All 63 source files are byte-identical between the pinned commit and the audited build. A second pass audited 139 headline declarations of the 28 new modules: 130 depend on `[propext, Classical.choice, Quot.sound]`, and 9 (`MultiTapeTM`, `MultiTapeTM.IsOblivious`, `ffProtocolCheck`, `ROBP`, `formula_kw_partition`, `CoverSystem`, `escapeMat`, `Depth3Circuit`, `rwFormulaSize_le`) are choice-free.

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
| **Total** | **63** | **141,795** | **24,872** | **13,770** | **6,083** | **19,285** | **5,587** | **24,804** | **68** | **18** | **21** | **452,622,408** |

Totals: 19,285 / 24,872 choice-free (77.5%), 24,804 computable (99.73%), 6,083 zero-axiom (24.5%), 47 / 63 modules fully computable, 452,622,408 bytes (431.65 MiB) of compiled `.olean`. Per-module counts for the 28 new modules:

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

All 63 modules have zero references to legacy `InPoly*` abstractions (`AvoidBootstrapSpec` in `NearMaxCircuitAndLinearBounds` is excluded), and none of the 28 new modules references the excluded Babai--Fortnow--Nisan--Wigderson modules. The 68 `noncomputable` declarations (53 exported, 15 private) are:

- **Pillars 1--6 (35):** `UniformEPrMANearMaxBounds` (1: `polyExpPRG_of_hard_table_and_reconstruction` L2308); `MachineAlgebrizationBarrier` (2 exported: `neqSepOracle` L1562, `sepAlgOracle` L2428; 5 private stage helpers `neqStageStep` L1533, `neqStageState` L1555, `sepStageParams` L2138, `sepStageStep` L2392, `sepStageState` L2419); `AffineRelativizationBarrier` (2 exported: `symSepBoolOracle` L1915, `symSepOracle` L1922; 6 private stage helpers `symEvenParams` L860, `symOddParams` L1549, `symSepEvenStep` L1813, `symSepOddStep` L1840, `symSepStageStep` L1865, `symSepStageState` L1909); `AlgebraicNaturalProofsCore` (14 exported: `expToFinsupp` L399, `coeffVec` L423, `polyOfCoeffVec` L428, six `*.toMvPoly` interpreters for `ArithCirc`, `ArithDAG`, `Depth3ProdGate`, `LinearForm`, `Depth3SPS`, and `SetMultilinearCirc`, `partitionMatrix` L2178, `iterPDeriv` L2195, `diagProdPoly` L2513, `blockPartitionMatrix` L2741, `blockInnerProdPoly` L2904; 2 private `linearFormLeftHalf` L2785, `linearFormRightHalf` L2789); `AlgebraicNaturalProofsBarrier` (3: `setMultilinearRank_algNaturalProof` L89, `algNonZeroSet` L292, `algZeroSet` L298).
- **Pillars 7--13 (33):** `PippengerFischerObliviousTMCore` (1: `compileOCP` L793); `RandomSelfReducibilityCore` (5: `polyLineRestriction` L881, private `permLinePoly` L983, `litArith` L1076, `clauseArith` L1080, `threeCNFArith` L1084); `NisanZuckermanRLVsSpacePRG` (10: `nzStagePrime` L2469, `nzStageP` L2488, `nzStageSeedLen` L2505, `nzStage` L2519, `towerSeedLen` L3015, `towerOutLen` L3020, `nzTower` L3042, `nzPRGSeedLen` L3175, `nzPRG` L3180, `detEnumPRG` L3258); `RazborovApproxBarrierVsMonotoneEscape` (2: `unifOn` L262, `upModel` L872); `MethodOfApproximationsBarrierAtlas` (1: `rho` L73); `RazborovMatrixMeasureCore` (2: `maxLitRank` L984, `maxPosLitRank` L990); `RazborovMonotoneMatrixRankLB` (4: `CoverSystem.monoFn` L95, `escapeVarEquiv` L187, `escapeCoverSystem` L243, `monoEscapeFn` L255); `NOFThresholdSimulationCore` (1: `discOf` L234); `KrauseWaackVariationRankCore` (1: `signRank` L227); `KrauseWaackSymBottomGateCore` (4: `Depth2THRSymCircuit.eval` L592, `Depth2THRLitSymCircuit.eval` L609, `Depth2THRNearlySymCircuit.eval` L670, `Depth2THRModCircuit.eval` L700); `KrauseWaackExpDepth2LowerBounds` (2: private `forsterPotential` L348, `disjTHRLitSymCircuit` L2203).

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

*Authored by an AI agent acting on joshlf's behalf.*
