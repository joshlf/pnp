# Artifact Map for `clocked-complexity-barriers` (v2)

This document maps every numbered Definition, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `39d4974`, Lean `v4.34.0`).

All 35 primary modules were audited directly via `Lean.collectAxioms` and `!Lean.isNoncomputable` with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | NC |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `BinarySATCodec{Core,Forward,Reverse,Bridge}` | 4 | 13,561 | 2,663 | 864 | 353 | 2,322 | 341 | 2,663 | 0 |
| `UniformOMCollapse{Core,Lattice,}` | 3 | 9,410 | 2,003 | 688 | 199 | 1,347 | 656 | 2,003 | 0 |
| `NearMaxCircuitAndLinearBounds` | 1 | 9,498 | 1,401 | 925 | 413 | 1,321 | 80 | 1,401 | 0 |
| `UniformEPrMANearMax{VM,Core,Shamir,Check,Kannan,Synth,Bounds}` | 7 | 19,469 | 3,280 | 1,800 | 979 | 2,847 | 433 | 3,279 | 1 |
| `ClockedAlternation{Core,Hierarchy,Evaluators,PureTables,CookLevin,CookLevinCompiler,SelfReduce,Sigma3,Kannan}` | 9 | 30,125 | 4,785 | 2,028 | 941 | 4,300 | 485 | 4,785 | 0 |
| `ClockedGST{RefuterCore,TableauEmitter,ListRefuter,Refuter}` | 4 | 10,718 | 2,219 | 1,195 | 554 | 1,628 | 591 | 2,219 | 0 |
| `MachineAlgebrization{Core,Barrier}` | 2 | 6,934 | 1,627 | 1,118 | 613 | 1,112 | 515 | 1,620 | 7 |
| `AffineRelativization{Core,Barrier}` + `AffineOracleMachines` | 3 | 7,274 | 962 | 348 | 186 | 699 | 263 | 954 | 8 |
| `AlgebraicNaturalProofs{Core,Barrier}` | 2 | 3,764 | 874 | 621 | 360 | 603 | 271 | 855 | 19 |
| **Total** | **35** | **110,753** | **19,814** | **9,587** | **4,598** | **16,179** | **3,635** | **19,779** | **35** |

All 35 modules have zero references to legacy `InPoly*` abstractions (`AvoidBootstrapSpec` in `NearMaxCircuitAndLinearBounds` is excluded). The 35 `noncomputable` declarations comprise 22 exported and 13 private definitions across `UniformEPrMANearMaxBounds` (`1` exported: `polyExpPRG_of_hard_table_and_reconstruction`), `MachineAlgebrizationBarrier` (`2` exported: `sepAlgOracle`, `neqSepOracle`, plus `5` private stage helpers), `AffineRelativizationBarrier` (`2` exported: `symSepBoolOracle`, `symSepOracle`, plus `6` private stage helpers), `AlgebraicNaturalProofsCore` (`14` exported polynomial/matrix definitions plus `2` private linear-form helpers), and `AlgebraicNaturalProofsBarrier` (`3` exported: `setMultilinearRank_algNaturalProof`, `algNonZeroSet`, `algZeroSet`).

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
| Thm. 4.4 (Clocked alternation hierarchy & constructive Kannan ladder) | `PNP/ClockedAlternationSigma3.lean`, `PNP/ClockedAlternationKannan.lean` | `inBM_sigma3_circuit_lower_bound`, `inBM_s2p_kannan_circuit_lower_bound`, `inBM_o2p_kannan_double_neg_dichotomy`, `constructive_inBM_sigma2_kannan_io`, `constructive_inBM_sigma2_advice1_kannan` | L2182 / L1021, L1009, L2336, L2353 | `[propext, Classical.choice, Quot.sound]` |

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
