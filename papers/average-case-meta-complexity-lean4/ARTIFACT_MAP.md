# Artifact Map for Average-Case Complexity, Meta-Complexity, Derandomization, $\mathsf{PP}$ Closure, Factoring, and Unprovability in Lean 4

> **AI Authorship Disclosure:** Portions of this artifact map and its underlying audit scripts were authored by an AI agent acting on Josh Liebow-Feeser's behalf. Every count, line number, axiom list, and computability classification was verified directly against the Lean 4.34.0 kernel over the published `joshlf/pnp` codebase.

- **Repository:** `https://github.com/joshlf/pnp`
- **Verified commit:** `fde62046` (`https://github.com/joshlf/pnp/commit/fde62046e8655d96e7365cd785f722e4dd48bdae`)
- **Toolchain:** Lean 4.34.0
- **Totals across 48 modules:** `60,590` lines (`45,116` Pillars 1–9 + `15,474` Pillars 10–13), `8,686` kernel constants (`6,292` exported, `1,665` axiom-free `#[]` [`19.17%`], `5,370` choice-free [`61.82%`], `3,316` Choice [`38.18%`], `8,630` computable [`99.36%`], `56` `noncomputable`, `0` `sorryAx`, `0` custom axioms), `4/48` `maxHeartbeats` (`BogdanovTrevisanBlackBoxBarrier.lean:1344` at `400000`, plus the 3 non-atlas Cook–Krajíček07 modules at `1600000`), `37/48` zero direct `import Mathlib`, `138,441.7 KiB` (`135.20 MiB`) `.olean`s.

## 1. Per-Module Kernel Audit (All 48 Modules)

All counts below are extracted in a single pass directly from the Lean 4.34.0 environment (`env.header.moduleData`, transitive axiom walk, `Lean.isNoncomputable`) after importing the ten capstone atlases (`WorstToAverageMetaComplexityAtlas`, `PowerFromRandomStringsAtlas`, `SparsificationAndFineGrainedETHAtlas`, `CircuitLowerBoundUnprovabilityAtlas`, `PichBoundedArithCircuitLBAtlas`, `FiniteDomainIncompletenessAtlas`, `PPTruthTableClosureFR96Atlas`, `PublishableProofsBFNWAtlas`, `FactoringAndModularRootsAtlas`, `NPInPPolyProvabilityAtlas`).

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
| 13 | `KolmogorovRandomStringsCore.lean` | 1,126 | 180 | 161 | 2 | 125 | 55 | 176 | 4 | 1,839.2 |
| 14 | `ABKMRGeneratorDistinguisherFromRK.lean` | 1,497 | 225 | 203 | 5 | 170 | 55 | 222 | 3 | 3,404.6 |
| 15 | `ABKMRPSPACEAndNEXPInRK.lean` | 802 | 103 | 97 | 18 | 31 | 72 | 102 | 1 | 1,102.5 |
| 16 | `PowerFromRandomStringsAtlas.lean` | 390 | 5 | 5 | 0 | 0 | 5 | 5 | 0 | 119.5 |
| 17 | `IPZSparsificationCore.lean` | 589 | 128 | 122 | 20 | 34 | 94 | 128 | 0 | 806.0 |
| 18 | `IPZSparsificationLemmaBounds.lean` | 1,137 | 200 | 190 | 11 | 67 | 133 | 200 | 0 | 2,843.6 |
| 19 | `IPZSERFReductionsAndETHSETH.lean` | 1,604 | 397 | 384 | 41 | 206 | 191 | 397 | 0 | 4,014.4 |
| 20 | `SparsificationAndFineGrainedETHAtlas.lean` | 196 | 26 | 26 | 0 | 2 | 24 | 26 | 0 | 181.2 |
| 21 | `RazborovCircuitLowerBoundFormulaCore.lean` | 1,239 | 565 | 481 | 170 | 547 | 18 | 565 | 0 | 6,139.6 |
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
| | **Pillars 5–9 Subtotal (20 modules)** | **13,385** | **2,627** | **2,398** | **426** | **1,579** | **1,048** | **2,602** | **25** | **27,127.4 (26.49 MiB)** |
| | **Pillars 1–9 Subtotal (32 modules)** | **45,116** | **6,041** | **3,910** | **1,109** | **3,767** | **2,274** | **6,004** | **37** | **108,973.5 (106.42 MiB)** |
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
| | **Grand Total (48 modules)** | **60,590** | **8,686** | **6,292** | **1,665** | **5,370** | **3,316** | **8,630** | **56** | **138,441.7 (135.20 MiB)** |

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

## 3. Complete Inventory of the 56 `noncomputable` Declarations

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

### Pillars 10–13 (`19` declarations; Cook–Krajíček07 has `0`)

| # | Module | Declaration | Line | Visibility | Role |
|---|---|---|---:|---|---|
| 38–46 | `FR96GapPCertificateCore.lean` | `GapFunc.evalPoly`, `newmanBasePoly`, `newmanSqPoly`, `newmanNumPoly`, `newmanDenPoly`, `newmanSignRat`, `newmanInd1`, `newmanInd0`, `newmanInd` | 1012, 1100, 1121, 1144, 1149, 1358, 1362, 1366, 1371 | public | Mathlib `Polynomial ℤ` and rational (`ℚ`) Newman sign/indicator helper definitions |
| 47–51 | `FR96RationalSymPolyClosureCore.lean` | `fr96CommonDen`, `fr96CommonDenTwo`, `fr96RationalEval`, `fr96ClearedGapVal`, `fr96ClearedGapValTwo` | 259, 264, 269, 275, 282 | public | Rational evaluation and common-denominator clearing helpers (all `GapFunc` compilers are computable) |
| 52–53 | `BFNWLowDegreeExtensionCore.lean` | `selFactorPoly`, `linePoly` | 222, 244 | public | Mathlib `(ZMod p)[X]` univariate line-restriction polynomial constructors |
| 54–56 | `JerabekAPC1FactoringAndSqrtWitness.lean` | `standardDWPHPSelector`, `modSqrtWitnessOfFactor`, `oddDivisorWitnessOfModSqrt` | 356, 621, 649 | public | Classical `DWPHPSelector` existence witness and selector-parameterized `MODSQRT ↔ FACT` witnesses |
