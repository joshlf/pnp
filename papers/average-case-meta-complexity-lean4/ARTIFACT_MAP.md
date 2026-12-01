# Artifact Map: Average-Case Complexity, Black-Box Barriers, and Non-Black-Box Meta-Complexity in Lean 4

- **Repository:** `https://github.com/joshlf/pnp`
- **Verified commit:** `67517f5` (modules introduced at `f7be32c`, verified byte-identical at `67517f5`)
- **Toolchain:** Lean 4.34.0
- **Totals across 12 modules:** `31,731` lines, `3,414` kernel constants (`1,512` exported, `683` axiom-free `#[]`, `2,188` choice-free [`64.1%`], `3,402` computable [`99.65%`], `12` `noncomputable`, `0` `sorryAx`, `0` custom axioms), `79.93 MiB` `.olean`s.

## 1. Per-Module Kernel Audit

All counts below are extracted directly from the Lean 4.34.0 environment (`env.constants.toList`, `Lean.collectAxioms`, `Lean.isNoncomputable`) after importing `PNP.WorstToAverageMetaComplexityAtlas`.

| # | Module (`PNP/*.lean`) | LoC | Total | Exported | `#[]` | CF | Choice | Comp | NC | `.olean` (KiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `ImpagliazzoFiveWorldsCore.lean` | 3,484 | 569 | 423 | 86 | 270 | 299 | 569 | 0 | 11,925.8 |
| 2 | `ImpagliazzoLevinFiveWorlds.lean` | 3,188 | 262 | 86 | 24 | 121 | 141 | 259 | 3 | 8,655.3 |
| 3 | `BogdanovTrevisanAMDerandCore.lean` | 3,483 | 385 | 100 | 125 | 292 | 93 | 383 | 2 | 6,628.4 |
| 4 | `BogdanovTrevisanReductionCore.lean` | 3,212 | 324 | 160 | 85 | 181 | 143 | 322 | 2 | 7,040.3 |
| 5 | `BogdanovTrevisanMatrixIP2.lean` | 2,394 | 97 | 26 | 1 | 42 | 55 | 97 | 0 | 5,348.4 |
| 6 | `BogdanovTrevisanBlackBoxBarrier.lean` | 2,193 | 171 | 51 | 19 | 108 | 63 | 170 | 1 | 6,357.1 |
| 7 | `HiraharaBerlekampWelchCore.lean` | 2,868 | 359 | 177 | 92 | 281 | 78 | 359 | 0 | 7,263.1 |
| 8 | `HiraharaRSHadamardCodec.lean` | 3,472 | 346 | 246 | 72 | 245 | 101 | 346 | 0 | 6,203.9 |
| 9 | `HiraharaUnivInterpCore.lean` | 2,720 | 377 | 59 | 68 | 304 | 73 | 377 | 0 | 8,547.8 |
| 10 | `HiraharaNonBlackBoxGapKt.lean` | 2,496 | 226 | 67 | 25 | 116 | 110 | 222 | 4 | 6,103.5 |
| 11 | `YapThirdLevelCollapseCore.lean` | 1,839 | 252 | 88 | 74 | 191 | 61 | 252 | 0 | 7,163.1 |
| 12 | `WorstToAverageMetaComplexityAtlas.lean` | 382 | 46 | 29 | 12 | 37 | 9 | 46 | 0 | 608.9 |
| | **Total** | **31,731** | **3,414** | **1,512** | **683** | **2,188** | **1,226** | **3,402** | **12** | **81,845.6 (79.93 MiB)** |

## 2. Paper-to-Lean Theorem & Definition Correspondence

Every theorem listed below was audited via `Lean.collectAxioms`; all depend solely on Lean 4's standard axioms `{propext, Classical.choice, Quot.sound}` (`Std` in the table below), with zero `sorryAx` and zero custom axioms.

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

## 3. Complete Inventory of the 12 `noncomputable` Declarations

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
