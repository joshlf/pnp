# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps one-to-one to verified Lean 4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (`leanprover/lean4:v4.34.0`, commit `d7ba922`), audited with zero `sorry`s and zero custom axioms (`Lean.collectAxioms`, `bad = 0`).

## 1. Audited Module Inventory (36 Modules, 87,931 LoC)

| Pillar / Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Uses Choice | Computable | Noncomp |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Sherali--Adams & Lovász--Schrijver (2 mods)** | **6,110** | **1,422** | **1,032** | **563** | **1,274** | **148** | **1,422** | **0** |
| `SheraliAdamsCore.lean` | 3,494 | 987 | 782 | 397 | 880 | 107 | 987 | 0 |
| `SheraliAdamsPHPLowerBound.lean` | 2,616 | 435 | 250 | 166 | 394 | 41 | 435 | 0 |
| **Chvátal--Gomory Closure & Rank (2 mods)** | **4,941** | **633** | **447** | **132** | **467** | **166** | **633** | **0** |
| `ChvatalGomoryRankCore.lean` | 1,826 | 318 | 233 | 91 | 261 | 57 | 318 | 0 |
| `ChvatalGomoryRankBounds.lean` | 3,115 | 315 | 214 | 41 | 206 | 109 | 315 | 0 |
| **Stabbing Planes (3 mods)** | **9,761** | **2,083** | **1,129** | **483** | **1,579** | **504** | **2,083** | **0** |
| `StabbingPlanesCore.lean` | 3,223 | 988 | 563 | 330 | 933 | 55 | 988 | 0 |
| `StabbingPlanesTseitinAndPHP.lean` | 3,265 | 653 | 266 | 43 | 326 | 327 | 653 | 0 |
| `StabbingPlanesLowerBounds.lean` | 3,273 | 442 | 300 | 110 | 320 | 122 | 442 | 0 |
| **Bit-PHP CP & Semantic vs. Syntactic CP (7 mods)** | **18,944** | **4,006** | **1,103** | **566** | **2,756** | **1,250** | **3,988** | **18** |
| `MonotoneUnsatCertificateCore.lean` | 1,575 | 202 | 91 | 33 | 190 | 12 | 201 | 1 |
| `BitPigeonholeCPLowerBound.lean` | 2,942 | 336 | 191 | 19 | 179 | 157 | 326 | 10 |
| `PKFregeToFregeCompiler.lean` | 2,796 | 892 | 8 | 92 | 471 | 421 | 892 | 0 |
| `UnaryVsBinaryPigeonholeDichotomy.lean` | 2,190 | 511 | 63 | 20 | 268 | 243 | 510 | 1 |
| `SemanticVsSyntacticCuttingPlanes.lean` | 3,332 | 743 | 437 | 223 | 545 | 198 | 743 | 0 |
| `SemanticVsSyntacticCPSeparation.lean` | 3,496 | 661 | 164 | 94 | 527 | 134 | 657 | 4 |
| `FHL16SeparationAndKSemCP.lean` | 2,613 | 661 | 149 | 85 | 576 | 85 | 659 | 2 |
| **Blackboard Proof Space (6 mods)** | **16,893** | **3,532** | **1,447** | **563** | **1,793** | **1,739** | **3,483** | **49** |
| `BlackboardProofSpaceCore.lean` | 2,421 | 1,011 | 581 | 353 | 678 | 333 | 995 | 16 |
| `BlackboardSpaceSimulations.lean` | 2,776 | 637 | 105 | 54 | 222 | 415 | 626 | 11 |
| `GalesiPudlakThapenCPSpace.lean` | 3,282 | 607 | 147 | 51 | 481 | 126 | 607 | 0 |
| `GalesiKolodziejczykThapenPCRSpace.lean` | 2,810 | 326 | 221 | 33 | 100 | 226 | 322 | 4 |
| `PCRShadowLocalityAndMatching.lean` | 2,992 | 391 | 308 | 3 | 114 | 277 | 389 | 2 |
| `AlgebraicVsSemiAlgebraicSpaceAtlas.lean` | 2,612 | 560 | 85 | 69 | 198 | 362 | 544 | 16 |
| **SoS Size--Degree, O'Donnell, & `TreeRef` (8 mods)** | **16,391** | **1,773** | **981** | **156** | **811** | **962** | **1,751** | **22** |
| `SumOfSquaresCoreAndDuality.lean` | 2,089 | 366 | 351 | 38 | 154 | 212 | 366 | 0 |
| `AtseriasHakoniemiSizeDegree.lean` | 2,911 | 284 | 97 | 28 | 104 | 180 | 284 | 0 |
| `ExpanderSoSLowerBounds.lean` | 1,473 | 195 | 61 | 28 | 116 | 79 | 190 | 5 |
| `BinaryRatPolyWordCore.lean` | 1,565 | 169 | 121 | 19 | 72 | 97 | 169 | 0 |
| `SAAndSoSWordVerifiers.lean` | 2,317 | 189 | 27 | 12 | 86 | 103 | 187 | 2 |
| `SoSWordVerifier.lean` | 1,444 | 91 | 45 | 3 | 32 | 59 | 89 | 2 |
| `ODonnellSoSBitComplexity.lean` | 3,157 | 353 | 215 | 21 | 174 | 179 | 340 | 13 |
| `SoSAndSheraliAdamsAtlas.lean` | 1,435 | 126 | 64 | 7 | 73 | 53 | 126 | 0 |
| **Semidefinite Lovász--Schrijver (`LS₊`, 4 mods)** | **7,572** | **1,245** | **943** | **360** | **547** | **698** | **1,243** | **2** |
| `LovaszSchrijverPSDCore.lean` | 2,645 | 690 | 537 | 217 | 303 | 387 | 689 | 1 |
| `CliqueCardinalityLSPlusSeparation.lean` | 2,412 | 377 | 276 | 142 | 209 | 168 | 376 | 1 |
| `LSPlusProtectionAndPHPLowerBound.lean` | 2,069 | 166 | 118 | 1 | 33 | 133 | 166 | 0 |
| `LiftAndProjectGrandAtlas.lean` | 446 | 12 | 12 | 0 | 2 | 10 | 12 | 0 |
| **Knapsack SoS & Semi-Algebraic Incomp. (4 mods)** | **7,319** | **892** | **654** | **51** | **291** | **601** | **887** | **5** |
| `KnapsackSymmetricPseudoExpCore.lean` | 1,497 | 236 | 231 | 7 | 73 | 163 | 234 | 2 |
| `GrigorievKnapsackSoSLowerBound.lean` | 2,087 | 206 | 151 | 4 | 80 | 126 | 204 | 2 |
| `KnapsackCPVsSoSIncomparability.lean` | 3,251 | 381 | 203 | 39 | 132 | 249 | 380 | 1 |
| `SemiAlgebraicIncomparabilityAtlas.lean` | 484 | 69 | 69 | 1 | 6 | 63 | 69 | 0 |
| **Grand Total (36 Modules)** | **87,931** | **15,586** | **7,736** | **2,874** | **9,518** | **6,068** | **15,490** | **96** |

- **Choice-free rate:** `9,518 / 15,586` (`61.1%`).
- **Computability rate:** `15,490 / 15,586` (`99.38%`). Pillars 1, 2, and 3 (`7` modules), `PKFregeToFregeCompiler`, `SemanticVsSyntacticCuttingPlanes`, `GalesiPudlakThapenCPSpace`, `SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`, `BinaryRatPolyWordCore`, `SoSAndSheraliAdamsAtlas`, `LSPlusProtectionAndPHPLowerBound`, `LiftAndProjectGrandAtlas`, and `SemiAlgebraicIncomparabilityAtlas` are `100.0%` computable (`0` `noncomputable`). The `96` (`0.62%`) `noncomputable` declarations arise from:
  - `Bit-PHP` & `SemCP` (`18`): graph-approximation/real-circuit helpers (`BitPigeonholeCPLowerBound` [10], `MonotoneUnsatCertificateCore` [1], `UnaryVsBinaryPigeonholeDichotomy` [1]) and FHL16 translation helpers (`SemanticVsSyntacticCPSeparation` [4], `FHL16SeparationAndKSemCP` [2]).
  - `Blackboard Proof Space` (`49`): generic `[Field F]` `PCR` polynomial/support measures over Mathlib `Finset` / `MvPolynomial` (`BlackboardProofSpaceCore` [16], `BlackboardSpaceSimulations` [11], `GalesiKolodziejczykThapenPCRSpace` [4], `PCRShadowLocalityAndMatching` [2], `AlgebraicVsSemiAlgebraicSpaceAtlas` [16]).
  - `SoS Size--Degree` & `O'Donnell` (`22`): expander Fourier pseudo-expectations (`ExpanderSoSLowerBounds` [5]), `CookReckhowVerifier` wrappers (`SAAndSoSWordVerifiers` [2]: `saVerifier`, `saSystem`; `SoSWordVerifier` [2]: `sosVerifier`, `sosSystem`), and Mathlib `MvPolynomial (Fin (n+1)) ℚ` polynomial definitions (`ODonnellSoSBitComplexity` [13]).
  - `Semidefinite Lovász--Schrijver (LS₊)` (`2`): `lsPlusToSoS` (`LovaszSchrijverPSDCore` [1], L2181) and `cliquePolytope_lsPlus_cliqueIneq_deriv` (`CliqueCardinalityLSPlusSeparation` [1], L466).
  - `Knapsack SoS & Incomparability` (`5`): `Finset` polynomial constructors (`KnapsackSymmetricPseudoExpCore` [2]: `polyOfFinsetFn`, `juntaQMLPoly`; `GrigorievKnapsackSoSLowerBound` [2]: `polyOfHomog`, `compMonoQMLPoly`) and the `Classical.choice` witness projector `lsPlusPolyToSoS` (`KnapsackCPVsSoSIncomparability` [1], L480).

## 2. Claim-to-Theorem Correspondence

| Paper Item | Lean Module (`PNP/`) | Exact Declaration(s) | Lines | Audited Axioms |
| :--- | :--- | :--- | :--- | :--- |
| `SA`/`LS` soundness & `LS -> SA` embedding | `SheraliAdamsCore.lean` | `sa_cnf_sound`, `ls_sound`, `ls_embeds_in_sa` | L1460, L1665, L2090 | `[propext, Quot.sound]` |
| Exact `PHP_n` `SA` degree `= n`, `LS >= n-1`, `TreeSA >= 2^{n-1}` | `SheraliAdamsPHPLowerBound.lean` | `php_sherali_adams_exact_degree`, `php_lovasz_schrijver_rounds_lower_bound`, `php_tree_sa_exp_lower_bound`, `cp_strictly_beats_bounded_degree_sa_on_php`, `polyhedral_proof_complexity_synthesis` | L1400, L1033, L2517, L2541, L2578 | `[propext, Classical.choice, Quot.sound]` |
| `cpDivisionDepth <= r <-> HasCGRefutation r` & `[0,1]^n` completeness | `ChvatalGomoryRankCore.lean` | `cpProof_divisionDepth_le_iff_hasCGRefutation`, `unsat_polySystem_hasCGRefutation`, `unsat_nodup_cnf_hasCGRefutation` | L1132, L1581, L1796 | `[propext, Quot.sound]` (`iff`), Choice (`hasCGRefutation`) |
| Exact `n-1` Cube/Parity, `Omega(|E|)` Tseitin, `Omega(log n)` Clique, `O(log n)` `PHP` | `ChvatalGomoryRankBounds.lean` | `allCubeCNF_cgRank_exact`, `unsatParityCNF_cgRank_exact`, `completeGraphTseitin_cgRank_lower_bound`, `clique_inequality_cgRank_log_lower_bound`, `php_cgRank_log_upper_bound`, `chvatal_gomory_rank_synthesis` | L684, L737, L2248, L2579, L2992, L3089 | `[propext, Classical.choice, Quot.sound]` |
| Stabbing Planes soundness, `DAG-CP <=_p SP`, `Unary-SP <=_p TC^0-Frege` | `StabbingPlanesCore.lean` | `sp_sound`, `sp_p_simulates_dagCP`, `tc0Frege_p_simulates_unarySP` | L493, L709, L3213 | `[propext, Quot.sound]` (`sound`, `dagCP`), Choice (`tc0Frege`) |
| `SP` `O(n^3)` `PHP`, quasipoly `Tseitin`, `DAGRes <_p SP`, `SP` vs `CG`-Rank | `StabbingPlanesTseitinAndPHP.lean`, `StabbingPlanesLowerBounds.lean` | `sp_refutes_php_poly`, `sp_refutes_tseitin_quasipoly`, `dagRes_strictly_p_dominated_by_sp`, `sp_vs_cg_rank_separation`, `stabbing_planes_grand_atlas` | L1584, L2247, L3443; L3114, L3236 | `[propext, Classical.choice, Quot.sound]` |
| Hrubeš--Pudlák weak Bit-`PHP` `CP` LB & Unary vs Binary `PHP` (`Unary-CP <_p Frege`) | `BitPigeonholeCPLowerBound.lean`, `UnaryVsBinaryPigeonholeDichotomy.lean` | `cp_unary_poly_vs_binary_exp_php_dichotomy`, `unaryCP_strictly_p_dominated_by_frege`, `bphp_log_width_cp_vs_frege_ef_separation` | L86, L2125, L2152 | `[propext, Classical.choice, Quot.sound]` |
| Filmus--Hrubeš--Lauria `CP <_p SemCP` & `k-SemCP` | `FHL16SeparationAndKSemCP.lean` | `fhl16_theorem12_separation`, `cp_strictly_p_dominated_by_semCP`, `kSemCP_p_simulates_semCP` | L2078, L2156, L2536 | `[propext, Classical.choice, Quot.sound]` |
| Blackboard `CP`/`Res`/`PCR` space soundness & universal `<= 5`-line `CP` completeness | `BlackboardProofSpaceCore.lean`, `BlackboardSpaceSimulations.lean`, `GalesiPudlakThapenCPSpace.lean` | `cpSpace_sound`, `resSpace_sound`, `pcrSpace_sound`, `res_worst_case_linear_clause_space`, `cp_constant_five_line_space_completeness` | L463, L1076, L1825; L2748; L2069 | `[propext, Quot.sound]` (`cp`/`res`/`five_line`), Choice (`pcr`) |
| GKT `PCR_F` space--width, Bonacina quadratic total space, `O(1)` `CP` vs `Omega(n)` `PCR_F` | `GalesiKolodziejczykThapenPCRSpace.lean`, `AlgebraicVsSemiAlgebraicSpaceAtlas.lean` | `pcr_monomial_space_bounds_res_width`, `res_total_space_quadratic_in_width`, `cp_const_space_strictly_separates_from_pcr_and_res_space`, `blackboard_proof_space_grand_atlas` | L2048, L2252; L2465, L2541 | `[propext, Classical.choice, Quot.sound]` |
| `SoS` soundness, pseudo-expectation duality, `SA -> SoS` | `SumOfSquaresCoreAndDuality.lean` | `sos_cnf_sound`, `sa_embeds_into_sos`, `sos_sound_via_pseudoExpectation` | L1261, L1488, L1605 | `[propext, Classical.choice, Quot.sound]` |
| Atserias--Hakoniemi size--degree & Grigoriev/Schoenebeck `2^{Omega(n)}` expander LBs | `AtseriasHakoniemiSizeDegree.lean`, `ExpanderSoSLowerBounds.lean` | `sos_degree_to_monomial_size_lb_quad`, `sa_degree_to_saSize_lb`, `expander_sos_exp_monomial_size_lb`, `expander_sa_exp_size_lb` | L1572, L2874; L1363, L1412 | `[propext, Classical.choice, Quot.sound]` |
| Clocked `BinaryMachine` verifiers `saVerifier` & `sosVerifier` | `SAAndSoSWordVerifiers.lean`, `SoSWordVerifier.lean` | `saVerifier` (NC), `saVerifier_accepts_cnf_sound`, `sosVerifier` (NC), `sosVerifier_accepts_cnf_sound`, `sosVerifier_complete_of_saProof` | L2181, L2197; L1140, L1156, L1433 | `[propext, Classical.choice, Quot.sound]` |
| O'Donnell degree-2 `2^{2^{Omega(n)}}` coeff / `2^{Omega(n)}` bit LB & `TreeRef` collapse | `ODonnellSoSBitComplexity.lean` | `odonnell_has_deg2_sos_proof`, `odonnell_sos_doubly_exp_coeff_lb`, `odonnell_sos_exponential_bit_complexity`, `treeRef_low_degree_sa_obstruction` | L648, L923, L1138, L3094 | `[propext, Classical.choice, Quot.sound]` |
| Linear-`PHP` degree-2 `SoS`, `TreeSA <_p SA`, `DAGRes <=_p SA <=_p SoS`, & Grand Atlas | `SoSAndSheraliAdamsAtlas.lean` | `linearPhp_deg2_sos_refutation`, `treesa_strictly_weaker_than_sa`, `dagRes_le_p_sa_le_p_sos`, `sos_sherali_adams_tradeoff_and_bit_complexity_atlas` | L513, L1188, L1204, L1344 | `[propext, Classical.choice, Quot.sound]` |
| Dynamic rational `LS₊` core, `LS <=_p LS₊`, `1`-round `LS₊ <-> Deg2SoS`, `LS₊ -> SoS`, `n`-round completeness | `LovaszSchrijverPSDCore.lean` | `lsPlusProof_sound`, `ls_simulates_in_lsPlus`, `lsPlus_round1_iff_deg2_sos`, `lsPlusToSoS` (NC), `lsPlus_embeds_in_sos`, `lsPlus_cnf_complete_in_n_rounds` | L828, L1084, L1745, L2181, L2209, L2590 | `[propext, Quot.sound]` (`lsPlusRefutation_sound` `#[]`); Choice (others) |
| Round-1 `O(n^2)` Clique / `O(n^3)` `PHP_n` `LS₊` UBs vs. `n - 2` `LS` LB & `TreeSA <_p LS₊` | `CliqueCardinalityLSPlusSeparation.lean` | `cliquePolytope_lsPlus_cliqueIneq_deriv` (NC), `cliquePolytope_lsPlus_cliqueIneq_round1`, `clique_linear_ls_round_lb`, `php_lsPlus_round1_poly_refutation`, `treeSA_strictly_p_dominated_by_lsPlus` | L466, L476, L2097, L2243, L2401 | `[propext, Classical.choice, Quot.sound]` |
| Constructive `ℚ` `L D Lᵀ` PSD duality, `M_+(PHP_n) = empty`, & `Omega(n)` Cube/Parity/Tseitin `LS₊` LBs | `LSPlusProtectionAndPHPLowerBound.lean` | `isRatSOSPSD_iff_exists_ldlt`, `allCubeCNF_lsPlus_linear_round_lb`, `unsatParityCNF_lsPlus_linear_round_lb`, `lsPlus_expander_tseitin_linear_round_lb`, `php_has_no_psd_protection_witness`, `php_lsPlus_vs_ls_and_cg` | L538, L1301, L1320, L1749, L1919, L2054 | `[propext, Classical.choice, Quot.sound]` (`IsRatSOSPSD`, `LDLTFactorization` `#[]`) |
| 5-system `LS₊` synthesis & separation matrix | `LiftAndProjectGrandAtlas.lean` | `lsPlus_rat_sos_psd_and_ldlt_duality`, `lsPlus_simulation_and_completeness_chain`, `clique_lsPlus_vs_ls_and_cg_separation`, `php_five_system_separation_atlas`, `lift_and_project_semidefinite_grand_atlas`, `lsPlus_grand_separation_matrix` | L83, L158, L213, L241, L344, L407 | `[propext, Classical.choice, Quot.sound]` |
| Knapsack symmetric `ℚ` pseudo-expectation & weak duality | `KnapsackSymmetricPseudoExpCore.lean` | `knapsackPE`, `knapsackPE_annihilates_knapsack_eq`, `knapsackPE_junta_exact`, `knapsackPE_junta_pos`, `knapsackSoS_blocked_by_pseudoExp`, `polySoS_knapsack_blocked_by_pseudoExp` | L711, L858, L988, L1074, L1309, L1351 | `[propext, Classical.choice, Quot.sound]` |
| Johnson-scheme harmonic PSD & sharp linear `Ω(n)` Knapsack `SoS` degree bounds | `GrigorievKnapsackSoSLowerBound.lean` | `downOp_upOp_comm`, `poly_knapsack_harmonic_decomp`, `knapsackPE_harmonic_orthog`, `knapsackPE_harmonic_sq`, `knapsackPE_psd_up_to_degree`, `grigoriev_knapsack_sos_degree_lb`, `grigoriev_knapsack_poly_sos_degree_lb`, `grigoriev_knapsack_half_linear_sos_degree_lb`, `knapsack_sos_degree_upper_bound` | L175, L646, L1288, L1299, L1313, L1456, L1512, L1616, L1881 | `[propext, Classical.choice, Quot.sound]` |
| `5`-line `1`-div `CP` vs. `2^{n/256}` `SoS` & `Ω(n)` `LS₊`; `BPHP` `SoS`; `CP ⋈_p SoS`; `CP/CG ⋈ LS₊` | `KnapsackCPVsSoSIncomparability.lean` | `knapsackCPProof_size`, `knapsack_cg_rank_one_refutation`, `knapsack_lsPlus_linear_round_lb`, `grigoriev_knapsack_sos_exp_size_lb`, `bphp_sos_poly_refutation`, `cp_cannot_p_simulate_sos`, `polyCP_incomparable_polySoS`, `cp_lsPlus_round_incomparable` | L179, L182, L549, L1799, L2536, L2849, L3185, L3195 | `[propext, Classical.choice, Quot.sound]` |
| Semi-algebraic incomparability grand atlas & flat tuple | `SemiAlgebraicIncomparabilityAtlas.lean` | `cp_p_simulates_dagRes_sys`, `dagRes_cannot_p_simulate_sos`, `treeRes_cannot_p_simulate_sos`, `semi_algebraic_incomparability_atlas`, `semiAlgebraic_hierarchy_and_incomparability_summary` | L123, L159, L163, L427, L444 | `[propext, Classical.choice, Quot.sound]` |
