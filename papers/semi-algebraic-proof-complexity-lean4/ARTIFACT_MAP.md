# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps one-to-one to verified Lean 4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (`leanprover/lean4:v4.34.0`, snapshot `80673b3`), audited with zero `sorry`s and zero custom axioms (`Lean.collectAxioms`, `bad = 0`).

## 1. Audited Module Inventory (28 Modules, 74,286 LoC)

| Pillar / Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Uses Choice | Computable | Noncomp |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Sherali--Adams & Lovász--Schrijver (2 mods)** | **6,110** | **1,422** | **1,032** | **563** | **1,274** | **148** | **1,422** | **0** |
| `SheraliAdamsCore.lean` | 3,494 | 987 | 782 | 397 | 880 | 107 | 987 | 0 |
| `SheraliAdamsPHPLowerBound.lean` | 2,616 | 435 | 250 | 166 | 394 | 41 | 435 | 0 |
| **Chvátal--Gomory Closure & Rank (2 mods)** | **4,941** | **634** | **448** | **133** | **468** | **166** | **634** | **0** |
| `ChvatalGomoryRankCore.lean` | 1,826 | 319 | 234 | 92 | 262 | 57 | 319 | 0 |
| `ChvatalGomoryRankBounds.lean` | 3,115 | 315 | 214 | 41 | 206 | 109 | 315 | 0 |
| **Stabbing Planes (3 mods)** | **9,984** | **2,095** | **1,127** | **484** | **1,564** | **531** | **2,095** | **0** |
| `StabbingPlanesCore.lean` | 3,223 | 989 | 564 | 331 | 934 | 55 | 989 | 0 |
| `StabbingPlanesTseitinAndPHP.lean` | 3,488 | 664 | 263 | 43 | 310 | 354 | 664 | 0 |
| `StabbingPlanesLowerBounds.lean` | 3,273 | 442 | 300 | 110 | 320 | 122 | 442 | 0 |
| **Bit-PHP CP & Semantic vs. Syntactic CP (7 mods)** | **18,944** | **4,011** | **1,108** | **571** | **2,761** | **1,250** | **3,993** | **18** |
| `MonotoneUnsatCertificateCore.lean` | 1,575 | 205 | 94 | 36 | 193 | 12 | 204 | 1 |
| `BitPigeonholeCPLowerBound.lean` | 2,942 | 336 | 191 | 19 | 179 | 157 | 326 | 10 |
| `PKFregeToFregeCompiler.lean` | 2,796 | 892 | 8 | 92 | 471 | 421 | 892 | 0 |
| `UnaryVsBinaryPigeonholeDichotomy.lean` | 2,190 | 511 | 63 | 20 | 268 | 243 | 510 | 1 |
| `SemanticVsSyntacticCuttingPlanes.lean` | 3,332 | 744 | 438 | 224 | 546 | 198 | 744 | 0 |
| `SemanticVsSyntacticCPSeparation.lean` | 3,496 | 662 | 165 | 95 | 528 | 134 | 658 | 4 |
| `FHL16SeparationAndKSemCP.lean` | 2,613 | 661 | 149 | 85 | 576 | 85 | 659 | 2 |
| **Blackboard Proof Space (6 mods)** | **16,893** | **3,560** | **1,475** | **564** | **1,812** | **1,748** | **3,511** | **49** |
| `BlackboardProofSpaceCore.lean` | 2,421 | 1,011 | 581 | 353 | 678 | 333 | 995 | 16 |
| `BlackboardSpaceSimulations.lean` | 2,776 | 638 | 106 | 55 | 223 | 415 | 627 | 11 |
| `GalesiPudlakThapenCPSpace.lean` | 3,282 | 614 | 154 | 51 | 488 | 126 | 614 | 0 |
| `GalesiKolodziejczykThapenPCRSpace.lean` | 2,810 | 345 | 240 | 33 | 111 | 234 | 341 | 4 |
| `PCRShadowLocalityAndMatching.lean` | 2,992 | 392 | 309 | 3 | 114 | 278 | 390 | 2 |
| `AlgebraicVsSemiAlgebraicSpaceAtlas.lean` | 2,612 | 560 | 85 | 69 | 198 | 362 | 544 | 16 |
| **SoS Size--Degree, O'Donnell, & `TreeRef` (8 mods)** | **17,414** | **1,834** | **984** | **161** | **835** | **999** | **1,812** | **22** |
| `SumOfSquaresCoreAndDuality.lean` | 2,089 | 366 | 351 | 38 | 154 | 212 | 366 | 0 |
| `AtseriasHakoniemiSizeDegree.lean` | 2,911 | 284 | 97 | 28 | 104 | 180 | 284 | 0 |
| `ExpanderSoSLowerBounds.lean` | 1,473 | 195 | 61 | 28 | 116 | 79 | 190 | 5 |
| `BinaryRatPolyWordCore.lean` | 1,565 | 171 | 123 | 19 | 74 | 97 | 171 | 0 |
| `SAAndSoSWordVerifiers.lean` | 3,340 | 247 | 27 | 16 | 107 | 140 | 245 | 2 |
| `SoSWordVerifier.lean` | 1,444 | 91 | 45 | 3 | 32 | 59 | 89 | 2 |
| `ODonnellSoSBitComplexity.lean` | 3,157 | 354 | 216 | 22 | 175 | 179 | 341 | 13 |
| `SoSAndSheraliAdamsAtlas.lean` | 1,435 | 126 | 64 | 7 | 73 | 53 | 126 | 0 |
| **Grand Total (28 Modules)** | **74,286** | **13,556** | **6,174** | **2,476** | **8,714** | **4,842** | **13,467** | **89** |

- **Choice-free rate:** `8,714 / 13,556` (`64.3%`).
- **Computability rate:** `13,467 / 13,556` (`99.34%`). Pillars 1, 2, and 3 (`7` modules), `PKFregeToFregeCompiler`, `SemanticVsSyntacticCuttingPlanes`, `GalesiPudlakThapenCPSpace`, `SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`, `BinaryRatPolyWordCore`, and `SoSAndSheraliAdamsAtlas` are `100.0%` computable (`0` `noncomputable`). The `89` (`0.66%`) `noncomputable` declarations arise from:
  - `Bit-PHP` & `SemCP` (`18`): graph-approximation/real-circuit helpers (`BitPigeonholeCPLowerBound` [10], `MonotoneUnsatCertificateCore` [1], `UnaryVsBinaryPigeonholeDichotomy` [1]) and FHL16 translation helpers (`SemanticVsSyntacticCPSeparation` [4], `FHL16SeparationAndKSemCP` [2]).
  - `Blackboard Proof Space` (`49`): generic `[Field F]` `PCR` polynomial/support measures over Mathlib `Finset` / `MvPolynomial` (`BlackboardProofSpaceCore` [16], `BlackboardSpaceSimulations` [11], `GalesiKolodziejczykThapenPCRSpace` [4], `PCRShadowLocalityAndMatching` [2], `AlgebraicVsSemiAlgebraicSpaceAtlas` [16]).
  - `SoS Size--Degree` & `O'Donnell` (`22`): expander Fourier pseudo-expectations (`ExpanderSoSLowerBounds` [5]), `CookReckhowVerifier` wrappers (`SAAndSoSWordVerifiers` [2]: `saVerifier`, `saSystem`; `SoSWordVerifier` [2]: `sosVerifier`, `sosSystem`), and Mathlib `MvPolynomial (Fin (n+1)) ℚ` polynomial definitions (`ODonnellSoSBitComplexity` [13]).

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
| Clocked `BinaryMachine` verifiers `saVerifier` & `sosVerifier` | `SAAndSoSWordVerifiers.lean`, `SoSWordVerifier.lean` | `saVerifier` (NC), `saVerifier_accepts_cnf_sound`, `sosVerifier` (NC), `sosVerifier_accepts_cnf_sound`, `sosVerifier_complete_of_saProof` | L2227, L2243; L1140, L1156, L1433 | `[propext, Classical.choice, Quot.sound]` |
| O'Donnell degree-2 `2^{2^{Omega(n)}}` coeff / `2^{Omega(n)}` bit LB & `TreeRef` collapse | `ODonnellSoSBitComplexity.lean` | `odonnell_has_deg2_sos_proof`, `odonnell_sos_doubly_exp_coeff_lb`, `odonnell_sos_exponential_bit_complexity`, `treeRef_low_degree_sa_obstruction` | L648, L923, L1138, L3094 | `[propext, Classical.choice, Quot.sound]` |
| Linear-`PHP` degree-2 `SoS`, `TreeSA <_p SA`, `DAGRes <=_p SA <=_p SoS`, & Grand Atlas | `SoSAndSheraliAdamsAtlas.lean` | `linearPhp_deg2_sos_refutation`, `treesa_strictly_weaker_than_sa`, `dagRes_le_p_sa_le_p_sos`, `sos_sherali_adams_tradeoff_and_bit_complexity_atlas` | L513, L1188, L1204, L1344 | `[propext, Classical.choice, Quot.sound]` |
