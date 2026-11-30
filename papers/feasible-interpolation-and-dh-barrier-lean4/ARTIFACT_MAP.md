# Artifact Map: `feasible-interpolation-and-dh-barrier-lean4`

This index maps every claim, theorem, and definition in `main.tex` to its exact verified Lean 4 declaration in `https://github.com/joshlf/pnp` (Lean `v4.34.0`, commit `f1216d9`). All declarations compile with `autoImplicit = false`, `warningAsError = true`, `0` `sorry`, and `0` custom axioms as verified by `Lean.collectAxioms` and `!Lean.isNoncomputable`. Modules marked `(Companion: P7)` or `(Companion: P8)` are credited to `papers/resolution-automatability-np-hard/` and `papers/tree-vs-dag-proof-complexity/`, respectively, and integrated here for cross-system comparison and `CuttingPlanes*` / `OBDD*` synthesis.

## 1. Module Inventory Summary (25 Modules, `81,045` LoC, `15,063` Declarations)

| Module (`PNP/*.lean`) | Lines | Decls | Exported | `#[]` | Choice-Free | Uses Choice | Comp. | Noncomp. | Role |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `BoundedDepthFregeAndInterpolation` | 4,011 | 1,198 | 959 | 628 | 1,198 | 0 | 1,198 | 0 | Part 1 (New) |
| `PudlakRealMonotoneCore` | 2,494 | 408 | 194 | 113 | 358 | 50 | 408 | 0 | Part 1 (New) |
| `PudlakCuttingPlanesLowerBound` | 1,449 | 162 | 140 | 1 | 88 | 74 | 162 | 0 | Part 1 (New) |
| **Part 1 Subtotal (3 modules)** | **7,954** | **1,768** | **1,293** | **742** | **1,644** | **124** | **1,768** | **0** | **Positive Interp & CP Core** |
| `CuttingPlanesWordArith` | 3,010 | 471 | 188 | 96 | 350 | 121 | 471 | 0 | Part 2 (Companion: P7) |
| `CuttingPlanesVerifierCore` | 3,055 | 417 | 208 | 154 | 261 | 156 | 415 | 2 | Part 2 (Companion: P7) |
| `CuttingPlanesAutomatabilityHardness` | 3,500 | 443 | 143 | 60 | 335 | 108 | 443 | 0 | Part 2 (Companion: P7) |
| **Part 2 Subtotal (3 modules)** | **9,565** | **1,331** | **539** | **310** | **946** | **385** | **1,329** | **2** | **CP Automatability** |
| `OBDDProofSystemCore` | 3,491 | 803 | 574 | 310 | 780 | 23 | 803 | 0 | Part 3 (Companion: P8) |
| `OBDDFeasibleInterpolation` | 3,268 | 371 | 80 | 117 | 352 | 19 | 371 | 0 | Part 3 (Companion: P8) |
| `OBDDUnaryCCRefutation` | 3,275 | 732 | 227 | 51 | 436 | 296 | 732 | 0 | Part 3 (Companion: P8) |
| `OBDDReorderingSeparations` | 3,448 | 632 | 96 | 55 | 230 | 402 | 631 | 1 | Part 3 (Companion: P8) |
| **Part 3 Subtotal (4 modules)** | **13,482** | **2,538** | **977** | **533** | **1,798** | **740** | **2,537** | **1** | **OBDD Interp & Reordering** |
| `StabbingPlanesCore` | 3,223 | 988 | 563 | 330 | 933 | 55 | 988 | 0 | Part 4 (New) |
| `StabbingPlanesTseitinAndPHP` | 3,488 | 664 | 263 | 43 | 310 | 354 | 664 | 0 | Part 4 (New) |
| `StabbingPlanesLowerBounds` | 3,273 | 442 | 300 | 110 | 320 | 122 | 442 | 0 | Part 4 (New) |
| **Part 4 Subtotal (3 modules)** | **9,984** | **2,094** | **1,126** | **483** | **1,563** | **531** | **2,094** | **0** | **Stabbing Planes** |
| `BonetPitassiRazModExpCore` | 3,499 | 859 | 677 | 261 | 859 | 0 | 859 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTModExp` | 3,437 | 655 | 594 | 61 | 655 | 0 | 655 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpProof` | 3,496 | 635 | 548 | 45 | 635 | 0 | 635 | 0 | Part 5 (New) |
| `BonetPitassiRazNumberTheoryCRT` | 3,494 | 761 | 614 | 94 | 761 | 0 | 761 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpCRT` | 3,444 | 565 | 340 | 24 | 565 | 0 | 565 | 0 | Part 5 (New) |
| `BonetPitassiRazSmallPrimes` | 2,954 | 762 | 536 | 209 | 762 | 0 | 762 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTPow` | 3,392 | 627 | 370 | 44 | 627 | 0 | 627 | 0 | Part 5 (New) |
| `BonetPitassiRazCRTRecon` | 2,611 | 574 | 183 | 54 | 574 | 0 | 574 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpLaws` | 3,235 | 639 | 518 | 112 | 639 | 0 | 639 | 0 | Part 5 (New) |
| `BonetPitassiRazModExpAdd` | 3,498 | 261 | 182 | 48 | 261 | 0 | 261 | 0 | Part 5 (New) |
| `BonetPitassiRazRepSqProof` | 3,500 | 337 | 177 | 35 | 337 | 0 | 337 | 0 | Part 5 (New) |
| `BonetPitassiRazFregeBarrier` | 3,500 | 657 | 159 | 117 | 584 | 73 | 656 | 1 | Part 5 (New) |
| **Part 5 Subtotal (12 modules)** | **40,060** | **7,332** | **4,898** | **1,104** | **7,259** | **73** | **7,331** | **1** | **NC¹/Tree/DAG Frege DH Barrier** |
| **Grand Total (25 modules)** | **81,045** | **15,063** | **8,833** | **3,172** | **13,210** | **1,853** | **15,059** | **4** | **18 New (`57,998`L) + 7 Companion (`23,047`L)** |

The four `noncomputable` declarations across all 25 modules are `cpSystem` (`CuttingPlanesVerifierCore.lean:2298`), `cpVerifier` (`CuttingPlanesVerifierCore.lean:2333`), `private noncomputable def pullbackOrderFromEmb` (`OBDDReorderingSeparations.lean:834`), and `private noncomputable def dhWitnessFin` (`BonetPitassiRazFregeBarrier.lean:672`).

---

## 2. Declaration Correspondence Table

### Part 1: Positive Interpolation & Cutting Planes Core (`7,954` LoC)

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

### Part 2: Cutting Planes Automatability (`9,565` LoC — Companion: `P7`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Canonical binary arithmetic (`CorePolyTimeFn`) | `encodeNatB`, `encodeIntB`, `isCanonIntB`, `addIntB`, `mulIntB` | `CuttingPlanesWordArith` | L174, L1352, L1366, L1484, L1494 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Multiplication-only division check & soundness | `checkDivStepW_sound`, `checkCPProofWord_sound` | `CuttingPlanesVerifierCore` | L1387, L2222 | Yes | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| Clocked Cook–Reckhow CP verifier | `cpSystem`, `cpVerifier` | `CuttingPlanesVerifierCore` | L2298, L2333 | No | `[propext, Classical.choice, Quot.sound]` |
| CNF-tagged soundness & DAG extraction | `cpVerifier_accepts_cnf_sound`, `cpVerifier_of_dagResProof`, `cp_extracts_triangleDAG`, `cp_extracts_simplexDAG` | `CuttingPlanesVerifierCore` | L2349, L2492, L2836, L2996 | Yes | `[propext, Classical.choice, Quot.sound]` |
| GKMP word reduction & $\mathsf{NP}$-hardness of automating CP | `gkmpReductionW`, `automating_cp_implies_satWordBin_inP`, `automating_cp_is_np_hard` | `CuttingPlanesAutomatabilityHardness` | L2701, L3353, L3461 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Unified CP & Resolution automatability atlas | `cp_and_resolution_automatability_atlas` | `CuttingPlanesAutomatabilityHardness` | L3471 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 3: OBDD Feasible Interpolation & Reordering Barriers (`13,482` LoC — Companion: `P8`)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| OBDD systems, soundness, & swap chains | `adjSwapChain`, `obddReorder_sound`, `obddProj_sound`, `obddConj_sound` | `OBDDProofSystemCore` | L1927, L2357–L2376 | Yes | `[propext, Quot.sound]` |
| `DAGRes` simulation & `gridTseitinCNF` exp separation | `obddProj_p_simulates_dagRes`, `parityConstraintOBDD_spec`, `obddProj_exponentially_separates_from_dagRes` | `OBDDProofSystemCore` | L2518, L2788, L3464 | Yes | `[propext, Quot.sound]` |
| `(10, 4)` OBDD feasible interpolation under `XBeforeY` | `obddProj_feasible_interpolation`, `obddProj_admits_feasible_interpolation` | `OBDDFeasibleInterpolation` | L3081, L3134 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Monotone OBDD feasible interpolation & `Clique–Coloring` | `obddProj_monotone_feasible_interpolation`, `obddProj_clique_coloring_exp_lower_bound` | `OBDDFeasibleInterpolation` | L3157, L3192 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Cyclic matching & fixed-order unary `Clique–Coloring` | `shiftMatch_exp_lower_bound_vs_linear_reorder`, `unaryCC_obddProj_exp_lower_bound`, `unaryCC_vertexOrder_obddConj_poly_refutation` | `OBDDUnaryCCRefutation` | L478, L1001, L3270 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BIKS `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` separation | `biksReorderSepCNF`, `obddProj_biksReorderSep_exp_lower_bound`, `obddReorder_exponentially_separates_from_fixedOrder` | `OBDDReorderingSeparations` | L460, L889, L3389 | Yes | `[propext, Classical.choice, Quot.sound]` |
| OBDD proof-complexity grand synthesis | `obdd_proof_complexity_grand_synthesis` | `OBDDReorderingSeparations` | L3413 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 4: Stabbing Planes Geometric Horizon (`9,984` LoC)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Farkas leaf certs, SP metrics, & choice-free soundness | `FarkasCert`, `spSize`, `spProofSize`, `spLeaves`, `spDepth`, `spUnarySize`, `sp_sound` | `StabbingPlanesCore` | L299, L440–L468, L493 | Yes | `[propext, Quot.sound]` |
| SP proof systems & `DAG-CP` / `DAGRes` simulations | `spSystem`, `unarySPSystem`, `sp_p_simulates_dagCP`, `sp_p_simulates_dagRes` | `StabbingPlanesCore` | L502, L508, L709, L718 | Yes | `[propext, Quot.sound]` |
| Linear equivalence `SP ≡_p Tree-R(CP)` | `treeRCPSystem`, `sp_equiv_treeRCP` | `StabbingPlanesCore` | L956, L1515 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Constant-depth `TC⁰`-Frege `p`-simulates `Unary-SP` | `tc0Frege_p_simulates_unarySP`, `frege_p_simulates_unarySP` | `StabbingPlanesCore` | L3213, L3220 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Balanced binary-search `PHP_n` ($O(n^3)$ size, $O(\log n)$ depth) | `FarkasDeriv`, `spBinarySearch`, `sp_refutes_php_poly` | `StabbingPlanesTseitinAndPHP` | L74, L699, L1584 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Quasipolynomial & cutwidth-polynomial `Tseitin` refutations | `sp_refutes_tseitin_quasipoly`, `sp_refutes_tseitin_cutwidth_poly` | `StabbingPlanesTseitinAndPHP` | L2247, L2929 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Strict separations `TreeRes, DAGRes ⊊_p SP` & `DAGRes ≰_p Unary-SP` | `dagRes_cannot_p_simulate_unarySP`, `dagRes_strictly_p_dominated_by_sp`, `treeRes_cannot_p_simulate_sp` | `StabbingPlanesTseitinAndPHP` | L3384, L3443, L3460 | Yes | `[propext, Classical.choice, Quot.sound]` |
| BFIKPPR Lemma 17 real-communication extraction | `sp_extracts_realProtocol`, `sp_extracts_clause_search_realProtocol` | `StabbingPlanesLowerBounds` | L353, L682 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Split-separated monotone real circuit extraction & `Clique–Coloring` | `IsSplitSeparatedTree`, `sp_split_extracts_monotone_real_circuit`, `sp_split_clique_coloring_lb` | `StabbingPlanesLowerBounds` | L835, L1561, L2416 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Half-integral midpoint cube bounds (`allCubeCNF`, `unsatParityCNF`) | `sp_allCube_exp_size_and_depth_lb`, `sp_unsatParity_exp_size_and_depth_lb` | `StabbingPlanesLowerBounds` | L2709, L2717 | Yes | `[propext, Classical.choice, Quot.sound]` |
| Superlinear `CG`-rank ($\Omega(n^2)$) vs `SP`-depth ($O(n)$) gap | `sp_vs_cg_rank_separation` | `StabbingPlanesLowerBounds` | L3114 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 11-conjunct Stabbing Planes grand atlas | `stabbing_planes_grand_atlas` | `StabbingPlanesLowerBounds` | L3236 | Yes | `[propext, Classical.choice, Quot.sound]` |

### Part 5: `NC¹`-Frege / `TreeFrege` / `DAGFrege` Diffie–Hellman Barrier (`40,060` LoC)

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
| Theorems 2a/2b/2c (`DAGFrege`, `TreeFrege`, `NC¹`-Frege barriers) | `bonet_pitassi_raz_frege_non_interpolation_barrier`, `_treeFrege_`, `_nc1_frege_` | `BonetPitassiRazFregeBarrier` | L3419, L3431, L3444 | Yes | `[propext, Classical.choice, Quot.sound]` |
| 5-conjunct Feasible Interpolation Horizon Synthesis | `feasible_interpolation_horizon_grand_synthesis` | `BonetPitassiRazFregeBarrier` | L3467 | Yes | `[propext, Classical.choice, Quot.sound]` |

*\*Note: `dhSplitCNF` itself uses `[propext, Quot.sound]`; `dh_split_characterization` and `dh_split_unsat` enter `[propext, Classical.choice, Quot.sound]`.*

### Cross-Referenced Support Modules (Imported by Part 5 / Synthesis)

| Paper Claim / Concept | Lean Declaration | Module (`PNP/*.lean`) | Line | Comp. | Verified Axioms |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Frege `CNFProofSystem` wrappers (`DAGFrege`, `TreeFrege`, `NC¹`-Frege) | `dagFregeCNFSystem`, `treeFregeCNFSystem`, `logDepthFregeCNFSystem` | `FregeTreeAndLogDepthEquiv` | L3236, L3242, L3248 | Yes | `[propext, Quot.sound]` |
| Concrete `<EF, WRP>` canonical pair conjunct #5 | `wrp_ef_tfnp_concrete_canon_pair_theorem` | `EFTFNPCanonicalPair` | L2953 | Yes | `[propext, Classical.choice, Quot.sound]` |
