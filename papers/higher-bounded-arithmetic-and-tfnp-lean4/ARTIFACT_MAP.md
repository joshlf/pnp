# Artifact Correspondence Map — Higher Bounded Arithmetic, Approximate Counting, and Syntactic TFNP in Lean 4

- **Audited Public Snapshot:** `https://github.com/joshlf/pnp-public` commit `a370260` (Lean `v4.34.0`)
- **Audit Summary (`Lean.collectAxioms`, `Lean.isNoncomputable`):** `24` modules, `51,899` LoC, `9,529` declarations (`6,036` exported, `2,321` `#[]` zero-axiom), `8,497` choice-free (`89.2%`), `9,528/9,529` computable (`99.99%`), `1` `noncomputable` (`PNP.APC2HigherApproxCounting.amAcceptCoins`), `0` `sorry`, `0` custom axioms.

## 1. Colored `PLS` (`CPLS`) and $T^2_2$ Witnessing (`6` Modules — `17,550` LoC, `2,095` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| Colored `PLS` instance & totality | `CPLSInstance`, `cpls_total`, `PV1CPLSInstance` | [`ColoredPLSAndT22Core.lean`](../../PNP/ColoredPLSAndT22Core.lean#L83) (`#L83`, `#L139`, `#L292`) | `#[propext, Classical.choice, Quot.sound]` / `#[]` |
| `PLS ≤_m CPLS`, `LogLevelCPLS ∈ FP`, `LogColorCPLS ≤_m PLS` | `pls_reduces_to_cpls`, `logLevelCpls_in_fp`, `logColorCpls_reduces_to_pls` | [`ColoredPLSAndT22Core.lean`](../../PNP/ColoredPLSAndT22Core.lean#L1230) (`#L1230`, `#L1486`, `#L1833`) | `#[propext, Classical.choice, Quot.sound]` |
| Provability in $T^2_2$, $S^3_2$, and $S^2_2$ | `t22_proves_cpls`, `s32_proves_cpls`, `s22_proves_logColorCpls` | [`ColoredPLSAndT22Core.lean`](../../PNP/ColoredPLSAndT22Core.lean#L2364) (`#L2364`, `#L2731`, `#L3090`) | `#[propext, Classical.choice, Quot.sound]` |
| $\Sigma^b_2$ syntactic canonization & $\Pi^b_1$ counterexample | `s1CanonFn`, `s1Canonize`, `pi1CexFn`, `s1CanonBool_implies_no_s2Cex`, `s1Canonize_of_no_s2Cex` | [`Sigma2bNormalForm.lean`](../../PNP/Sigma2bNormalForm.lean#L962) (`#L962`, `#L1286`, `#L1371`, `#L2293`, `#L2347`) | `#[propext, Classical.choice, Quot.sound]` |
| Sequential `CPLS` structural & cut combinators | `scplsHelper`, `scplsLeaf`, `scplsBranch`, `scplsCut`, `scplsConjR` | [`SeqCPLSCombinators.lean`](../../PNP/SeqCPLSCombinators.lean#L741) (`#L741`, `#L768`, `#L878`, `#L1432`, `#L2023`) | — |
| Sequential `CPLS` negation & implication combinators | `scplsNegR`, `scplsImplR` | [`SeqCPLSPi1AndInd.lean`](../../PNP/SeqCPLSPi1AndInd.lean#L3086) (`#L3086`, `#L3104`) | — |
| Sequential `CPLS` bounded & sharp quantifier rules | `scplsAllBL`, `scplsAllSharpL`, `scplsAllBR`, `scplsAllSharpR`, `scplsExBL`, `scplsExSharpR` | [`SeqCPLSQuantifiers.lean`](../../PNP/SeqCPLSQuantifiers.lean#L199) (`#L199`–`#L2761`) | — |
| $T^2_2$ $\forall\Sigma^b_1$-witnessing & Buss `S²₂` vs. `T²₂` boundary | `t22_sigma1b_witnessed_by_cpls`, `t22_sigma0b_manyOneReduces_to_cpls`, `t22_iff_pv1_plus_cpls_sigma1b`, `s22_vs_t22_buss_boundary` | [`T22WitnessingCPLS.lean`](../../PNP/T22WitnessingCPLS.lean#L2113) (`#L2113`, `#L2190`, `#L2338`, `#L2748`) | `#[propext, Classical.choice, Quot.sound]` |

## 2. Relativized Lower Bounds & Five-Level Hierarchy (`3` Modules — `8,648` LoC, `1,962` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| Relativized $T^1_2(\alpha) \to \PLS^\alpha$ witnessing | `RelPV1PLSInstance`, `relPlsSeqCompose`, `relPlsIndCompose`, `t12Alpha_sequent_witnessing_relPLS` | [`RelativizedT12PLSWitnessing.lean`](../../PNP/RelativizedT12PLSWitnessing.lean) | `#[propext, Classical.choice, Quot.sound]` |
| Relativized $S^2_2(\alpha)$ / $T^2_2(\alpha)$ calculi & provability | `RelS22AlphaProof`, `RelT22AlphaProof`, `t22_proves_relativized_cpls`, `s22_proves_relativized_logCpls` | [`RelativizedS22AndT22Calculi.lean`](../../PNP/RelativizedS22AndT22Calculi.lean#L459) (`#L459`, `#L463`, `#L2824`, `#L2838`) | `#[propext, Classical.choice, Quot.sound]` |
| Black-box query lower bounds & $T^1_2(\alpha) \subsetneq T^2_2(\alpha)$ | `pls_cannot_reduce_cpls_blackbox`, `t12_cannot_prove_relativized_cpls`, `fp_cannot_reduce_pls_blackbox` | [`RelativizedT12VsT22Separation.lean`](../../PNP/RelativizedT12VsT22Separation.lean#L2030) (`#L2030`, `#L2158`, `#L2472`) | `#[propext, Classical.choice, Quot.sound]` |
| Relativized chains & conditional collapse | `relativized_tfnp_fp_pls_cpls_strict_chain`, `t12Alpha_strictly_below_t22Alpha`, `t12_eq_t22_sigma1b_implies_cpls_in_pls`, `five_level_relativized_ba_strict_chain` | [`RelativizedT12VsT22Separation.lean`](../../PNP/RelativizedT12VsT22Separation.lean#L2668) (`#L2668`, `#L2689`, `#L2701`, `#L2721`) | `#[propext, Classical.choice, Quot.sound]` |

## 3. Weak-Pigeonhole `TFNP` Lattice & `APC₁` Witnessing (`3` Modules — `6,095` LoC, `1,348` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| `sWPHP`, `LossyCode`, `dWPHP` (choice-free) | `PV1SWPHPInstance`, `PV1LossyCodeInstance`, `PV1DWPHPInstance`, `dwphpInstance_provable_in_apc1` | [`WeakPigeonholeTFNPSubclasses.lean`](../../PNP/WeakPigeonholeTFNPSubclasses.lean#L110) (`#L110`, `#L233`, `#L962`, `#L1050`) | `#[propext]` for `dwphpInstance_provable_in_apc1` |
| Erdős–Szekeres `RamseyTFNP` & `PPLS` upper lattice | `ramsey_erdos_szekeres_total`, `PV1RamseyInstance`, `PV1PPLSInstance`, `weak_pigeonhole_tfnp_lattice_synthesis` | [`WeakPigeonholeTFNPSubclasses.lean`](../../PNP/WeakPigeonholeTFNPSubclasses.lean#L1211) (`#L1211`, `#L1227`, `#L1639`, `#L1798`) | `#[propext, Classical.choice, Quot.sound]` |
| `APC₁` adaptive `dWPHP` witnessing | `DWPHPQueryTree`, `APC1WitnessProof`, `apc1_sigma1b_witnessed_by_dwphp` | [`APC1WitnessingCore.lean`](../../PNP/APC1WitnessingCore.lean#L255) (`#L255`, `#L583`, `#L1961`) | `#[propext, Classical.choice, Quot.sound]` |
| $T^1_2 + \mathrm{WPHP} \equiv \mathrm{PPLS}$ & query LB | `t12_plus_wphp_iff_ppls`, `DetQueryTree`, `dwphp_deterministic_query_lower_bound`, `apc1_witnessing_and_ppls_synthesis` | [`APC1WitnessingAndPPLS.lean`](../../PNP/APC1WitnessingAndPPLS.lean#L2037) (`#L2037`, `#L2089`, `#L2146`, `#L2172`) | `#[propext, Classical.choice, Quot.sound]` |

## 4. `APC₂`, Stockmeyer `#NP`, & `APC₁(α) ⊊ APC₂(α)` (`5` Modules — `8,379` LoC, `2,349` Decls, `1` NC Def)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms / Comp |
| :--- | :--- | :--- | :--- |
| `APC₂` calculus & Carter–Wegman hashing | `APC2Proof`, `apc1_to_apc2`, `gf2LinHash_injective_of_card_sq_lt` | [`APC2HigherApproxCounting.lean`](../../PNP/APC2HigherApproxCounting.lean#L674) (`#L674`, `#L1036`, `#L1511`) | `#[propext, Classical.choice, Quot.sound]` |
| `AM ⊆ Π₂ᵖ`, `BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`, `APC₂ ⊢ Ramsey` | `amAcceptCoins` (`noncomputable`), `am_subset_pi2p_via_apc2`, `apc2_am_refutation_via_dwphp2`, `bppNP_subset_sigma3_pi3_via_apc2`, `apc2_proves_ramsey`, `apc2_higher_approx_counting_synthesis` | [`APC2HigherApproxCounting.lean`](../../PNP/APC2HigherApproxCounting.lean#L1719) (`#L1719`, `#L1882`, `#L1941`, `#L1960`, `#L1978`, `#L1993`) | `amAcceptCoins` is `noncomputable` |
| Relativized `OracleRelPV1Func` & `APC₂(α)` soundness | `OracleRelPV1Func`, `evalORPV1`, `relAPC2_sound` | [`RelativizedAPC2Core.lean`](../../PNP/RelativizedAPC2Core.lean#L53) (`#L53`, `#L64`, `#L1030`) | `#[propext, Classical.choice, Quot.sound]` |
| Relativized `APC₁(α) → APC₂(α)` & `RTree` compiler | `relAPC2_proves_wphp`, `RelAPC1Proof`, `relAPC1_to_relAPC2`, `compileAPC1_wins` | [`RelativizedAPC1VsAPC2.lean`](../../PNP/RelativizedAPC1VsAPC2.lean#L1760) (`#L1760`, `#L2053`, `#L2115`, `#L3030`) | `#[propext, Classical.choice, Quot.sound]` |
| Birthday-paradox separation `APC₁(α) ⊊ APC₂(α)` | `relAPC1_unprovable_wphp`, `apc1Alpha_strictly_below_apc2Alpha` | [`RelativizedAPC1VsAPC2Separation.lean`](../../PNP/RelativizedAPC1VsAPC2Separation.lean#L614) (`#L614`, `#L702`) | `#[propext, Classical.choice, Quot.sound]` |
| Stockmeyer `#NP` isolation & unified atlas | `stockmeyerIsolate`, `stockmeyer_approx_sharp_np`, `stockmeyer_amplified_sharp_np`, `stockmeyer_in_fp_sigma2`, `apc1_subseteq_apc2_and_s32_witnessing`, `relativized_apc1_strictly_below_apc2`, `jerabek_apc1_apc2_tfnp_counting_atlas` | [`StockmeyerApproxSharpNPAndAtlas.lean`](../../PNP/StockmeyerApproxSharpNPAndAtlas.lean#L87) (`#L87`, `#L229`, `#L418`, `#L728`, `#L772`, `#L807`, `#L854`) | `#[propext, Classical.choice, Quot.sound]` |

## 5. Constructive Lower Bounds & `APC₁` PRF Phase Transition (`2` Modules — `2,871` LoC, `271` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| `PV₁`, `PV₁ + tt`, and succinct `APC₁` lower bounds | `pv1_proves_depth2_parity_lb`, `pv1_tt_proves_ac0_parity_lb`, `pv1_tt_proves_monotone_clique_lb`, `apc1_succinct_proves_ac0_parity_lb`, `apc1_succinct_proves_monotone_lb`, `muller_pich_provable_lb_core_synthesis` | [`MullerPichProvableLBCore.lean`](../../PNP/MullerPichProvableLBCore.lean#L677) (`#L677`, `#L1061`, `#L1707`, `#L2143`, `#L2195`, `#L2245`) | `apc1_succinct_proves_ac0_parity_lb`: `#[propext, Quot.sound]` (choice-free); others: `#[propext, Classical.choice, Quot.sound]` |
| Refuter extraction & unconditional PRF separation | `apc1_extracts_ac0_parity_refuter`, `apc1_extracts_monotone_clique_refuter`, `no_ac0_prf_unconditional`, `no_monotone_prf_unconditional` | [`MullerPichBoundedArithPhaseTransition.lean`](../../PNP/MullerPichBoundedArithPhaseTransition.lean#L76) (`#L76`, `#L112`, `#L149`, `#L358`) | `no_ac0_prf_unconditional`: `#[propext, Quot.sound]` (choice-free); others: `#[propext, Classical.choice, Quot.sound]` |
| Bounded-arithmetic & `tt` phase transitions | `muller_pich_bounded_arithmetic_phase_transition`, `muller_pich_tt_proof_complexity_phase_transition`, `muller_pich_grand_synthesis` | [`MullerPichBoundedArithPhaseTransition.lean`](../../PNP/MullerPichBoundedArithPhaseTransition.lean#L433) (`#L433`, `#L513`, `#L564`) | `#[propext, Classical.choice, Quot.sound]` |

## 6. Propositional Ramsey Proof Complexity & `RAMSEY ⊈ PLS` (`5` Modules — `8,356` LoC, `1,504` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| Propositional Ramsey CNFs, Ramsey numbers, scaling | `ramseyCNF`, `diagRamseyCNF`, `diagRamseyCNF_quasipoly_regime_bounds`, `ramseyNumber`, `diagRamseyNumber`, `diagRamseyNumber_bounds` | [`PropositionalRamseyCore.lean`](../../PNP/PropositionalRamseyCore.lean#L442) (`#L442`, `#L446`, `#L639`, `#L1475`, `#L1483`, `#L1570`) | `#[propext, Quot.sound]` / `#[propext, Classical.choice, Quot.sound]` |
| Lexicographic product & depth-2 `TC⁰`-Frege / Frege UBs | `lexProd_ramsey_free`, `lexProd_diagRamsey_sat`, `tc0Frege_proves_ramsey`, `frege_proves_ramsey`, `tc0Frege_proves_diagRamsey_poly`, `frege_proves_diagRamsey_poly` | [`RamseyFregeUpperBounds.lean`](../../PNP/RamseyFregeUpperBounds.lean#L390) (`#L390`, `#L417`, `#L1944`, `#L2015`, `#L2053`, `#L2137`) | `#[propext, Classical.choice, Quot.sound]` |
| Pudlák `WPHP` pullbacks & `DAGRes` / `AC⁰`-Frege LBs | `ac0Frege_ramsey_to_weakPhp`, `dagRes_ramsey_to_ac0Frege_php`, `ac0Frege_diagRamsey_exp_lb`, `dagRes_diagRamsey_pudlak_lb`, `ac0Frege_diagRamsey_superpoly_in_cnfSize`, `dagRes_diagRamsey_superpoly_in_cnfSize`, `ramsey_resolution_vs_frege_separation` | [`RamseyResolutionAndFregeBounds.lean`](../../PNP/RamseyResolutionAndFregeBounds.lean#L2439) (`#L2439`, `#L2513`, `#L2577`, `#L2629`, `#L2740`, `#L2800`, `#L2863`) | `#[propext, Classical.choice, Quot.sound]` |
| Succinct `RAMSEY`, syntactic `PV₁` pullback, `BA` landscape | `SuccinctRamseyInstance`, `succinctRamsey_total`, `pv1WPHPPullbackRamsey`, `pv1_ramsey_extracts_wphp_collision`, `ramsey_bounded_arith_landscape` | [`RamseyBoundedArithAndTFNP.lean`](../../PNP/RamseyBoundedArithAndTFNP.lean#L101) (`#L101`, `#L380`, `#L559`, `#L578`, `#L777`) | `pv1_ramsey_extracts_wphp_collision`: `#[propext, Quot.sound]`; others: `#[propext, Classical.choice, Quot.sound]` |
| Unconditional black-box `RAMSEY ⊈ PLS` & master atlas | `queryRamsey_decision_tree_exp_lb`, `queryRamsey_not_reducible_to_pls`, `ramsey_proof_complexity_and_tfnp_atlas` | [`RamseyBoundedArithAndTFNP.lean`](../../PNP/RamseyBoundedArithAndTFNP.lean#L1134) (`#L1134`, `#L1297`), [`RamseyProofComplexityAtlas.lean`](../../PNP/RamseyProofComplexityAtlas.lean#L319) (`#L319`) | `#[propext, Classical.choice, Quot.sound]` |
