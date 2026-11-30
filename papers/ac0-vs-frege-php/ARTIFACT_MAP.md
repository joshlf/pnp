# Artifact Map for `ac0-vs-frege-php`

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `6705762`, Lean `v4.34.0`).

All declarations were audited via `Lean.collectAxioms` and `Lean.isNoncomputable` with zero `sorry`s, zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`), and `15,423/15,423` (`100.0%`) computable definitions.

---

## Module Summary (Audited Metrics at `6705762`)

| Lean Module | LoC | Total Decls | Exported | `#[]` Zero-Axiom | Choice-Free | Uses `Classical.choice` | Computable |
|---|---:|---:|---:|---:|---:|---:|---:|
| `PNP/ParisWilkieAC0FregeCore.lean` | 2,830 | 1,213 | 953 | 863 | 1,213 | 0 | 1,213 |
| `PNP/ParisWilkieAC0FregeIndependence.lean` | 3,098 | 1,284 | 538 | 202 | 1,284 | 0 | 1,284 |
| `PNP/AC0FregePHPSwitchingCore.lean` | 3,498 | 598 | 405 | 233 | 540 | 58 | 598 |
| `PNP/AC0FregePHPKEval.lean` | 2,282 | 371 | 214 | 94 | 313 | 58 | 371 |
| `PNP/AC0FregePHPLowerBound.lean` | 1,028 | 270 | 199 | 21 | 147 | 123 | 270 |
| `PNP/BussFregePHPCountingCore.lean` | 2,499 | 776 | 739 | 272 | 776 | 0 | 776 |
| `PNP/BussFregePHPPolyProof.lean` | 1,368 | 342 | 329 | 36 | 338 | 4 | 342 |
| `PNP/AC0FregeTseitinCore.lean` | 3,138 | 619 | 446 | 112 | 583 | 36 | 619 |
| `PNP/AC0FregeTseitinSeparations.lean` | 3,490 | 1,367 | 165 | 102 | 1,171 | 196 | 1,367 |
| `PNP/ModularFregeCore.lean` | 3,189 | 1,199 | 839 | 412 | 1,139 | 60 | 1,199 |
| `PNP/ModularFregeTranslation.lean` | 3,123 | 732 | 419 | 53 | 637 | 95 | 732 |
| `PNP/ModularFregeParisWilkie.lean` | 3,322 | 780 | 631 | 208 | 668 | 112 | 780 |
| `PNP/ModularFregeRefutations.lean` | 3,180 | 511 | 207 | 98 | 393 | 118 | 511 |
| `PNP/ModularFregeSeparations.lean` | 2,684 | 983 | 612 | 74 | 875 | 108 | 983 |
| `PNP/ModularFregeXorFlatCore.lean` | 3,011 | 1,111 | 739 | 151 | 963 | 148 | 1,111 |
| `PNP/ModularFregeGridRefutation.lean` | 2,704 | 1,163 | 131 | 144 | 1,096 | 67 | 1,163 |
| `PNP/ModularFregeGridAssembly.lean` | 2,091 | 678 | 32 | 30 | 654 | 24 | 678 |
| `PNP/ModularFregeHierarchy.lean` | 1,556 | 358 | 80 | 50 | 253 | 105 | 358 |
| `PNP/SipserDepthTautologiesCore.lean` | 3,045 | 498 | 389 | 55 | 458 | 40 | 498 |
| `PNP/SipserDepthPHPUpperBound.lean` | 1,838 | 315 | 195 | 42 | 290 | 25 | 315 |
| `PNP/AC0FregeMultiSwitchingCore.lean` | 450 | 104 | 64 | 10 | 87 | 17 | 104 |
| `PNP/AC0FregeDepthHierarchyLB.lean` | 573 | 122 | 57 | 4 | 112 | 10 | 122 |
| `PNP/AC0FregeDepthHierarchyAtlas.lean` | 366 | 29 | 22 | 2 | 26 | 3 | 29 |
| **Total (23 Modules)** | **54,363** | **15,423** | **8,405** | **3,268** | **14,016** | **1,407** | **15,423** |

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 2 --- Proof Systems and Propositional Syntax

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 2.1 (`AC⁰`-Frege `PK_d` & `PK`) | `PNP/ParisWilkieAC0FregeCore.lean`, `PNP/BussFregePHPCountingCore.lean` | `AC0Sequent`, `AC0FregeStep`, `AC0FregeDerivation`, `ac0PKFregeSystem`, `FregeDerivation`, `FregeRefutation`, `pkFregeSystem`, `ac0Frege_refutation_sound`, `frege_refutation_sound`, `ac0Frege_embeds_in_frege` | L1811, L1873, L2255, L2309 / L99, L127, L210 | `[propext, Quot.sound]` |
| Def. 2.2 (`p`-simulation) | `PNP/BussFregePHPPolyProof.lean` | `PSimulates`, `cnfSize`, `treeResSystem` | L826, L795, L831 | `#[]` / `[propext, Quot.sound]` |

### Section 3 --- Two-Sorted Bounded Arithmetic and the Paris–Wilkie Translation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 ($\Sigma^B_0$ and $\Sigma^B_0[2]$ formulas) | `PNP/ParisWilkieAC0FregeCore.lean` | `NumTerm`, `SigmaB0Form`, `satSigmaB0`, `SigmaB0Mod2Form`, `satSigmaB0Mod2`, `substNum`, `satSigmaB0_substNum`, `substStr`, `satSigmaB0_substStr` | L100, L235, L261, L673, L701 | `#[]` / `[propext, Quot.sound]` |
| Thm. 3.2 (Paris–Wilkie $\Sigma^B_0 \to \mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeCore.lean` | `pwTranslate`, `pwNoXorToAC0Circuit`, `paris_wilkie_sigmaB0_to_ac0` | L760, L1548, L1577 | `[propext, Quot.sound]` |
| Cor. 3.3 ($V^0 \subsetneq V^0[2]$ definability) | `PNP/ParisWilkieAC0FregeCore.lean` | `v0_sigmaB0_cannot_define_parity`, `v0_mod2_defines_parity`, `v0_strictly_weaker_than_v0_mod2_definability` | L1714, L1734, L1751 | `[propext, Quot.sound]` |
| Thm. 3.4 (Paris–Wilkie proof translation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `V0Proof`, `v0Proof_sound`, `compileV0Proof`, `paris_wilkie_v0_proof_to_ac0_frege`, `ac0_frege_superpoly_lb_implies_v0_unprovable` | L73, L168, L2144, L2158, L2245 | `[propext, Quot.sound]` |
| Thm. 3.5 ($V^0$ $\Sigma^B_1$ witnessing in $\mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `V0SigmaB1Proof`, `extractV0Witness`, `v0_sigma11_witnessing_in_ac0` | L2453, L2868, L2881 | `[propext, Quot.sound]` |
| Cor. 3.6 ($V^0 \subsetneq V^0[2]$ provability separation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `isParityPrefixForm`, `v0_cannot_prove_parity_comprehension`, `v0_mod2_witnesses_parity_prefix`, `v0_strictly_weaker_than_v0_mod2` | L2916, L2971, L3017, L3077 | `[propext, Quot.sound]` |

### Section 4 --- PHP-Switching Lemma, $k$-Evaluations, and Ajtai's $V^0 \nvdash \mathrm{PHP}$

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (PHP-Switching Lemma) | `PNP/AC0FregePHPSwitchingCore.lean` | `PMatch`, `allMatchings_card_step`, `PHPTree`, `canonPHPTree`, `StepCode`, `decodeBad`, `php_switching_lemma`, `exists_good_matching_for_family` | L65, L1180, L1239, L2010, L2378, L2541, L3323, L3438 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 ($k$-evaluation soundness) | `PNP/AC0FregePHPKEval.lean` | `exists_good_extension_for_family`, `towerUp_le_pow`, `iterated_php_switching_collapse`, `kevalTree`, `keval_sound_for_ac0Frege` | L871, L1141, L1214, L1500, L2202 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (Exponential & superpoly $\mathrm{AC}^0$-Frege $\mathrm{PHP}_n$ LB) | `PNP/AC0FregePHPLowerBound.lean` | `natRoot`, `ac0_frege_php_exponential_lower_bound`, `ac0_frege_php_superpoly_lower_bound` | L89, L147, L185 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.4 (Ajtai $V^0 \nvdash \mathrm{PHP}$) | `PNP/AC0FregePHPLowerBound.lean` | `phpSigmaB0Form`, `phpSigmaB0Form_true_standard`, `v0_php_derivation_to_phpCNF_refutation`, `v0_cannot_prove_php` | L251, L256, L511, L938 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Buss's Polynomial-Size Frege Refutation and Separations

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Lem. 5.1 (Hybrid counting invariants) | `PNP/BussFregePHPCountingCore.lean`, `PNP/BussFregePHPPolyProof.lean` | `BForm`, `Derives`, `derives_of_valid`, `countBits_size_le`, `frege_count_inc_single_bit`, `frege_php_col_sum_le_n`, `frege_php_row_sum_ge_n_add_1` | L220, L389, L1064, L1508, L1976 / L551, L559 | `[propext, Quot.sound]` |
| Thm. 5.2 (Buss polynomial-size Frege $\mathrm{PHP}_n$ proof) | `PNP/BussFregePHPPolyProof.lean` | `buss_frege_php_poly_proof` | L786 | `[propext, Quot.sound]` |
| Thm. 5.3 & Fig. 2 (Simulations & separations) | `PNP/BussFregePHPPolyProof.lean` | `frege_p_simulates_ac0_frege`, `frege_p_simulates_dagRes`, `frege_strictly_stronger_than_treeRes`, `frege_strictly_stronger_than_ac0_frege`, `dagRes_cannot_p_simulate_frege_of_php_lower_bound`, `buss_frege_php_unconditional_separation_synthesis` | L837, L1101, L1254, L1298, L1317, L1359 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Tseitin Separations, Modular $\mathrm{AC}^0[p]$-Frege, and the Constant-Depth Hierarchy

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 6.1 (Ben-Sasson $\mathrm{AC}^0$-Frege Tseitin LB & $\mathrm{AC}^0\text{-Frege} \subsetneq_p \mathrm{AC}^0[2]\text{-Frege}$) | `PNP/AC0FregeTseitinCore.lean`, `PNP/AC0FregeTseitinSeparations.lean` | `benSassonGraph`, `benSassonGraph_degree_le_three`, `ac0Frege_tseitin_exponential_lower_bound`, `ac0Frege_tseitin_hilbert_lower_bound`, `ac02Frege_strictly_p_dominates_ac0Frege`, `ac02_vs_ac0_tseitin_separation` | L1960, L2600 / L1724, L3152, L3448, L3469 | `benSassonGraph`: `[propext, Quot.sound]`; separations: `[propext, Classical.choice, Quot.sound]` |
| Def. 6.2 ($\mathrm{AC}^0[p]$-Frege & soundness) | `PNP/ModularFregeCore.lean` | `AC0ModPFregeDerivation`, `ac0ModPFrege_sound`, `ac0ModPFrege_refutation_sound`, `ac0ModPFregeSystem` | L787, L814, L831, L842 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 ($\mathrm{DAGRes} \subsetneq_p \mathrm{AC}^0\text{-Frege}$, $V^0[p] \to \mathrm{AC}^0[p]\text{-Frege}$, & $p \ne q$ reflection) | `PNP/ModularFregeXorFlatCore.lean`, `PNP/ModularFregeGridRefutation.lean`, `PNP/ModularFregeGridAssembly.lean`, `PNP/ModularFregeTranslation.lean`, `PNP/ModularFregeParisWilkie.lean`, `PNP/ModularFregeRefutations.lean`, `PNP/ModularFregeSeparations.lean`, `PNP/ModularFregeHierarchy.lean` | `v0ModP_translates_to_ac0ModPFrege`, `ac0ModP_lower_bound_implies_v0ModP_unprovable`, `v0ModP_modQ_reflection_and_incomparability`, `modP_modQ_pairwise_incomparability`, `dagRes_cannot_p_simulate_ac0PKFrege`, `ac0PKFrege_strictly_p_dominates_dagRes`, `master_constant_depth_propositional_hierarchy` | L2490, L2515, L2616, L2652 (`Separations`) / L1223, L1265, L1501 (`Hierarchy`) | `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Strict Infinite Depth-by-Depth Hierarchy Inside $\mathrm{AC}^0$-Frege

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 7.1 (Sipser formulas, $B$-ary exact-counting trees, & budgeted derivability) | `PNP/SipserDepthTautologiesCore.lean` | `sipserFormula`, `baryCount`, `AC0DerivesL`, `baryCount_exclusivity`, `baryCount_inc_single_leaf`, `baryCount_all_false`, `baryCount_active_true` | L193, L382, L773, L2127, L2305, L2584, L2697 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Subexponential $B$-ary PHP upper bound & linear-size `depthSepCNF`) | `PNP/SipserDepthPHPUpperBound.lean` | `ac0Frege_php_depth_subexp_ub`, `sepTargetDepth`, `lt_sepTargetDepth`, `depthSepCNF`, `depthSepCNF_unsat`, `depthSepCNF_size_poly`, `ac0Frege_depthSepCNF_poly_ub`, `ac0Frege_depthSepCNF_pk_ub` | L1050, L1590, L1594, L1686, L1690, L1721, L1776, L1830 | `[propext, Classical.choice, Quot.sound]` |
| Lem. 7.3 (Depth-$0$ emptiness & exact-depth padding pullback) | `PNP/AC0FregeMultiSwitchingCore.lean` | `ac0Frege_depth_zero_empty`, `ac0PKFregeSystem_p_simulates_of_le`, `strict_p_separation_of_depth_tradeoff`, `ac0Frege_pad_pullback`, `ac0Frege_php_keval_contradiction`, `ac0Frege_depthSepCNF_pullback_lb` | L106, L164, L178, L340, L433, L442 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.4 (Infinite strict $\mathrm{AC}^0_d$-Frege depth chain on `depthSepCNF` & `phpCNF`) | `PNP/AC0FregeDepthHierarchyLB.lean` | `ac0Frege_depthSepCNF_superpoly_lb`, `ac0Frege_not_p_simulates_higher_depth`, `ac0Frege_php_not_p_simulates_higher_depth`, `ac0Frege_strict_depth_separation`, `depthChain`, `ac0Frege_infinite_strict_depth_chain`, `ac0Frege_strictly_increasing_hierarchy`, `no_fixed_depth_simulates_ac0Frege` | L340, L363, L374, L515, L526, L543, L550, L563 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.5 & Fig. 5 (Prover--Liar depth calibration, $V^0$ bridge, & grand atlas) | `PNP/AC0FregeDepthHierarchyAtlas.lean` | `depthSepCNF_prover_liar_depth_separation`, `v0_paris_wilkie_depth_calibration`, `ac0Frege_depth_hierarchy_grand_atlas` | L122, L256, L294 | `[propext, Classical.choice, Quot.sound]` |
