# Artifact Map for `ac0-vs-frege-php`

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `2d48fbf`, Lean `v4.34.0`).

All declarations were audited via `Lean.collectAxioms` and `Lean.isNoncomputable` with zero `sorry`s, zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`), and `14,287/14,287` (`100.0%`) computable definitions.

---

## Module Summary (Audited Metrics at `2d48fbf`)

| Lean Module | LoC | Total Decls | Exported | `#[]` Zero-Axiom | Choice-Free | Uses `Classical.choice` | Computable |
|---|---:|---:|---:|---:|---:|---:|---:|
| `PNP/ParisWilkieAC0FregeCore.lean` | 2,830 | 1,213 | 953 | 863 | 1,213 | 0 | 1,213 |
| `PNP/ParisWilkieAC0FregeIndependence.lean` | 3,098 | 1,284 | 538 | 202 | 1,284 | 0 | 1,284 |
| `PNP/AC0FregePHPSwitchingCore.lean` | 3,498 | 598 | 405 | 233 | 540 | 58 | 598 |
| `PNP/AC0FregePHPKEval.lean` | 2,282 | 371 | 214 | 94 | 313 | 58 | 371 |
| `PNP/AC0FregePHPLowerBound.lean` | 1,028 | 270 | 199 | 21 | 147 | 123 | 270 |
| `PNP/BussFregePHPCountingCore.lean` | 2,499 | 776 | 726 | 272 | 776 | 0 | 776 |
| `PNP/BussFregePHPPolyProof.lean` | 1,368 | 342 | 329 | 36 | 338 | 4 | 342 |
| `PNP/AC0FregeTseitinCore.lean` | 3,137 | 619 | 446 | 112 | 583 | 36 | 619 |
| `PNP/AC0FregeTseitinSeparations.lean` | 3,490 | 1,367 | 165 | 102 | 1,171 | 196 | 1,367 |
| `PNP/ModularFregeCore.lean` | 3,474 | 1,126 | 1,007 | 370 | 1,017 | 109 | 1,126 |
| `PNP/ModularFregeTranslation.lean` | 3,478 | 752 | 474 | 93 | 638 | 114 | 752 |
| `PNP/ModularFregeParisWilkie.lean` | 3,322 | 780 | 631 | 208 | 668 | 112 | 780 |
| `PNP/ModularFregeRefutations.lean` | 3,179 | 511 | 207 | 98 | 393 | 118 | 511 |
| `PNP/ModularFregeSeparations.lean` | 2,824 | 948 | 857 | 54 | 826 | 122 | 948 |
| `PNP/ModularFregeXorFlatCore.lean` | 3,011 | 1,111 | 739 | 151 | 963 | 148 | 1,111 |
| `PNP/ModularFregeGridRefutation.lean` | 2,997 | 1,183 | 134 | 135 | 1,032 | 151 | 1,183 |
| `PNP/ModularFregeGridAssembly.lean` | 2,091 | 678 | 32 | 30 | 654 | 24 | 678 |
| `PNP/ModularFregeHierarchy.lean` | 1,556 | 358 | 80 | 50 | 253 | 105 | 358 |
| **Total (18 Modules)** | **49,162** | **14,287** | **8,136** | **3,124** | **12,809** | **1,478** | **14,287** |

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
| Thm. 6.1 (Ben-Sasson $\mathrm{AC}^0$-Frege Tseitin LB & $\mathrm{AC}^0\text{-Frege} \subsetneq_p \mathrm{AC}^0[2]\text{-Frege}$) | `PNP/AC0FregeTseitinCore.lean`, `PNP/AC0FregeTseitinSeparations.lean` | `benSassonGraph`, `benSassonGraph_degree_le_three`, `ac0Frege_tseitin_exponential_lower_bound`, `ac0Frege_tseitin_hilbert_lower_bound`, `ac02Frege_strictly_p_dominates_ac0Frege`, `ac02_vs_ac0_tseitin_separation` | L1959, L2599 / L1724, L3152, L3448, L3469 | `benSassonGraph`: `[propext, Quot.sound]`; separations: `[propext, Classical.choice, Quot.sound]` |
| Def. 6.2 ($\mathrm{AC}^0[p]$-Frege & soundness) | `PNP/ModularFregeCore.lean` | `AC0ModPFregeDerivation`, `ac0ModPFrege_sound`, `ac0ModPFrege_refutation_sound`, `ac0ModPFregeSystem` | L797, L814, L825 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 ($\mathrm{DAGRes} \subsetneq_p \mathrm{AC}^0\text{-Frege}$, $V^0[p] \to \mathrm{AC}^0[p]\text{-Frege}$, & $p \ne q$ reflection) | `PNP/ModularFregeXorFlatCore.lean`, `PNP/ModularFregeGridRefutation.lean`, `PNP/ModularFregeGridAssembly.lean`, `PNP/ModularFregeTranslation.lean`, `PNP/ModularFregeParisWilkie.lean`, `PNP/ModularFregeRefutations.lean`, `PNP/ModularFregeSeparations.lean`, `PNP/ModularFregeHierarchy.lean` | `dagRes_cannot_p_simulate_ac0PKFrege`, `ac0PKFrege_strictly_p_dominates_dagRes`, `v0ModP_translates_to_ac0ModPFrege`, `ac0ModP_lower_bound_implies_v0ModP_unprovable`, `v0ModP_modQ_reflection_and_incomparability`, `modP_modQ_pairwise_incomparability`, `master_constant_depth_propositional_hierarchy` | L2626, L2655, L2756, L2792 (`Separations`) / L1223, L1265, L1501 (`Hierarchy`) | `[propext, Classical.choice, Quot.sound]` |
