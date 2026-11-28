# Artifact Map for `ac0-vs-frege-php`

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `509b79f`, Lean `v4.34.0`).

All declarations were audited via `Lean.collectAxioms` with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Module Summary (Audited Metrics)

| Lean Module | LoC | Total Decls | Exported | `#[]` Zero-Axiom | Choice-Free | Uses `Classical.choice` | Computable |
|---|---:|---:|---:|---:|---:|---:|---:|
| `PNP/ParisWilkieAC0FregeCore.lean` | 2,830 | 1,213 | 953 | 863 | 1,213 | 0 | 1,213 |
| `PNP/ParisWilkieAC0FregeIndependence.lean` | 3,098 | 1,284 | 538 | 202 | 1,284 | 0 | 1,284 |
| `PNP/AC0FregePHPSwitchingCore.lean` | 3,498 | 598 | 405 | 233 | 540 | 58 | 598 |
| `PNP/AC0FregePHPKEval.lean` | 2,282 | 371 | 214 | 94 | 313 | 58 | 371 |
| `PNP/AC0FregePHPLowerBound.lean` | 1,028 | 270 | 199 | 21 | 147 | 123 | 270 |
| `PNP/BussFregePHPCountingCore.lean` | 2,499 | 776 | 726 | 272 | 776 | 0 | 776 |
| `PNP/BussFregePHPPolyProof.lean` | 1,368 | 342 | 329 | 36 | 338 | 4 | 342 |
| **Total (7 Modules)** | **16,603** | **4,854** | **3,364** | **1,721** | **4,611** | **243** | **4,854** |

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 2 --- Proof Systems and Propositional Syntax

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 2.1 (`AC02Formula`, XOR-free) | `PNP/AC02FregeWRPBarrierCore.lean` | `AC02Formula`, `AC02Formula.hasNoXor` | — | `[propext, Quot.sound]` (imported) |
| Def. 2.2 (`AC⁰`-Frege `PK_d`) | `PNP/ParisWilkieAC0FregeCore.lean` | `AC0Sequent`, `AC0FregeStep`, `AC0FregeDerivation`, `ac0PKFregeSystem` | L1811, L1873, L2255, L2309 | `[propext, Quot.sound]` |
| Lem. 2.3 (`AC⁰`-Frege soundness) | `PNP/ParisWilkieAC0FregeCore.lean` | `ac0Frege_sound`, `ac0Frege_refutation_sound` | L2281, L2298 | `[propext, Quot.sound]` |
| Def. 2.4 (Unrestricted Frege `PK`) | `PNP/BussFregePHPCountingCore.lean` | `FregeDerivation`, `FregeRefutation`, `pkFregeSystem` | L99, L127, L210 | `[propext, Quot.sound]` |
| Prop. 2.5 (`AC⁰`-Frege $\leftrightarrow$ Frege embedding) | `PNP/BussFregePHPCountingCore.lean` | `ac0Frege_embeds_in_frege`, `FregeDerivation.toAC0Frege`, `frege_refutation_sound` | L173, L181, L204 | `[propext]`, `[propext, Quot.sound]` |
| Def. 2.6 (`p`-simulation) | `PNP/BussFregePHPPolyProof.lean` | `PSimulates`, `cnfSize`, `treeResSystem` | L826, L795, L831 | `#[]` / `[propext, Quot.sound]` |

### Section 3 --- Two-Sorted Bounded Arithmetic and the Paris–Wilkie Translation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 ($V^0$ and $V^0[2]$ syntax & semantics) | `PNP/ParisWilkieAC0FregeCore.lean` | `NumTerm`, `SigmaB0Form`, `satSigmaB0`, `SigmaB0Mod2Form`, `satSigmaB0Mod2` | L100, L235, L261, L673, L701 | `#[]` / `[propext, Quot.sound]` |
| Lem. 3.2 (Capture-free substitution) | `PNP/ParisWilkieAC0FregeCore.lean` | `SigmaB0Form.freshen`, `SigmaB0Form.substNum`, `satSigmaB0_substNum`, `SigmaB0Form.substStr`, `satSigmaB0_substStr` | L321, L639, L644, L2728, L2733 | `[propext, Quot.sound]` |
| Thm. 3.3 (Paris–Wilkie $\Sigma^B_0 \to \mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeCore.lean` | `pwTranslate`, `eval_pwTranslate_eq_satSigmaB0`, `pwNoXorToAC0Circuit`, `paris_wilkie_sigmaB0_to_ac0` | L760, L866, L1548, L1577 | `[propext, Quot.sound]` |
| Cor. 3.4 ($V^0 \subsetneq V^0[2]$ definability) | `PNP/ParisWilkieAC0FregeCore.lean` | `v0_sigmaB0_cannot_define_parity`, `v0_mod2_defines_parity`, `v0_strictly_weaker_than_v0_mod2_definability` | L1714, L1734, L1751 | `[propext, Quot.sound]` |
| Def. 3.5 ($V^0$ sequent calculus) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `V0Proof`, `v0Proof_sound` | L73, L168 | `[propext, Quot.sound]` |
| Thm. 3.6 (Paris–Wilkie proof translation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `compileV0Proof`, `paris_wilkie_v0_proof_to_ac0_frege` | L2144, L2158 | `[propext, Quot.sound]` |
| Cor. 3.7 (Unprovability transfer) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `ac0_frege_superpoly_lb_implies_v0_unprovable`, `ac0_frege_cnf_superpoly_lb_implies_v0_unprovable` | L2245, L2261 | `[propext, Quot.sound]` |
| Thm. 3.8 ($V^0$ $\Sigma^B_1$ witnessing in $\mathrm{AC}^0$) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `SigmaB1Form`, `V0SigmaB1Proof`, `extractV0Witness`, `v0_sigma11_witnessing_in_ac0` | L2440, L2453, L2868, L2881 | `[propext, Quot.sound]` |
| Cor. 3.9 ($V^0 \subsetneq V^0[2]$ provability separation) | `PNP/ParisWilkieAC0FregeIndependence.lean` | `isParityPrefixForm`, `v0_cannot_prove_parity_comprehension`, `v0_mod2_witnesses_parity_prefix`, `v0_strictly_weaker_than_v0_mod2` | L2916, L2971, L3017, L3077 | `[propext, Quot.sound]` |

### Section 4 --- PHP-Switching Lemma, $k$-Evaluations, and Ajtai's $V^0 \nvdash \mathrm{PHP}$

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 4.1 (Partial matchings & enumeration) | `PNP/AC0FregePHPSwitchingCore.lean` | `PMatch`, `allMatchings`, `allMatchings_card_step` | L65, L1163, L1180 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| Def. 4.2 (`PHPTree` & canonical tree) | `PNP/AC0FregePHPSwitchingCore.lean` | `PHPTree`, `PHPTree.trueDiffs`, `PHPTree.allTrue`, `canonPHPTree` | L1239, L1770, L1807, L2010 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (PHP-Switching Lemma) | `PNP/AC0FregePHPSwitchingCore.lean` | `StepCode`, `decodeBad`, `php_switching_lemma`, `exists_good_matching_for_family` | L2378, L2541, L3323, L3438 | `[propext, Classical.choice, Quot.sound]` |
| Lem. 4.4 (Residual-graph lifting & collapse) | `PNP/AC0FregePHPKEval.lean` | `embP`, `embH`, `exists_good_extension_for_family`, `towerUp`, `iterated_php_switching_collapse` | L103, L107, L871, L1331, L1500 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.5 ($k$-evaluation soundness) | `PNP/AC0FregePHPKEval.lean` | `proofClosure`, `kevalTree`, `keval_sound_for_ac0Frege`, `ac0Frege_php_size_lower_bound_of_param` | L1141, L1214, L2202, L2245 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.6 (Exponential & superpoly $\mathrm{AC}^0$-Frege $\mathrm{PHP}_n$ LB) | `PNP/AC0FregePHPLowerBound.lean` | `natRoot`, `ac0_frege_php_exp_lower_bound_of_pow`, `ac0_frege_php_exponential_lower_bound`, `ac0_frege_php_superpoly_lower_bound` | L89, L120, L147, L185 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.7 (Ajtai $V^0 \nvdash \mathrm{PHP}$) | `PNP/AC0FregePHPLowerBound.lean` | `phpSigmaB0Form`, `phpSigmaB0Form_true_standard`, `v0_php_derivation_to_phpCNF_refutation`, `v0_cannot_prove_php` | L251, L256, L511, L938 | `[propext, Classical.choice, Quot.sound]` |
| Cor. 4.8 (Unified Ajtai–KPW synthesis) | `PNP/AC0FregePHPLowerBound.lean` | `ajtai_kpw_php_independence_synthesis` | L994 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Buss's Polynomial-Size Frege Refutation and Proof-System Separations

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 5.1 (`BForm` & budgeted `Derives`) | `PNP/BussFregePHPCountingCore.lean` | `BForm`, `Derives`, `derives_of_valid` | L220, L389, L1064 | `[propext, Quot.sound]` |
| Lem. 5.2 (Polynomial ripple-carry counting trees) | `PNP/BussFregePHPCountingCore.lean` | `addBits`, `countBits`, `countBits_size_le`, `frege_count_inc_single_bit`, `frege_count_const` | L1183, L1469, L1508, L1976, L2061 | `[propext, Quot.sound]` |
| Lem. 5.3 (Counting invariant & hybrids) | `PNP/BussFregePHPCountingCore.lean`, `PNP/BussFregePHPPolyProof.lean` | `frege_le_step`, `hyb`, `frege_php_col_sum_le_n`, `frege_php_row_sum_ge_n_add_1`, `php_refute` | L2131 / L135, L551, L559, L579 | `[propext, Quot.sound]` |
| Thm. 5.4 (Buss polynomial-size Frege $\mathrm{PHP}_n$ proof) | `PNP/BussFregePHPPolyProof.lean` | `PolyBd`, `php_size_bound`, `buss_frege_php_poly_proof` | L614, L675, L786 | `[propext, Quot.sound]` |
| Thm. 5.5 ($p$-simulations by Frege) | `PNP/BussFregePHPPolyProof.lean` | `frege_p_simulates_ac0_frege`, `dagRes_to_frege`, `frege_p_simulates_dagRes`, `frege_p_simulates_treeRes` | L837, L1061, L1101, L1108 | `[propext, Quot.sound]` |
| Thm. 5.6 (Unconditional $\mathrm{TreeRes} \subsetneq_p \mathrm{Frege}$) | `PNP/BussFregePHPPolyProof.lean` | `treeRes_cannot_p_simulate_frege`, `frege_strictly_stronger_than_treeRes`, `frege_exponentially_separates_from_treeRes` | L1246, L1254, L1261 | `[propext, Quot.sound]` |
| Thm. 5.7 (Unconditional $\mathrm{AC}^0\text{-Frege} \subsetneq_p \mathrm{Frege}$) | `PNP/BussFregePHPPolyProof.lean` | `ac0_frege_cannot_p_simulate_frege`, `frege_strictly_stronger_than_ac0_frege`, `frege_exponentially_separates_from_ac0_frege` | L1290, L1298, L1308 | `[propext, Classical.choice, Quot.sound]` |
| Cor. 5.8 (Choice-free conditional & unconditional syntheses) | `PNP/BussFregePHPPolyProof.lean` | `dagRes_cannot_p_simulate_frege_of_php_lower_bound`, `buss_frege_php_and_separation_synthesis`, `buss_frege_php_unconditional_separation_synthesis` | L1317, L1339, L1359 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
