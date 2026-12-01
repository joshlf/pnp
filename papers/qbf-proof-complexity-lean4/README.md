# Quantified Boolean Formula Proof Complexity, Strategy Extraction, Semantic Capacity Lower Bounds, and Quantified Frege in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** CCC / STOC / LICS / ITP / CPP / SAT
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `0386b93`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, BibTeX bibliography, claim-to-declaration map, and compiled PDF for *Quantified Boolean Formula Proof Complexity, Strategy Extraction, Semantic Capacity Lower Bounds, and Quantified Frege in Lean 4*, grounded in 34 kernel-audited Lean 4 modules (`80,679` lines of code, `15,479` declarations, `7,414` non-private, `4,372` [`28.2%`] empty axiom closure `#[]`, `13,437` [`86.8%`] choice-free, `15,476/15,479` [`99.98%`] computable, `3` `noncomputable` declarations, `0` `sorry`, `0` custom axioms, `240,101,800` B `.olean`):

1. **Core QBF Resolution, Expansion, and Separations (`QBFProofComplexityCore`, `QBFStrategyLowerBounds`, `QBFStrategyAndSeparations` — `8,059` LoC, `1,505` decls, `100.0%` computable):** Formalizes prenex CNF (`PCNF`), Skolem–Herbrand game duality (`evalPCNF_eq_false_iff_exists_strategy`), `Q-Res` (`QResProof`), `QU-Res` (`QUResProof`), `∀Exp+Res` (`ForallExpResProof`), `AC⁰` and decision-tree `∀`-strategy extraction (`qres_extracts_ac0_strategy`, `forallExpRes_extracts_dt_strategy`), `Sigma3Split` lower bounds, `QParity_n` / `QPrefixParity_n` / `Eq_n` / `JMS_n` / `KBKF_n` separations (`Q-Res ⋈_p ∀Exp+Res`, `Q-Res ⊊_p QU-Res`), and the `SelfReduciblePSPACE` / `SplitCNF` synthesis.
2. **Complete 6-System QBF Resolution–Expansion Lattice (`LongDistanceQResCore`, `IRCalcCore`, `IRMCalcCore`, `IRMStrategyExtraction`, `IRMRoundInv`, `IRMCircuitExtraction`, `IRMStrategySoundness`, `QBFExpansionAndLDQResBounds`, `QBFKBKFAndIRCalcBounds`, `QBFKBKFLqCore`, `QBFKBKFLqLowerBound`, `QBFIRCalcKBKFLowerBound`, `QBFLatticeCompleteSeparations` — `32,211` LoC, `3,797` decls, `3,794` computable, `3` `noncomputable`):** Formalizes Balabanov–Jiang `LD-Q-Res` (`LDQResProof`) and Beyersdorff–Chew–Janota `IR-calc` / `IR(M)-calc`, winning and polynomial-circuit strategy extraction (`ldQRes_extracts_poly_circuit_strategy`), `O(n)` `LD-Q-Res` refutations of `QParity_n` and `KBKF_n`, exponential lower bounds on `LQParity_n` and `KBKF-lq_n`, `2^n` `IR-calc` lower bound vs. `O(n³)` `IR(M)-calc` upper bound on `KBKF_n`, all strict `p`-dominations, and all six pairwise exponential incomparabilities (`qbf_resolution_expansion_complete_lattice_atlas`).
3. **Line-Based QBF Frege (`C-Frege + ∀-red`) and Genuine Transfer (`QBFFregeStrategyCore`, `QBFFregeParitySeparation`, `QBFFregeAC0Compile`, `QBFFregeHierarchySim`, `QBFFregeCircuitStrategy`, `QBFFregeReverseTransfer`, `QBFFregeGenuineTransfer` — `18,132` LoC, `3,131` decls, `100.0%` computable):** Formalizes `AC⁰-Frege + ∀-red`, `TC⁰-Frege + ∀-red`, `Frege + ∀-red`, and `EF + ∀-red`, round-by-round `AC⁰` and general Boolean circuit `∀`-strategy extraction, the unconditional `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` separation on `QParity_n`, full hierarchy `p`-simulations, and the Beyersdorff–Bonacina–Chew–Pich circuit-versus-propositional transfer dichotomy (`qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`).
4. **Semantic Cost, Capacity, and Circuit-Free Hard Families (`QBFCostAndCapacityCore`, `QBFCapacityQResLowerBounds`, `QBFSemanticHardFamilies`, `QBFSemanticLowerBoundGrandAtlas` — `7,873` LoC, `1,033` decls, `100.0%` computable):** Formalizes Beyersdorff–Blinkhorn–Hinde universal-block semantic cost (`qbfCost`) and joint-response total cost (`qbfTotalCost`) across arbitrary quantifier alternations, semantic capacity lower bounds (`qRes_size_ge_qbfCost`, `quRes_size_ge_qbfCost`, `forallExpRes_size_ge_qbfTotalCost`, `irCalc_pi2_size_ge_qbfCost`, star-width-bounded `Σ_3` `LD-Q-Res` `ldQRes_sigma3_star_capacity_bound`), `2^n` / `4^n` lower bounds on `equalityQBF`, `twinEqualityQBF` (`Σ_5`), `completionQBF`, and `parityGadgetQBF`, polynomial `LD-Q-Res` (`5n+1`), `IR(M)-calc`, and `AC⁰-Frege + ∀-red` upper bounds yielding circuit-free `Q-Res`, `QU-Res ⊊_p AC⁰-Frege + ∀-red` (`quRes_strictly_p_dominated_by_qAC0Frege_semantic`), and the semantic-vs-circuit dichotomy (`qbf_semantic_vs_circuit_lb_grand_atlas`) contrasting `qbfCost (QParity_n) = 2`.
5. **Quantified Propositional Calculi `G`, `G_i`, and `G_i^*` (`QuantifiedFregeGCore`, `QuantifiedFregeG0AndG1Star`, `QuantifiedFregeGEquiv` — `10,089` LoC, `5,276` decls, `100.0%` computable):** Formalizes Krajíček–Pudlák quantified propositional formulas `QForm`, tree-like `G_i^*` and DAG `G_i`/`G` sequent calculi, constructive equivalences `G_0 ≡_p Frege` (`g0_p_equiv_ef_frege`) and `G_1^* ≡_p Extended Frege` (`g1Star_p_equiv_ef`), stratified hierarchy simulations `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G`, propositional `Σ^q_1-PIND` / binary-doubling `IND` translations paired with `S¹₂` / `T¹₂` witnessing, and bidirectional lower-bound transfers (`g_hierarchy_and_bounded_arith_synthesis`).
6. **Extension-Free `Frege + ∀-red` Formula Strategies, `QParity` `Θ(n²)` Bounds, & Exact Dichotomy (`FregeAndEFForallRedCore`, `QParityFregeForallRedUpperBound`, `BBCPFregeForallRedDichotomy`, `HigherQBFProofComplexityAtlas` — `4,315` LoC, `737` decls, `684` [`92.8%`] choice-free, `100.0%` computable):** Contrasts `EF + ∀-red` (`P/poly` circuit strategies) with extension-free `Frege + ∀-red` (`FormulaUnivStrategy`, nonuniform `NC¹` formula strategies over `{→, ⊥}`), formalizing linear-size decision-list formula extraction (`qFrege_extracts_formula_strategy`), quadratic forward transfer (`qfrege_from_formula_strategy_and_frege`), cubic extension-free reverse transfer (`qfrege_to_formula_strategy_fregeDeriv`), direct balanced-`↔` `O(n²)` `QParity_n` refutations (`qFrege_qparity_quadratic_refutation`, separating `Q-Res, QU-Res, AC⁰-Frege + ∀-red ⊊_p Frege + ∀-red`) matched by Khrapchenko's `n²` formula leaf lower bound (`qparity_formula_strategy_size_lb`, `qfrege_qparity_quadratic_lower_bound`), and the exact formula dichotomy `qfrege_superpoly_iff_frege_hard_or_strategy_not_in_formulaPoly` (`higher_qbf_frege_dichotomy_grand_atlas`).

## Building the Paper

```bash
make clean && make
```

## Verifying the Lean 4 Artifacts

From the root of `https://github.com/joshlf/pnp`:

```bash
./scripts/check.sh
python3 scripts/test_audit.py
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 mapping between paper claims and Lean 4 declarations.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, `Lean.isNoncomputable`, zero `sorry`, zero custom axioms).
