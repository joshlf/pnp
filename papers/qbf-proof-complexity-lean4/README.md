# Quantified Boolean Formula Proof Complexity, Strategy Extraction, and Quantified Frege in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** CCC / STOC / LICS / ITP / CPP / SAT
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `4cf86c8`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, BibTeX bibliography, claim-to-declaration map, and compiled PDF for *Quantified Boolean Formula Proof Complexity, Strategy Extraction, and Quantified Frege in Lean 4*, grounded in 26 kernel-audited Lean 4 modules (`68,843` lines of code, `13,892` declarations, `3,076` exported, `4,066` [`29.3%`] empty axiom closure `#[]`, `12,216` [`87.9%`] choice-free, `13,889/13,892` [`99.98%`] computable, `3` `noncomputable` declarations, `0` `sorry`, `0` custom axioms):

1. **Core QBF Resolution, Expansion, and Separations (`QBFProofComplexityCore`, `QBFStrategyLowerBounds`, `QBFStrategyAndSeparations` — `8,059` LoC, `1,505` decls, `100.0%` computable):** Formalizes prenex CNF (`PCNF`), Skolem–Herbrand game duality (`evalPCNF_eq_false_iff_exists_strategy`), `Q-Res` (`QResProof`), `QU-Res` (`QUResProof`), `∀Exp+Res` (`ForallExpResProof`), `AC⁰` and decision-tree `∀`-strategy extraction (`qres_extracts_ac0_strategy`, `forallExpRes_extracts_dt_strategy`), `Sigma3Split` lower bounds, `QParity_n` / `QPrefixParity_n` / `Eq_n` / `JMS_n` / `KBKF_n` separations (`Q-Res ⋈_p ∀Exp+Res`, `Q-Res ⊊_p QU-Res`), and the `SelfReduciblePSPACE` / `SplitCNF` synthesis.
2. **Complete 6-System QBF Resolution–Expansion Lattice (`LongDistanceQResCore`, `IRCalcCore`, `IRMCalcCore`, `IRMStrategyExtraction`, `IRMRoundInv`, `IRMCircuitExtraction`, `IRMStrategySoundness`, `QBFExpansionAndLDQResBounds`, `QBFKBKFAndIRCalcBounds`, `QBFKBKFLqCore`, `QBFKBKFLqLowerBound`, `QBFIRCalcKBKFLowerBound`, `QBFLatticeCompleteSeparations` — `32,563` LoC, `3,980` decls, `3,977` computable, `3` `noncomputable`):** Formalizes Balabanov–Jiang `LD-Q-Res` (`LDQResProof`) and Beyersdorff–Chew–Janota `IR-calc` / `IR(M)-calc`, winning and polynomial-circuit strategy extraction (`ldQRes_extracts_poly_circuit_strategy`), `O(n)` `LD-Q-Res` refutations of `QParity_n` and `KBKF_n`, exponential lower bounds on `LQParity_n` and `KBKF-lq_n`, `2^n` `IR-calc` lower bound vs. `O(n³)` `IR(M)-calc` upper bound on `KBKF_n`, all strict `p`-dominations, and all six pairwise exponential incomparabilities (`qbf_resolution_expansion_complete_lattice_atlas`).
3. **Line-Based QBF Frege (`C-Frege + ∀-red`) and Genuine Transfer (`QBFFregeStrategyCore`, `QBFFregeParitySeparation`, `QBFFregeAC0Compile`, `QBFFregeHierarchySim`, `QBFFregeCircuitStrategy`, `QBFFregeReverseTransfer`, `QBFFregeGenuineTransfer` — `18,132` LoC, `3,131` decls, `100.0%` computable):** Formalizes `AC⁰-Frege + ∀-red`, `TC⁰-Frege + ∀-red`, `Frege + ∀-red`, and `EF + ∀-red`, round-by-round `AC⁰` and general Boolean circuit `∀`-strategy extraction, the unconditional `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` separation on `QParity_n`, full hierarchy `p`-simulations, and the Beyersdorff–Bonacina–Chew–Pich circuit-versus-propositional transfer dichotomy (`qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`).
4. **Quantified Propositional Calculi `G`, `G_i`, and `G_i^*` (`QuantifiedFregeGCore`, `QuantifiedFregeG0AndG1Star`, `QuantifiedFregeGEquiv` — `10,089` LoC, `5,276` decls, `100.0%` computable):** Formalizes Krajíček–Pudlák quantified propositional formulas `QForm`, tree-like `G_i^*` and DAG `G_i`/`G` sequent calculi, constructive equivalences `G_0 ≡_p Frege` (`g0_p_equiv_ef_frege`) and `G_1^* ≡_p Extended Frege` (`g1Star_p_equiv_ef`), stratified hierarchy simulations `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G`, propositional `Σ^q_1-PIND` / binary-doubling `IND` translations paired with `S¹₂` / `T¹₂` witnessing, and bidirectional lower-bound transfers (`g_hierarchy_and_bounded_arith_synthesis`).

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
