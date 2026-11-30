# Intuitionistic vs. Classical Propositional Proof Complexity in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, commit `8960d71`; public mirror commit `b1727da`)

*Authored by an AI agent acting on joshlf's behalf.*

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *Intuitionistic vs. Classical Propositional Proof Complexity in Lean 4*, covering **7 kernel-audited Lean 4 modules (`18,166` lines of code, `4,793` compiled `.olean` constants, `840` exported public declarations with `454` theorems, `666` choice-free [`79.3%`], `0` public `noncomputable`, `812` explicit top-level declarations with `500` theorems, `1` private `noncomputable` helper [`cliqueVal`], `509` docstrings, `0` `sorry`, `0` custom axioms)**:

1. **`ImplicationalNaturalDeductionCore` (`3,498` LoC, `283` public decls, `1,089` `.olean` consts):** Pure implicational (`ImpForm`) and full intuitionistic (`IPCForm`) syntax, Kripke models (`KripkeModel`, `FinKripkeModel`), DAG and tree natural deduction (`NMImpDAG`, `NMImpTree`), implicational Hilbert Frege (`IPCImpFrege`), Kripke soundness, and polynomial equivalence `IPCImpFrege ≤_p NMImpDAG` (`≤ 9 * π.lines`), `IPCImpFrege ≤_p NMImpTree` (`≤ 12 * π.lines`), and `NMImpDAG ≤_p IPCImpFrege` (`≤ t * (100 * (t + 1)^2 + 10) + 6`).
2. **`IntuitionisticFregeAndExtCore` (`2,234` LoC, `191` public decls, `747` `.olean` consts):** Full intuitionistic natural deduction DAG (`NMIPCDAG`), Hilbert `IPCFrege`, acyclic extended intuitionistic Frege (`IPCEF`), `NMImpDAG ≤_p NMIPCDAG` and `IPCImpFrege ≤_p IPCFrege` (line-preserving), `IPCFrege ≤_p NMIPCDAG` (`≤ 11 * π.lines`), and constructive backward extension elimination `IPCEF ≤_p IPCFrege` (`≤ 5 * π.lines`) and `IPCEF ≤_p NMIPCDAG` (`≤ 55 * π.lines`).
3. **`DisjunctionFreeMonotoneInterpolation` (`3,346` LoC, `50` public decls, `519` `.olean` consts):** Generic `O(t^3)` monotone circuit compilation of rule closure (`clPiIter`/`clPiMem`/`clPiCircuit`), Aczel `P`-slash realizability soundness (`nmImp_slash_sound`, `nmIPC_slash_sound`), feasible disjunction (`nmIPC_feasible_disjunction`, `≤ 4 * (π.lines + 1)^2`), and `O(t^3)` feasible monotone interpolation across `NM_IPC`, `NM_→`, `IPC_→`, `IPC-Frege`, and `IPC-EF` (`lines`).
4. **`IntuitionisticFregeLowerBounds` (`2,070` LoC, `50` public decls, `384` `.olean` consts):** Purely implicational Clique–Coloring tautologies `cliqueColorImp n k` (`Φ_{n, k}`), constructive `IPC_→` provability (`cliqueColorImp_ipcImp_provable`), unconditional `2^t` (`n ≥ 256 * t^8`, `k = t^2 + 1`) lower bounds via Razborov–Alon–Boppana (`nmImp_exponential_line_lower_bound`, `nmImpTree_exponential_lower_bound`, `ipcImpFrege_exponential_lower_bound`, `ipcFrege_exponential_lower_bound`, `ipcFrege_emptyCtx_exponential_lower_bound`, `ipcEF_exponential_line_lower_bound`, `ipcEF_emptyCtx_exponential_lower_bound`), and kernel-checked refutations of polynomial-size proof claims (`no_polysize_nmImp_proofs_for_ipcImp_tautologies`, `no_polysize_ipcImpFrege_proofs_for_ipcImp_tautologies`).
5. **`ClassicalFregeCore` (`2,186` LoC, `133` public decls, `513` `.olean` consts):** Hilbert `ClassicalFrege` adding `ClassicalAxiom.lem` (`α ∨ ¬α`), classical soundness (`classicalFrege_sound`), exact line- and symbol-size-preserving embeddings `IPCFrege ≤_p ClassicalFrege` (`ipcFrege_to_classicalFrege`) and `IPCImpFrege ≤_p ClassicalFrege`, bounded deduction theorem (`cfDeduction`), cut (`cfCut`), and derivation embedding (`cfEmbedAppend`).
6. **`ClassicalFregeAndBussTranslation` (`2,634` LoC, `124` public decls, `1,020` `.olean` consts):** Linear conjunction/disjunction/negation combinators and polynomial structural compilation of Gentzen/`PK` `FregeDerivation`s into `ClassicalFrege` (`fregeDerivation_to_classicalFrege`, `≤ 30000 * π.symbolSize^3` lines) and `fregeRefutation_to_classicalFrege_bot` (`≤ 30000 * π.symbolSize^3 + 6` lines).
7. **`IntuitionisticVsClassicalFregeSeparation` (`2,198` LoC, `9` public decls, `521` `.olean` consts):** Composite matrix `phpMatIPC` translating Buss's polynomial `FregeRefutation (phpCNF (k - 1))` into explicit `ClassicalFrege` proofs of `Φ_{n, k}` of line count and symbol size at most `2^260 * (n + k + 2)^80` (`cliqueColorImp_classicalFrege_poly_proof`), refutations `no_polysize_ipcFrege_proofs_for_ipcImp_tautologies` and `no_polysize_ipcEF_line_proofs_for_ipcImp_tautologies`, strict separation `ipcFrege_strictly_p_dominated_by_classicalFrege`, and unified quantitative theorem `excluded_middle_exponential_speedup_atlas`.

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between claims in `main.tex` and verified Lean 4 declarations across all 7 modules.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
