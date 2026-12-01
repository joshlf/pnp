# Propositional Proof Space in Lean 4

*Pebbling Time–Space Trade-Offs, Quadratic Total Space, and Constant-Slot Frege Collapse*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space complexity across Resolution, Cutting Planes (`CP`), Polynomial Calculus Resolution (`PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 9 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `67a87a2`):

1. **Resolution Clause Space, Black–White Pebbling, Time–Space Trade-Offs, and Sharp Quadratic Total Space (5 modules, 8,364 LoC):**
   - `PNP/ResolutionBlackboardSpaceCore.lean` (2,480 LoC)
   - `PNP/PebblingDAGAndBWCore.lean` (1,719 LoC)
   - `PNP/PebblingSubstitutionTimeSpace.lean` (2,883 LoC)
   - `PNP/BonacinaTotalSpaceLowerBounds.lean` (1,016 LoC)
   - `PNP/ResolutionSpaceTimeGrandAtlas.lean` (266 LoC)
2. **Frege, Extended Frege, and `AC⁰`-Frege Formula Space, Exact Horton–Strahler Tree Space, and Total Symbol-Space Barriers (4 modules, 10,628 LoC):**
   - `PNP/BlackboardFregeSpaceCore.lean` (3,474 LoC)
   - `PNP/EstebanToranStrahlerTreeSpace.lean` (2,312 LoC)
   - `PNP/ConstantFormulaSpaceFregeAndAC0.lean` (3,494 LoC)
   - `PNP/TotalSymbolSpaceLowerBoundsAndAtlas.lean` (1,348 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@67a87a2`)

| Metric | Resolution Space Stack (5) | Frege / EF / AC⁰ Space Stack (4) | Total (9 modules) |
|---|---:|---:|---:|
| Source lines of code | 8,364 | 10,628 | **18,992** |
| Kernel constants | 2,368 | 3,057 | **5,425** |
| Exported (non-private) declarations | 717 | 1,602 | **2,319** |
| Zero-axiom (`#[]`) declarations | 162 | 1,086 | **1,248** |
| Choice-free declarations | 1,093 (46.2%) | 2,648 (86.6%) | **3,741 (69.0%)** |
| Computable declarations | 2,367 (99.96%) | 3,057 (100.0%) | **5,424 (99.98%)** |
| `noncomputable` declarations | 1 (`PNP.bwPebCost`) | 0 | **1** |
| `sorryAx` / custom axioms | 0 / 0 | 0 / 0 | **0 / 0** |
| Compiled `.olean` footprint | 33,464,976 B (31.91 MiB) | 31,064,704 B (29.63 MiB) | **64,529,680 B (61.54 MiB)** |

Allowed Lean kernel axioms across all 5,425 constants are strictly a subset of `{propext, Classical.choice, Quot.sound}`.

## Scope Notes and Mechanized Prior Art

- **Clause-space vs. width separation:** Proved on `pebXorCNF (treePebDAG h)` (`cnfWidth ≤ 6`, explicit `O(|V|)` linear-length width-`≤ 6` refutation, and `ClauseSpace ≥ h/2 = Ω(log N)`), separating clause space from every function of width (Nordström 2009) without constructing the asymptotically optimal `Ω(N / log N)` expander separation of Ben-Sasson–Nordström (2008).
- **Resolution time–space trade-off:** Proved on `pebXorCNF (csTradeoffDAG k L m)` (`N = 1 + k(L+1) + mk`), giving simultaneous linear-length (`≤ 26N + 5`) and constant-space (`≤ 34`) width-`≤ 6` refutations against a super-linear multiplicative trade-off `q * ((k - 2s) * L - 1) < length` whenever `q * 2s < m` (yielding `Ω(mL) = Ω(N^2 / (ks))`), not super-polynomial small-space trade-offs.
- **Sharp quadratic `PHP` total space:** `php_resSpace_totalSpace_sharp_lb` and `php_totalSpace_sharp_lb` hold unconditionally for every `n : Nat` with sharp constant `n^2 / 4` (and hence `n^2 / 64` for `n ≥ 8`).
- **Frege / `EF` / `AC⁰`-Frege scope:** `linear_totalSpace_of_high_clause_width_or_sensitivity` proves `n ≤ totalSymbolSpace` on `phpCNF n` via mandatory initial-clause `.hyp` download on `MinimallyUnsat` formulas (not a superlinear bounded-width Frege total-space lower bound); the quadratic `(w - k)^2 / 8` bound holds for `ResSpaceProof` on `expanderTseitin3CNF`; `ac0Frege_depth_bump_constant_formula_space` incurs a `d -> d + 1` depth bump and quadratic `5S^2 + 5S + 5` symbol space; non-consumptive blackboard embeddings of `TreeFregeProof` and `TreeResProof` carry an explicit `+1` slot slack over exact consumptive Strahler rank.
- **Prior-art credits:** Propositional Resolution space and black/reversible pebbling were independently formalized in `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace,TseitinSpace}.lean`, `Computability/Pebbling/{Basic,BinaryTree,Pyramid,Blocking,Descending,Map,Path,Reversible,ReversiblePath,ReversiblePathReachable,Words}.lean`, and `Circuit/Pebbling.lean`). Our formalization adds black–white pebbling, 2-XOR pebbling substitutions and strict clause-space vs. width separation, unconditional Resolution time–space trade-offs, Bonacina–Galesi–Thapen sharp `n^2 / 4` quadratic total space on `phpCNF n`, exact Horton–Strahler tree-blackboard space equivalence, and universal `≤ 5`-slot Frege/`EF`/`AC⁰`-Frege collapse.

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: CrossRef-verified BibTeX bibliography (36 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, theorem-to-Lean index, and complete `noncomputable` inventory.
- `README.md`: This overview document.
