# Propositional Proof Space in Lean 4

*Pebbling Time--Space Trade-Offs, All-Field Algebraic Space Separation, and Constant-Slot Frege Collapse*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space complexity across Resolution, Cutting Planes (`CP`), Nullstellensatz (`NS`), Polynomial Calculus Resolution (`PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 13 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `55ba32b`, archive `c274cea`):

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
3. **All-Field Algebraic `NS_F` & `PCR_F` Blackboard Monomial Space, XOR-Pebbling Projection, Degree–Space Separations, and Size–Space Trade-Offs (4 modules, 8,075 LoC):**
   - `PNP/AlgebraicPebblingSpaceCore.lean` (3,482 LoC)
   - `PNP/NullstellensatzSpaceDegreeTradeoff.lean` (2,897 LoC)
   - `PNP/PCRSizeSpaceTradeoffAllFields.lean` (1,333 LoC)
   - `PNP/AlgebraicProofSpaceTradeoffAtlas.lean` (363 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@55ba32b`)

| Metric | Resolution Stack (5) | Frege / EF / AC⁰ Stack (4) | Algebraic NS / PCR Stack (4) | Total (13 modules) |
|---|---:|---:|---:|---:|
| Source lines of code | 8,364 | 10,628 | 8,075 | **27,067** |
| Prebuilt `.olean` constants | 2,368 | 3,057 | 2,059 | **7,484** |
| Exported (non-private) declarations | 717 | 1,602 | 478 | **2,797** |
| Zero-axiom (`#[]`) declarations | 162 | 1,086 | 153 | **1,401** |
| Choice-free declarations | 1,093 (46.2%) | 2,648 (86.6%) | 543 (26.4%) | **4,284 (57.2%)** |
| Computable declarations | 2,367 (99.96%) | 3,057 (100.0%) | 2,011 (97.67%) | **7,435 (99.35%)** |
| `noncomputable` declarations | 1 (`PNP.bwPebCost`) | 0 | 48 (13 exp. + 35 priv.) | **49** |
| `sorryAx` / custom axioms | 0 / 0 | 0 / 0 | 0 / 0 | **0 / 0** |
| Compiled `.olean` footprint | 33,464,976 B (31.91 MiB) | 31,064,704 B (29.63 MiB) | 28,297,504 B (26.99 MiB) | **92,827,184 B (88.53 MiB)** |

Allowed Lean kernel axioms across all 7,484 prebuilt `.olean` constants are strictly a subset of `{propext, Classical.choice, Quot.sound}` (`maxHeartbeats` overrides appear in 4/13 modules: `ResolutionBlackboardSpaceCore`, `BlackboardFregeSpaceCore`, `AlgebraicPebblingSpaceCore`, and `NullstellensatzSpaceDegreeTradeoff`; single-module `--sync-elab` elaboration counts `2,028` constants across Stack 3 vs.\ `2,059` prebuilt `.olean` module constants).

## Scope Notes and Mechanized Prior Art

- **Clause-space vs. width separation:** Proved on `pebXorCNF (treePebDAG h)` (`cnfWidth ≤ 6`, explicit `O(|V|)` linear-length width-`≤ 6` refutation, and `ClauseSpace ≥ h/2 = Ω(log N)`), separating clause space from every function of width (Nordström 2009) without constructing the asymptotically optimal `Ω(N / log N)` expander separation of Ben-Sasson–Nordström (2008).
- **Resolution and algebraic time–space trade-offs:** Proved on `pebXorCNF (csTradeoffDAG k L m)` (`N = 1 + k(L+1) + mk`), giving simultaneous linear-length (`≤ 26N + 5` Res, `≤ 1000N + 200` `PCR_F` deg `≤ 6`) and constant-space (`≤ 34` Res, `≤ 22` `PCR_F` deg `≤ 6`) refutations against super-linear multiplicative trade-offs (`q * ((k - 2s) * L - 1) < len` in Res; `q * ((k - (8s + 6)) * L - 1) < 2 * len` in both `PCR_F` and `NS_F` over every `[Field F]`, giving `Ω(B^4 / s)` length at `csTradeoffDAG B B (B^2)`). Lifting-based super-polynomial small-space trade-offs (de Rezende–Nordström–Vinyals, *FOCS* 2016) remain outside this formulation.
- **All-field algebraic space–degree separation:** Over every `[Field F]`, `pebXorCNF (treePebDAG h hh)` admits `O(2^h)` degree-`≤ 6` `PCR_F` refutations while XOR-shadow Hall compression forces `h / 2 ≤ 4 * pcrMonomialSpace π + 4` and `h / 2 ≤ 4 * nsMonomialSpace π + 28`, bypassing the Galesi–Kołodziejczyk–Thapen width-to-space barrier.
- **Sharp quadratic `PHP` total space:** `php_resSpace_totalSpace_sharp_lb` and `php_totalSpace_sharp_lb` hold unconditionally for every `n : Nat` with sharp constant `n^2 / 4` (and hence `n^2 / 64` for `n ≥ 8`).
- **Frege / `EF` / `AC⁰`-Frege scope:** `linear_totalSpace_of_high_clause_width_or_sensitivity` proves `n ≤ totalSymbolSpace` on `phpCNF n` via mandatory initial-clause `.hyp` download on `MinimallyUnsat` formulas (not a superlinear bounded-width Frege total-space lower bound); the quadratic `(w - k)^2 / 8` bound holds for `ResSpaceProof` on `expanderTseitin3CNF`; `ac0Frege_depth_bump_constant_formula_space` incurs a `d -> d + 1` depth bump and quadratic `5S^2 + 5S + 5` symbol space; non-consumptive blackboard embeddings of `TreeFregeProof` and `TreeResProof` carry an explicit `+1` slot slack over exact consumptive Strahler rank.
- **Prior-art credits:** Propositional Resolution space, black/reversible pebbling, and algebraic degree/completeness modules appear in `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace,TseitinSpace}.lean`, `Computability/Pebbling/*.lean`, `Circuit/Pebbling.lean`, `Nullstellensatz/Proof.lean`, and `PolynomialCalculus/*.lean`), while `open-goat/pequalnp-proofs` covers circuit lower bounds, expanders, and algebraic proof/rank-lifting helpers with zero overlap on `NSSpaceProof`/`PCRSpaceProof` proof space. Our formalization adds black–white pebbling, 2-XOR pebbling substitutions and strict clause-space vs. width separation, unconditional Resolution, `NS_F`, and `PCR_F` time–space trade-offs over every `[Field F]`, all-field algebraic monomial-space vs. constant-degree separation, Bonacina–Galesi–Thapen sharp `n^2 / 4` quadratic total space on `phpCNF n`, exact Horton–Strahler tree-blackboard space equivalence, and universal `≤ 5`-slot Frege/`EF`/`AC⁰`-Frege collapse.

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: CrossRef-verified BibTeX bibliography (40 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, theorem-to-Lean index, and complete `noncomputable` inventory.
- `README.md`: This overview document.
