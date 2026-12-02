# Propositional Proof Space in Lean 4

*Pebbling Time--Space Trade-Offs, All-Field Algebraic Monomial Space, Real-Communication Lifting for Cutting Planes, Dynamical `Res(k)` Space, and Constant-Slot Frege Collapse*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space complexity across Resolution, `Tree-Res(k)` / `Res(k)`, Cutting Planes (`CP`), Nullstellensatz (`NS`), Polynomial Calculus Resolution (`PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 25 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `9eae8ea`):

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
3. **All-Field Algebraic `NS_F` & `PCR_F` Pebbling Monomial Space, Degree–Space Separations, and Size–Space Trade-Offs (4 modules, 8,075 LoC):**
   - `PNP/AlgebraicPebblingSpaceCore.lean` (3,482 LoC)
   - `PNP/NullstellensatzSpaceDegreeTradeoff.lean` (2,897 LoC)
   - `PNP/PCRSizeSpaceTradeoffAllFields.lean` (1,333 LoC)
   - `PNP/AlgebraicProofSpaceTradeoffAtlas.lean` (363 LoC)
4. **Bonacina–Galesi Algebraic Monomial-Space Framework (`IsKFamily`, Rational-Expander Online Matchings, Dense/Graph `PHP`, Random `k`-CNFs, & `PCR` Line vs. Monomial/Total Space Separations; 4 modules, 5,269 LoC):**
   - `PNP/BonacinaGalesiMatchingFamiliesCore.lean` (2,243 LoC)
   - `PNP/BonacinaGalesiPHPAndGraphSpaceLB.lean` (859 LoC)
   - `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` (1,816 LoC)
   - `PNP/AlgebraicMonomialSpaceFrameworkAtlas.lean` (351 LoC)
5. **dRNV Real-Communication Lifting, Monotone Real-Circuit Depth, & Unconditional Cutting Planes Size–Space Trade-Offs (4 modules, 5,547 LoC):**
   - `PNP/RealCommunicationAndDAGProtocolCore.lean` (1,848 LoC)
   - `PNP/DRNVRealCommRoundLifting.lean` (2,264 LoC)
   - `PNP/CuttingPlanesTimeSpaceTradeoffs.lean` (984 LoC)
   - `PNP/RealCommunicationLiftingSpaceAtlas.lean` (451 LoC)
6. **Esteban–Galesi–Messner `Tree-Res(k)` & Dynamical Satisfiability `Res(k)` Space (4 modules, 2,385 LoC):**
   - `PNP/TreeResKAndSpaceCore.lean` (1,386 LoC)
   - `PNP/DynamicalSatisfiabilityResKSpace.lean` (634 LoC)
   - `PNP/TreeResKStrictSizeHierarchy.lean` (247 LoC)
   - `PNP/TreeResKAndDynamicalSpaceAtlas.lean` (118 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@9eae8ea`)

| Metric | Stack 1: Res (5) | Stack 2: Frege (4) | Stack 3: Alg Peb (4) | Stack 4: BG15 (4) | Stack 5: dRNV CP (4) | Stack 6: EGM Res(k) (4) | Total (25 modules) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Source lines of code | 8,364 | 10,628 | 8,075 | 5,269 | 5,547 | 2,385 | **40,268** |
| Prebuilt `.olean` constants | 2,368 | 3,061 | 2,059 | 730 | 1,138 | 679 | **10,035** |
| Exported (non-private) decls | 717 | 1,606 | 478 | 589 | 619 | 630 | **4,639** |
| Zero-axiom (`#[]`) decls | 162 | 1,086 | 153 | 38 | 455 | 255 | **2,149** |
| Choice-free declarations | 1,093 (46.2%) | 2,652 (86.6%) | 543 (26.4%) | 165 (22.6%) | 917 (80.6%) | 619 (91.2%) | **5,989 (59.7%)** |
| Computable declarations | 2,367 (99.96%) | 3,061 (100.0%) | 2,011 (97.67%) | 723 (99.04%) | 1,138 (100.0%) | 679 (100.0%) | **9,979 (99.44%)** |
| `noncomputable` decls | 1 | 0 | 48 | 7 | 0 | 0 | **56** |
| `sorryAx` / custom axioms | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | **0 / 0** |
| Compiled `.olean` footprint | 31.91 MiB | 29.63 MiB | 26.99 MiB | 18.34 MiB | 12.88 MiB | 5.81 MiB | **125.56 MiB** |

Allowed Lean kernel axioms across all 10,035 prebuilt `.olean` constants are strictly a subset of `{propext, Classical.choice, Quot.sound}` (`maxHeartbeats` overrides appear in 16/25 modules: 4 earlier modules plus all 12 new modules at `1,200,000`–`1,600,000`; direct `Mathlib` imports appear in 3/25 modules: `ResolutionBlackboardSpaceCore`, `BonacinaGalesiMatchingFamiliesCore`, and `BonacinaGalesiRandomKCNFSpaceLB`).

## Scope Notes and Mechanized Prior Art

- **Clause-space vs. width separation:** Proved on `pebXorCNF (treePebDAG h)` (`cnfWidth ≤ 6`, explicit `O(|V|)` linear-length width-`≤ 6` refutation, and `ClauseSpace ≥ h/2 = Ω(log N)`), separating clause space from every function of width (Nordström 2009) without constructing the asymptotically optimal `Ω(N / log N)` expander separation of Ben-Sasson–Nordström (2008).
- **Resolution and algebraic pebbling trade-offs vs. lifting-based `CP` trade-offs:** Resolution and all-field `PCR_F`/`NS_F` pebbling trade-offs operate on `pebXorCNF (csTradeoffDAG k L m)` (`Ω(B^4/s)` length at `csTradeoffDAG B B (B^2)`). For Cutting Planes (`CPSpaceProof`), Stack 5 establishes unconditional lifting-based super-polynomial small-space trade-offs (`drnv_cp_superpoly_tradeoff`) and exponential constant-space lower bounds on `pebIndCNF h ((256 * tri h)^5)` via real-communication query lifting (de Rezende–Nordström–Vinyals, *FOCS* 2016). Lifting-based super-polynomial small-space *algebraic* (`PCR_F`/`NS_F`) trade-offs (e.g. reversible-pebbling Nullstellensatz) remain outside the algebraic stack.
- **Bonacina–Galesi framework & `FPHP` obstruction:** Stack 4 generalizes all-field `PCR_F` monomial-space lower bounds beyond pebbling via abstract `k`-matching families (`IsKFamily`) and rational-expander online matchings (`BGOnlineMatching`), delivering non-pebbling `Ω(n)` all-field `PCR_F` space on dense `PHP_n`/`OntoPHP_n`, explicit `10`-CNF expander `GraphPHP`/`GraphOntoPHP` (`n ≥ 320000`), and w.h.p. random `k`-CNFs (`k ≥ 4`), plus `≤ 5` line-space `PCR_{𝔽₂}` on `3`-CNF expander Tseitin and `≤ 8` monomial-space `PCR_F` on `wideNegClauseCNF n`. It also formally proves the Filmus–Lauria–Mikša–Nordström–Vinyals obstruction that `fphpCNF n` admits no hole-coordinate `IsKFamily` for `n ≥ 2, k ≥ 4`.
- **`Tree-Res(k)` & dynamical satisfiability scope:** Stack 6 proves `Tree-Res(1) ≡_p TreeRes`, `Tree-Res(k) ≤_p Tree-Res(k + 1)`, exact Strahler space characterization (`treeResK_space_eq_strahler`), dynamical-satisfiability `Res(k)` clause-space lower bounds (`gtCNF_resK_space_lb`), exponential `2^m` `Tree-Res(k)` leaf lower bounds on `gtCNF (2 k m + 2)`, `DAGRes ⋠_p Tree-Res(k)`, and `Tree-Res(k) ⊊_p Res(k)` / `AC⁰`-Frege / `TC⁰`-Frege / Frege. It does **not** prove strictness of the tree-like hierarchy `Tree-Res(k) ⊊_p Tree-Res(k + 1)` or that `Tree-Res(2)` beats `DAGRes`.
- **Frege / `EF` / `AC⁰`-Frege scope:** `linear_totalSpace_of_high_clause_width_or_sensitivity` proves `n ≤ totalSymbolSpace` on `phpCNF n` via mandatory initial-clause `.hyp` download on `MinimallyUnsat` formulas (not a superlinear bounded-width Frege total-space lower bound); `ac0Frege_depth_bump_constant_formula_space` incurs a `d -> d + 1` depth bump and quadratic `5S^2 + 5S + 5` symbol space; non-consumptive blackboard embeddings of `TreeFregeProof`, `TreeResProof`, and `TreeResKProof` carry an explicit `+1` slot slack over exact consumptive Strahler rank.
- **Prior-art credits:** Propositional Resolution space, black/reversible pebbling, algebraic degree/completeness, and DAG communication-protocol modules appear in `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace,TseitinSpace}.lean`, `Computability/Pebbling/*.lean`, `Circuit/{Pebbling,DagProtocol}.lean`, `Communication/DagProtocol.lean`, `Nullstellensatz/Proof.lean`, and `PolynomialCalculus/*.lean`), while `open-goat/pequalnp-proofs` covers circuit lower bounds, expanders, `CP/TriDag`, and `RectConv` with zero overlap on `NSSpaceProof`/`PCRSpaceProof` blackboard space, Bonacina–Galesi matching families, dRNV `Ind_{M^5}` real-communication lifting, or dynamical-satisfiability `Res(k)` space.

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: CrossRef-verified BibTeX bibliography (46 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, theorem-to-Lean index, and complete `noncomputable` inventory.
- `README.md`: This overview document.
