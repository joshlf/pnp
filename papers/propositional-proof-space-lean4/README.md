# Propositional Proof Space in Lean 4

*Pebbling Trade-Offs, All-Field Algebraic Monomial Space, Real-Communication Lifting, Dynamical `Res(k)` Space, Unified ABSRW Space, Narrow-vs.-Spacious Separations, Pebbling-Game Equivalence, and Tree-vs.-DAG Resolution*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space complexity spanning Resolution (`TreeRes`, `DAGRes`, simultaneous-erasure `ABSRWRes`, and weakening-free `ResConfigProof`), `Tree-Res(k)` / `Res(k)`, Cutting Planes (`CP`), Nullstellensatz (`NS`), Polynomial Calculus (`PC` / `PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 45 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `f7e303d8bde577717303380e669f749ef0ed08ec`):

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
7. **ABSRW Unified Propositional Proof Space Across Resolution, `PC_F`/`PCR_F`, and Frege (4 modules, 6,758 LoC):**
   - `PNP/ABSRWUnifiedProofSpaceCore.lean` (3,297 LoC)
   - `PNP/ABSRWResolutionClauseSpaceLowerBounds.lean` (1,616 LoC)
   - `PNP/ABSRWPCMonomialSpaceAndFregeSpace.lean` (1,515 LoC)
   - `PNP/UnifiedPropositionalSpaceABSRWAtlas.lean` (330 LoC)
8. **Ben-Sasson Tree-Like vs. DAG Resolution Space and Exponential Size–Space Trade-Offs (4 modules, 5,496 LoC):**
   - `PNP/BenSassonTreeVsDAGSpaceCore.lean` (1,078 LoC)
   - `PNP/BenSassonTreeSpaceLowerBounds.lean` (2,224 LoC)
   - `PNP/BenSassonDAGSizeSpaceTradeoffs.lean` (1,936 LoC)
   - `PNP/ResolutionSizeSpaceTradeoffsBenSassonAtlas.lean` (258 LoC)
9. **Nordström Narrow-vs.-Spacious Resolution and Klawe Pyramid `Ω(√N)` Clause-Space Separation (4 modules, 5,934 LoC):**
   - `PNP/NarrowSpaciousPebblingCore.lean` (2,380 LoC)
   - `PNP/NordstromClauseSpaceProjectionEngine.lean` (1,723 LoC)
   - `PNP/NordstromSpaceVsWidthSeparation.lean` (1,587 LoC)
   - `PNP/NarrowVsSpaciousResolutionAtlas.lean` (244 LoC)
10. **Galesi–Thapen Resolution and Pebbling Games Equivalence and `n^{O(k)}` Proof Search (4 modules, 4,437 LoC):**
    - `PNP/GalesiThapenPebbleGameCore.lean` (941 LoC)
    - `PNP/GalesiThapenGameUpperBoundsAndSearch.lean` (2,552 LoC)
    - `PNP/GalesiThapenDelayerLowerBounds.lean` (649 LoC)
    - `PNP/ResolutionPebbleGameEquivAtlas.lean` (295 LoC)
11. **BSIW Near-Optimal Tree-vs.-DAG Resolution Simulation and Separations (4 modules, 2,333 LoC):**
    - `PNP/BSIWGraphPebblingHardDAGCore.lean` (492 LoC)
    - `PNP/BSIWNearOptimalDAGToTreeSim.lean` (845 LoC)
    - `PNP/BSIWExpTreeVsLinearDAGSeparation.lean` (825 LoC)
    - `PNP/TreeVsDAGNearOptimalResolutionAtlas.lean` (171 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@f7e303d8`)

| Stack (Module Count) | LoC | `.olean` Decls | Exported | `#[]` | Choice-Free (%) | Computable | `nc` | `.olean` MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stack 1 — Resolution Space & Pebbling (5) | 8,364 | 2,368 | 717 | 162 | 1,092 (46.1%) | 2,367 | 1 | 31.91 |
| Stack 2 — Frege / EF / `AC⁰` Space (4) | 10,628 | 3,061 | 1,606 | 1,086 | 2,652 (86.6%) | 3,061 | 0 | 29.63 |
| Stack 3 — Algebraic `NS`/`PCR` Pebbling Space (4) | 8,075 | 2,059 | 478 | 153 | 543 (26.4%) | 2,011 | 48 | 26.99 |
| Stack 4 — Bonacina–Galesi Monomial Space (4) | 5,269 | 730 | 589 | 38 | 165 (22.6%) | 723 | 7 | 18.34 |
| Stack 5 — dRNV Real-Comm Lifting & `CP` Trade-Offs (4) | 5,547 | 1,138 | 619 | 455 | 917 (80.6%) | 1,138 | 0 | 12.88 |
| Stack 6 — EGM `Tree-Res(k)` & Dynamical Space (4) | 2,385 | 679 | 630 | 255 | 619 (91.2%) | 679 | 0 | 5.81 |
| Stack 7 — ABSRW Unified Propositional Space (4) | 6,758 | 1,264 | 857 | 240 | 673 (53.2%) | 1,240 | 24 | 17.46 |
| Stack 8 — Ben-Sasson Tree vs. DAG & Size–Space (4) | 5,496 | 1,081 | 415 | 64 | 671 (62.1%) | 1,081 | 0 | 19.75 |
| Stack 9 — Nordström Narrow Proofs May Be Spacious (4) | 5,934 | 1,014 | 355 | 101 | 387 (38.2%) | 1,010 | 4 | 12.72 |
| Stack 10 — Galesi–Thapen Pebble-Game Equivalence (4) | 4,437 | 1,141 | 551 | 304 | 931 (81.6%) | 1,141 | 0 | 14.60 |
| Stack 11 — BSIW Near-Optimal Tree vs. DAG (4) | 2,333 | 481 | 448 | 157 | 346 (71.9%) | 481 | 0 | 4.52 |
| **Grand Total (45 modules)** | **65,226** | **15,016** | **7,265** | **3,015** | **8,996 (59.9%)** | **14,932** | **84** | **194.61** |

Allowed Lean kernel axioms across all 15,016 prebuilt `.olean` constants are strictly a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` custom axioms). `maxHeartbeats` overrides appear in `31/45` modules (`16/25` baseline modules plus `15/20` new modules across Stacks 7–10 at `800,000`–`1,600,000`; `0/4` in Stack 11). Direct `import Mathlib` appears in `4/45` modules (`ResolutionBlackboardSpaceCore`, `BonacinaGalesiMatchingFamiliesCore`, `BonacinaGalesiRandomKCNFSpaceLB`, and `BSIWNearOptimalDAGToTreeSim`), leaving `41/45` modules (`91.1%`) free of direct Mathlib imports.

## Scope Notes and Mechanized Prior Art

- **Simultaneous-erasure vs. add-before-erase Resolution and `PC_F` vs. `PCR_F` (Stack 7):** `ABSRWResProof` erases obsolete clauses simultaneously with deriving or downloading a new clause, attaining the exact universal `n + 1` clause-space upper bound matching `CT_n` (`ctCNF n`), linked by exact `±1` simulations to add-before-erase `ResConfigProof`/`ResSpaceProof` (`n + 2` bound). Wide positive clauses (`CT_n`, `phpCNF n`) carry `2^n` monomials in `PC_F` without twin variables, separating `PC_F` exponentially from `PCR_F` (`O(n)`). On constant-width expanders (`10`-CNF `GraphPHP` `Ω(n)` at `n ≥ 320000`, `3`-CNF Tseitin `Ω(√m)` at `m ≥ 1208`, and `10`-CNF `graphBijectivePHPCNF` `Ω(√n)` at `n ≥ 6400000`), lower bounds hold in both `PC_F` and `PCR_F` over every field.
- **Ben-Sasson size–space trade-offs and tree-vs.-DAG separations (Stack 8):** The Paul–Tarjan–Celoni (1977) `Ω(n / log n)` superconcentrator black-pebbling lower bound is not formalized at commit `f7e303d8`. Our unconditional `TreeRes` vs. `DAGRes` clause-space separation achieves `Ω(log N)` vs. `O(1)` (`≤ 8`) on `lineXorCNF (2^K)` (`4`-CNF), pyramid `pebORCNF` achieves `Ω(√N)` `TreeRes` space and `2^{Ω(√N)}` `TreeRes` size vs. `O(N)` width-`≤ 4` `DAGRes`, and our unconditional exponential `DAGRes` (and `TreeRes`) length–space trade-off uses `pebXorCNF (iterSpineDAG m d)` (`6`-CNF, `N = Θ(d³)`, `O(N)` length, `O(N^{1/3})` space, and `> 2^d = 2^{Ω(N^{1/3})}` length below clause space `2d + 30`).
- **Narrow proofs may be spacious (Stack 9):** Unconditional `Ω(√N)` pyramid (`h ≤ 6 * clauseSpace + 25` via Klawe's `h ≤ 6 * bwPebCost + 7`) and `Ω(log N)` binary-tree (`h/2 ≤ clauseSpace + 1`) clause-space lower bounds against width `≤ 6` and linear length are proved on `XOR₂`-substituted `pebXorCNF G` (Ben-Sasson–Nordström 2008/2011), contrasted with `≤ 3` constant clause space on unsubstituted `pebCNF G`. Nordström's tree-specific `L`-configuration potential on authoritarian `pebOR2CNF G` is not formalized; the `pebOR2CNF` space projection is conditional on `OR2SupportWitness π s`.
- **Galesi–Thapen pebble-game equivalence and proof search (Stack 10):** Unmodified `gtCNF n` has width-`(n - 1)` no-maximum clauses forcing `narrowWidth ≥ n - 2` (proved explicitly), so the `4`-pebble Prover and width-`≤ 4` `O(n³)` `DAGResProof` upper bound holds on the `3`-local conservative extension `extLopCNF n`. For arbitrary wide-axiom CNFs, `gtSolvePebbleGame` yields DAG size `≤ 3(2n + 1)^k` (tightening to `(2n + 1)^k` under `IsKLocalCNF F k`).
- **BSIW DAG-to-Tree simulation and conditional separation (Stack 11):** The Valiant-cut DAG-to-Tree simulation yields `exp(O(S (log log S)² / log S))` (for `n ≤ S`), one `log log S` factor above BSIW (the Hopcroft–Paul–Valiant pebbling route is not formalized). At commit `f7e303d8`, `HardBlackPebblingFamily` and `HardVertexGameFamily` are uninstantiated hypothesis interfaces, so the `2^{Ω(n / log n)}` vs. `O(n)` separation is conditional, whereas the unconditional complete binary-tree witness `treePebDAG h` (`2^h - 1` vertices) gives polynomial `2^{h - 1}` vs. `O(2^h)` size.
- **Baseline scope boundaries (Stacks 1–6):** Algebraic `PCR_F`/`NS_F` pebbling trade-offs operate on `pebXorCNF (csTradeoffDAG k L m)` (`Ω(B^4/s)` length), whereas Cutting Planes (`CPSpaceProof`) attains unconditional lifting-based super-polynomial small-space trade-offs (`drnv_cp_superpoly_tradeoff`) via real-communication query lifting. Stack 4 records the Filmus–Lauria–Mikša–Nordström–Vinyals obstruction that `fphpCNF n` admits no hole-coordinate `IsKFamily` for `n ≥ 2, k ≥ 4`. Stack 6 proves `Tree-Res(k) ⊊_p Res(k)` / `AC⁰`-Frege without proving strictness of `Tree-Res(k) ≤_p Tree-Res(k + 1)`. Stack 2 linear Frege total-space bounds on `phpCNF n` proceed via mandatory initial-clause `.hyp` download (`MinimallyUnsat`), `ac0Frege_depth_bump_constant_formula_space` incurs a `d -> d + 1` depth bump, and non-consumptive blackboard tree embeddings carry a `+1` slot slack over Strahler rank.
- **Prior-art credits:** Propositional Resolution space, black/reversible pebbling, existential pebble games, algebraic proof systems, and DAG communication-protocol modules appear in `cslib-community/cslib-frontier` (surveyed through commit `d532e4f9`: `Computability/Pebbling/{Basic,BinaryTree,Blocking,Descending,Map,Path,Pyramid,Reversible,ReversiblePath,Words}.lean`, `Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace,TseitinSpace}.lean`, `Communication/DagProtocol.lean`, `Nullstellensatz/Proof.lean`, and `PolynomialCalculus/*.lean`). Additional Lean 4 proof-complexity developments live in `astrogirlnim/SATurday` (`SizeWidth.lean`, `MonotoneCalculus.lean`, `PolyCalc.lean`, `TseitinPC.lean`, `CookReckhow.lean`) and `open-goat/pequalnp-proofs` (circuit lower bounds, expanders, `CP/TriDag`, and `RectConv`).

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: Verified BibTeX bibliography (54 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, complete `noncomputable` inventory, and theorem-to-Lean index across all 45 modules.
- `README.md`: This overview document.
