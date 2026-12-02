# Propositional Proof Space in Lean 4

*Pebbling Trade-Offs, All-Field Algebraic Monomial Space, Real-Communication Lifting, Dynamical `Res(k)` Space, Unified ABSRW Space, Optimal `Ω(N / log N)` Superconcentrator Separations, Random `k`-CNF and `WPHP` Space, and Slice-Decomposition Time–Space Trade-Offs*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space complexity spanning Resolution (`TreeRes`, `DAGRes`, simultaneous-erasure `ABSRWRes`, and weakening-free `ResConfigProof`), `Tree-Res(k)` / `Res(k)`, Cutting Planes (`CP`), Nullstellensatz (`NS`), Polynomial Calculus (`PC` / `PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 65 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `e95b7ca5e517653dd3131ad86f5b34ab4420dc50`):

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
3. **All-Field Algebraic `NS_F` and `PCR_F` Pebbling Monomial Space, Degree–Space Separations, and Size–Space Trade-Offs (4 modules, 8,075 LoC):**
   - `PNP/AlgebraicPebblingSpaceCore.lean` (3,482 LoC)
   - `PNP/NullstellensatzSpaceDegreeTradeoff.lean` (2,897 LoC)
   - `PNP/PCRSizeSpaceTradeoffAllFields.lean` (1,333 LoC)
   - `PNP/AlgebraicProofSpaceTradeoffAtlas.lean` (363 LoC)
4. **Bonacina–Galesi Algebraic Monomial-Space Framework (`IsKFamily`, Rational-Expander Online Matchings, Dense/Graph `PHP`, Random `k`-CNFs, and `PCR` Line vs. Monomial/Total Space Separations; 4 modules, 5,269 LoC):**
   - `PNP/BonacinaGalesiMatchingFamiliesCore.lean` (2,243 LoC)
   - `PNP/BonacinaGalesiPHPAndGraphSpaceLB.lean` (859 LoC)
   - `PNP/BonacinaGalesiRandomKCNFSpaceLB.lean` (1,816 LoC)
   - `PNP/AlgebraicMonomialSpaceFrameworkAtlas.lean` (351 LoC)
5. **dRNV Real-Communication Lifting, Monotone Real-Circuit Depth, and Unconditional Cutting Planes Size–Space Trade-Offs (4 modules, 5,547 LoC):**
   - `PNP/RealCommunicationAndDAGProtocolCore.lean` (1,848 LoC)
   - `PNP/DRNVRealCommRoundLifting.lean` (2,264 LoC)
   - `PNP/CuttingPlanesTimeSpaceTradeoffs.lean` (984 LoC)
   - `PNP/RealCommunicationLiftingSpaceAtlas.lean` (451 LoC)
6. **Esteban–Galesi–Messner `Tree-Res(k)` and Dynamical Satisfiability `Res(k)` Space (4 modules, 2,385 LoC):**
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
12. **Paul–Tarjan–Celoni Linear-Size Superconcentrators, `Θ(N / log N)` Black Pebbling, and Unconditional BSIW Separation Discharge (4 modules, 5,069 LoC):**
    - `PNP/SuperconcentratorGraphCore.lean` (2,062 LoC)
    - `PNP/PTCPebblingExpansionSubgraphCore.lean` (1,570 LoC)
    - `PNP/PTCOmegaNOverLogNPebblingLB.lean` (1,245 LoC)
    - `PNP/SuperconcentratorPebblingAtlas.lean` (192 LoC)
13. **Nordström–Håstad Labeled `L`-Configurations, Generalized Blob Pebbling, and `OR₂` Semantic Locality (4 modules, 5,629 LoC):**
    - `PNP/NordstromHastadLConfigPebblingCore.lean` (3,499 LoC)
    - `PNP/NordstromHastadOR2SpaceProjection.lean` (1,280 LoC)
    - `PNP/NordstromHastadNearOptimalSpaceSeparation.lean` (612 LoC)
    - `PNP/OptimalResolutionSpaceSeparationAtlas.lean` (238 LoC)
14. **Ben-Sasson–Nordström General Non-Authoritarian Substitutions and Unconditional Optimal `Ω(N / log N)` Clause-Space Separation (4 modules, 5,950 LoC):**
    - `PNP/BSNSubstitutionPebblingCore.lean` (2,085 LoC)
    - `PNP/BSNUniversalSpaceProjectionCore.lean` (1,795 LoC)
    - `PNP/BSNOptimalNOverLogNSeparation.lean` (1,768 LoC)
    - `PNP/OptimalSpaceLengthBSNAtlas.lean` (302 LoC)
15. **Ben-Sasson–Galesi Matching Games, Random `k`-CNF (`k ≥ 3`) Linear Clause Space, and Arbitrary-`m` `WPHP^m_n` Bounds (4 modules, 3,387 LoC):**
    - `PNP/BSGMatchingGameSpaceCore.lean` (548 LoC)
    - `PNP/BSGExpanderClauseSpaceLB.lean` (664 LoC)
    - `PNP/BSGRandomKCNFSpaceAndWPHP.lean` (1,954 LoC)
    - `PNP/RandomFormulaSpaceBSGAtlas.lean` (221 LoC)
16. **Beame–Beck–Impagliazzo Slice Decompositions, Random-Restriction Narrowing, and Sublinear-Space Trade-Offs (4 modules, 1,431 LoC):**
    - `PNP/BBIKWaySubspaceAndTotalSpaceCore.lean` (800 LoC)
    - `PNP/BBISuperlinearSpaceLowerBound.lean` (279 LoC)
    - `PNP/BBIClauseVsTotalSpaceHierarchy.lean` (233 LoC)
    - `PNP/ResolutionTimeSpaceTradeoffAtlas.lean` (119 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@e95b7ca5`)

| Stack (Module Count) | LoC | `.olean` Decls | Exported | `#[]` | Choice-Free (%) | Computable | `nc` | `.olean` MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stack 1 — Resolution Space & Pebbling (5) | 8,364 | 2,368 | 717 | 162 | 1,093 (46.2%) | 2,367 | 1 | 31.91 |
| Stack 2 — Frege / EF / `AC⁰` Space (4) | 10,628 | 3,061 | 1,606 | 1,086 | 2,652 (86.6%) | 3,061 | 0 | 29.63 |
| Stack 3 — Algebraic `NS`/`PCR` Pebbling Space (4) | 8,075 | 2,059 | 478 | 153 | 543 (26.4%) | 2,011 | 48 | 26.99 |
| Stack 4 — Bonacina–Galesi Monomial Space (4) | 5,269 | 730 | 589 | 38 | 165 (22.6%) | 723 | 7 | 18.34 |
| Stack 5 — dRNV Real-Comm Lifting & `CP` Trade-Offs (4) | 5,547 | 1,138 | 619 | 455 | 917 (80.6%) | 1,138 | 0 | 12.88 |
| Stack 6 — EGM `Tree-Res(k)` & Dynamical Space (4) | 2,385 | 679 | 630 | 255 | 619 (91.2%) | 679 | 0 | 5.81 |
| Stack 7 — ABSRW Unified Propositional Space (4) | 6,758 | 1,264 | 857 | 244 | 677 (53.6%) | 1,240 | 24 | 17.46 |
| Stack 8 — Ben-Sasson Tree vs. DAG & Size–Space (4) | 5,496 | 1,081 | 415 | 64 | 673 (62.3%) | 1,081 | 0 | 19.75 |
| Stack 9 — Nordström Narrow Proofs May Be Spacious (4) | 5,934 | 1,014 | 355 | 101 | 387 (38.2%) | 1,010 | 4 | 12.72 |
| Stack 10 — Galesi–Thapen Pebble-Game Equivalence (4) | 4,437 | 1,141 | 551 | 308 | 931 (81.6%) | 1,141 | 0 | 14.60 |
| Stack 11 — BSIW Near-Optimal Tree vs. DAG (4) | 2,333 | 481 | 448 | 157 | 346 (71.9%) | 481 | 0 | 4.52 |
| Stack 12 — PTC77 Superconcentrators & Black Pebbling (4) | 5,069 | 1,229 | 966 | 164 | 483 (39.3%) | 1,214 | 15 | 16.53 |
| Stack 13 — NH13 `L`-Configuration & `OR₂` Space (4) | 5,629 | 1,553 | 942 | 211 | 698 (44.9%) | 1,552 | 1 | 16.96 |
| Stack 14 — BSN08/11 Optimal `Ω(N / log N)` Separation (4) | 5,950 | 839 | 579 | 110 | 403 (48.0%) | 839 | 0 | 13.06 |
| Stack 15 — BSG03 Random `k`-CNF & `WPHP` Space (4) | 3,387 | 414 | 305 | 33 | 149 (36.0%) | 405 | 9 | 6.43 |
| Stack 16 — BBI16 Subspace & Total-Space Trade-Offs (4) | 1,431 | 228 | 210 | 26 | 89 (39.0%) | 228 | 0 | 2.64 |
| **Grand Total (65 modules)** | **86,692** | **19,279** | **10,267** | **3,567** | **10,825 (56.1%)** | **19,170** | **109** | **250.23** |

Allowed Lean kernel axioms across all 19,279 prebuilt `.olean` constants (measured directly via official `Lean.collectAxioms` over every constant in `env.header.moduleData`) are strictly a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` custom axioms). `maxHeartbeats` overrides appear in `44/65` modules (`31/45` across Stacks 1–11 plus `13/20` across Stacks 12–15 at `800,000`–`1,600,000`, and `0/4` in Stack 16). Direct `import Mathlib` appears in `9/65` modules (`ResolutionBlackboardSpaceCore`, `BonacinaGalesiMatchingFamiliesCore`, `BonacinaGalesiRandomKCNFSpaceLB`, `BSIWNearOptimalDAGToTreeSim`, `SuperconcentratorGraphCore`, `BSNSubstitutionPebblingCore`, `BSNUniversalSpaceProjectionCore`, `BSGMatchingGameSpaceCore`, and `BSGRandomKCNFSpaceAndWPHP`), leaving `56/65` modules (`86.2%`) free of direct Mathlib imports.

## Scope Notes and Mechanized Prior Art

- **Paul–Tarjan–Celoni superconcentrators and unconditional BSIW discharge (Stacks 11 and 12):** Stack 12 proves the existence of linear-size fan-in-`2` superconcentrators (`valiantSC n`, size `≤ 512 n`), constructs the recursive stack `ptcPebDAG m` (`m ≤ numVerts ≤ 205002(m + 1)`), proves exact `Θ(m / log m)` black-pebbling complexity on `ptcPebDAG m`, and unconditionally inhabits Stack 11's `HardBlackPebblingFamily` (`ptcHardBlackPebblingFamily`) and `HardVertexGameFamily` (`ptcHardVertexGameFamily`), yielding the unconditional `2^{Ω(m / log m)}` vs. `O(m)` `TreeRes`-vs.-`DAGRes` separation (`bsiw_ptc_near_optimal_separation`). For general fan-in-`2` DAGs, the pebbling upper bound uses Valiant depth reduction (`O(N log log N / log N)`), and the DAG-to-Tree simulation carries one extra `log log S` factor over BSIW (the Hopcroft–Paul–Valiant `O(N / log N)` simulation is not formalized). Stack 12's own `Ω(m / log m)` lower bound targets black pebbling and `Surv`; Stack 14 upgrades the superconcentrator bottleneck to black–white pebbling.
- **Nordström–Håstad `L`-configurations and Ben-Sasson–Nordström optimal `Ω(N / log N)` separation (Stacks 9, 13, and 14):** Stack 13 formalizes labeled `L`-configurations (`LConfigDeriv`), generalized blob pebbling (`BlobDeriv`), exact `1×` compilation `lConfigDeriv_to_bwPebTrace`, unconditional `OR₂` semantic blob locality (`ImplBlob` step soundness, Hall white-locality, black hitting-set, and disjoint-subgraph capacity), unconditional `Ω(√N)` pyramid and `Ω(log N)` tree separations, and the parametric `Ω(N / log N)` separation under `HardBWPebFamily`. Stack 14 (`0` `noncomputable` declarations) formalizes general `k`-ary non-authoritarian substitution `pebSubstCNF G f` (`xorGadget`, `xnorGadget`, `eq2Gadget`, `maj3Gadget`), proves the black–white superconcentrator bottleneck and two-endpoint `ptc_bw_interval_lemma`, establishes tight `Θ(m / log m)` black–white pebbling on `ptcPebDAG m` (`ptc_bw_pebbling_omega_n_over_log_n`, unconditionally discharging every mathematical obligation of Stack 13's `HardBWPebFamily` interface), proves the unconditional optimal `Ω(N / log N)` clause-space vs. `O(N)` length and `O(1)` width separation (`bsn_optimal_space_vs_length_width_separation`), contrasts it against `O(1)` authoritarian collapse (`idGadget`, `and2Gadget`, `dictator2Gadget`), and lifts exponential (`iterSpineDAG`) and parametric (`csTradeoffDAG`) trade-offs to every non-authoritarian gadget. Direct authoritarian `pebOR2CNF` lower bounds remain conditioned on `OR2SupportWitness` (Nordström–Håstad Sections 5–7 submodular potentials are not formalized), and Esteban–Torán's general `O(N / log N)` clause-space ceiling over arbitrary linear-length refutations is not formalized.
- **Ben-Sasson–Galesi random `k`-CNF and `WPHP^m_n` clause space (Stack 15):** Stack 15 proves rational `(r, 1 + p / d)`-expander and boundary-expander clause-space lower bounds (delegating online-matching construction through `BGOnlineMatching` from Stack 4), juxtaposes exact `n + 1` `ctCNF` clause space against Atserias–Dalmau width-difference `0`, proves linear `Ω(n)` clause space w.h.p. (`1 - O(1 / n)`) for random `k`-CNFs (`k ≥ 4`, `Δ ≥ 2^k`) and random `3`-CNFs (`Δ ≥ 6`), proves superlinear-density scaling using conservative concentration base `expConcBase k = 3 * 3^k * (k - 1)^k` and an extra `d = log₂ Δ + 1` factor (`r = Ω(n / (Δ^{1/(k-2)} log Δ))`), and establishes the `m`-invariant sandwich `n + 1 ≤ clauseSpace(WPHP^m_n) ≤ n + 2` juxtaposed against Buss–Pitassi subexponential (`2^{6 · bpRadius(n)}`) and polynomial (`25 m²`) Resolution size upper bounds.
- **Beame–Beck–Impagliazzo slice decompositions and sublinear-space trade-offs (Stack 16):** Stack 16 (`0` `noncomputable`, `0/4` `maxHeartbeats`) formalizes `T`-slice decompositions, `q`-way and three-valued random-restriction wide-clause killing, and `NarrowSliceChain`, proves an unconditional polynomial length–space trade-off (`n^{2c + 1} < 16 s L`, i.e., `Ω(N^{2 - 1/(c+1)} / s)` vs. `O(N)` length and `≤ 34` space) in the *sublinear* space regime (`s ≤ n / 4`) on `bbiFormula n c`, and maps logarithmic-width narrow chains for arbitrarily large total space `ts`. Beame–Beck–Impagliazzo's formula-specific narrow-progress analysis on grid-like Tseitin formulas yielding superpolynomial length lower bounds at *superlinear* space is not formalized; the corresponding superlinear total-space lower bound (`bbi_superlinear_total_space_length_lb_of_no_narrow_chain`) is explicitly conditional on `no_narrow_chain`.
- **Stacks 1–10 scope boundaries:** Simultaneous-erasure `ABSRWResProof` (`n + 1`) and add-before-erase `ResConfigProof`/`ResSpaceProof` (`n + 2`) connect via `±1` simulations; twin-free `PC_F` separates exponentially from `PCR_F` on wide positive clauses while matching lower bounds hold on constant-width expanders (`GraphPHP` `n ≥ 320,000`, `expanderTseitin3CNF` `m ≥ 1,208`, `graphBijectivePHPCNF` `n ≥ 6,400,000`). Stack 10's `4`-pebble Prover upper bound targets `3`-local `extLopCNF n` (unmodified `gtCNF n` has `narrowWidth ≥ n - 2`), and `gtSolvePebbleGame` yields DAG size `≤ 3(2n + 1)^k` (tightening to `(2n + 1)^k` under `IsKLocalCNF`). Algebraic `PCR_F`/`NS_F` pebbling trade-offs use `csTradeoffDAG`, whereas `CPSpaceProof` achieves lifting-based super-polynomial small-space trade-offs (`drnv_cp_superpoly_tradeoff`). Stack 4 proves the hole-coordinate `fphpCNF` `IsKFamily` obstruction, Stack 6 leaves strictness of `Tree-Res(k) ≤_p Tree-Res(k + 1)` open, and Stack 2 Frege total-space bounds on `phpCNF n` rely on mandatory initial-clause downloads (`MinimallyUnsat`) with a `d -> d + 1` depth bump for constant-slot `AC⁰`-Frege.
- **Prior-art credits:** Propositional Resolution space, black/reversible pebbling, existential pebble games, algebraic proof systems, and DAG communication-protocol modules appear in `cslib-community/cslib-frontier` (surveyed through commits `3229a24a` / `d30b089a`: `Computability/Pebbling/{Basic,BinaryTree,Blocking,Descending,Map,Path,Pyramid,Reversible,ReversiblePath,Words}.lean`, `Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace,TseitinSpace}.lean`, `Communication/DagProtocol.lean`, `Nullstellensatz/Proof.lean`, `PolynomialCalculus/*.lean`, and `SumOfSquares/*.lean`). Independent Lean 4 proof-complexity and complexity-theory developments live in `astrogirlnim/SATurday` (commit `32fbd91a`: `SizeWidth.lean`, `MonotoneCalculus.lean`, `PolyCalc.lean`, `TseitinPC.lean`, `CookReckhow.lean`, `CP*` Clique–Coloring), `open-goat/pequalnp-proofs` (commit `5e243540`: circuit lower bounds, expanders, `CP/TriDag`, `RectConv`), `mcmorrod-web/lean-complexity-theory` (commit `4fa84397`: `ProofComplexity.lean`, `KarchmerWigderson.lean`, `ExtendedFormulations.lean`, `Catalytic.lean`), `Quantyra/*` (`formal-resolution-lower-bounds@906c07b4`, `formal-switching-lemma@f3d7bc84`, `certified-affine-extraction@5b7aecef`), and `Mintpath/kw-games-lean` (commit `c0e3b65e`).

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: Verified BibTeX bibliography (64 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, complete `noncomputable` inventory, and theorem-to-Lean index across all 65 modules.
- `README.md`: This overview document.
