# Propositional Proof Space, Depth, Branchwidth, Caching, Supercritical Trade-Offs, Parity Games, and Effective Simulation in Lean 4

*Pebbling Trade-Offs, All-Field Algebraic Monomial Space, Real-Communication Lifting, Dynamical `Res(k)` Space, Unified ABSRW Space, Optimal `Ω(N / log N)` Superconcentrator Separations, Random `k`-CNF and `WPHP` Space, Slice Trade-Offs, Supercritical Width–Depth, Urquhart Depth and Expander Tseitin Bounds, Width Games, Branchwidth Dichotomy, Formula Caching, Parity Games, and Effective `p`-Simulation*

> **Authorship disclosure:** This manuscript and its accompanying Lean 4 formalization artifacts were authored by an AI agent acting on Josh Liebow-Feeser's behalf.

## Overview

This directory contains the standalone LaTeX manuscript (`main.tex`, compiled to `main.pdf`) and artifact map (`ARTIFACT_MAP.md`) documenting our Lean 4 (`v4.34.0`) formalization of propositional proof-space, proof-depth, width, branchwidth, expander-Tseitin, caching, parity-game, and effective-simulation complexity spanning Resolution (`TreeRes`, `DAGRes`, simultaneous-erasure `ABSRWRes`, and weakening-free `ResConfigProof`), `Tree-Res(k)` / `Res(k)`, Cutting Planes (`CP`), Nullstellensatz (`NS`), Polynomial Calculus (`PC` / `PCR`), Hilbert Frege, Extended Frege (`EF`), and bounded-depth `AC⁰`-Frege.

All 98 source modules live in the public `joshlf/pnp` repository (verified byte-identical at commit `ad39a7d8592b7c52d21759ca07732993a20511e3`):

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
17. **Razborov-Style Supercritical Resolution Width–Depth Trade-Offs (4 modules, 2,293 LoC):**
    - `PNP/SupercriticalResolutionCore.lean` (800 LoC)
    - `PNP/RazborovHardnessCompressionCore.lean` (873 LoC)
    - `PNP/RazborovSupercriticalSeparations.lean` (482 LoC)
    - `PNP/SupercriticalTradeoffsAtlas.lean` (138 LoC)
18. **Urquhart Resolution Depth Complexity and Search-Tree Height Duality (4 modules, 4,847 LoC):**
    - `PNP/ResolutionDepthAndSearchTreeCore.lean` (1,577 LoC)
    - `PNP/UrquhartDepthAdversaryEngine.lean` (804 LoC)
    - `PNP/UrquhartTseitinAndPHPDepthLB.lean` (2,160 LoC)
    - `PNP/ResolutionDepthComplexityAtlas.lean` (306 LoC)
19. **Atserias–Dalmau Existential Pebble Games, Berkholz Width-Saturation Reductions, and Sherali–Adams Consistency (4 modules, 5,507 LoC):**
    - `PNP/ExistentialPebbleConsistencyCore.lean` (1,298 LoC)
    - `PNP/AtseriasDalmauWidthDuality.lean` (1,371 LoC)
    - `PNP/BerkholzResolutionWidthHardness.lean` (2,130 LoC)
    - `PNP/ResolutionWidthGameAndSAAtlas.lean` (708 LoC)
20. **Robertson–Seymour & Alekhnovich–Razborov Branchwidth–Resolution Dichotomy (5 modules, 13,559 LoC):**
    - `PNP/GraphBranchWidthAndTreeWidthCore.lean` (3,189 LoC)
    - `PNP/BoundedBranchWidthFPTResolution.lean` (3,498 LoC)
    - `PNP/AlekhnovichRazborovTseitinWidthLB.lean` (2,655 LoC)
    - `PNP/CanonicalGraphWidthFamilies.lean` (3,492 LoC)
    - `PNP/BranchWidthResolutionDichotomyAtlas.lean` (725 LoC)
21. **Beame–Impagliazzo–Pitassi–Segerlind Memoized DPLL, Formula Caching, and FBDD Separations (4 modules, 7,784 LoC):**
    - `PNP/FormulaCachingAndFBDDCore.lean` (3,309 LoC)
    - `PNP/BIPSFormulaCachingSeparations.lean` (3,437 LoC)
    - `PNP/BIPSFBDDAndCachingLowerBounds.lean` (623 LoC)
    - `PNP/MemoizedDPLLAndCachingAtlas.lean` (415 LoC)
22. **Beckmann–Pudlák–Thapen Propositional Parity-Game Proof Complexity (4 modules, 3,666 LoC):**
    - `PNP/ParityGamePropositionalCore.lean` (1,600 LoC)
    - `PNP/BPTParityGameUpperBounds.lean` (1,222 LoC)
    - `PNP/BPTParityGameLowerBoundsAndHierarchy.lean` (760 LoC)
    - `PNP/ParityGamesProofComplexityAtlas.lean` (84 LoC)
23. **Pitassi–Santhanam Effective `p`-Simulation Complexity, Tseitin Extensions, and Reflection (4 modules, 3,937 LoC):**
    - `PNP/EffectivePSimulationCore.lean` (1,076 LoC)
    - `PNP/PitassiSanthanamEffectiveSeparations.lean` (1,714 LoC)
    - `PNP/PitassiSanthanamAutomAndQBFBridge.lean` (787 LoC)
    - `PNP/EffectiveSimulationComplexityAtlas.lean` (360 LoC)
24. **Urquhart (1987) Expander Tseitin Hard Examples, Balanced Forcing Subsets, Pinsker `8`-Regular Expanders, and Four-Tier Separations (4 modules, 6,340 LoC):**
    - `PNP/Urquhart87ExpanderTseitinCore.lean` (1,068 LoC)
    - `PNP/Urquhart87ResolutionClauseWidthCore.lean` (2,088 LoC)
    - `PNP/Urquhart87TseitinExpResLBTheorem.lean` (2,186 LoC)
    - `PNP/HardExamplesResolutionUrquhart87Atlas.lean` (998 LoC)

## Live Lean 4.34.0 Kernel Audit Summary (`joshlf/pnp@ad39a7d8`)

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
| Stack 17 — Supercritical Width–Depth Trade-Offs (4) | 2,293 | 393 | 379 | 113 | 278 (70.7%) | 392 | 1 | 4.61 |
| Stack 18 — Urquhart11 Resolution Depth Duality (4) | 4,847 | 875 | 639 | 221 | 707 (80.8%) | 875 | 0 | 10.81 |
| Stack 19 — AD08 / Berkholz12 Width & SA (4) | 5,507 | 784 | 596 | 364 | 699 (89.2%) | 784 | 0 | 7.59 |
| Stack 20 — RS91 / AR11 Branchwidth Dichotomy (5) | 13,559 | 2,206 | 891 | 779 | 1,790 (81.1%) | 2,203 | 3 | 28.91 |
| Stack 21 — BIPS10 Formula Caching & FBDD (4) | 7,784 | 1,546 | 1,035 | 455 | 1,093 (70.7%) | 1,545 | 1 | 19.85 |
| Stack 22 — BPT14 Parity-Game Proof Complexity (4) | 3,666 | 726 | 685 | 278 | 688 (94.8%) | 724 | 2 | 6.49 |
| Stack 23 — PS10 Effective `p`-Simulation (4) | 3,937 | 421 | 304 | 72 | 240 (57.0%) | 409 | 12 | 5.16 |
| Stack 24 — Urquhart87 Expander Tseitin Hard Examples (4) | 6,340 | 1,042 | 877 | 107 | 447 (42.9%) | 1,039 | 3 | 15.72 |
| **Grand Total (98 modules)** | **134,625** | **27,272** | **15,673** | **5,956** | **16,767 (61.5%)** | **27,141** | **131** | **349.37** |

Allowed Lean kernel axioms across all 27,272 prebuilt `.olean` constants (measured directly via official `Lean.collectAxioms` over every constant in `env.header.moduleData`) are strictly a subset of `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` custom axioms). `maxHeartbeats` overrides appear in `56/98` modules (`44/65` across Stacks 1–16 plus `12/33` across Stacks 17–24 at `1,200,000`–`1,600,000`, and `0/4` in Stacks 17, 21, 23, and 24). Direct `import Mathlib` appears in `15/98` modules (`9/65` in Stacks 1–16, `2` in Stack 17, and `4/4` in Stack 24), leaving `83/98` modules (`84.7%`) free of direct Mathlib imports.

## Scope Notes and Mechanized Prior Art

- **Paul–Tarjan–Celoni superconcentrators and unconditional BSIW discharge (Stacks 11 and 12):** Stack 12 proves the existence of linear-size fan-in-`2` superconcentrators (`valiantSC n`, size `≤ 512 n`), constructs the recursive stack `ptcPebDAG m` (`m ≤ numVerts ≤ 205002(m + 1)`), proves exact `Θ(m / log m)` black-pebbling complexity on `ptcPebDAG m`, and unconditionally inhabits Stack 11's `HardBlackPebblingFamily` (`ptcHardBlackPebblingFamily`) and `HardVertexGameFamily` (`ptcHardVertexGameFamily`), yielding the unconditional `2^{Ω(m / log m)}` vs. `O(m)` `TreeRes`-vs.-`DAGRes` separation (`bsiw_ptc_near_optimal_separation`). For general fan-in-`2` DAGs, the pebbling upper bound uses Valiant depth reduction (`O(N log log N / log N)`), and the DAG-to-Tree simulation carries one extra `log log S` factor over BSIW (the Hopcroft–Paul–Valiant `O(N / log N)` simulation is not formalized). Stack 12's own `Ω(m / log m)` lower bound targets black pebbling and `Surv`; Stack 14 upgrades the superconcentrator bottleneck to black–white pebbling.
- **Nordström–Håstad `L`-configurations and Ben-Sasson–Nordström optimal `Ω(N / log N)` separation (Stacks 9, 13, and 14):** Stack 13 formalizes labeled `L`-configurations (`LConfigDeriv`), generalized blob pebbling (`BlobDeriv`), exact `1×` compilation `lConfigDeriv_to_bwPebTrace`, unconditional `OR₂` semantic blob locality (`ImplBlob` step soundness, Hall white-locality, black hitting-set, and disjoint-subgraph capacity), unconditional `Ω(√N)` pyramid and `Ω(log N)` tree separations, and the parametric `Ω(N / log N)` separation under `HardBWPebFamily`. Stack 14 (`0` `noncomputable` declarations) formalizes general `k`-ary non-authoritarian substitution `pebSubstCNF G f` (`xorGadget`, `xnorGadget`, `eq2Gadget`, `maj3Gadget`), proves the black–white superconcentrator bottleneck and two-endpoint `ptc_bw_interval_lemma`, establishes tight `Θ(m / log m)` black–white pebbling on `ptcPebDAG m` (`ptc_bw_pebbling_omega_n_over_log_n`, unconditionally discharging every mathematical obligation of Stack 13's `HardBWPebFamily` interface), proves the unconditional optimal `Ω(N / log N)` clause-space vs. `O(N)` length and `O(1)` width separation (`bsn_optimal_space_vs_length_width_separation`), contrasts it against `O(1)` authoritarian collapse (`idGadget`, `and2Gadget`, `dictator2Gadget`), and lifts exponential (`iterSpineDAG`) and parametric (`csTradeoffDAG`) trade-offs to every non-authoritarian gadget. Direct authoritarian `pebOR2CNF` lower bounds remain conditioned on `OR2SupportWitness` (Nordström–Håstad Sections 5–7 submodular potentials are not formalized), and Esteban–Torán's general `O(N / log N)` clause-space ceiling over arbitrary linear-length refutations is not formalized.
- **Ben-Sasson–Galesi random `k`-CNF and `WPHP^m_n` clause space (Stack 15):** Stack 15 proves rational `(r, 1 + p / d)`-expander and boundary-expander clause-space lower bounds (delegating online-matching construction through `BGOnlineMatching` from Stack 4), juxtaposes exact `n + 1` `ctCNF` clause space against Atserias–Dalmau width-difference `0`, proves linear `Ω(n)` clause space w.h.p. (`1 - O(1 / n)`) for random `k`-CNFs (`k ≥ 4`, `Δ ≥ 2^k`) and random `3`-CNFs (`Δ ≥ 6`), proves superlinear-density scaling using conservative concentration base `expConcBase k = 3 * 3^k * (k - 1)^k` and an extra `d = log₂ Δ + 1` factor (`r = Ω(n / (Δ^{1/(k-2)} log Δ))`), and establishes the `m`-invariant sandwich `n + 1 ≤ clauseSpace(WPHP^m_n) ≤ n + 2` juxtaposed against Buss–Pitassi subexponential (`2^{6 · bpRadius(n)}`) and polynomial (`25 m²`) Resolution size upper bounds.
- **Beame–Beck–Impagliazzo slice decompositions and sublinear-space trade-offs (Stack 16):** Stack 16 (`0` `noncomputable`, `0/4` `maxHeartbeats`) formalizes `T`-slice decompositions, `q`-way and three-valued random-restriction wide-clause killing, and `NarrowSliceChain`, proves an unconditional polynomial length–space trade-off (`n^{2c + 1} < 16 s L`, i.e., `Ω(N^{2 - 1/(c+1)} / s)` vs. `O(N)` length and `≤ 34` space) in the *sublinear* space regime (`s ≤ n / 4`) on `bbiFormula n c`, and maps logarithmic-width narrow chains for arbitrarily large total space `ts`. Beame–Beck–Impagliazzo's formula-specific narrow-progress analysis on grid-like Tseitin formulas yielding superpolynomial length lower bounds at *superlinear* space is not formalized; the corresponding superlinear total-space lower bound (`bbi_superlinear_total_space_length_lb_of_no_narrow_chain`) is explicitly conditional on `no_narrow_chain`.
- **Stacks 1–10 scope boundaries:** Simultaneous-erasure `ABSRWResProof` (`n + 1`) and add-before-erase `ResConfigProof`/`ResSpaceProof` (`n + 2`) connect via `±1` simulations; twin-free `PC_F` separates exponentially from `PCR_F` on wide positive clauses while matching lower bounds hold on constant-width expanders (`GraphPHP` `n ≥ 320,000`, `expanderTseitin3CNF` `m ≥ 1,208`, `graphBijectivePHPCNF` `n ≥ 6,400,000`). Stack 10's `4`-pebble Prover upper bound targets `3`-local `extLopCNF n` (unmodified `gtCNF n` has `narrowWidth ≥ n - 2`), and `gtSolvePebbleGame` yields DAG size `≤ 3(2n + 1)^k` (tightening to `(2n + 1)^k` under `IsKLocalCNF`). Algebraic `PCR_F`/`NS_F` pebbling trade-offs use `csTradeoffDAG`, whereas `CPSpaceProof` achieves lifting-based super-polynomial small-space trade-offs (`drnv_cp_superpoly_tradeoff`). Stack 4 proves the hole-coordinate `fphpCNF` `IsKFamily` obstruction, Stack 6 leaves strictness of `Tree-Res(k) ≤_p Tree-Res(k + 1)` open, and Stack 2 Frege total-space bounds on `phpCNF n` rely on mandatory initial-clause downloads (`MinimallyUnsat`) with a `d -> d + 1` depth bump for constant-slot `AC⁰`-Frege.
- **Stacks 17–24 scope notes:** Stack 17 uses an XOR-chain over a Reed–Solomon sparse-overlap block design in the spirit of Razborov (2016) (modest `12c + 4` vs. `13c + 4` width gap, polynomial leaf consequence); Stack 18 covers Resolution/search-tree depth duality (`0` `noncomputable`); Stack 19 formalizes combinatorial Berkholz width-saturation reductions without `P`/`EXPTIME`/`PSPACE`-completeness or `n^{(k-3)/12}` time-hierarchy lower bounds (`0` `noncomputable`); Stack 20 proves `Theta(bw(G))` width on connected bounded-degree Tseitin graphs without general excluded-grid theorems; Stack 21 distinguishes provenance-tracked caching (`FBDD ≡_p FullCache ≡_p RegularRes`) from provenance-free syntactic residual caching (`FormulaCache`/`CompCache`); Stack 22 credits Christoph Dittmann's Isabelle AFP `Parity_Game` (2015) for standalone positional determinacy; Stack 23 uses universal quantification `IsUniformEffPOptimal` for unconditional optimality equivalence while conditioning per-system `IsEffPOptimal` on wrapper-closure (`isEffPOptimal_iff_isPOptimal_of_wrapClosed`); and Stack 24 (`0/4` `maxHeartbeats`) formalizes Urquhart's (1987) balanced forcing-subset `urquhartMu`/`critical_clause_unique_component` mechanism, Pinsker-style probabilistic existence of connected `8`-regular `1/80`-expanders (`m ≥ 80`, infinite hard family at `m ≥ 7,372,800`, size `≥ 2^{n/14745600}`), deterministic `explicitMGTGraph n` (`α = 1/31`, `d ≤ 22`, `n ≥ 6,088,896`), bidirectional `branchWidth`/`treeWidth` Alekhnovich–Razborov bridges, and four-tier `Res`/`AC⁰`-Frege/`AC⁰[2]`-Frege/`Res(⊕)` separations. Conjunct 5 (`L946–L951`) of `urquhart87_grand_atlas` exports a vacuous `KannanTheorem.InPolySigma3` predicate and is strictly excluded from all claims; `urquhart87_situated_in_four_barriers` (`L967`) carries an explicit `[Entailment.Consistent Peano]` assumption. Companion `tree-vs-dag-proof-complexity` covers tree-vs.-DAG, sub-Resolution, random-SAT, and interactive proof complexity without double-counting any of our 98 modules.
- **Prior-art credits:** Exponential DAG Resolution lower bounds for Tseitin expander tautologies and explicit expander constructions already exist in Lean 4 in `cslib-community/cslib-frontier` (surveyed through commit `1f48356f`, `17,196` `.lean` files: `Logics/Propositional/Resolution/{TseitinExpander,TseitinSpace,Space,SpaceWidth,TreeLikeSpace,ExistentialPebble,PigeonholeSpace,WidePigeonholeSpace}.lean`, `Computability/Pebbling/*`, `Logics/SecondOrder/Horn/{PebbleGame,BoundedTreewidth}.lean`, `Problems/HornSAT.lean`, `Foundations/Combinatorics/SimpleGraph/TreeDecomposition/*`, `BranchingProgram/ReadOnce.lean`, `Circuit/NNF/ReadOnce.lean`, `Communication/DagProtocol.lean`, `Nullstellensatz/Proof.lean`, `PolynomialCalculus/*.lean`, and `SumOfSquares/*.lean`), `astrogirlnim/SATurday` (`32fbd91a`: `SizeWidth.lean`, `TseitinExplicit.lean`, `TseitinSize.lean`), `mcmorrod-web/lean-complexity-theory` (`26dd9b5c`: `ProofComplexity.lean`), `Quantyra/formal-resolution-lower-bounds` (`906c07b4`: `K_n` Tseitin DAG-Res LB), and `xliu2022/LPS1988Ramanujan-Lean` (`6221bfc6`: explicit Lubotzky–Phillips–Sarnak Ramanujan Cayley expanders), alongside Isabelle AFP `Parity_Game` (Dittmann 2015), Coq/Ssreflect treewidth-2/graph minors (Doczkal–Pous), `open-goat/pequalnp-proofs`, and `Mintpath/kw-games-lean` (`c0e3b65e`). Stack 24 makes no priority claim on Lean 4 exponential Tseitin DAG-Resolution lower bounds; its contribution is Urquhart's original balanced forcing-subset `urquhartMu`/`critical_clause_unique_component` derivation, Pinsker `Equiv.Perm` `8`-regular expander existence, direct transfer to deterministic `explicitMGTGraph n`, bidirectional `branchWidth`/`treeWidth` Alekhnovich–Razborov bridges, and the four-tier `Res`/`AC⁰`-Frege/`AC⁰[2]`-Frege/`Res(⊕)` synthesis.

## Building the Paper

```bash
make clean && make
```

## Files

- `main.tex`: LaTeX source of the manuscript.
- `main.pdf`: Compiled PDF manuscript.
- `references.bib`: Verified BibTeX bibliography (80 entries).
- `Makefile`: Deterministic `pdflatex`/`bibtex` build script.
- `ARTIFACT_MAP.md`: Module-by-module kernel audit table, complete `noncomputable` inventory, and theorem-to-Lean index across all 98 modules.
- `README.md`: This overview document.
