# A Formalized Phase-Transition Atlas for Tree-like versus DAG-like Propositional Proof Complexity in Lean 4

This directory contains the LaTeX manuscript (`main.tex`), BibTeX bibliography (`references.bib`), build script (`Makefile`), and theorem-level trace (`ARTIFACT_MAP.md`) for our paper unifying tree-like versus DAG-like proof complexity and the six-tier SAT-solver lattice in Lean 4.

## Verified Scope (Public Lean 4 Artifact)

Grounded in the 28 audited modules (`67,297` LoC, `16,221` declarations, `8,443` exported, `5,055` [`31.2%`] zero-axiom, `13,707` [`84.5%`] choice-free, `16,215/16,221` [`99.96%`] computable, `6` `noncomputable`, zero `sorry`s, zero custom axioms) in `https://github.com/joshlf/pnp` (commit `7a0d614`):

1. **Six-Tier Resolution and SAT-Solver Lattice (`RegularResAndROBP`, `OrderingPrincipleSeparation`, `RegularVsDAGResolution`, `PoolResolutionCore`, `PoolResStageElim`, `PoolResLemmaExtract`, `PoolResBeatsRegularRes`, `CDCLAssertingLearningCore`, `CDCLRestartsEquivDAGRes` — 9 modules, `17,976` LoC):** Exact $\mathrm{TreeRes} = \mathrm{DPLL}$ and $\mathrm{RegularRes} = \mathrm{SearchROBP}$ dualities; Van Gelder Pool Resolution (`PoolResProof`) with strictly choice-free soundness and linear simulation in `DAGRes`; unconditional exponential separations $\mathrm{TreeRes} \subsetneq_p \mathrm{RegularRes}$ (via $GT_n$) and $\mathrm{RegularRes} \subsetneq_p \mathrm{PoolRes}$ (via $O(k^6)$ pool refutations of deterministic guarded $GT'_k$, Bonet--Buss--Johannsen 2014); genuine `CDCL+Restarts` with unit propagation, asserting `1UIP` clause learning, non-chronological backjumping, and restarts (`cdclSystem`), proving $\mathrm{CDCL+Restarts} \equiv_p \mathrm{DAGRes}$ (Pipatsrisawat--Darwiche 2011; Atserias--Fichte--Thurley 2011) and unifying the complete 6-tier lattice $\mathrm{TreeRes} \subsetneq_p \mathrm{RegularRes} \subsetneq_p \mathrm{PoolRes} \le_p \mathrm{CDCL+Restarts} \equiv_p \mathrm{DAGRes} \equiv_p \mathrm{Res}(1) \subsetneq_p \mathrm{Res}(2) \subsetneq_p \cdots \subsetneq_p \mathrm{Res}(k) \subsetneq_p \mathrm{AC}^0\text{-Frege}$.
2. **Asymmetric Prover--Delayer Games, $\mathrm{LNP}_n$, and Riis Combinatorial Gap (`AsymmetricProverDelayerCore`, `LeastNumberPrincipleSeparations`, `RiisCombinatorialGapTheorem`, `FirstOrderTreeVsDAGResolutionAtlas` — 4 modules, `5,928` LoC):** Pure `Nat` and rational-fraction asymmetric Prover--Delayer games (`NatMassDelayer`, `FracAsymDelayer`), tight $O(\log n)$ symmetric comb ceiling (`combCNF`) vs. $\lfloor (n+1)/2 \rfloor!$ (`phpCNF`) `TreeRes` lower bound, totality-free $\mathrm{LNP}_n$ (`lnpCNF` $O(n^3)$ `RegularRes`/`DAGRes` vs. $2^{n-1}$ `TreeRes`), and Riis's combinatorial gap dichotomy (`riis_combinatorial_gap_dichotomy`: `InfiniteModelOf` $\Rightarrow 2^{\Omega(n)}$ `TreeRes` via König-prefix compactness vs. bounded Herbrand refutation $\Rightarrow \mathrm{poly}(n)$ / $O(1)$ `TreeRes`).
3. **Tree-like vs. DAG-like Cutting Planes & Parity Resolution (`TreeCPCommunicationCore`, `TreeCPDensityCore`, `TreeCPVsDAGCP`, `ResXorLinearAlgebraCore`, `TreeResXorAndAtlas` — 5 modules, `13,877` LoC):** Real-protocol median-split reduction, Lindsey's `IP_2` discrepancy bridge, $\mathrm{IND}_m$-lifted pyramid pebbling ($\mathrm{TreeCP} \subsetneq_p \mathrm{DAG\text{-}CP}$ and $\mathrm{TreeCP} \bowtie_p \mathrm{DAGRes}$), Rado's one-pivot-per-block matroid theorem, and $\mathrm{MAJ}_3$-lifted pyramid pebbling ($\mathrm{TreeRes}(\oplus) \subsetneq_p \mathrm{DAG\text{-}Res}(\oplus)$).
4. **Frege Formula Balancing, $\mathsf{NC}^1$-Frege, and Prover--Liar Games (`FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`, `BussPudlakLiarGameCore`, `BussPudlakGameToFrege`, `BussPudlakFregeGameEquiv` — 6 modules, `16,034` LoC):** Exact constructive collapse $\mathrm{TreeFrege} \equiv_p \mathrm{DAGFrege} \equiv_p \mathrm{LogDepthFrege}$ (Krajíček's binary prefix compilation and Bonet--Buss Theorem 2.2) alongside the round characterization of Frege and constant-depth `AC⁰`-Frege via Prover--Liar games.
5. **OBDD Constraint-Propagation Systems (`OBDDProofSystemCore`, `OBDDFeasibleInterpolation`, `OBDDUnaryCCRefutation`, `OBDDReorderingSeparations` — 4 modules, `13,482` LoC):** $\mathrm{DAGRes} <_p \mathrm{OBDD}(\land,\exists)$ via grid Tseitin formulas, Krajíček's `XBeforeY` monotone feasible interpolation for `Clique--Coloring`, and arbitrary-order exponential separation $\mathrm{OBDD}(\land,\exists) \subsetneq_p \mathrm{OBDD}(\land,\exists,\mathrm{reorder})$.

## Building

```bash
make clean && make
```

This runs three `pdflatex` passes plus `bibtex` to produce `main.pdf`. Run `make clean` to remove intermediate LaTeX artifacts.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
