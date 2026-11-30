# A Formalized Phase-Transition Atlas for Tree-like versus DAG-like Propositional Proof Complexity in Lean 4

This directory contains the LaTeX manuscript (`main.tex`), BibTeX bibliography (`references.bib`), build script (`Makefile`), and theorem-level trace (`ARTIFACT_MAP.md`) for our paper unifying tree-like versus DAG-like proof complexity and the six-tier SAT-solver lattice in Lean 4.

## Verified Scope (Public Lean 4 Artifact)

Grounded in the 24 audited modules (`61,507` LoC, `15,003` declarations, `8,080` exported, `4,524` [`30.2%`] zero-axiom, `12,591` [`83.9%`] choice-free, `15,002/15,003` [`99.99%`] computable, `1` `noncomputable`, zero `sorry`s, zero custom axioms) in `https://github.com/joshlf/pnp` (commit `9d78ee4`):

1. **Six-Tier Resolution and SAT-Solver Lattice (`RegularResAndROBP`, `OrderingPrincipleSeparation`, `RegularVsDAGResolution`, `PoolResolutionCore`, `PoolResStageElim`, `PoolResLemmaExtract`, `PoolResBeatsRegularRes`, `CDCLAssertingLearningCore`, `CDCLRestartsEquivDAGRes` — 9 modules, `17,976` LoC):** Exact $\mathrm{TreeRes} = \mathrm{DPLL}$ and $\mathrm{RegularRes} = \mathrm{SearchROBP}$ dualities; Van Gelder Pool Resolution (`PoolResProof`) with strictly choice-free soundness and linear simulation in `DAGRes`; unconditional exponential separations $\mathrm{TreeRes} \subsetneq_p \mathrm{RegularRes}$ (via $GT_n$) and $\mathrm{RegularRes} \subsetneq_p \mathrm{PoolRes}$ (via $O(k^6)$ pool refutations of deterministic guarded $GT'_k$, Bonet--Buss--Johannsen 2014); genuine `CDCL+Restarts` with unit propagation, asserting `1UIP` clause learning, non-chronological backjumping, and restarts (`cdclSystem`), proving $\mathrm{CDCL+Restarts} \equiv_p \mathrm{DAGRes}$ (Pipatsrisawat--Darwiche 2011; Atserias--Fichte--Thurley 2011) and unifying the complete 6-tier lattice $\mathrm{TreeRes} \subsetneq_p \mathrm{RegularRes} \subsetneq_p \mathrm{PoolRes} \le_p \mathrm{CDCL+Restarts} \equiv_p \mathrm{DAGRes} \equiv_p \mathrm{Res}(1) \subsetneq_p \mathrm{Res}(2) \subsetneq_p \cdots \subsetneq_p \mathrm{Res}(k) \subsetneq_p \mathrm{AC}^0\text{-Frege}$.
2. **Tree-like vs. DAG-like Cutting Planes & Parity Resolution (`TreeCPCommunicationCore`, `TreeCPDensityCore`, `TreeCPVsDAGCP`, `ResXorLinearAlgebraCore`, `TreeResXorAndAtlas` — 5 modules, `13,877` LoC):** Real-protocol median-split reduction, Lindsey's `IP_2` discrepancy bridge, $\mathrm{IND}_m$-lifted pyramid pebbling ($\mathrm{TreeCP} \subsetneq_p \mathrm{DAG\text{-}CP}$ and $\mathrm{TreeCP} \bowtie_p \mathrm{DAGRes}$), Rado's one-pivot-per-block matroid theorem, and $\mathrm{MAJ}_3$-lifted pyramid pebbling ($\mathrm{TreeRes}(\oplus) \subsetneq_p \mathrm{DAG\text{-}Res}(\oplus)$).
3. **Frege Formula Balancing, $\mathsf{NC}^1$-Frege, and Prover--Liar Games (`FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`, `BussPudlakLiarGameCore`, `BussPudlakGameToFrege`, `BussPudlakFregeGameEquiv` — 6 modules, `16,172` LoC):** Exact constructive collapse $\mathrm{TreeFrege} \equiv_p \mathrm{DAGFrege} \equiv_p \mathrm{LogDepthFrege}$ (Krajíček's binary prefix compilation and Bonet--Buss Theorem 2.2) alongside the round characterization of Frege and constant-depth `AC⁰`-Frege via Prover--Liar games.
4. **OBDD Constraint-Propagation Systems (`OBDDProofSystemCore`, `OBDDFeasibleInterpolation`, `OBDDUnaryCCRefutation`, `OBDDReorderingSeparations` — 4 modules, `13,482` LoC):** $\mathrm{DAGRes} <_p \mathrm{OBDD}(\land,\exists)$ via grid Tseitin formulas, Krajíček's `XBeforeY` monotone feasible interpolation for `Clique--Coloring`, and arbitrary-order exponential separation $\mathrm{OBDD}(\land,\exists) \subsetneq_p \mathrm{OBDD}(\land,\exists,\mathrm{reorder})$.

## Building

```bash
make clean && make
```

This runs three `pdflatex` passes plus `bibtex` to produce `main.pdf`. Run `make clean` to remove intermediate LaTeX artifacts.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
