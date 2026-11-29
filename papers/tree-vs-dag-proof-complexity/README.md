# A Formalized Phase-Transition Atlas for Tree-like versus DAG-like Propositional Proof Complexity in Lean 4

This directory contains the LaTeX manuscript (`main.tex`), BibTeX bibliography (`references.bib`), build script (`Makefile`), and theorem-level trace (`ARTIFACT_MAP.md`) for our paper unifying tree-like versus DAG-like proof complexity in Lean 4.

## Verified Scope (Public Lean 4 Artifact)

Grounded in the 18 audited modules (`48,768` LoC, `12,769` declarations, `10,886` choice-free, `12,768` computable, `1` `noncomputable`, zero `sorry`s, zero custom axioms) in `https://github.com/joshlf/pnp` (commit `514476a`):

1. **Resolution Refinement Hierarchy (`RegularResAndROBP`, `OrderingPrincipleSeparation`, `RegularVsDAGResolution`)**: Exact $\mathrm{RegularRes} = \mathrm{SearchROBP}$ duality and strict exponential separations $\mathrm{TreeRes} \subsetneq_p \mathrm{RegularRes} \subsetneq_p \mathrm{DAGRes}$ via $GT_n$ and deterministic guarded $GT'_k$.
2. **Tree-like vs. DAG-like Cutting Planes & Parity Resolution (`TreeCPCommunicationCore`, `TreeCPDensityCore`, `TreeCPVsDAGCP`, `ResXorLinearAlgebraCore`, `TreeResXorAndAtlas`)**: Real-protocol median-split reduction, Lindsey's `IP_2` discrepancy bridge, $\mathrm{IND}_m$-lifted pyramid pebbling ($\mathrm{TreeCP} \subsetneq_p \mathrm{DAG\text{-}CP}$ and $\mathrm{TreeCP} \bowtie_p \mathrm{DAGRes}$), Rado's one-pivot-per-block matroid theorem, and $\mathrm{MAJ}_3$-lifted pyramid pebbling ($\mathrm{TreeRes}(\oplus) \subsetneq_p \mathrm{DAG\text{-}Res}(\oplus)$).
3. **Frege Formula Balancing, $\mathsf{NC}^1$-Frege, and Prover–Liar Games (`FregeTreeAndDepthCore`, `SpiraFormulaBalancing`, `FregeTreeAndLogDepthEquiv`, `BussPudlakLiarGameCore`, `BussPudlakGameToFrege`, `BussPudlakFregeGameEquiv`)**: Exact constructive collapse $\mathrm{TreeFrege} \equiv_p \mathrm{DAGFrege} \equiv_p \mathrm{LogDepthFrege}$ (Krajíček's binary prefix compilation and Bonet–Buss Theorem 2.2) alongside the round characterization of Frege and constant-depth `AC⁰`-Frege via Prover–Liar games.
4. **OBDD Constraint-Propagation Systems (`OBDDProofSystemCore`, `OBDDFeasibleInterpolation`, `OBDDUnaryCCRefutation`, `OBDDReorderingSeparations`)**: $\mathrm{DAGRes} <_p \mathrm{OBDD}(\land,\exists)$ via grid Tseitin formulas, Krajíček's `XBeforeY` monotone feasible interpolation for `Clique–Coloring`, and arbitrary-order exponential separation $\mathrm{OBDD}(\land,\exists) \subsetneq_p \mathrm{OBDD}(\land,\exists,\mathrm{reorder})$.

## Building

```bash
make
```

This runs three `pdflatex` passes plus `bibtex` to produce `main.pdf`. Run `make clean` to remove intermediate LaTeX artifacts.
