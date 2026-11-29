# Proof-Complexity Automatability Barriers and Atserias–Müller's NP-Hardness of Automating Resolution in Lean 4

- **Target Venues:** ITP / CPP / LICS / Journal of Automated Reasoning / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Verified Lean 4 Artifacts (`joshlf/pnp`, commit `4535b15`, Lean `v4.34.0`):**
  - `PNP/ProofAutomatabilityCore.lean` (2,727 LoC)
  - `PNP/EFAutomatabilityBarrier.lean` (1,556 LoC)
  - `PNP/DAGResolutionWordCore.lean` (2,614 LoC)
  - `PNP/DAGResolutionVerifier.lean` (2,448 LoC)
  - `PNP/RRefReflectionCore.lean` (2,287 LoC)
  - `PNP/RRefWidthLowerBound.lean` (1,882 LoC)
  - `PNP/RRefExponentialLowerBound.lean` (2,535 LoC)
  - `PNP/BinarySATToCanonicalCNF.lean` (3,308 LoC)
  - `PNP/ResolutionAutomatabilityHardness.lean` (3,491 LoC)

Across these 9 modules (22,848 LoC, 3,101 audited declarations, 2,279 choice-free [73.5%], 3,086 computable [99.5%], 0 `sorry`s, 0 custom axioms), we present the first formalized mechanization in Lean 4 of Krajíček–Pudlák weak automatability and feasible interpolation, Pudlák's canonical-pair equivalence (`SAT*`, `REF_P`), Extended Frege non-(weak-)automatability, `p`-optimality collapse, and Atserias–Müller's theorem that automating general DAG Resolution is NP-hard (`automating_resolution_is_np_hard`), grounded on clocked one-tape `BinaryMachine` verifiers and polynomial-time transducers.

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` via `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Artifact Map

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between every Definition, Theorem, and Table entry in `main.tex` and the verified Lean 4 declarations and axiom footprints in `joshlf/pnp`.

## Disclosure of AI Assistance

Portions of the Lean 4 proof development and manuscript drafting were carried out with AI assistance under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`PNP.Audit.checkModules`, zero `sorry`s, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
