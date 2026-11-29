# Proof-Complexity Automatability Barriers and NP-Hardness of Automating Resolution and Cutting Planes in Lean 4

- **Target Venues:** ITP / CPP / LICS / CCC / JAR / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Verified Lean 4 Artifacts (`joshlf/pnp`, commit `5731127`, Lean `v4.34.0`):**
  - `PNP/ProofAutomatabilityCore.lean` (2,727 LoC)
  - `PNP/EFAutomatabilityBarrier.lean` (1,556 LoC)
  - `PNP/DAGResolutionWordCore.lean` (2,614 LoC)
  - `PNP/DAGResolutionVerifier.lean` (2,448 LoC)
  - `PNP/RRefReflectionCore.lean` (2,287 LoC)
  - `PNP/RRefWidthLowerBound.lean` (1,882 LoC)
  - `PNP/RRefExponentialLowerBound.lean` (2,535 LoC)
  - `PNP/BinarySATToCanonicalCNF.lean` (3,308 LoC)
  - `PNP/ResolutionAutomatabilityHardness.lean` (3,466 LoC)
  - `PNP/CuttingPlanesWordArith.lean` (3,010 LoC)
  - `PNP/CuttingPlanesVerifierCore.lean` (3,055 LoC)
  - `PNP/SimplexDAGLiftingCore.lean` (3,484 LoC)
  - `PNP/RRefWidth2Proof.lean` (2,050 LoC)
  - `PNP/GKMPDagLiftingAndRRefLB.lean` (2,902 LoC)
  - `PNP/CuttingPlanesAutomatabilityHardness.lean` (3,500 LoC)

Across these 15 modules (40,824 LoC, 5,786 audited declarations, 4,143 choice-free [71.6%], 5,753 computable [99.4%], 0 `sorry`s, 0 custom axioms), we present a mechanized Lean 4 formalization uniting proof-complexity automatability barriers (Krajíček–Pudlák feasible interpolation, Pudlák's canonical-pair equivalence, Extended Frege non-automatizability, and `p`-optimality collapse) with both Atserias–Müller's theorem that automating general DAG Resolution is NP-hard (`automating_resolution_is_np_hard`) and Göös–Koroth–Mertz–Pitassi's (GKMP) theorem that automating Cutting Planes is NP-hard (`automating_cp_is_np_hard`), together with an unconditional explicit exponential-vs-polynomial Cutting Planes separation (`cp_explicit_exp_poly_separation`) and unified synthesis (`cp_and_resolution_automatability_atlas`).

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` via `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Artifact Map

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact per-module Lean 4 audit table and one-to-one correspondence between every Definition, Theorem, and Table entry in `main.tex` and verified declarations in `joshlf/pnp`.

## Disclosure of AI Assistance

Portions of the Lean 4 proof development and manuscript drafting were carried out with AI assistance under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`PNP.Audit.checkModules`, zero `sorry`s, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
