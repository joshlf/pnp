# Algebraic Proof Complexity (`IPS`), Monotone Algebraic Separations (`mVP ⊊ mVNP, VP`), and Coefficient-Space Algebraic Natural Proofs in Lean 4

- **Target Venues:** ITP / CPP / LICS / ECCC
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Lean 4 Modules (Published in `joshlf/pnp` at `514476a`, Lean `v4.34.0`):**
  - `PNP/IdealProofSystemCore.lean` (`3,299` LoC)
  - `PNP/IdealProofSystemSimulations.lean` (`3,312` LoC)
  - `PNP/IdealProofSystemAndValiant.lean` (`2,820` LoC)
  - `PNP/MonotoneAlgebraicCore.lean` (`2,053` LoC)
  - `PNP/JerrumSnirMonotoneSeparations.lean` (`3,446` LoC)
  - `PNP/AlgebraicNaturalProofsCore.lean` (`3,191` LoC)
  - `PNP/AlgebraicNaturalProofsBarrier.lean` (`573` LoC)

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` using `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Verifying the Lean 4 Formalization

From the root of the Lean repository (`https://github.com/joshlf/pnp`):

```bash
./scripts/check.sh
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions, theorems, and Lean declarations across all seven modules (`18,694` LoC, `4,190` audited declarations, `3,272` choice-free, `4,170` computable, `0` `sorry`s, `0` custom axioms).

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization and manuscript drafting were carried out with AI coding and writing assistants under human architectural direction, theorem specification review, and automated Lean 4 kernel auditing (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims and error accountability remain the author's responsibility.
