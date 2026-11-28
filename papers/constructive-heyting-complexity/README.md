# Constructive Metamathematics of Search and Arithmetized Complexity in Lean 4

- **Target Venues:** ITP / LICS / CPP
- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Primary Artifact Set:** 33 audited modules in `PNP/` (`88,034` LoC, `16,388` declarations, `10,002` choice-free, `2,906` zero-axiom `#[]`, `16,251` computable, `0` `sorry`s, `0` custom axioms) verified at `pnp@de14923` (`pnp-public@8b08469`).

## Building the Paper

```bash
make clean && make
```

The build produces `main.pdf` using `pdflatex` and `bibtex` with zero LaTeX errors, zero undefined references, and zero BibTeX warnings.

## Verifying the Lean 4 Artifacts

From the root of the Lean repository (`https://github.com/joshlf/pnp`):

```bash
lake build
./scripts/check.sh
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact 1-to-1 correspondence between definitions/theorems in `main.tex` and audited declarations in `PNP/*.lean`.

## Disclosure of AI Assistance

In accordance with open authorship norms, portions of the Lean 4 formalization, refactoring, and manuscript drafting were carried out with AI coding and writing assistants under human architectural direction, theorem specification review, and automated kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms). All scientific claims, caveats, and error accountability remain the author's responsibility.
