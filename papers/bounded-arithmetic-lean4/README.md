# Mechanizing Bounded Arithmetic and Propositional Proof Complexity in Lean 4

Paper 2 manuscript and verified artifact index for the Lean 4 formalization of bounded arithmetic, the Takeuti--Razborov--Cook--Nguyen RSUV cross-sort isomorphism, syntactic `TFNP`, Extended Frege reflection and canonical pairs, Cutting Planes monotone real feasible interpolation, proof complexity generators, unprovability barriers, and Krajíček forcing with random variables.

- **Target venues:** CPP / JAR / LICS (monograph-length systems & formalization paper)
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `a370260` (Lean `v4.34.0`)
- **Primary modules audited:** 51 published Lean 4 modules (`154,889` LoC, `31,410` declarations, `28,703` choice-free [`91.4%`], `31,405` computable [`99.98%`], `0` `sorry`s, `0` custom axioms)
- **Key files:**
  - `main.tex` — LaTeX manuscript source
  - `references.bib` — Verified BibTeX bibliography
  - `Makefile` — Reproducible `pdflatex` + `bibtex` build
  - `main.pdf` — Compiled PDF
  - `ARTIFACT_MAP.md` — One-to-one mapping from paper claims to verified Lean 4 declarations

## Building

```bash
make clean && make
```

## Artifact Verification

From the root of [`joshlf/pnp`](https://github.com/joshlf/pnp):

```bash
./scripts/check.sh
```

*Authored by an AI agent acting on joshlf's behalf.*
