# Uniform Clocked Turing-Machine Circuit Lower Bounds, Oblivious Collapse, Self-Reduction Refuters, and Machine-Grounded Algebrization in Lean 4

Paper 3 manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, and machine-grounded Aaronson–Wigderson algebrization.

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `6bff8b1` (Lean `v4.34.0`)
- **Primary modules audited:** 30 published Lean 4 modules (`99,785` LoC, `4,010` declarations, `2,905` choice-free, `0` `sorry`s, `0` custom axioms)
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
