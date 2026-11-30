# Uniform Clocked Turing-Machine Circuit Lower Bounds, Oblivious Collapse, Self-Reduction Refuters, and Symmetric Affine & Algebraic Complexity Barriers in Lean 4

Paper 3 (v2) manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, machine-grounded Aaronson–Wigderson algebrization, Aydınlıoğlu–Bach single-oracle symmetric affine relativization, and Forbes–Shpilka–Volk / Grochow–Kumar–Saks–Saraf coefficient-space algebraic natural proofs.

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `39d4974` (Lean `v4.34.0`)
- **Primary modules audited:** 35 published Lean 4 modules (`110,753` LoC, `19,814` declarations, `16,179` choice-free [`81.7%`], `19,779` computable [`99.82%`], `35` `noncomputable`, `0` `sorry`s, `0` custom axioms)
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
