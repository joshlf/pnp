# Mechanizing Bounded Arithmetic and Propositional Proof Complexity in Lean 4

Paper 2 manuscript and verified artifact index for the Lean 4 formalization of bounded arithmetic, the Takeuti--Razborov--Cook--Nguyen RSUV cross-sort isomorphism, the Cook--Nguyen $VTC^0 \leftrightarrow \mathsf{PKT}$ and $VNC^1 \leftrightarrow \mathsf{NC}^1\text{-Frege}/\text{Frege}$ correspondence, recursive Krajíček--Pudlák structural proof compilers $S^1_2 \to G_1^* \equiv_p \mathrm{EF}$ and $T^1_2 \to G_1 \le_p G_2^*$, syntactic `TFNP`, Extended Frege reflection and canonical pairs, Cutting Planes monotone real feasible interpolation, proof complexity generators, unprovability barriers, and Krajíček forcing with random variables.

- **Target venues:** CPP / JAR / LICS (monograph-length systems & formalization paper)
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `f197452` (Lean `v4.34.0`)
- **Primary modules audited:** 95 published Lean 4 modules (`284,510` LoC, `66,615` declarations [`44,045` exported], `57,933` choice-free [`87.0%`], `66,610` computable [`99.99%`], `0` `sorry`s, `0` custom axioms, `931,176,152` B `.olean`)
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
