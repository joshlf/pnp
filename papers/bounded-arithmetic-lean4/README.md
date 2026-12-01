# Mechanizing Bounded Arithmetic and Propositional Proof Complexity in Lean 4

Paper 2 manuscript and verified artifact index for the Lean 4 formalization of bounded arithmetic, the Takeuti--Razborov--Cook--Nguyen RSUV cross-sort isomorphism, the Cook--Nguyen $VTC^0 \leftrightarrow \mathsf{PKT}$ and $VNC^1 \leftrightarrow \mathsf{NC}^1\text{-Frege}/\text{Frege}$ correspondence, recursive Krajíček--Pudlák structural proof compilers $S^1_2 \to G_1^* \equiv_p \mathrm{EF}$ and $T^1_2 \to G_1 \le_p G_2^*$, syntactic `TFNP`, Extended Frege reflection and canonical pairs, Cutting Planes monotone real feasible interpolation, proof complexity generators, conditional unprovability of circuit lower bounds in $V^0$, $VTC^0$, and $VNC^1$ across a six-tier bounded-arithmetic horizon, and Krajíček forcing with random variables.

- **Target venues:** CPP / JAR / LICS (monograph-length systems & formalization paper)
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp/commit/43289e0) (Lean `v4.34.0`)
- **Primary modules audited:** 103 published Lean 4 modules (`301,873` LoC, `69,566` declarations [`45,636` exported, `15,083` zero-axiom `#[]`], `60,743` choice-free [`87.3%`], `69,561` computable [`99.99%`; 102/103 modules 100% computable], `0` `sorry`s, `0` custom axioms, `945,121,112` B `.olean`)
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
