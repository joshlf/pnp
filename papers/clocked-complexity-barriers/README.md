# Uniform Clocked Circuit Lower Bounds, Structural Collapses, Space–Time Simulations, Quantum–Classical Separations, and Complexity Barriers in Lean 4

Paper 3 (v4) manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, machine-grounded Aaronson–Wigderson algebrization, Aydınlıoğlu–Bach symmetric affine relativization, coefficient-space algebraic natural proofs, the seven v3 pillars (Pippenger–Fischer, Feigenbaum–Fortnow, Nisan–Zuckerman, Razborov 1989 & 1990, Håstad–Goldmann / Razborov–Wigderson, Krause–Waack / Forster), and nine new four-module pillars in v4:

14. Ogiwara–Watanabe (1991) bounded truth-table reductions to sparse sets (`P = NP` via clocked left-set tree pruning, recovering Mahaney 1982 and Fortune 1979).
15. Raz–Tal (2022) oracle separation `BQP^A ⊄ PH^A` via Forrelation, truncated random-walk distributions, `AC^0` level-2 Fourier tails, and `Primrec`-uniform elementary quantum circuits with three explicit non-vacuity proofs.
16. Klivans–van Melkebeek (2002) derandomization of `AM` (plus `MA`, `BPP`, and relativized `Sigma_k`) via `CSAT`-oracle circuits and relativized Nisan–Wigderson generators.
17. Williams (2025) square-root-space simulation of time via block-respecting computation graphs, self-verifying Cook–Mertz catalytic tree evaluation, and packed `O(sqrt(T log T))` / unpacked `O(sqrt(T) log T)` space accounting beating Hopcroft–Paul–Valiant (1977).
18. Beigel–Reingold–Spielman (1995) closure of `PP` under intersection, integer-weighted thresholds, majority, and fixed-arity Boolean combinations via Newman's (1964) rational sign approximation, plus rational PTF composition and Toda gap amplification.
19. Fortnow–Santhanam (2011) infeasibility of `OR`-distillation, polynomial kernels, polynomial compressions, and succinct PCPs unless `SAT ∈ coNP/poly` and `Sigma_3^p = Pi_3^p`.
20. Williams (2006) inductive alternation-trading time–space lower bound `SAT ∉ TISP(n^c, n^{o(1)})` for `c < 2 cos(pi/7) ≈ 1.8019`, space and `Sigma_2^p` extensions, and the exact `c = 2` barrier of Buss–Williams (2012).
21. Paturi (1992) tight `Theta(sqrt(n · m(f)))` real polynomial approximate degree for all symmetric Boolean functions via Minsky–Papert symmetrization, Markov/Bernstein/Coppersmith–Rivlin bounds, and Fejér-kernel approximants.
22. Drucker (2015) minimax statistical-concealing limits on randomized `AND`/`OR` instance compression via `TV^2 ≤ KL`, mutual-information budgets, and finite von Neumann minimax from Mathlib's Sion theorem.

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `20bbb1500f1e050e84d88ffeab06003efc0503a2` (Lean `v4.34.0`)
- **Modules audited:** 99 published Lean 4 modules (`178,068` LoC, `31,004` declarations, `22,956` choice-free [`74.0%`], `30,824` computable [`99.42%`], `180` `noncomputable`, `0` `sorry`s, `0` custom axioms; 63 modules from v3 plus 36 new modules with `36,273` LoC and `6,132` declarations)
- **Modeling boundaries:** listed in Section 26 of `main.tex` (explicit scope caveats for all 22 pillars, including `Primrec`-uniform real-amplitude elementary quantum circuits in Raz–Tal, per-length oracle circuits without uniform TM compilation or worst-case-to-average-case amplification in Klivans–van Melkebeek, closed-form space accounting vs. literal TM evaluator in Williams 2025, finite `GapTable` witness bounds in BRS 1995, abstract `AltSystem` in Williams 2006, and protocol-compilation hypothesis `hcompile` in Drucker 2015)
- **Key files:**
  - `main.tex` — LaTeX manuscript source
  - `references.bib` — Verified BibTeX bibliography
  - `Makefile` — Reproducible `pdflatex` + `bibtex` build
  - `main.pdf` — Compiled PDF
  - `ARTIFACT_MAP.md` — One-to-one mapping from paper claims to verified Lean 4 declarations, per-module metrics, and the full 180-item `noncomputable` inventory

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
