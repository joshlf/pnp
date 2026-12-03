# Uniform Clocked Circuit Lower Bounds, Structural Collapses, Space–Time Simulations, Quantum–Classical Separations, and Complexity Barriers in Lean 4

Paper 3 (v5) manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, machine-grounded Aaronson–Wigderson algebrization, Aydınlıoğlu–Bach symmetric affine relativization, coefficient-space algebraic natural proofs, pillars 7–13 (Pippenger–Fischer, Feigenbaum–Fortnow, Nisan–Zuckerman, Razborov 1989 & 1990, Håstad–Goldmann / Razborov–Wigderson, Krause–Waack / Forster), pillars 14–22 (Ogiwara–Watanabe, Raz–Tal, Klivans–van Melkebeek, Williams 2025, Beigel–Reingold–Spielman, Fortnow–Santhanam, Williams 2006, Paturi, Drucker), and two new four-module pillars in v5:

14. Ogiwara–Watanabe (1991) bounded truth-table reductions to sparse sets (`P = NP` via clocked left-set tree pruning, recovering Mahaney 1982 and Fortune 1979).
15. Raz–Tal (2022) oracle separation `BQP^A ⊄ PH^A` via Forrelation, truncated random-walk distributions, `AC^0` level-2 Fourier tails, and `Primrec`-uniform elementary quantum circuits with three explicit non-vacuity proofs.
16. Klivans–van Melkebeek (2002) derandomization of `AM` (plus `MA`, `BPP`, and relativized `Sigma_k`) via `CSAT`-oracle circuits and relativized Nisan–Wigderson generators.
17. Williams (2025) square-root-space simulation of time via block-respecting computation graphs, self-verifying Cook–Mertz catalytic tree evaluation, and packed `O(sqrt(T log T))` / unpacked `O(sqrt(T) log T)` space accounting beating Hopcroft–Paul–Valiant (1977).
18. Beigel–Reingold–Spielman (1995) closure of `PP` under intersection, integer-weighted thresholds, majority, and fixed-arity Boolean combinations via Newman's (1964) rational sign approximation, plus rational PTF composition and Toda gap amplification.
19. Fortnow–Santhanam (2011) infeasibility of `OR`-distillation, polynomial kernels, polynomial compressions, and succinct PCPs unless `SAT ∈ coNP/poly` and `Sigma_3^p = Pi_3^p`.
20. Williams (2006) inductive alternation-trading time–space lower bound `SAT ∉ TISP(n^c, n^{o(1)})` for `c < 2 cos(pi/7) ≈ 1.8019`, space and `Sigma_2^p` extensions, and the exact `c = 2` barrier of Buss–Williams (2012).
21. Paturi (1992) tight `Theta(sqrt(n · m(f)))` real polynomial approximate degree for all symmetric Boolean functions via Minsky–Papert symmetrization, Markov/Bernstein/Coppersmith–Rivlin bounds, and Fejér-kernel approximants.
22. Drucker (2015) minimax statistical-concealing limits on randomized `AND`/`OR` instance compression via `TV^2 ≤ KL`, mutual-information budgets, and finite von Neumann minimax from Mathlib's Sion theorem.
23. Chandra–Kozen–Stockmeyer (1981) alternation: configuration-graph and concrete `TapeATM` models, duality and complement closure, zero-overhead embeddings, the four alternating time–space simulations (`ATIME(T) ⊆ DSPACE(O(T))`, `NSPACE(S) ⊆ ATIME(O(S^2))`, `ASPACE(S) ⊆ DTIME(2^{O(S)})`, `DTIME(T) ⊆ ASPACE(O(log T))`), two-way simulation identities `APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME`, bounded alternation, `TQBF`/`CVP` evaluators, and live bridges to `SelfReduciblePSPACE`, `SecondOrderPSpaceExpArith`, and `SATTimeSpaceTradeoff`.
24. Paul–Pippenger–Szemerédi–Trotter (1983) `DTIME(n) ⊊ NTIME(n)` and weakly-superlinear `DTIME(t) ⊊ NTIME(t)` separations via Valiant bit-bucket depth reduction, Hopcroft–Paul–Valiant black pebbling, multi-pushdown block computation DAGs for `DetMultiTapeTM`, exact `Sigma_4` segregator game soundness/completeness, `logStar` divergence, padding and alternation collapse, Book–Greibach–Wegbreit linear-time execution traces, sharp `ω(1)` deterministic diagonalization, and live barrier/catalytic bridges.

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `086f04abe33d13aa0ba0ebf8d5234aaed0a05bb4` (Lean `v4.34.0`)
- **Modules audited:** 107 published Lean 4 modules (`188,411` LoC, `33,632` declarations, `25,124` choice-free [`74.7%`], `33,437` computable [`99.42%`], `195` `noncomputable`, `0` `sorry`s, `0` custom axioms; 99 modules from v4 plus 8 new modules with `10,343` LoC and `2,628` declarations)
- **Modeling boundaries:** listed in Section 28 of `main.tex` (explicit scope caveats for all 24 pillars, including `Primrec`-uniform real-amplitude elementary quantum circuits in Raz–Tal, per-length oracle circuits without uniform TM compilation or worst-case-to-average-case amplification in Klivans–van Melkebeek, closed-form space accounting vs. literal TM evaluator in Williams 2025, finite `GapTable` witness bounds in BRS 1995, abstract `AltSystem` in Williams 2006, protocol-compilation hypothesis `hcompile` in Drucker 2015, two-way simulation form without `TapeATM` compiler or space-constructible clock in CKS81, and explicit typed `HasPushdownSegregator` / `HasPPSTSigma4Machine` / `HasLinearUniversalNTIME` interfaces in PPST83)
- **Key files:**
  - `main.tex` — LaTeX manuscript source
  - `references.bib` — Verified BibTeX bibliography
  - `Makefile` — Reproducible `pdflatex` + `bibtex` build
  - `main.pdf` — Compiled PDF
  - `ARTIFACT_MAP.md` — One-to-one mapping from paper claims to verified Lean 4 declarations, per-module metrics, and the full 195-item `noncomputable` inventory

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
