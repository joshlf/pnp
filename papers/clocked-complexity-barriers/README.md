# Uniform Clocked Circuit Lower Bounds, Structural Collapses, Space–Time Simulations, Quantum–Classical Separations, and Complexity Barriers in Lean 4

Paper 3 (v6) manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, machine-grounded Aaronson–Wigderson algebrization, Aydınlıoğlu–Bach symmetric affine relativization, coefficient-space algebraic natural proofs, pillars 7–13 (Pippenger–Fischer, Feigenbaum–Fortnow, Nisan–Zuckerman, Razborov 1989 & 1990, Håstad–Goldmann / Razborov–Wigderson, Krause–Waack / Forster), pillars 14–24 (Ogiwara–Watanabe, Raz–Tal, Klivans–van Melkebeek, Williams 2025, Beigel–Reingold–Spielman, Fortnow–Santhanam, Williams 2006, Paturi, Drucker, Chandra–Kozen–Stockmeyer, Paul–Pippenger–Szemerédi–Trotter), and four new four-module pillars in v6:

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
25. Beigel–Tarui (1994) `ACC^0[m] ⊆ SYM^+` and `SYM ∘ ACC^0[m] ⊆ SYM^+`: exact degree-`(2k - 1)` modulus-amplifying polynomials (`beigelTaruiPoly`), Lucas's theorem prime-power `MOD_{p^e}` representation, composite Chinese Remainder factorization, top-down `SYM ∘ MOD_p` layer absorption, finite-counting Adleman derandomization, exact translation into `WilliamsACC0Bridge.SymPlusCircuit` (sharp linear-in-`d` degree exponent for prime powers, quasipolynomial `2^{polylog(S+n)}` for arbitrary composite `m ≥ 2`), and an explicit fast-zeta SAT decider (crediting `cslib-frontier`'s `Circuit/Boolean/SymAnd/ACC0.lean` and excluding two legacy uninhabitable `WilliamsComplexitySystem` wrapper lemmas).
26. Beigel (1994) Perceptrons, `PP`, and the Polynomial Hierarchy: order-`d` Perceptron equivalence with real/rational/integer threshold degree, Minsky–Papert `S_m × (S_k)^m` symmetrization (`AND_m ∘ OR_{4m^2}` needs order `m`), `PARITY_n` order `n`, `OMB_n` weight–order trade-off `3^{n/(32d^2)} ≤ 4W + 3`, `PP^A` machine-to-perceptron compilation, `THR ∘ AC^0` collapsing-restriction bounds, and the oracle separation `P^{NP^A} = Δ_2^{P,A} ⊄ PP^A` via `L_OMB` (explicitly noting `P^{NP^A}_{tt} ⊆ PP^A` holds for every oracle by Beigel–Hemachandra–Wechsung and crediting `cslib-frontier` `PP/*`, `WeightedThreshold/*`).
27. Cai (1989) measure-1 random-oracle separation `PSPACE^A ⊄ PH^A`: average-case `AC^0` parity agreement `≤ 7/8` from published Razborov–Smolensky polynomial approximation, Furst–Saxe–Sipser / Yao compilation of `Σ_k^{P,A}` oracle machines to quasipolynomial depth-`(k + 2)` circuits, independent sparse slice sequences on Mathlib's Cantor product measure `Measure.infinitePi`, Borel–Cantelli null sets, and probability-one `PSPACE^A ⊄ PH^A` (plus `P^A ≠ PSPACE^A`, `NP^A ≠ PSPACE^A`) in the concrete `InCounterPSPACEA` model.
28. Klivans–O'Donnell–Servedio (2004) learning intersections and thresholds of halfspaces: Boolean Walsh–Fourier analysis, finite-sum `m`-block Peres noise-sensitivity bound `NS_ε(h) ≤ √(2ε)` (no Gaussian/Berry–Esseen), `k`-halfspace Fourier tail concentration (`≤ 4k/√d`) and total influence (`≤ k√n`) with tight `PARITY_n` and `MAJ_n` witnesses, Linial–Mansour–Nisan low-degree PAC learning, Newman-rational `O(k log k log N)` polynomial threshold degree for `k`-halfspace intersections and thresholds, and live bridges to `ThresholdGateRestrictionCore`, `Depth3ThresholdCircuitCore`, `ThresholdAndNaturalProofsFrontier`, and `XORCommFourierSparsityCore` (crediting `cslib-frontier` `BooleanAnalysis/{Unate,Peres,SpectralConcentration}.lean`).

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `4a490db7b2eb12e8ac7be3f036c0e5bbd123d251` (Lean `v4.34.0`)
- **Modules audited:** 123 published Lean 4 modules (`205,022` LoC, `36,752` declarations, `26,761` choice-free [`72.8%`], `36,508` computable [`99.34%`], `244` `noncomputable`, `0` `sorry`s, `0` custom axioms; 107 modules from v5 plus 16 new modules with `16,611` LoC and `3,120` declarations)
- **Modeling boundaries:** listed in Section 32 of `main.tex` (explicit scope caveats for all 28 pillars, including `Primrec`-uniform real-amplitude elementary quantum circuits in Raz–Tal, per-length oracle circuits in Klivans–van Melkebeek, closed-form space accounting vs. literal TM evaluator in Williams 2025, finite `GapTable` witness bounds in BRS 1995, abstract `AltSystem` in Williams 2006, protocol-compilation hypothesis `hcompile` in Drucker 2015, two-way simulation form in CKS81, typed `HasPushdownSegregator` / `HasPPSTSigma4Machine` / `HasLinearUniversalNTIME` interfaces in PPST83, non-uniform coin fixing and composite `2^{O_m(d)}` degree exponent vs. sharp prime-power `(O_{p,e}(log(S+n)))^{d+1}` plus explicit `HasACC0DefectCompilation`/`HasModPDefectPoly` interfaces in BT94, adaptive `Δ_2^{P,A}` vs. `P^{NP^A}_{tt} ⊆ PP^A` and collapsing-restriction hypothesis in Beigel94, Razborov–Smolensky `7/8` correlation and concrete `InCounterPSPACEA` in Cai89, and finite-sum `m`-block Peres proof without Gaussian/Berry–Esseen in KOS04)
- **Key files:**
  - `main.tex` — LaTeX manuscript source
  - `references.bib` — Verified BibTeX bibliography
  - `Makefile` — Reproducible `pdflatex` + `bibtex` build
  - `main.pdf` — Compiled PDF
  - `ARTIFACT_MAP.md` — One-to-one mapping from paper claims to verified Lean 4 declarations, per-module metrics, and the full 244-item `noncomputable` inventory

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
