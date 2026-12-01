# Average-Case Complexity, Black-Box Barriers, and Non-Black-Box Meta-Complexity in Lean 4

> **AI Authorship Disclosure:** Portions of this paper, its verification scripts, and its companion artifact map were authored by an AI agent acting on Josh Liebow-Feeser's behalf. Every theorem statement, line count, axiom list, and computability count has been verified directly against the Lean 4.34.0 kernel over the published `joshlf/pnp` codebase.

## Overview

This directory contains the LaTeX source (`main.tex`), bibliography (`references.bib`), compiled PDF (`main.pdf`), build script (`Makefile`), and theorem-to-Lean correspondence (`ARTIFACT_MAP.md`) for our Lean 4 formalization unifying four pillars of average-case complexity and meta-complexity over a single clocked one-tape `BinaryMachine` computational model:

1. **Impagliazzo (1995) Five Worlds & Impagliazzo–Levin (1990) Reduction:** Exact exhaustive and pairwise-disjoint partition of the universe into `Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`, and `Cryptomania`, `ExistsPKC → ExistsOWF`, a discrete $\mathbb{F}_2$ Leftover Hash Lemma, and `ExistsOWF → DistNP ⊈ HeurBPP`.
2. **Bogdanov–Trevisan (FOCS 2003 / SICOMP 2006) Smooth Non-Adaptive Black-Box Barrier:** Unconditional 1-query (`OneQueryBBReduction`) and joint quasi-uniform multi-query (`JointQuasiUniformBBReduction`) worst-case-to-average-case reductions to any `NP` language imply membership in `coNP/poly ∩ NP/poly`, proved via $M \times q$ random-matrix hiding into private-coin `IP[2]`, Goldwasser–Sipser `AM/poly` emulation, and Adleman derandomization.
3. **Yap (1983) Third-Level Polynomial Hierarchy Collapse:** Clocked `SAT ∈ coNP/poly → Σ₃^p = Π₃^p` (`InBM_Sigma3 ↔ InBM_Pi3`), chaining with Bogdanov–Trevisan to block smooth non-adaptive black-box worst-to-average-case reductions from `SAT` to `NP` unless the clocked third level collapses.
4. **Hirahara (FOCS 2018 / SICOMP 2023) White-Box `GapBMKt` Reconstruction & Explicit Oracle Separation:** Unconditional errorless `AvgP → prBPP` worst-case approximation for time-bounded Levin Kolmogorov complexity `GapBMKt`, compiled onto `BinaryMachine` via `ZMod q` Gauss–Jordan RREF Berlekamp–Welch decoding, concatenated Reed–Solomon + Walsh–Hadamard reconstruction, universal-interpreter invariance (`hasBMKtBound_comp_bmPoly`), and Nisan–Wigderson + Yao XOR + Goldreich–Levin reconstruction, paired with an explicit `switchedOracle` white-box vs. black-box separation and a conditional `Pessiland`-exclusion corollary.

## Artifact Snapshot & Kernel Audit

- **Public repository:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp)
- **Verified commit:** `67517f5` (the 12 Lean modules were introduced at `f7be32c` and verified byte-identical at `67517f5`)
- **Lean / Mathlib toolchain:** Lean 4.34.0
- **Scope:** 12 Lean modules (`31,731` total lines, `79.93 MiB` compiled `.olean`s)
- **Kernel constants:** `3,414` total (`1,512` exported, `683` axiom-free `#[]`, `2,188` choice-free [`64.1%`], `3,402` computable [`99.65%`], `12` `noncomputable`, `0` `sorryAx`, `0` custom axioms)
- **Axioms of all audited headline theorems:** `{propext, Classical.choice, Quot.sound}`

## Explicitly Disclosed Modeling Boundaries

- **Multi-query smoothness:** `SmoothNonAdaptiveBBReduction` is the disjunction `OneQueryBBReduction ∨ JointQuasiUniformBBReduction`; the `q = 1` barrier is unconditional, while the multi-query barrier assumes joint query-tuple smoothness rather than arbitrary dependent multi-query reductions.
- **Conditional `Pessiland` exclusion:** `pessiland_excluded_under_gapBMKt_owf_bridge` takes an explicit conditional bridge hypothesis `hBridge` rather than proving an unconditional Liu–Pass / Hirahara `K^t`-to-OWF equivalence.
- **Uniform adversaries & exact decryption:** `IsOWF` and `PKCScheme.indist` quantify over uniform `PPTAlg` adversaries, `PKCScheme.correct` enforces exact decryption, and `five_worlds_partition_universe` uses classical `by_cases`.
- **Computability:** `3,402 / 3,414` (`99.65%`) kernel declarations are computable; the `12` `noncomputable` declarations (explicitly listed in `ARTIFACT_MAP.md` and Section 6 of `main.tex`) consist exclusively of classical prover witness selectors, counting wrappers, and `Classical.choose` parameter extractions.
- **Prior mechanized work:** Related components in `cslib-frontier@2bc59443` (`Classes/PH/Yap.lean`, `Foundations/Data/Code/{BerlekampWelch,ReedSolomon,Hadamard}.lean`, `Crypto/Computational/GoldreichLevin/*`, `Classes/IP/Games/GoldwasserSipser.lean`, `Probability/{Extractor,MinEntropy}/LeftoverHash.lean`, `Classes/AverageCase/*`, `Crypto/Computational/OneWay/{NP,LiuPass*}.lean`, `Computability/Kolmogorov/MINKTStar/Hardness.lean`, `Computability/Kolmogorov/AverageCase.lean`, and `Computability/MCSP/ZeroErrorAverageCase.lean`), Coq `infotheo`, and Lean 4 `ArkLib` are credited explicitly in Section 7.

## Building the Paper

```bash
make clean && make
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the full module-by-module audit table and theorem-by-theorem line map.
