# Mechanizing Higher Bounded Arithmetic, Approximate Counting, Syntactic TFNP, and Black-Box TFNP Separations in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** CCC / STOC / LICS / ITP / CPP
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `59fc2b2`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, BibTeX bibliography, claim-to-declaration map, and compiled PDF for *Mechanizing Higher Bounded Arithmetic, Approximate Counting, Syntactic TFNP, and Black-Box TFNP Separations in Lean 4*, grounded in 38 kernel-audited Lean 4 modules (`84,775` lines of code, `15,026` prebuilt `.olean` declarations [`5,451` in the 14 Query-`TFNP`/pentagram modules; `5,305` under `--sync-elab`], `7,930` exported, `3,274` [`21.8%`] empty axiom closure `#[]`, `11,879` [`79.1%`] choice-free, `14,960/15,026` [`99.56%`] computable, `66` `noncomputable` declarations [`1` in Pillar 4 + `65` in Pillar 7], `0` `sorry`, `0` custom axioms, `233,060,768` B `.olean`):

1. **Colored `PLS` (`CPLS`) and $T^2_2$ Witnessing (`ColoredPLSAndT22Core`, `Sigma2bNormalForm`, `SeqCPLSCombinators`, `SeqCPLSPi1AndInd`, `SeqCPLSQuantifiers`, `T22WitnessingCPLS` — `17,550` LoC, `2,095` decls, `100.0%` computable):** Formalizes Krajíček–Skelley–Thapen colored polynomial local search (`CPLSInstance`, `PV1CPLSInstance`), reductions `PLS ≤_m CPLS` and `LogColorCPLS ≤_m PLS`, upper bounds `T²₂ ⊢ CPLS`, `S³₂ ⊢ CPLS`, `S²₂ ⊢ LogColorCPLS`, $\Sigma^b_2$ syntactic normalization (`s1Canonize`, `pi1CexFn`), lexicographic sequential `CPLS` proof combinators (`SeqCPLS*`), the witnessing characterization $T^2_2 = \PV_1 + \mathrm{CPLS}$ on $\forall\Sigma^b_1$ sentences (`t22_iff_pv1_plus_cpls_sigma1b`), and Buss's `S²₂` vs. `T²₂` witnessing boundary (`s22_vs_t22_buss_boundary`).
2. **Relativized Lower Bounds and the Five-Level Relativized Hierarchy (`RelativizedT12PLSWitnessing`, `RelativizedS22AndT22Calculi`, `RelativizedT12VsT22Separation` — `8,648` LoC, `1,962` decls, `100.0%` computable):** Mechanizes relativized `T¹₂(α) → PLS^α` witnessing, oracle calculi `RelS22AlphaProof` and `RelT22AlphaProof`, and adversary-state (`CplsAdvState`) black-box separations proving $\mathsf{FP}^{\mathcal{O}} \subsetneq \PLS^{\mathcal{O}} \subsetneq \mathrm{CPLS}^{\mathcal{O}}$, $T^1_2(\alpha) \subsetneq T^2_2(\alpha)$, and the five-level strict hierarchy $V^0(\alpha) \subsetneq \PV_1(\alpha) \subsetneq S^1_2(\alpha) \subsetneq T^1_2(\alpha) \subsetneq T^2_2(\alpha)$.
3. **Weak-Pigeonhole `TFNP` Lattice and `APC₁` Witnessing (`WeakPigeonholeTFNPSubclasses`, `APC1WitnessingCore`, `APC1WitnessingAndPPLS` — `6,095` LoC, `1,348` decls, `100.0%` computable):** Formalizes `sWPHP`, `dWPHP` (choice-free `dwphpInstance_provable_in_apc1`), `LossyCode`, Erdős–Szekeres `RamseyTFNP`, `PPLS` (lifting `PLS`, `PWPP`, `sWPHP`, `LossyCode`, `rWPHP`, `EOPL`), adaptive `DWPHPQueryTree` $\forall\Sigma^b_1$-witnessing for `APC₁`, deterministic query lower bounds for `dWPHP`, and $T^1_2 + \mathrm{WPHP} \equiv \mathrm{PPLS}$.
4. **`APC₂` Higher Approximate Counting, Stockmeyer `#NP`, and `APC₁(α) ⊊ APC₂(α)` (`APC2HigherApproxCounting`, `RelativizedAPC2Core`, `RelativizedAPC1VsAPC2`, `RelativizedAPC1VsAPC2Separation`, `StockmeyerApproxSharpNPAndAtlas` — `8,379` LoC, `2,348` decls, `2,347` computable, `1` `noncomputable` def `amAcceptCoins`):** Mechanizes Jeřábek's `APC₂ = S¹₂ + OPEN(PV(Σ₁ᵇ))-PIND + dWPHP(PV(Σ₁ᵇ))`, Carter–Wegman $\mathbb{F}_2$-linear hash isolation, `AM ⊆ Π₂ᵖ` / `BPP^{NP} ⊆ Σ₃ᵖ ∩ Π₃ᵖ`, `APC₂ ⊢ Ramsey`, Stockmeyer approximate `#NP` in `FP^{Σ₂ᵖ}` (`stockmeyer_in_fp_sigma2`), and birthday-paradox `RTree` oracle separations proving $T^1_2(\alpha) \subseteq \mathsf{APC}_1(\alpha) \subsetneq \mathsf{APC}_2(\alpha)$.
5. **Constructive Lower Bounds and `APC₁` PRF Phase Transition (`MullerPichProvableLBCore`, `MullerPichBoundedArithPhaseTransition` — `2,871` LoC, `271` decls, `100.0%` computable):** Formalizes Müller–Pich's `PV₁`, `PV₁ + tt`, and succinct `APC₁` provability of $\AC^0$ parity and monotone clique circuit lower bounds (`[propext, Quot.sound]` for `AC⁰` parity), explicit refuter extraction (`apc1_extracts_ac0_parity_refuter`, `apc1_extracts_monotone_clique_refuter`), unconditional non-existence of `AC⁰` and monotone PRFs, and the bounded-arithmetic / truth-table proof-complexity phase transitions.
6. **Propositional Ramsey Proof Complexity and `RAMSEY ⊈ PLS` (`PropositionalRamseyCore`, `RamseyFregeUpperBounds`, `RamseyResolutionAndFregeBounds`, `RamseyBoundedArithAndTFNP`, `RamseyProofComplexityAtlas` — `8,339` LoC, `1,551` decls, `100.0%` computable):** Formalizes diagonal and off-diagonal `ramseyCNF`/`diagRamseyCNF`, exact Ramsey numbers `R(s, t)` and `R(3, 3) = 6`, Krishnamurthy–Pudlák lexicographic-product polynomial-in-`|CNF|` depth-2 `TC⁰`-Frege and unrestricted Frege refutations for `N ≥ 4^k`, Pudlák's $2^{2^{\Omega(K)}}$ and super-polynomial `DAG`-Resolution and constant-depth `AC⁰`-Frege lower bounds at `N = diagRamseyNumber K`, syntactic `PV₁` `WPHP → RamseyTFNP` pullback, provability in `T¹₂ + WPHP(PV₁)` and `APC₂`, and an unconditional black-box decision-tree separation `RAMSEY ⊈ PLS` (`queryRamsey_not_reducible_to_pls`).
7. **Query-`TFNP` ↔ Proof-Complexity Dictionary & Complete Black-Box `TFNP` Pentagram (`QueryTFNPAndReductionsCore`, `QueryTFNPProofComplexityBridge`, `QueryTFNPProofComplexitySACore`, `QueryTFNPProofComplexitySAResBridge`, `QueryTFNPProofComplexityResBridge`, `BCEIPBlackBoxTFNPCore`, `BCEIPBlackBoxLonelyCore`, `BCEIPBlackBoxTseitinModQCore`, `BCEIPBlackBoxPLSSeparationsCore`, `BCEIPBlackBoxSoDCore`, `BCEIPBlackBoxSoDLagrangeCore`, `BCEIPBlackBoxSoDLowerBound`, `BCEIPBlackBoxTFNPSeparations`, `TFNPProofComplexityGrandAtlas` — `32,893` LoC, `5,451` prebuilt `.olean` [`5,305` `--sync-elab`] decls, `5,386` [`98.81%`] computable, `65` `noncomputable`, `95,484,640` B `.olean`):** Formalizes black-box `QueryTFNPProblem` and `PolylogReduces` decision-tree reductions alongside the quantitative BCEIP/Buss–Johnson/GHJMPRT dictionary (`bceip_query_tfnp_dictionary`: `PPA_p → NS_{𝔽_p}`, `PPAD → NS_R`, `PPADS`/`PPAD → SA` under `SAQueryDomain.NoJunta`, `PLS → DAGRes`, `SolvesDT ↔ TreeRes`), drives unconditional pentagram separations (`tfnp_blackbox_pentagram_separations`: `PPAD ⊊ PPADS ⊊ PPP`, `PPAD ⊊ PPA = PPA_2`, `PPA ⋈ PPP`, `PPA_p ⋈ PPA_q`, `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `PPAD ∩ PLS ⊊ {PPAD, PLS}`) via `SinkOfLine` `NS_ℚ`, `Lonely` `SA`, 4D `gridTseitinModQ` `NS_{𝔽_p}`, split-activity `SoD` `(8/5)^n` unary-`SA`, `pyrCNF` `NS`, and Morioka adversaries, and unifies black-box and white-box bounded-arithmetic `TFNP` hierarchies in `tfnp_pentagram_and_proof_complexity_grand_atlas`.

## Building the Paper

```bash
make clean && make
```

## Verifying the Lean 4 Artifacts

From the root of `https://github.com/joshlf/pnp`:

```bash
./scripts/check.sh
python3 scripts/test_audit.py
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 mapping between paper claims and Lean 4 declarations.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, `Lean.isNoncomputable`, zero `sorry`, zero custom axioms).
