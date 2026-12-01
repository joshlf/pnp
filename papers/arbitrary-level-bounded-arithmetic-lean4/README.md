# Arbitrary-Level First- and Second-Order Bounded Arithmetic Hierarchies $S^i_2 / T^i_2$ and $V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** LICS / STOC / FOCS / JSL / APAL / ITP / CPP
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `a1bfe88`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, BibTeX bibliography, claim-to-declaration map, and compiled PDF for *Arbitrary-Level First- and Second-Order Bounded Arithmetic Hierarchies $S^i_2 / T^i_2$ and $V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$ in Lean~4*, grounded in 47 kernel-audited Lean~4 modules (`107,924` lines of code, `26,947` environment declarations, `14,418` non-private, `7,400` [`27.5%`] empty axiom closure `#[]`, `22,904` [`85.0%`] choice-free, `26,925/26,947` [`99.92%`] computable, `22` `noncomputable` definitions, `0` `sorry`, `0` custom axioms, `423,248,000` bytes `.olean`, 100% disjoint from our companion bounded-arithmetic papers):

1. **Part I — Arbitrary-Level Second-Order Bounded Arithmetic $V^i \leftrightarrow G_i \leftrightarrow \Sigma^p_i$ (`34` modules, `75,538` LoC, `18,552` decls, `99.98%` computable, `84.0%` choice-free, `3` `noncomputable`):**
   - *Core Calculi, Definability, and $V^i \to G_i$ Translations (`SecondOrderPHHierarchyCore`, `SecondOrderPHDefinability`, `SOToQBFTranslation`, `QuantifiedFregeBlockCombinators`, `ViToQuantifiedFregeGi` — `15,250` LoC, `3,256` decls, `100.0%` computable):* Unified two-sorted sequent calculus `ViProof i` ($V^i$) and $V = \bigcup_i V^i$ (`VFullProof`), soundness, monotonicity, exact clocked `BinaryMachine` Polynomial Hierarchy definability $\Sigma^B_i \leftrightarrow \Sigma^p_i$ and $\Pi^B_i \leftrightarrow \Pi^p_i$ ($i \ge 1$) and $\mathrm{SOFormula} \leftrightarrow \mathsf{PH}$, locally nameless `exBlockQ`/`allBlockQ` translation `translateSOForm`, simultaneous $m$-bit substitution/comprehension combinators (`gStarSubstStrEquiv`, `gStarCompAxiom_poly_size`), constructive polynomial-size translations $V^0 \to G_0$, $V^i \to G_i^* / G_i$ ($i \ge 1$), and $V \to G$, and superpolynomial $G_i$ lower-bound transfer to $V^i$ unprovability.
   - *Unconditional Level-0 Separation $V^0 \subsetneq V^1$ (`Vi0AC0SymCore` through `Vi0AC0Separation`, `9` modules — `19,510` LoC, `3,609` decls, `100.0%` computable):* Symbolic $\Sigma^B_0$ expression algebra (`SymNum0`/`SymStr0`/`SymBool0`), `HVal0` witness trees, total polarity extractor `vi0_extract`, multi-bit $\mathsf{AC}^0$ $\Sigma^B_1$ witnessing (`vi0_sigmaB1_witnessing_in_ac0`), $V^0 \nvdash \mathrm{PARITY}$ (`vi0_cannot_prove_parity`), $V^1 \vdash \mathrm{PARITY}$ (`v1_proves_parity`), and `vi0_strictly_below_vi1`.
   - *Canonicalization, Extensionality, $FP^{\Sigma^p_{i-1}}$ Witnessing, and KPT Extraction (`ViSOCanonAlphaCore`, `V0ExtSubstCong`, `ViSubstExtCore`, `ViSubstExtCong`, `ViEqSubstCong`, `ViWitnessingCore`, `ViHierarchyCheckers`, `ViHierarchyConnectives`, `ViHierarchyWitnessing`, `ViKPTWitnessingCore`, `ViKPTWitnessing` — `29,642` LoC, `8,780` decls, `100.0%` computable):* De-Bruijn alpha-equivalence compiler `viOfSOCanon`, string-definition extensionality congruence `vi_substStr_extCong`, `InBM_FP_SigmaP` transducers via `prefixFindStr` and `canonizeOutSlots` (`vi_sigmaB_i_witnessing` for $i \ge 1$), and constant-round `SOKPTProtocol` / `LinearKPT` extraction (`vi_sigmaB_succ_kpt_witnessing`, `vi_sigmaB_succ_kpt_witnessing_delta`).
   - *Batch Truth, Slot-Game Covering, and KPT Karp--Lipton Collapse (`ViPHCollapseCore`, `ViPHBatchCollapse`, `ViPHBatchTruth`, `ViPHFixedNormalForm`, `ViPHKPTCoveringGame`, `ViPHKPTSemantics`, `ViPHKPTDeltaAdvice`, `ViPHKarpLiptonCollapse`, `ViCollapseAndPHSeparation` — `11,136` LoC, `2,907` decls, `99.90%` computable, `3` `noncomputable`):* Formal derivations of $\Sigma^B_i\text{-MAX}$ and `BatchTruth` in $V^{i+1}$ (`vi_succ_proves_batchTruth`), $\Pi^B_{i-1}$-kernel fixed-length normal form for $\Sigma^p_i$ (`i \ge 2`), combinatorial $D$-slot covering (`cover_all`), self-certifying $\Delta^p_i$ coverage advice (`covAll_delta`), Krajíček--Pudlák--Takeuti collapse **`vi_eq_v_succ_implies_ph_collapse`** ($i \ge 2$: $V^i = V^{i+1} \Rightarrow \mathsf{PH} \subseteq \Sigma^p_{i+1}$, without Yap's theorem or self-reducibility), **`vFull_eq_vi_implies_ph_collapse`** (every $i$: $V = V^i \Rightarrow \mathsf{PH} \subseteq \Sigma^p_{\max(i,2)+1}$), `ph_proper_implies_vi_strict_hierarchy`, and `second_order_vi_gi_ph_grand_atlas`.
2. **Part II — Arbitrary-Level Relativized Single-Sorted Buss Hierarchy $S^i_2(\alpha) / T^i_2(\alpha)$ (`13` modules, `32,386` LoC, `8,395` decls, `99.77%` computable, `87.1%` choice-free, `19` `noncomputable`):**
   - *Calculi, Free-Cut Elimination, `BB`, Witnessing, and Buss Conservation (`BussHierarchyArbitraryLevelCore`, `BussHierarchyArbitraryLevelFreeCut`, `BussHierarchyOracleAlgebra`, `BussHierarchyWitnessingCore`, `BussHierarchyBBAndMax`, `BussHierarchyConservationBB` — `15,520` LoC, `4,477` decls, `100.0%` computable, `96.5%` choice-free):* Free-cut-free and unrestricted-cut calculi `S2iProof i`, `T2iProof i`, `Ti2ConservProof i`, `FullS2iProof i`, `FullT2iProof i` for every $i : \mathbb{N}$; constructive free-cut elimination (`s2i_free_cut_elim`, `t2i_free_cut_elim`, `ti2Conserv_free_cut_elim`); `RelOraclePV1Func_i` witnessing (`s2i_witnessing_fp_sigma_pred`, `fullS2i_witnessing_fp_sigma_pred` for $i \ge 1$); $S^i_2(\alpha) \vdash \mathrm{BB}\Sigma^b_i(\alpha)$ and $S^{i+1}_2(\alpha) \vdash \mathrm{BB}\Pi^b_i(\alpha)$; $T^i_2(\alpha) \vdash \Sigma^b_i(\alpha)\text{-MAX}$; Buss $\forall\Sigma^b_{i+1}(\alpha)$-conservativity (`buss_relativized_si2_succ_conservative_over_ti2`); $\mathsf{PLS}^{\Sigma^p_{i-1}(\alpha)}$ totality in $T^i_2(\alpha)$; and Krajíček--Pudlák--Takeuti collapse criteria (`kpt_s2i_eq_t2i_implies_pls_i_in_fp_i`, `kpt_s2i_eq_s2i_succ_implies_oracle_collapse`, `kpt_t2i_eq_s2i_succ_collapses_ph`).
   - *Håstad $R^+/R^-$ Switching, $d$-Layer Sipser Collapse, and Infinite Strict Ladder (`RelativizedHastadSwitchingCore`, `RelativizedSipserCollapseCore`, `RelativizedSipserCollapseDriver`, `RelativizedBussSi2VsTi2Core`, `RelativizedBussSi2VsTi2Separation`, `RelativizedBussTi2VsSiSuccSeparation`, `BussArbitraryHierarchyGrandAtlas` — `16,866` LoC, `3,918` decls, `99.52%` computable, `19` `noncomputable`):* Constructive pure-$\mathbb{N}$ Razborov CDT switching (`badPos_length_le`), pure-$\mathbb{Z}$ Chebyshev variance chunk survival (`hastad_family_switch_and_survive`), inductive $d$-layer collapse (`sipser_kpt_collapse`, `sipser_forms_collapse`), unconditional relativized separations $S^i_2(\alpha) \subsetneq T^i_2(\alpha)$ (`s2i_strictly_below_t2i_alpha` via `maxSipserForm i`) and $T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$ (`t2i_strictly_below_s2i_succ_alpha` via `bbPiSipserForm i`) for every $i \ge 1$, `relativized_ba_infinite_strict_ladder`, and `buss_arbitrary_hierarchy_grand_atlas` (subsuming `five_level_relativized_ba_strict_chain`).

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
