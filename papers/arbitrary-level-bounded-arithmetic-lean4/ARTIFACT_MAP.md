# Artifact Map for `arbitrary-level-bounded-arithmetic-lean4`

This document maps every numbered Definition, Lemma, Proposition, and Theorem in `main.tex` one-to-one to verified Lean~4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `ec2e1275c64bc0db8a0c763c6ec24aad88513cdd`, Lean `v4.34.0`).

All 51 modules are 100% disjoint from our companion bounded-arithmetic papers and were kernel-audited directly in a single Lean~4.34.0 environment via `Lean.collectAxioms` and `Lean.isNoncomputable`, yielding zero `sorry` placeholders and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Summary by Subcluster (Kernel-Audited Metrics)

| Subcluster (Modules in `PNP/`) | Files | LoC | Total Decls | Non-Private | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1A:** `SecondOrderPH*`, `SOToQBFTranslation`, `QuantifiedFregeBlockCombinators`, `ViToQuantifiedFregeGi` | 5 | 15,250 | 3,259 | 2,272 | 1,185 | 2,843 | 416 | 3,259 | 0 |
| **1B:** `Vi0AC0*` ($V^0 \subsetneq V^1$ separation) | 9 | 18,992 | 3,695 | 2,284 | 1,304 | 3,074 | 621 | 3,695 | 0 |
| **1C:** `ViSOCanonAlphaCore`, `V0ExtSubstCong`, `ViSubstExt*`, `ViEqSubstCong`, `ViWitnessingCore`, `ViHierarchy*`, `ViKPTWitnessing*` | 11 | 29,434 | 8,142 | 3,317 | 2,588 | 6,710 | 1,432 | 8,142 | 0 |
| **1D:** `ViPH*`, `ViCollapseAndPHSeparation` | 9 | 11,136 | 2,908 | 1,741 | 503 | 2,532 | 376 | 2,905 | 3 |
| **Part I Subtotal ($V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$)** | **34** | **74,812** | **18,004** | **9,614** | **5,580** | **15,159** | **2,845** | **18,001** | **3** |
| **2A:** `BussHierarchy*` ($S^i_2(\alpha)/T^i_2(\alpha)$, free-cut elim, `BB`, Buss conservation) | 6 | 15,520 | 4,477 | 3,100 | 909 | 4,319 | 158 | 4,477 | 0 |
| **2B:** `RelativizedHastadSwitchingCore`, `RelativizedSipserCollapse*`, `RelativizedBuss*`, `BussArbitraryHierarchyGrandAtlas` | 7 | 16,553 | 3,698 | 1,550 | 802 | 2,884 | 814 | 3,670 | 28 |
| **Part II Subtotal ($S^i_2(\alpha) / T^i_2(\alpha)$)** | **13** | **32,073** | **8,175** | **4,650** | **1,711** | **7,203** | **972** | **8,147** | **28** |
| **3:** `GameInductionAndKTurnSearchCore`, `ParityGameUPCoUPAndWitnessing`, `SkelleyThapenGIHierarchyBounds`, `SubPSPACEGameHierarchyAtlas` | 4 | 9,973 | 2,071 | 874 | 863 | 1,950 | 121 | 2,071 | 0 |
| **Combined Total** | **51** | **116,858** | **28,250** | **15,138** | **8,154** | **24,312** | **3,938** | **28,219** | **31** |

Total compiled `.olean` footprint across all 51 modules is `379,946,848` bytes (`362.35` MiB: `255,040,368` bytes in Part I, `99,547,592` bytes in Part II, and `25,358,888` bytes in Part III). `37/51` modules set `maxHeartbeats` (`5` at `1,200,000`, `32` at `1,600,000`), and `0/51` directly import Mathlib.

---

## Per-Module Kernel Audit Table

| Module (`PNP/<Module>.lean`) | LoC | Total Decls | Non-Private | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Part I --- Second-Order $V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$ (34 modules)** | | | | | | | | |
| `SecondOrderPHHierarchyCore` | 3,051 | 1,078 | 915 | 585 | 1,052 | 26 | 1,078 | 0 |
| `SecondOrderPHDefinability` | 2,983 | 433 | 303 | 87 | 305 | 128 | 433 | 0 |
| `SOToQBFTranslation` | 3,382 | 446 | 342 | 177 | 412 | 34 | 446 | 0 |
| `QuantifiedFregeBlockCombinators` | 3,064 | 651 | 294 | 240 | 587 | 64 | 651 | 0 |
| `ViToQuantifiedFregeGi` | 2,770 | 651 | 418 | 96 | 487 | 164 | 651 | 0 |
| `Vi0AC0SymCore` | 2,306 | 809 | 599 | 412 | 770 | 39 | 809 | 0 |
| `Vi0AC0VarMap` | 2,186 | 335 | 213 | 181 | 253 | 82 | 335 | 0 |
| `Vi0AC0FormulaRel` | 2,899 | 826 | 600 | 340 | 769 | 57 | 826 | 0 |
| `Vi0AC0Congr` | 2,125 | 686 | 251 | 155 | 563 | 123 | 686 | 0 |
| `Vi0AC0Elim` | 3,094 | 403 | 154 | 53 | 296 | 107 | 403 | 0 |
| `Vi0AC0Extract` | 2,207 | 440 | 341 | 144 | 314 | 126 | 440 | 0 |
| `Vi0AC0PropSound` | 1,546 | 37 | 35 | 1 | 19 | 18 | 37 | 0 |
| `Vi0AC0Witnessing` | 1,714 | 109 | 52 | 14 | 57 | 52 | 109 | 0 |
| `Vi0AC0Separation` | 915 | 50 | 39 | 4 | 33 | 17 | 50 | 0 |
| `ViSOCanonAlphaCore` | 2,785 | 1,878 | 809 | 1,208 | 1,788 | 90 | 1,878 | 0 |
| `V0ExtSubstCong` | 1,949 | 951 | 128 | 89 | 938 | 13 | 951 | 0 |
| `ViSubstExtCore` | 3,393 | 815 | 178 | 251 | 747 | 68 | 815 | 0 |
| `ViSubstExtCong` | 2,743 | 1,107 | 140 | 225 | 969 | 138 | 1,107 | 0 |
| `ViEqSubstCong` | 2,434 | 1,031 | 129 | 352 | 891 | 140 | 1,031 | 0 |
| `ViWitnessingCore` | 2,930 | 381 | 302 | 112 | 239 | 142 | 381 | 0 |
| `ViHierarchyCheckers` | 1,763 | 241 | 169 | 84 | 198 | 43 | 241 | 0 |
| `ViHierarchyConnectives` | 3,168 | 314 | 248 | 79 | 166 | 148 | 314 | 0 |
| `ViHierarchyWitnessing` | 2,685 | 267 | 198 | 17 | 169 | 98 | 267 | 0 |
| `ViKPTWitnessingCore` | 2,737 | 486 | 439 | 90 | 172 | 314 | 486 | 0 |
| `ViKPTWitnessing` | 2,847 | 671 | 577 | 81 | 433 | 238 | 671 | 0 |
| `ViPHCollapseCore` | 3,463 | 747 | 342 | 157 | 639 | 108 | 747 | 0 |
| `ViPHBatchCollapse` | 3,124 | 744 | 406 | 180 | 713 | 31 | 744 | 0 |
| `ViPHBatchTruth` | 1,948 | 924 | 553 | 58 | 865 | 59 | 924 | 0 |
| `ViPHFixedNormalForm` | 154 | 40 | 37 | 19 | 39 | 1 | 40 | 0 |
| `ViPHKPTCoveringGame` | 627 | 106 | 100 | 37 | 77 | 29 | 104 | 2 |
| `ViPHKPTSemantics` | 448 | 112 | 87 | 8 | 73 | 39 | 111 | 1 |
| `ViPHKPTDeltaAdvice` | 677 | 142 | 124 | 40 | 81 | 61 | 142 | 0 |
| `ViPHKarpLiptonCollapse` | 441 | 71 | 70 | 4 | 34 | 37 | 71 | 0 |
| `ViCollapseAndPHSeparation` | 254 | 22 | 22 | 0 | 11 | 11 | 22 | 0 |
| **Part II --- Relativized Buss $S^i_2(\alpha) / T^i_2(\alpha)$ (13 modules)** | | | | | | | | |
| `BussHierarchyArbitraryLevelCore` | 3,241 | 912 | 749 | 225 | 900 | 12 | 912 | 0 |
| `BussHierarchyArbitraryLevelFreeCut` | 3,384 | 1,272 | 801 | 218 | 1,240 | 32 | 1,272 | 0 |
| `BussHierarchyOracleAlgebra` | 1,759 | 517 | 373 | 252 | 498 | 19 | 517 | 0 |
| `BussHierarchyWitnessingCore` | 2,096 | 424 | 271 | 115 | 349 | 75 | 424 | 0 |
| `BussHierarchyBBAndMax` | 2,724 | 735 | 398 | 80 | 733 | 2 | 735 | 0 |
| `BussHierarchyConservationBB` | 2,316 | 617 | 508 | 19 | 599 | 18 | 617 | 0 |
| `RelativizedHastadSwitchingCore` | 3,358 | 854 | 404 | 411 | 703 | 151 | 854 | 0 |
| `RelativizedSipserCollapseCore` | 3,379 | 771 | 588 | 264 | 722 | 49 | 771 | 0 |
| `RelativizedSipserCollapseDriver` | 1,822 | 296 | 228 | 11 | 229 | 67 | 294 | 2 |
| `RelativizedBussSi2VsTi2Core` | 1,781 | 345 | 226 | 45 | 287 | 58 | 339 | 6 |
| `RelativizedBussSi2VsTi2Separation` | 2,492 | 903 | 23 | 19 | 588 | 315 | 883 | 20 |
| `RelativizedBussTi2VsSiSuccSeparation` | 3,462 | 523 | 75 | 52 | 351 | 172 | 523 | 0 |
| `BussArbitraryHierarchyGrandAtlas` | 259 | 6 | 6 | 0 | 4 | 2 | 6 | 0 |
| **Part III --- Game Induction $\mathrm{GI}_k$, Parity Games, & Sub-$\mathsf{PSPACE}$ (4 modules)** | | | | | | | | |
| `GameInductionAndKTurnSearchCore` | 2,699 | 482 | 311 | 198 | 445 | 37 | 482 | 0 |
| `ParityGameUPCoUPAndWitnessing` | 3,442 | 501 | 189 | 283 | 485 | 16 | 501 | 0 |
| `SkelleyThapenGIHierarchyBounds` | 3,490 | 1,083 | 369 | 382 | 1,020 | 63 | 1,083 | 0 |
| `SubPSPACEGameHierarchyAtlas` | 342 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 3 --- Second-Order $V^i$, $\mathsf{PH}$ Definability, and $V^i \to G_i$ Translation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 (`SOFormula`, `IsSigmaB`, `ViProof`, `VFullProof`) | `PNP/SecondOrderPHHierarchyCore.lean` | `SOFormula`, `IsSigmaB`, `IsPiB`, `ViProof`, `VFullProof` | L58, L234, L238, L2181, L2300 | `#[]` (`SOFormula`/`Is*`), `[propext]` (`ViProof`/`VFullProof`) |
| Thm. 3.2 (Soundness & hierarchy inclusions) | `PNP/SecondOrderPHHierarchyCore.lean` | `viProof_sound`, `vFullProof_sound`, `second_order_hierarchy_chain` | L2352, L2724, L3026 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.3 (Exact $\Sigma^B_i \leftrightarrow \Sigma^p_i$ & $\mathrm{SOFormula} \leftrightarrow \mathsf{PH}$) | `PNP/SecondOrderPHDefinability.lean` | `sigmaB0_implies_inBM_P`, `sigmaBi_iff_inBM_SigmaP`, `piBi_iff_inBM_PiP`, `soDefinable_iff_inBM_PH` | L2261, L2914, L2942, L2970 | `[propext, Classical.choice, Quot.sound]` |
| Def. 3.4 (`translateSOForm` & $G_i^*$ block combinators) | `PNP/SOToQBFTranslation.lean`, `PNP/QuantifiedFregeBlockCombinators.lean` | `translateS0`, `translateSOForm`, `isSigmaQ_translateSOForm`, `eval_translateSOForm_iff` / `gStarSubstStrEquiv`, `gStarCompAxiom_poly_size` | L501, L519, L775, L933 / L2770, L2938 | `#[]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.5 ($V^0 \to G_0$, $V^i \to G_i$, $V \to G$ & LB transfer) | `PNP/ViToQuantifiedFregeGi.lean` | `v0_proof_translates_to_poly_g0`, `vi_proof_translates_to_poly_gStar`, `vi_proof_translates_to_poly_gi`, `vFull_translates_to_poly_fullG`, `gi_superpoly_lb_implies_vi_unprovable` | L2504, L2527, L2544, L2668, L2701 | `[propext, Classical.choice, Quot.sound]` |

### Section 4 --- Unconditional $V^0 \subsetneq V^1$, $FP^{\Sigma^p_{i-1}}$ Witnessing, and KPT Protocols

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (Multi-bit $\mathsf{AC}^0$ witnessing & $V^0 \subsetneq V^1$) | `PNP/Vi0AC0SymCore.lean`, `PNP/Vi0AC0Extract.lean`, `PNP/Vi0AC0Separation.lean` | `checkH0_sound` / `vi0_extract` / `vi0_extract_sound`, `vi0_sigmaB1_witnessing_in_ac0`, `vi0_cannot_prove_parity`, `v1_proves_parity`, `vi0_strictly_below_vi1` | L2299 / L907 / L29, L823, L869, L901, L908 | `[propext, Classical.choice, Quot.sound]` |
| Prop. 4.2 (De-Bruijn alpha canon. & string extensionality) | `PNP/ViSOCanonAlphaCore.lean`, `PNP/V0ExtSubstCong.lean`, `PNP/ViSubstExtCong.lean` | `toSOCanonSO`, `viOfSOCanon` / `v0Ext_substStr_extCong` / `vi_substStr_extCong` | L99, L2747 / L1909 / L2705 | `#[]` (`toSOCanonSO`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (Arbitrary-level $V^i$ $FP^{\Sigma^p_{i-1}}$ witnessing, $i \ge 1$) | `PNP/ViWitnessingCore.lean`, `PNP/ViHierarchyCheckers.lean`, `PNP/ViHierarchyWitnessing.lean` | `InBM_FP_SigmaP`, `inBM_FP_SigmaP_decider_in_deltaP` / `prefixFindStr_sound` / `vi_extract_lvl`, `vi_sigmaB_i_witnessing` | L161, L1270 / L1683 / L2466, L2636 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.4 (Arbitrary-level KPT witnessing for $V^i$, $i \ge 1$) | `PNP/ViKPTWitnessingCore.lean`, `PNP/ViKPTWitnessing.lean` | `SOKPTProtocol`, `LinearKPT` / `vi_sigmaB_succ_kpt_witnessing`, `vi_sigmaB_succ_kpt_witnessing_delta` | L597, L695 / L2776, L2825 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Batch Truth, Covering Slot Games, and KPT $\mathsf{PH}$ Collapse

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 5.1 ($\Sigma^B_i\text{-MAX}$ & `BatchTruth` in $V^{i+1}$) | `PNP/ViPHCollapseCore.lean`, `PNP/ViPHBatchCollapse.lean`, `PNP/ViPHBatchTruth.lean` | `vi_succ_proves_sigmaB_i_max` / `BatchLayout`, `vi_succ_proves_maxPrefix` / `vi_succ_proves_batchTruth` | L2880 / L1651, L3080 / L1924 | `#[]` (`BatchLayout`), `[propext, Classical.choice, Quot.sound]` |
| Lemma 5.2 (Fixed-length $\Pi^B_{i-1}$ normal form, $i \ge 2$) | `PNP/ViPHFixedNormalForm.lean` | `BatchNormalForm.sigmaP_batch_normal_form` | L93 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.3 (Slot-game covering & self-certifying $\Delta^p_i$ advice) | `PNP/ViPHKPTCoveringGame.lean`, `PNP/ViPHKPTSemantics.lean`, `PNP/ViPHKPTDeltaAdvice.lean`, `PNP/ViPHKarpLiptonCollapse.lean` | `SlotGame`, `cover_all` / `exists_covering_advice` / `covAll_delta` / `klLang_iff`, `piP_succ_subset_sigmaP_succ` | L43, L586 / L397 / L652 / L329, L419 | `#[]` (`SlotGame`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.4 ($V^i = V^{i+1} \Rightarrow \mathsf{PH} \subseteq \Sigma^p_{i+1}$, $V = V^i$ collapse, & Grand Atlas) | `PNP/ViCollapseAndPHSeparation.lean` | `vi_eq_v_succ_implies_ph_collapse`, `vFull_eq_vi_implies_ph_collapse`, `ph_proper_implies_vi_strict_hierarchy`, `second_order_vi_gi_ph_grand_atlas` | L173, L183, L191, L220 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Arbitrary-Level Relativized Buss Hierarchy $S^i_2(\alpha) / T^i_2(\alpha)$ & Conservation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 6.1 (Inductive $S^i_2(\alpha) / T^i_2(\alpha)$ calculi & inclusions) | `PNP/BussHierarchyArbitraryLevelCore.lean` | `IsRelSigmaKb`, `IsRelPiKb`, `RelLKBProof`, `S2iProof`, `T2iProof`, `Ti2ConservProof`, `S2AlphaProof`, `s2i_le_t2i`, `t2i_le_s2i_succ`, `s2Alpha_eq_union_ti2` | L88, L92, L1519, L1645, L1649, L1654, L1658, L2536, L3166, L3182 | `#[]` (`IsRel*`), `[propext, Quot.sound]` |
| Thm. 6.2 (Constructive free-cut elimination for all $i : \mathbb{N}$) | `PNP/BussHierarchyArbitraryLevelFreeCut.lean` | `FullRelLKBProof`, `BoundedRelLKBProof`, `relLKB_free_cut_elim`, `s2i_free_cut_elim`, `t2i_free_cut_elim`, `ti2Conserv_free_cut_elim` | L354, L779, L2846, L2857, L2865, L2873 | `[propext, Quot.sound]` (`Full*`/`Bounded*`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 ($FP^{\Sigma^p_{i-1}(\alpha)}$ witnessing, `BB`, & $\Sigma^b_i$-MAX) | `PNP/BussHierarchyOracleAlgebra.lean`, `PNP/BussHierarchyWitnessingCore.lean`, `PNP/BussHierarchyBBAndMax.lean` | `RelOraclePV1Func_i`, `relWitnessBoolK` / `s2i_witnessing_fp_sigma_pred`, `fullS2i_witnessing_fp_sigma_pred` / `fullS2i_proves_bbSigmaB_i`, `fullS2i_succ_proves_bbPiB_i`, `ti2Conserv_proves_relSigmaKb_max` | L49, L1171 / L2069, L2081 / L1443, L1458, L2422 | `#[]` (`RelOracle*`), `[propext, Quot.sound]` (`BB`/`MAX`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.4 (Buss conservation, `PLS`, & KPT collapses, $i \ge 1$) | `PNP/BussHierarchyConservationBB.lean` | `buss_relativized_si2_succ_conservative_over_ti2`, `relTi2_and_si2_succ_same_sigma_i_b`, `fullRelPls_i_totality_in_t2i`, `kpt_s2i_eq_t2i_implies_pls_i_in_fp_i`, `kpt_s2i_eq_s2i_succ_implies_oracle_collapse`, `kpt_t2i_eq_s2i_succ_collapses_ph` | L992, L1019, L1763, L2249, L2266, L2292 | `[propext, Quot.sound]` (`PLS`), `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Håstad Switching, $d$-Layer Sipser Collapse, and Infinite Strict Ladder

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 7.1 (Constructive $R^+/R^-$ switching & family survival) | `PNP/RelativizedHastadSwitchingCore.lean`, `PNP/RelativizedSipserCollapseCore.lean` | `BlockDT`, `buildCDT`, `badPos_length_le` / `hastad_family_switch_and_survive` | L87, L861, L3178 / L1055 | `#[]` (`BlockDT`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Inductive $d$-layer Sipser collapse driver) | `PNP/RelativizedSipserCollapseCore.lean`, `PNP/RelativizedSipserCollapseDriver.lean` | `maxSipserForm`, `bbPiSipserForm` / `sipser_d_layer_collapse_general`, `sipser_kpt_collapse`, `sipser_forms_collapse` | L1535, L1497 / L1468, L1655, L1788 | `[propext]` (`maxSipserForm`), `[propext, Quot.sound]` (`bbPi*`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.3 (Relativized $S^i_2(\alpha) \subsetneq T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$, $i \ge 1$) | `PNP/RelativizedBussSi2VsTi2Core.lean`, `PNP/RelativizedBussSi2VsTi2Separation.lean`, `PNP/RelativizedBussTi2VsSiSuccSeparation.lean` | `fullT2i_proves_maxSipserForm` / `fullS2i_refutes_maxSipserForm`, `s2i_strictly_below_t2i_alpha` / `fullS2i_succ_proves_bbPiSipserForm`, `fullT2i_refutes_bbPiSipserForm`, `t2i_strictly_below_s2i_succ_alpha` | L318 / L2410, L2483 / L333, L3360, L3452 | `[propext, Quot.sound]` (upper bounds), `[propext, Classical.choice, Quot.sound]` (refutations & separations) |
| Thm. 7.4 (Infinite strict ladder & Part II Grand Atlas) | `PNP/BussArbitraryHierarchyGrandAtlas.lean` | `relativized_ba_infinite_strict_ladder`, `buss_arbitrary_hierarchy_grand_atlas` | L64, L92 | `[propext, Classical.choice, Quot.sound]` |

### Section 8 --- Game Induction $\mathrm{GI}_k$, Parity-Game $\mathsf{UP} \cap \mathsf{coUP}$, & Sub-$\mathsf{PSPACE}$ Hierarchy

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 8.1 (`KTurnGame`, `CausalStrat`, `GIKInstance`, `PV1GIKInstance`, `GIKSolution`) | `PNP/GameInductionAndKTurnSearchCore.lean` | `KTurnGame`, `CausalStrat`, `KTurnGame.zermeloValue`, `GIKInstance`, `GIKSolution`, `PV1GIKInstance` | L126, L134, L231, L562, L628, L1069 | `#[]` |
| Thm. 8.2 (Zermelo determinacy, $\mathrm{GI}_k$ totality, $\mathrm{PLS}/\mathrm{CPLS}$, & $\mathsf{FPSPACE}$) | `PNP/GameInductionAndKTurnSearchCore.lean` | `kTurnGame_zermelo_determinacy`, `giK_total`, `giK_reduces_to_succ`, `gi1_manyOneEquiv_pls`, `cpls_reduces_to_gi2`, `giK_in_bm_fpspace`, `giK_solutionBit_in_bm_pspace` | L535, L885, L1590, L2108, L2147, L2682, L2687 | `[propext, Quot.sound]` (`kTurnGame_zermelo_determinacy`, `giK_total`), `[propext, Classical.choice, Quot.sound]` |
| Def. 8.3 (`ParityGame`, `EvenWinsFrom`/`OddWinsFrom`, Zielonka & progress-measure verifiers) | `PNP/ParityGameUPCoUPAndWitnessing.lean` | `ParityGame`, `EvenWinsFrom`, `OddWinsFrom`, `evenWinsFrom_not_oddWinsFrom`, `ParityGame.dual`, `zielonkaSolve`, `isEvenProgressMeasure`, `isOddProgressMeasure`, `leastEvenProgressMeasure` | L75, L212, L216, L432, L444, L1217, L1855, L1868 | `#[]` (`ParityGame`, `EvenWinsFrom`, `OddWinsFrom`, `dual`, `zielonkaSolve`, `leastEvenProgressMeasure`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.4 (Zielonka determinacy, $\NP \cap \mathrm{coNP}$, & Jurdziński $\mathsf{UP} \cap \mathsf{coUP}$) | `PNP/ParityGameUPCoUPAndWitnessing.lean` | `zielonkaSolve_spec`, `parityGame_positional_determinacy`, `parityGame_evenWins_iff_progressMeasure`, `parityGame_oddWins_iff_progressMeasure`, `leastEvenProgressMeasure_unique`, `parityGame_up_inter_coup_canonical_witness` | L1753, L1793, L2458, L2477, L3383, L3409 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.5 (`giKCNF`, quadratic $G_k^*/G_k/G$ refutations, & $\Pi^q_k\text{-IND}$) | `PNP/SkelleyThapenGIHierarchyBounds.lean` | `giKCNF`, `giKCNF_unsat`, `giKCNF_poly_gStar`, `giKCNF_poly_gDag`, `giKCNF_poly_next_gStar`, `giKCNF_poly_fullG`, `gDagPiKCut`, `gk_piKq_binary_ind`, `gkSuccStar_piKq_binary_ind` | L343, L445, L2971, L3022, L3031, L3040, L3049, L3095, L3127 | `[propext, Quot.sound]` (`giKCNF*`, `gDagPiKCut`, `gk*_piKq_binary_ind`), `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.6 (Oracle separations $\mathrm{GI}_k^O \subsetneq \mathrm{GI}_{k+1}^O \subsetneq \mathsf{PSPACE}^O$ & Grand Atlas) | `PNP/SkelleyThapenGIHierarchyBounds.lean`, `PNP/SubPSPACEGameHierarchyAtlas.lean` | `relativized_pv1_fp_pls_gi1_cpls_gi2_bridge`, `GIMOracleAlg`, `gi1_strictly_below_gi2_query`, `giK_strictly_below_succ_oracle`, `giK_exponential_query_separation`, `giK_strictly_below_pspace_oracle` / `giK_choice_free_totality_and_pls_cpls_atlas`, `parity_game_determinacy_and_up_coup_atlas`, `skelley_thapen_propositional_gk_and_u12_atlas`, `giK_blackbox_subpspace_hierarchy_atlas`, `sub_pspace_game_induction_grand_atlas` | L3145, L3185, L3400, L3357, L3417, L3428 / L74, L121, L153, L214, L275 | `#[]` (`GIMOracleAlg`), `[propext, Classical.choice, Quot.sound]` |
