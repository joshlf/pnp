# Artifact Map for `arbitrary-level-bounded-arithmetic-lean4`

This document maps every numbered Definition, Lemma, Proposition, and Theorem in `main.tex` one-to-one to verified Lean~4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `a1bfe88`, Lean `v4.34.0`).

All 47 modules are 100% disjoint from our companion bounded-arithmetic papers and were kernel-audited directly in a single Lean~4.34.0 environment via `Lean.collectAxioms` and `Lean.isNoncomputable`, yielding zero `sorry` placeholders and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Summary by Subcluster (Kernel-Audited Metrics)

| Subcluster (Modules in `PNP/`) | Files | LoC | Total Decls | Non-Private | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **1A:** `SecondOrderPH*`, `SOToQBFTranslation`, `QuantifiedFregeBlockCombinators`, `ViToQuantifiedFregeGi` | 5 | 15,250 | 3,256 | 2,269 | 1,185 | 2,840 | 416 | 3,256 | 0 |
| **1B:** `Vi0AC0*` ($V^0 \subsetneq V^1$ separation) | 9 | 19,510 | 3,609 | 2,437 | 1,301 | 2,916 | 693 | 3,609 | 0 |
| **1C:** `ViSOCanonAlphaCore`, `V0ExtSubstCong`, `ViSubstExt*`, `ViEqSubstCong`, `ViWitnessingCore`, `ViHierarchy*`, `ViKPTWitnessing*` | 11 | 29,642 | 8,780 | 3,318 | 2,704 | 7,303 | 1,477 | 8,780 | 0 |
| **1D:** `ViPH*`, `ViCollapseAndPHSeparation` | 9 | 11,136 | 2,907 | 1,740 | 502 | 2,531 | 376 | 2,904 | 3 |
| **Part I Subtotal ($V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$)** | **34** | **75,538** | **18,552** | **9,764** | **5,692** | **15,590** | **2,962** | **18,549** | **3** |
| **2A:** `BussHierarchy*` ($S^i_2(\alpha)/T^i_2(\alpha)$, free-cut elim, `BB`, Buss conservation) | 6 | 15,520 | 4,477 | 3,100 | 909 | 4,319 | 158 | 4,477 | 0 |
| **2B:** `RelativizedHastadSwitchingCore`, `RelativizedSipserCollapse*`, `RelativizedBuss*`, `BussArbitraryHierarchyGrandAtlas` | 7 | 16,866 | 3,918 | 1,554 | 799 | 2,995 | 923 | 3,899 | 19 |
| **Part II Subtotal ($S^i_2(\alpha) / T^i_2(\alpha)$)** | **13** | **32,386** | **8,395** | **4,654** | **1,708** | **7,314** | **1,081** | **8,376** | **19** |
| **Combined Total** | **47** | **107,924** | **26,947** | **14,418** | **7,400** | **22,904** | **4,043** | **26,925** | **22** |

Total compiled `.olean` footprint across all 47 modules is `423,248,000` bytes (`403.64` MiB: `316,239,016` bytes in Part I and `107,008,984` bytes in Part II).

---

## Per-Module Kernel Audit Table

| Module (`PNP/<Module>.lean`) | LoC | Total Decls | Non-Private | `#[]` Zero-Ax | Choice-Free | Choice | Comp. | `nc` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Part I --- Second-Order $V^i \leftrightarrow G_i \leftrightarrow \mathsf{PH}$ (34 modules)** | | | | | | | | |
| `SecondOrderPHHierarchyCore` | 3,051 | 1,078 | 915 | 585 | 1,052 | 26 | 1,078 | 0 |
| `SecondOrderPHDefinability` | 2,983 | 433 | 303 | 87 | 305 | 128 | 433 | 0 |
| `SOToQBFTranslation` | 3,382 | 446 | 342 | 177 | 412 | 34 | 446 | 0 |
| `QuantifiedFregeBlockCombinators` | 3,064 | 651 | 294 | 240 | 587 | 64 | 651 | 0 |
| `ViToQuantifiedFregeGi` | 2,770 | 648 | 415 | 96 | 484 | 164 | 648 | 0 |
| `Vi0AC0SymCore` | 2,306 | 809 | 599 | 412 | 770 | 39 | 809 | 0 |
| `Vi0AC0VarMap` | 2,186 | 335 | 213 | 181 | 253 | 82 | 335 | 0 |
| `Vi0AC0FormulaRel` | 2,899 | 826 | 600 | 340 | 769 | 57 | 826 | 0 |
| `Vi0AC0Congr` | 2,554 | 548 | 331 | 152 | 416 | 132 | 548 | 0 |
| `Vi0AC0Elim` | 3,094 | 403 | 154 | 53 | 296 | 107 | 403 | 0 |
| `Vi0AC0Extract` | 2,207 | 437 | 338 | 144 | 311 | 126 | 437 | 0 |
| `Vi0AC0PropSound` | 1,546 | 37 | 35 | 1 | 19 | 18 | 37 | 0 |
| `Vi0AC0Witnessing` | 1,803 | 164 | 128 | 14 | 49 | 115 | 164 | 0 |
| `Vi0AC0Separation` | 915 | 50 | 39 | 4 | 33 | 17 | 50 | 0 |
| `ViSOCanonAlphaCore` | 2,785 | 1,874 | 805 | 1,208 | 1,784 | 90 | 1,874 | 0 |
| `V0ExtSubstCong` | 1,949 | 951 | 128 | 89 | 938 | 13 | 951 | 0 |
| `ViSubstExtCore` | 3,393 | 815 | 178 | 251 | 747 | 68 | 815 | 0 |
| `ViSubstExtCong` | 2,743 | 1,107 | 140 | 225 | 969 | 138 | 1,107 | 0 |
| `ViEqSubstCong` | 2,641 | 1,673 | 134 | 468 | 1,488 | 185 | 1,673 | 0 |
| `ViWitnessingCore` | 2,931 | 381 | 302 | 112 | 239 | 142 | 381 | 0 |
| `ViHierarchyCheckers` | 1,763 | 241 | 169 | 84 | 198 | 43 | 241 | 0 |
| `ViHierarchyConnectives` | 3,168 | 314 | 248 | 79 | 166 | 148 | 314 | 0 |
| `ViHierarchyWitnessing` | 2,685 | 267 | 198 | 17 | 169 | 98 | 267 | 0 |
| `ViKPTWitnessingCore` | 2,737 | 486 | 439 | 90 | 172 | 314 | 486 | 0 |
| `ViKPTWitnessing` | 2,847 | 671 | 577 | 81 | 433 | 238 | 671 | 0 |
| `ViPHCollapseCore` | 3,463 | 747 | 342 | 157 | 639 | 108 | 747 | 0 |
| `ViPHBatchCollapse` | 3,124 | 744 | 406 | 180 | 713 | 31 | 744 | 0 |
| `ViPHBatchTruth` | 1,948 | 923 | 552 | 57 | 864 | 59 | 923 | 0 |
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
| `RelativizedBussSi2VsTi2Separation` | 2,805 | 1,124 | 28 | 16 | 700 | 424 | 1,113 | 11 |
| `RelativizedBussTi2VsSiSuccSeparation` | 3,462 | 522 | 74 | 52 | 350 | 172 | 522 | 0 |
| `BussArbitraryHierarchyGrandAtlas` | 259 | 6 | 6 | 0 | 4 | 2 | 6 | 0 |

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
| Thm. 7.3 (Relativized $S^i_2(\alpha) \subsetneq T^i_2(\alpha) \subsetneq S^{i+1}_2(\alpha)$, $i \ge 1$) | `PNP/RelativizedBussSi2VsTi2Core.lean`, `PNP/RelativizedBussSi2VsTi2Separation.lean`, `PNP/RelativizedBussTi2VsSiSuccSeparation.lean` | `fullT2i_proves_maxSipserForm` / `fullS2i_refutes_maxSipserForm`, `s2i_strictly_below_t2i_alpha` / `fullS2i_succ_proves_bbPiSipserForm`, `fullT2i_refutes_bbPiSipserForm`, `t2i_strictly_below_s2i_succ_alpha` | L318 / L2723, L2796 / L333, L3360, L3452 | `[propext, Quot.sound]` (upper bounds), `[propext, Classical.choice, Quot.sound]` (refutations & separations) |
| Thm. 7.4 (Infinite strict ladder & Part II Grand Atlas) | `PNP/BussArbitraryHierarchyGrandAtlas.lean` | `relativized_ba_infinite_strict_ladder`, `buss_arbitrary_hierarchy_grand_atlas` | L64, L92 | `[propext, Classical.choice, Quot.sound]` |
