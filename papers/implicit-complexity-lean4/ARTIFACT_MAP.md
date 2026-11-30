# Artifact Correspondence Map (`papers/implicit-complexity-lean4/`)

- **Audited Repository:** `https://github.com/joshlf/pnp`
- **Snapshot Commit:** `49d2f22` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)
- **Audited Scope:** 47 modules (`111,106` LoC, `26,160` declarations, `6,981` exported, `12,008` zero-axiom `#[]`, `24,267` [`92.8%`] choice-free, `1,893` [`7.2%`] choice, `26,160/26,160` [`100.0%`] computable, `0` `noncomputable`, `0` `sorry`, `0` custom axioms)

## 1. Per-Module Kernel Audit (`Lean.collectAxioms` & `Lean.isNoncomputable`)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` Zero | Choice-Free | Choice | Computable |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BellantoniCookSafeRecCore.lean` | 2,316 | 752 | 287 | 233 | 752 | 0 | 752 |
| `BellantoniCookFPCharacterization.lean` | 2,496 | 606 | 150 | 191 | 546 | 60 | 606 |
| `SoftLinearLogicCore.lean` | 3,326 | 1,104 | 502 | 707 | 1,104 | 0 | 1,104 |
| `SoftLinearLogicNorm.lean` | 3,496 | 1,053 | 241 | 651 | 1,053 | 0 | 1,053 |
| `SoftLinearLogicComplete.lean` | 3,495 | 790 | 184 | 260 | 735 | 55 | 790 |
| `SoftLinearLogicTokens.lean` | 1,716 | 513 | 123 | 240 | 500 | 13 | 513 |
| `SoftLinearLogicSound.lean` | 2,723 | 581 | 77 | 248 | 440 | 141 | 581 |
| `SoftLinearLogicFPEquiv.lean` | 3,088 | 492 | 42 | 133 | 425 | 67 | 492 |
| `BoundedLinearLogicCore.lean` | 1,595 | 691 | 381 | 533 | 691 | 0 | 691 |
| `BoundedLinearLogicSubjectReduction.lean` | 1,789 | 333 | 81 | 137 | 333 | 0 | 333 |
| `BoundedLinearLogicNorm.lean` | 834 | 188 | 43 | 92 | 188 | 0 | 188 |
| `BoundedLinearLogicConfluence.lean` | 1,419 | 105 | 65 | 23 | 96 | 9 | 105 |
| `BoundedLinearLogicStrategy.lean` | 961 | 137 | 24 | 45 | 128 | 9 | 137 |
| `BoundedLinearLogicComplete.lean` | 236 | 12 | 6 | 4 | 11 | 1 | 12 |
| `BoundedLinearLogicTokens.lean` | 940 | 131 | 50 | 73 | 102 | 29 | 131 |
| `BoundedLinearLogicSound.lean` | 494 | 54 | 9 | 18 | 37 | 17 | 54 |
| `BoundedLinearLogicFPEquiv.lean` | 183 | 5 | 5 | 0 | 0 | 5 | 5 |
| `LightLinearLogicCore.lean` | 3,448 | 1,333 | 609 | 908 | 1,321 | 12 | 1,333 |
| `LightLinearLogicNorm.lean` | 3,185 | 836 | 66 | 373 | 799 | 37 | 836 |
| `LightLinearLogicConfluence.lean` | 3,321 | 331 | 9 | 111 | 293 | 38 | 331 |
| `LightLinearLogicPhaseA.lean` | 3,394 | 1,007 | 274 | 427 | 971 | 36 | 1,007 |
| `LightLinearLogicPhaseB.lean` | 3,253 | 703 | 131 | 159 | 606 | 97 | 703 |
| `LightLinearLogicBound.lean` | 2,639 | 1,160 | 356 | 680 | 1,111 | 49 | 1,160 |
| `LightLinearLogicExpSep.lean` | 1,815 | 551 | 4 | 236 | 524 | 27 | 551 |
| `LightLinearLogicComplete.lean` | 3,397 | 553 | 102 | 257 | 455 | 98 | 553 |
| `LightLinearLogicStrat.lean` | 1,827 | 460 | 28 | 175 | 437 | 23 | 460 |
| `LightLinearLogicTokens.lean` | 2,537 | 696 | 119 | 351 | 680 | 16 | 696 |
| `LightLinearLogicSound.lean` | 3,131 | 544 | 120 | 244 | 409 | 135 | 544 |
| `LightLinearLogicSoundStep.lean` | 3,496 | 562 | 24 | 144 | 460 | 102 | 562 |
| `LightLinearLogicSoundBridge.lean` | 800 | 122 | 6 | 25 | 82 | 40 | 122 |
| `LightLinearLogicPolyClock.lean` | 1,684 | 170 | 65 | 82 | 117 | 53 | 170 |
| `LightLinearLogicFPEquivCore.lean` | 3,212 | 455 | 92 | 191 | 381 | 74 | 455 |
| `LightLinearLogicExtract.lean` | 1,854 | 266 | 45 | 70 | 231 | 35 | 266 |
| `LightLinearLogicFPEquiv.lean` | 1,549 | 211 | 22 | 53 | 152 | 59 | 211 |
| `HofmannLFPLCore.lean` | 3,380 | 1,252 | 584 | 765 | 1,225 | 27 | 1,252 |
| `HofmannLFPLHeapSemantics.lean` | 2,036 | 912 | 439 | 404 | 879 | 33 | 912 |
| `HofmannLFPLCostAndMachine.lean` | 3,048 | 761 | 236 | 400 | 714 | 47 | 761 |
| `HofmannLFPLCharacterization.lean` | 2,804 | 578 | 116 | 118 | 499 | 79 | 578 |
| `ElementaryLinearLogicCore.lean` | 3,089 | 1,214 | 529 | 839 | 1,214 | 0 | 1,214 |
| `ElementaryLinearLogicConfluence.lean` | 1,995 | 237 | 71 | 96 | 230 | 7 | 237 |
| `ElementaryLinearLogicNorm.lean` | 3,479 | 998 | 195 | 450 | 968 | 30 | 998 |
| `ElementaryLinearLogicCombinators.lean` | 3,387 | 746 | 245 | 385 | 700 | 46 | 746 |
| `ElementaryLinearLogicComplete.lean` | 3,447 | 508 | 54 | 130 | 399 | 109 | 508 |
| `ElementaryLinearLogicSoundnessCore.lean` | 3,211 | 600 | 89 | 207 | 557 | 43 | 600 |
| `ElementaryLinearLogicSoundness.lean` | 2,354 | 430 | 41 | 38 | 383 | 47 | 430 |
| `ElementaryLinearLogicRoundStep.lean` | 1,484 | 225 | 3 | 56 | 191 | 34 | 225 |
| `ElementaryLinearLogicEquiv.lean` | 1,743 | 192 | 37 | 46 | 138 | 54 | 192 |
| **Total (47 modules)** | **111,106** | **26,160** | **6,981** | **12,008** | **24,267** | **1,893** | **26,160** |

## 2. Claim-to-Theorem Correspondence (`main.tex`)

| Paper Item | Lean Module (`PNP/`) | Line | Lean Declaration | Audited Axioms |
| :--- | :--- | ---: | :--- | :--- |
| Thm. 3.1 (Poly-Max Bounding & Unsafe Escape) | `BellantoniCookSafeRecCore.lean` | 569 | `bc_poly_max_bitLen_bound` | `[propext, Quot.sound]` |
| Thm. 3.1 (Impredicative `2^x` Separation) | `BellantoniCookSafeRecCore.lean` | 2307 | `bc_strict_subset_unsafeBC` | `[propext, Quot.sound]` |
| Thm. 3.2 (Leivant `RamifiedRec ↔ BC`) | `BellantoniCookFPCharacterization.lean` | 2360 | `inRamifiedRec_iff_inBCFunc` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.2 (Six-Way `BC`/`PV₁`/`S¹₂`/`FP` Synthesis) | `BellantoniCookFPCharacterization.lean` | 2474 | `bellantoni_cook_leivant_grand_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.1 (`SLL₂` Subject Reduction) | `SoftLinearLogicCore.lean` | 2371 | `sllStep_preserves_typing` | `[propext, Quot.sound]` |
| Thm. 4.1 (`SLL₂` Poly Strong Normalization) | `SoftLinearLogicNorm.lean` | 1183 | `sll_strong_normalization_bound` | `[propext, Quot.sound]` |
| Thm. 4.1 (`SLL₂` Digging `2^n` Blowup) | `SoftLinearLogicNorm.lean` | 2656 | `digging_yields_exponential_blowup` | `[propext, Quot.sound]` |
| Thm. 4.1 (Lafont `SLL₂ = FP` & Synthesis) | `SoftLinearLogicFPEquiv.lean` | 3058, 3070 | `lafont_soft_linear_logic_iff_fp`, `lafont_sll2_fp_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (`BLL₂` Weighted Subject Reduction) | `BoundedLinearLogicSubjectReduction.lean` | 1772 | `bllStep_preserves_typing` | `[propext, Quot.sound]` |
| Thm. 4.2 (`BLL₂` Safe Dereliction/Digging & Poly Norm) | `BoundedLinearLogicNorm.lean` | 792 | `bll_safe_dereliction_and_digging_poly_bound` | `[propext, Quot.sound]` |
| Thm. 4.2 (`BLL₂` Confluence & Unique Normal Forms) | `BoundedLinearLogicConfluence.lean` | 1375, 1407 | `bllStep_confluent`, `bllStep_unique_nf` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (`SLL₂ ↪ BLL₂` Embedding) | `BoundedLinearLogicComplete.lean` | 199 | `inSLLComputable_implies_inBLLComputable` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (GSS `BLL₂ = SLL₂ = FP` & Atlas, Fig. 2) | `BoundedLinearLogicFPEquiv.lean` | 59, 73, 108 | `girard_scedrov_scott_bll_iff_fp`, `bll_equiv_sll_equiv_fp`, `substructural_exponential_disciplines_atlas` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Subject Reduction) | `LightLinearLogicCore.lean` | 3231, 3434 | `lllStep_preserves_typing`, `lllSteps_preserves_typing` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Confluence & Unique Normal Forms) | `LightLinearLogicConfluence.lean` | 2377, 3302, 3315 | `lllStep_local_confluent`, `lllSteps_confluent`, `lllSteps_unique_nf` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Depth Preservation & Girard `(2S)^{2^{d+1}}` Bound) | `LightLinearLogicPhaseA.lean`, `LightLinearLogicBound.lean` | 1232, 1618 | `lllSteps_preserves_boxDepth`, `lll_poly_normalization_bound` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Two-Premise `!` Uninhabitability vs. `ELL₂` Typing & Size Blowup) | `LightLinearLogicBound.lean` | 1979, 2274, 2567 | `lll_cannot_type_twoPremiseBang`, `ell_types_twoPremiseBang`, `ellExpTerm_normal_size_blowup` | `[propext, Classical.choice, Quot.sound]` (`[propext]` for `ell_types_twoPremiseBang`) |
| Thm. 4.3 (`ELL₂` Multi-Premise `!` `2^n` Step Separation) | `LightLinearLogicExpSep.lean` | 1797 | `multiPremise_bang_yields_exponential_blowup` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂ ⊆ FP` Token-Reducer Soundness) | `LightLinearLogicSoundBridge.lean` | 712, 796 | `inLLLComputable_to_corePolyTimeFn`, `inLLLComputable_to_bmPolyTimeFn` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`FP ⊆ LLL₂` Completeness & `LLL₂ = SLL₂ = FP` Synthesis, Fig. 3) | `LightLinearLogicFPEquiv.lean` | 1261, 1496, 1502, 1508, 1526 | `bmPolyTimeFn_to_inLLLComputable`, `girard_light_linear_logic_iff_fp`, `lll2_iff_sll2`, `lll2_sll2_fp_three_way_equiv`, `girard_lll2_fp_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`LFPL` `♢`-Contraction Rejection) | `HofmannLFPLCore.lean` | 572 | `twiceBad_not_typable` | `[propext]` |
| Thm. 5.1 (`LFPL` Diamond Conservation) | `HofmannLFPLCore.lean` | 1124 | `lfpl_diamond_conservation` | `[propext, Quot.sound]` |
| Thm. 5.1 (`LFPL` Zero-Alloc Heap) | `HofmannLFPLHeapSemantics.lean` | 1323 | `lfpl_closed_word_zero_allocation` | `[propext, Quot.sound]` |
| Thm. 5.1 (`LFPL₁ = FP` & Non-Size-Increasing `FP`) | `HofmannLFPLCharacterization.lean` | 2222, 2240 | `bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`, `lfpl1_computable_iff_nonSizeIncreasing_bmFP` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`HO-LFPL` $2^{\lvert w\rvert}$ LB, $\mathsf{DTIME}(2^{O(\lvert w\rvert)})$ UB, & Synthesis, Fig. 4) | `HofmannLFPLCharacterization.lean` | 2641, 2698, 2753 | `higherOrder_lfpl_computes_exp_steps`, `higherOrder_lfpl_bounded_by_linear_space_exp_time`, `hofmann_lfpl_grand_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Unprovability of Dereliction & Digging) | `ElementaryLinearLogicCore.lean` | 2186, 2195 | `dereliction_unprovable`, `digging_unprovable` | `[propext, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Elementary Normalization & `Tower(n)` Separation) | `ElementaryLinearLogicNorm.lean` | 2935, 3452 | `ell_elementary_normalization_bound`, `ell_vs_ll_tower_separation` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂ = FELEMENTARY` & Three-Regime Synthesis) | `ElementaryLinearLogicEquiv.lean` | 1682, 1696 | `ellComputable_iff_bmElementaryFn`, `ell_bounded_arith_three_regimes_synthesis` | `[propext, Classical.choice, Quot.sound]` |
