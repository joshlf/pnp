# Artifact Correspondence Map (`papers/implicit-complexity-lean4/`)

> *Authored by an AI agent acting on joshlf's behalf.*

- **Audited Repository:** `https://github.com/joshlf/pnp`
- **Snapshot Commit:** `f87611b` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)
- **Audited Scope:** 88 modules (`207,791` LoC, `47,767` declarations, `26,503` exported, `20,185` zero-axiom `#[]`, `42,376` [`88.71%`] choice-free, `5,391` [`11.29%`] choice, `47,765/47,767` [`99.996%`] computable, `2` `noncomputable`, `0` `sorry`, `0` custom axioms, `0/88` `set_option maxHeartbeats`, `87/88` zero direct `import Mathlib`)

## 1. Per-Module Kernel Audit (`Lean.collectAxioms` & `Lean.isNoncomputable`)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` Zero | Choice-Free | Choice | Computable | NC |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BellantoniCookSafeRecCore.lean` | 2,316 | 752 | 640 | 233 | 752 | 0 | 752 | 0 |
| `BellantoniCookFPCharacterization.lean` | 2,496 | 606 | 439 | 191 | 546 | 60 | 606 | 0 |
| `SoftLinearLogicCore.lean` | 3,326 | 1,104 | 872 | 678 | 1,104 | 0 | 1,104 | 0 |
| `SoftLinearLogicNorm.lean` | 3,496 | 1,053 | 707 | 651 | 1,053 | 0 | 1,053 | 0 |
| `SoftLinearLogicComplete.lean` | 3,495 | 790 | 404 | 260 | 735 | 55 | 790 | 0 |
| `SoftLinearLogicTokens.lean` | 1,716 | 513 | 369 | 240 | 500 | 13 | 513 | 0 |
| `SoftLinearLogicSound.lean` | 2,723 | 581 | 244 | 248 | 440 | 141 | 581 | 0 |
| `SoftLinearLogicFPEquiv.lean` | 3,088 | 492 | 174 | 133 | 425 | 67 | 492 | 0 |
| `BoundedLinearLogicCore.lean` | 1,595 | 691 | 667 | 526 | 691 | 0 | 691 | 0 |
| `BoundedLinearLogicSubjectReduction.lean` | 1,789 | 333 | 228 | 137 | 333 | 0 | 333 | 0 |
| `BoundedLinearLogicNorm.lean` | 834 | 188 | 140 | 92 | 188 | 0 | 188 | 0 |
| `BoundedLinearLogicConfluence.lean` | 1,419 | 105 | 105 | 23 | 96 | 9 | 105 | 0 |
| `BoundedLinearLogicStrategy.lean` | 961 | 137 | 95 | 45 | 128 | 9 | 137 | 0 |
| `BoundedLinearLogicComplete.lean` | 236 | 12 | 9 | 4 | 11 | 1 | 12 | 0 |
| `BoundedLinearLogicTokens.lean` | 940 | 154 | 100 | 78 | 128 | 26 | 154 | 0 |
| `BoundedLinearLogicSound.lean` | 494 | 54 | 21 | 18 | 38 | 16 | 54 | 0 |
| `BoundedLinearLogicFPEquiv.lean` | 183 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| `LightLinearLogicCore.lean` | 3,125 | 1,486 | 1,002 | 1,148 | 1,473 | 13 | 1,486 | 0 |
| `LightLinearLogicNorm.lean` | 3,185 | 837 | 121 | 374 | 800 | 37 | 837 | 0 |
| `LightLinearLogicConfluence.lean` | 3,321 | 331 | 13 | 111 | 293 | 38 | 331 | 0 |
| `LightLinearLogicPhaseA.lean` | 3,075 | 939 | 741 | 430 | 902 | 37 | 939 | 0 |
| `LightLinearLogicPhaseB.lean` | 3,253 | 703 | 645 | 159 | 606 | 97 | 703 | 0 |
| `LightLinearLogicBound.lean` | 2,639 | 1,160 | 829 | 634 | 1,111 | 49 | 1,160 | 0 |
| `LightLinearLogicExpSep.lean` | 1,815 | 551 | 39 | 232 | 524 | 27 | 551 | 0 |
| `LightLinearLogicComplete.lean` | 3,397 | 553 | 279 | 257 | 455 | 98 | 553 | 0 |
| `LightLinearLogicStrat.lean` | 1,827 | 460 | 219 | 177 | 437 | 23 | 460 | 0 |
| `LightLinearLogicTokens.lean` | 2,537 | 696 | 365 | 351 | 680 | 16 | 696 | 0 |
| `LightLinearLogicSound.lean` | 3,131 | 544 | 279 | 244 | 409 | 135 | 544 | 0 |
| `LightLinearLogicSoundStep.lean` | 3,496 | 562 | 81 | 144 | 460 | 102 | 562 | 0 |
| `LightLinearLogicSoundBridge.lean` | 800 | 122 | 21 | 25 | 82 | 40 | 122 | 0 |
| `LightLinearLogicPolyClock.lean` | 1,684 | 170 | 122 | 82 | 117 | 53 | 170 | 0 |
| `LightLinearLogicFPEquivCore.lean` | 3,212 | 455 | 220 | 191 | 381 | 74 | 455 | 0 |
| `LightLinearLogicExtract.lean` | 1,854 | 266 | 103 | 68 | 231 | 35 | 266 | 0 |
| `LightLinearLogicFPEquiv.lean` | 1,549 | 211 | 70 | 53 | 152 | 59 | 211 | 0 |
| `HofmannLFPLCore.lean` | 3,292 | 1,100 | 956 | 665 | 1,077 | 23 | 1,100 | 0 |
| `HofmannLFPLHeapSemantics.lean` | 1,999 | 910 | 714 | 377 | 880 | 30 | 910 | 0 |
| `HofmannLFPLCostAndMachine.lean` | 3,048 | 761 | 574 | 379 | 714 | 47 | 761 | 0 |
| `HofmannLFPLCharacterization.lean` | 2,804 | 578 | 300 | 99 | 499 | 79 | 578 | 0 |
| `ElementaryLinearLogicCore.lean` | 3,089 | 1,214 | 1,078 | 805 | 1,214 | 0 | 1,214 | 0 |
| `ElementaryLinearLogicConfluence.lean` | 1,995 | 237 | 162 | 80 | 230 | 7 | 237 | 0 |
| `ElementaryLinearLogicNorm.lean` | 3,479 | 998 | 567 | 441 | 968 | 30 | 998 | 0 |
| `ElementaryLinearLogicCombinators.lean` | 3,387 | 746 | 437 | 374 | 694 | 52 | 746 | 0 |
| `ElementaryLinearLogicComplete.lean` | 3,447 | 508 | 120 | 129 | 399 | 109 | 508 | 0 |
| `ElementaryLinearLogicSoundnessCore.lean` | 3,211 | 600 | 279 | 207 | 557 | 43 | 600 | 0 |
| `ElementaryLinearLogicSoundness.lean` | 2,354 | 430 | 211 | 38 | 383 | 47 | 430 | 0 |
| `ElementaryLinearLogicRoundStep.lean` | 1,484 | 225 | 6 | 56 | 191 | 34 | 225 | 0 |
| `ElementaryLinearLogicEquiv.lean` | 1,743 | 193 | 51 | 47 | 139 | 54 | 193 | 0 |
| `LeivantTieredWordRecCore.lean` | 1,892 | 382 | 266 | 43 | 326 | 56 | 382 | 0 |
| `LeivantTieredWordRecFPEquiv.lean` | 2,207 | 469 | 115 | 147 | 352 | 117 | 469 | 0 |
| `LeivantMarionTieredPSpaceCore.lean` | 2,696 | 607 | 355 | 249 | 547 | 60 | 607 | 0 |
| `LeivantMarionTieredPSpaceTier1.lean` | 3,357 | 534 | 230 | 77 | 512 | 22 | 534 | 0 |
| `LeivantMarionTieredPSpaceDFS.lean` | 3,487 | 546 | 75 | 106 | 519 | 27 | 546 | 0 |
| `LeivantMarionTieredPSpaceSound.lean` | 1,583 | 423 | 206 | 18 | 400 | 23 | 423 | 0 |
| `LeivantMarionTieredPSpaceBridge.lean` | 1,081 | 175 | 12 | 28 | 145 | 30 | 175 | 0 |
| `LeivantMarionTieredPSpace.lean` | 2,889 | 462 | 46 | 99 | 381 | 81 | 461 | 1 |
| `BonfanteMarionSupInterpretationsCore.lean` | 2,561 | 990 | 899 | 512 | 661 | 329 | 990 | 0 |
| `BonfanteMarionSupInterpretationsDP.lean` | 3,225 | 412 | 136 | 101 | 223 | 189 | 411 | 1 |
| `BonfanteMarionSupInterpretationsLinear.lean` | 2,800 | 387 | 360 | 108 | 152 | 235 | 387 | 0 |
| `BonfanteMarionSupInterpretationsComp.lean` | 2,734 | 576 | 444 | 267 | 448 | 128 | 576 | 0 |
| `BonfanteMarionSupInterpretations.lean` | 2,584 | 361 | 76 | 51 | 115 | 246 | 361 | 0 |
| `ImplicitComplexityGrandAtlas.lean` | 340 | 19 | 9 | 1 | 10 | 9 | 19 | 0 |
| `DualLightAffineLogicCore.lean` | 3,364 | 1,286 | 1,190 | 856 | 1,260 | 26 | 1,286 | 0 |
| `DualLightAffineNormalizationCore.lean` | 3,268 | 1,008 | 803 | 622 | 968 | 40 | 1,008 | 0 |
| `DualLightAffineNormalization.lean` | 3,259 | 621 | 239 | 216 | 605 | 16 | 621 | 0 |
| `DualLightAffineUnstratSep.lean` | 1,105 | 477 | 225 | 313 | 465 | 12 | 477 | 0 |
| `DualLightAffineSoundCore.lean` | 2,484 | 858 | 551 | 415 | 834 | 24 | 858 | 0 |
| `DualLightAffineSoundMid.lean` | 2,430 | 669 | 376 | 368 | 586 | 83 | 669 | 0 |
| `DualLightAffineSoundImp.lean` | 1,623 | 300 | 89 | 135 | 200 | 100 | 300 | 0 |
| `DualLightAffineSound.lean` | 3,389 | 562 | 69 | 172 | 451 | 111 | 562 | 0 |
| `DualLightAffineComplete.lean` | 3,473 | 438 | 277 | 242 | 368 | 70 | 438 | 0 |
| `DualLightAffineKernel.lean` | 3,170 | 303 | 116 | 151 | 241 | 62 | 303 | 0 |
| `DualLightAffineFPEquiv.lean` | 1,511 | 186 | 164 | 44 | 152 | 34 | 186 | 0 |
| `SubstructuralICCGrandAtlas.lean` | 1,024 | 90 | 71 | 17 | 68 | 22 | 90 | 0 |
| `ConsFreeProgramsCore.lean` | 1,959 | 794 | 458 | 110 | 573 | 221 | 794 | 0 |
| `ConsFreePointerMachine.lean` | 1,104 | 526 | 168 | 296 | 410 | 116 | 526 | 0 |
| `ConsFreeLogSpaceMachine.lean` | 1,125 | 340 | 197 | 251 | 316 | 24 | 340 | 0 |
| `ConsFreeLogSpaceCompiler.lean` | 2,995 | 1,117 | 362 | 651 | 1,045 | 72 | 1,117 | 0 |
| `ConsFreeLogSpaceSimulation.lean` | 2,812 | 719 | 115 | 296 | 691 | 28 | 719 | 0 |
| `ConsFreeFirstOrderMemoization.lean` | 2,102 | 512 | 10 | 132 | 426 | 86 | 512 | 0 |
| `ConsFreeFirstOrderPTimeEquiv.lean` | 3,109 | 650 | 28 | 86 | 443 | 207 | 650 | 0 |
| `ConsFreeHigherOrderSoundness.lean` | 3,387 | 618 | 393 | 157 | 497 | 121 | 618 | 0 |
| `ConsFreeHigherOrderMemoization.lean` | 2,441 | 763 | 567 | 217 | 683 | 80 | 763 | 0 |
| `ConsFreeHigherOrderExpTimeEquiv.lean` | 3,494 | 603 | 6 | 71 | 407 | 196 | 603 | 0 |
| `ConsFreeDataOrderHierarchyAtlas.lean` | 1,285 | 218 | 20 | 63 | 151 | 67 | 218 | 0 |
| `ImperativeStackProgramCore.lean` | 1,263 | 631 | 510 | 420 | 605 | 26 | 631 | 0 |
| `KristiansenNigglMuZeroSoundness.lean` | 3,184 | 387 | 233 | 24 | 351 | 36 | 387 | 0 |
| `KristiansenNigglMuZeroCompleteness.lean` | 1,885 | 371 | 159 | 104 | 325 | 46 | 371 | 0 |
| `ImperativeGarlandICCAtlas.lean` | 1,771 | 261 | 55 | 15 | 238 | 23 | 261 | 0 |
| **Total (88 modules)** | **207,791** | **47,767** | **26,503** | **20,185** | **42,376** | **5,391** | **47,765** | **2** |

### Exhaustive Enumeration of `noncomputable` Declarations (`2` of `47,767`)

1. `PNP/LeivantMarionTieredPSpace.lean:547` (`private noncomputable def tier1OfCorePoly`): extracts an existential `TieredWordProg [1] 0` witness from `CorePolyTimeFn f` via `Classical.choose` inside the Savitch completeness compiler `bm_pspace_to_tieredSubstRec`; the soundness evaluator and `CellTM` stack/register machine (`tieredSubstRec_in_bm_pspace`) remain 100% computable.
2. `PNP/BonfanteMarionSupInterpretationsDP.lean:1798` (`private noncomputable def dpRecOracle`): classical specification helper bridging the computable bottom-up DP evaluator (`dpRecFn` / `evalDPFn`) to `EvalFOP` inside the soundness proof `supInterp_predicative_to_fp`.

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
| Thm. 4.2 (GSS `BLL₂ = SLL₂ = FP` & Atlas) | `BoundedLinearLogicFPEquiv.lean` | 59, 73, 108 | `girard_scedrov_scott_bll_iff_fp`, `bll_equiv_sll_equiv_fp`, `substructural_exponential_disciplines_atlas` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Subject Reduction) | `LightLinearLogicCore.lean` | 2964, 3111 | `lllStep_preserves_typing`, `lllSteps_preserves_typing` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Confluence & Unique Normal Forms) | `LightLinearLogicConfluence.lean` | 2377, 3302, 3315 | `lllStep_local_confluent`, `lllSteps_confluent`, `lllSteps_unique_nf` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Depth Preservation & Girard `(2S)^{2^{d+1}}` Bound) | `LightLinearLogicPhaseA.lean`, `LightLinearLogicBound.lean` | 948, 1618 | `lllSteps_preserves_boxDepth`, `lll_poly_normalization_bound` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂` Two-Premise `!` Uninhabitability vs. `ELL₂` Typing & Size Blowup) | `LightLinearLogicBound.lean` | 1979, 2274, 2567 | `lll_cannot_type_twoPremiseBang`, `ell_types_twoPremiseBang`, `ellExpTerm_normal_size_blowup` | `[propext, Classical.choice, Quot.sound]` (`[propext]` for `ell_types_twoPremiseBang`) |
| Thm. 4.3 (`ELL₂` Multi-Premise `!` `2^n` Step Separation) | `LightLinearLogicExpSep.lean` | 1797 | `multiPremise_bang_yields_exponential_blowup` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`LLL₂ ⊆ FP` Token-Reducer Soundness) | `LightLinearLogicSoundBridge.lean` | 712, 796 | `inLLLComputable_to_corePolyTimeFn`, `inLLLComputable_to_bmPolyTimeFn` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (`FP ⊆ LLL₂` Completeness & `LLL₂ = SLL₂ = FP` Synthesis) | `LightLinearLogicFPEquiv.lean` | 1261, 1496, 1502, 1508, 1526 | `bmPolyTimeFn_to_inLLLComputable`, `girard_light_linear_logic_iff_fp`, `lll2_iff_sll2`, `lll2_sll2_fp_three_way_equiv`, `girard_lll2_fp_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`LFPL` `♢`-Contraction Rejection) | `HofmannLFPLCore.lean` | 583 | `twiceBad_not_typable` | `[propext]` |
| Thm. 5.1 (`LFPL` Diamond Conservation) | `HofmannLFPLCore.lean` | 1149 | `lfpl_diamond_conservation` | `[propext, Quot.sound]` |
| Thm. 5.1 (`LFPL` Zero-Alloc Heap) | `HofmannLFPLHeapSemantics.lean` | 1322 | `lfpl_closed_word_zero_allocation` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`LFPL₁ = FP` & Non-Size-Increasing `FP`) | `HofmannLFPLCharacterization.lean` | 2222, 2240 | `bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`, `lfpl1_computable_iff_nonSizeIncreasing_bmFP` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`HO-LFPL` $2^{\\lvert w\\rvert}$ LB, $\\mathsf{DTIME}(2^{O(\\lvert w\\rvert)})$ UB, & Synthesis) | `HofmannLFPLCharacterization.lean` | 2641, 2698, 2753 | `higherOrder_lfpl_computes_exp_steps`, `higherOrder_lfpl_bounded_by_linear_space_exp_time`, `hofmann_lfpl_grand_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Unprovability of Dereliction & Digging) | `ElementaryLinearLogicCore.lean` | 2186, 2195 | `dereliction_unprovable`, `digging_unprovable` | `[propext, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Elementary Normalization & `Tower(n)` Separation) | `ElementaryLinearLogicNorm.lean` | 2935, 3452 | `ell_elementary_normalization_bound`, `ell_vs_ll_tower_separation` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂ = FELEMENTARY` & Three-Regime Synthesis) | `ElementaryLinearLogicEquiv.lean` | 1682, 1696 | `ellComputable_iff_bmElementaryFn`, `ell_bounded_arith_three_regimes_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.1 (Tier-0 Affine Bound, `k`-Tier Poly Bound, & `2^k` Cascade) | `LeivantTieredWordRecCore.lean` | 487, 1296, 1429 | `tier0_only_affine_length`, `tieredWordProg_poly_bound`, `iterQuadTier_spec` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.1 (`k`-Tier Word Rec `= FP` & Unstratified `2^n`/`wordTower` Escape) | `LeivantTieredWordRecFPEquiv.lean` | 1909, 2186 | `leivant_tiered_word_rec_iff_fp`, `unstratified_rec_strictly_exceeds_fp` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (`TieredSubstProg` Poly Length & Soundness to `InBM_PSPACE`) | `LeivantMarionTieredPSpaceSound.lean` | 383, 1506 | `tieredSubstRec_poly_output_len`, `tieredSubstRec_in_bm_pspace` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Leivant–Marion `TieredSubstProg = PSPACE` & Synthesis) | `LeivantMarionTieredPSpace.lean` | 2706, 2843, 2876 | `bm_pspace_to_tieredSubstRec`, `inBM_pspace_iff_tieredSubstRec`, `leivant_marion_pspace_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.3 (`PolySupInterp` Unconditional Output Bound & DP Soundness) | `BonfanteMarionSupInterpretationsCore.lean`, `BonfanteMarionSupInterpretationsDP.lean` | 740, 3207 | `polySupInterp_main_poly_bound`, `supInterp_predicative_to_fp` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.3 (`SupInterp + PPO = FP` & `expTreeCountProg`/`loopIdProg` Sep.) | `BonfanteMarionSupInterpretations.lean` | 2227, 2463, 2517, 2564 | `supInterp_predicative_iff_fp`, `expTreeCount_not_bmPolyTimeFn`, `loopId_diverges`, `bonfante_marion_sup_interp_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.4 (7-Way `FP` Equivalence & 3-Tier Super-`FP` Atlas) | `ImplicitComplexityGrandAtlas.lean` | 185, 227, 288 | `implicit_complexity_seven_way_fp_equiv`, `implicit_complexity_super_fp_ladder`, `implicit_complexity_seven_way_fp_and_pspace_atlas` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.1 (`DLAL` Subject Reduction & Depth Non-Increase) | `DualLightAffineLogicCore.lean` | 3263, 3344, 3360 | `dlalStep_preserves_typing`, `dlalStep_boxDepth_le`, `dlalSteps_boxDepth_le` | `[propext, Classical.choice, Quot.sound]` (`[propext, Quot.sound]` for `dlalStep_boxDepth_le`) |
| Thm. 8.1 (`DLAL` Poly Normalization & Newman Confluence) | `DualLightAffineNormalization.lean` | 774, 3240, 3252 | `dlal_poly_normalization`, `dlal_confluent`, `dlal_unique_nf` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.1 (`DLAL` Dereliction Uninhabited & Unstratified `2^n` Blowup) | `DualLightAffineUnstratSep.lean` | 132, 1077, 1093 | `dlal_dereliction_uninhabited`, `unstrat_exp_blowup`, `dlal_fixed_depth_vs_unstratified` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 8.2 (`DLAL` Token Reducer & Bidirectional `DLAL = FP`) | `DualLightAffineSound.lean`, `DualLightAffineFPEquiv.lean` | 2491, 3385, 1488, 1495 | `normAtDepthTokCapW`, `dlal_computable_implies_bm_polytime`, `dlal_iff_bm_polytime`, `dlal_fp_synthesis` | `[]` (`normAtDepthTokCapW`); `[propext, Classical.choice, Quot.sound]` (rest) |
| Thm. 8.3 (5/6-Way Linear-Logic `FP`, `DLAL ⊊ ELL₂`, & Grand Atlas) | `SubstructuralICCGrandAtlas.lean` | 689, 853, 881, 896, 913, 930 | `bmElementaryFn_expReplicate`, `not_bmPolyTimeFn_expReplicate`, `five_way_linear_logic_fp_equiv`, `six_way_icc_fp_equiv`, `dlal_strictly_below_ell2`, `substructural_icc_grand_atlas` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.1 (Tail-Recursive `CONS`-Free `CF_0 = L`) | `ConsFreeProgramsCore.lean`, `ConsFreeLogSpaceSimulation.lean` | 1930, 2782, 2809 | `tailCF_implies_inBM_L`, `inBM_L_implies_tailCF`, `tailCF_iff_inBM_L` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.1 (First-Order `CONS`-Free `CF_1 = P`) | `ConsFreeFirstOrderMemoization.lean`, `ConsFreeFirstOrderPTimeEquiv.lean` | 2083, 2902, 3099, 3105 | `consFreeFO_implies_inBM_P`, `inBM_P_implies_consFreeFO`, `consFreeFO_iff_inBM_P`, `consFreeFO_iff_secondOrderInBM_P` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.2 (Second-Order `CONS`-Free `CF_2 = EXPTIME`) | `ConsFreeHigherOrderSoundness.lean`, `ConsFreeHigherOrderExpTimeEquiv.lean` | 3351, 3447, 3489 | `consFreeSO_implies_inBM_EXPTIME`, `inBM_EXPTIME_implies_consFreeSO`, `consFreeSO_iff_inBM_EXPTIME` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 9.2 (Diagonal `P ⊊ EXPTIME`, `CF_0 ⊆ CF_1 ⊊ CF_2`, & Jones Grand Atlas) | `ConsFreeDataOrderHierarchyAtlas.lean` | 1170, 1190, 1203, 1220, 1236 | `diagExpLang_not_in_bm_P`, `inBM_p_strictly_below_exptime`, `consFreeFO_strictly_below_consFreeSO`, `consFreeFO_iff_bmPolyTimeFn_singleton`, `jones_consfree_hierarchy_grand_atlas` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 10.1 (Stack Program Core & Kristiansen–Niggl `μ = 0 ↔ FP`) | `ImperativeStackProgramCore.lean`, `KristiansenNigglMuZeroSoundness.lean`, `KristiansenNigglMuZeroCompleteness.lean` | 1027, 1087 / 3135 / 1659, 1870, 1881 | `garlandMeasure_loopFree`, `inStackMuK_mono`, `inStackMuZero_implies_bmPolyTimeFn`, `bmToStackStmt_muZero`, `bmPolyTimeFn_implies_inStackMuZero`, `kristiansen_niggl_muZero_iff_bmPolyTimeFn` | `[propext, Quot.sound]` / `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 10.2 (`μ ≤ 1 ⊆ ELEMENTARY`, `μ = 0 ⊊ μ = 1`, & 11-Way `FP` ICC Atlas) | `ImperativeGarlandICCAtlas.lean` | 1405, 1455, 1540, 1562, 1666, 1705, 1728, 1752 | `muOne_elem_bound`, `inStackMuOne_implies_bmElementaryFn`, `inStackMuOne_implies_ellComputable`, `exp2StackProg_garlandMeasure`, `exp2StackProg_exec`, `muZero_strict_subset_muOne`, `eleven_way_icc_fp_equiv`, `imperative_garland_icc_grand_atlas` | `[propext]` (`exp2StackProg_garlandMeasure`); `[propext, Classical.choice, Quot.sound]` |
