# Artifact Correspondence Map (`papers/implicit-complexity-lean4/`)

- **Audited Repository:** `https://github.com/joshlf/pnp`
- **Snapshot Commit:** `c26dc50` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)
- **Audited Scope:** 73 modules (`173,875` LoC, `39,190` declarations, `10,175` exported, `17,567` zero-axiom `#[]`, `35,155` [`89.70%`] choice-free, `4,035` [`10.30%`] choice, `39,188/39,190` [`99.99%`] computable, `2` `noncomputable`, `0` `sorry`, `0` custom axioms, `0/73` `set_option maxHeartbeats`)

## 1. Per-Module Kernel Audit (`Lean.collectAxioms` & `Lean.isNoncomputable`)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` Zero | Choice-Free | Choice | Computable | NC |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BellantoniCookSafeRecCore.lean` | 2,316 | 752 | 287 | 233 | 752 | 0 | 752 | 0 |
| `BellantoniCookFPCharacterization.lean` | 2,496 | 606 | 150 | 191 | 546 | 60 | 606 | 0 |
| `SoftLinearLogicCore.lean` | 3,326 | 1,104 | 502 | 707 | 1,104 | 0 | 1,104 | 0 |
| `SoftLinearLogicNorm.lean` | 3,496 | 1,053 | 241 | 651 | 1,053 | 0 | 1,053 | 0 |
| `SoftLinearLogicComplete.lean` | 3,495 | 790 | 184 | 260 | 735 | 55 | 790 | 0 |
| `SoftLinearLogicTokens.lean` | 1,716 | 513 | 123 | 240 | 500 | 13 | 513 | 0 |
| `SoftLinearLogicSound.lean` | 2,723 | 581 | 77 | 248 | 440 | 141 | 581 | 0 |
| `SoftLinearLogicFPEquiv.lean` | 3,088 | 492 | 42 | 133 | 425 | 67 | 492 | 0 |
| `BoundedLinearLogicCore.lean` | 1,595 | 691 | 381 | 533 | 691 | 0 | 691 | 0 |
| `BoundedLinearLogicSubjectReduction.lean` | 1,789 | 333 | 81 | 137 | 333 | 0 | 333 | 0 |
| `BoundedLinearLogicNorm.lean` | 834 | 188 | 43 | 92 | 188 | 0 | 188 | 0 |
| `BoundedLinearLogicConfluence.lean` | 1,419 | 105 | 65 | 23 | 96 | 9 | 105 | 0 |
| `BoundedLinearLogicStrategy.lean` | 961 | 137 | 24 | 45 | 128 | 9 | 137 | 0 |
| `BoundedLinearLogicComplete.lean` | 236 | 12 | 6 | 4 | 11 | 1 | 12 | 0 |
| `BoundedLinearLogicTokens.lean` | 940 | 131 | 50 | 73 | 105 | 26 | 131 | 0 |
| `BoundedLinearLogicSound.lean` | 494 | 54 | 9 | 18 | 38 | 16 | 54 | 0 |
| `BoundedLinearLogicFPEquiv.lean` | 183 | 5 | 5 | 0 | 0 | 5 | 5 | 0 |
| `LightLinearLogicCore.lean` | 3,125 | 1,486 | 609 | 1,167 | 1,473 | 13 | 1,486 | 0 |
| `LightLinearLogicNorm.lean` | 3,185 | 837 | 66 | 374 | 800 | 37 | 837 | 0 |
| `LightLinearLogicConfluence.lean` | 3,321 | 331 | 9 | 111 | 293 | 38 | 331 | 0 |
| `LightLinearLogicPhaseA.lean` | 3,075 | 939 | 274 | 430 | 902 | 37 | 939 | 0 |
| `LightLinearLogicPhaseB.lean` | 3,253 | 703 | 131 | 159 | 606 | 97 | 703 | 0 |
| `LightLinearLogicBound.lean` | 2,639 | 1,160 | 356 | 680 | 1,111 | 49 | 1,160 | 0 |
| `LightLinearLogicExpSep.lean` | 1,815 | 551 | 4 | 236 | 524 | 27 | 551 | 0 |
| `LightLinearLogicComplete.lean` | 3,397 | 553 | 102 | 257 | 455 | 98 | 553 | 0 |
| `LightLinearLogicStrat.lean` | 1,827 | 460 | 28 | 177 | 437 | 23 | 460 | 0 |
| `LightLinearLogicTokens.lean` | 2,537 | 696 | 119 | 351 | 680 | 16 | 696 | 0 |
| `LightLinearLogicSound.lean` | 3,131 | 544 | 120 | 244 | 409 | 135 | 544 | 0 |
| `LightLinearLogicSoundStep.lean` | 3,496 | 562 | 24 | 144 | 460 | 102 | 562 | 0 |
| `LightLinearLogicSoundBridge.lean` | 800 | 122 | 6 | 25 | 82 | 40 | 122 | 0 |
| `LightLinearLogicPolyClock.lean` | 1,684 | 170 | 65 | 82 | 117 | 53 | 170 | 0 |
| `LightLinearLogicFPEquivCore.lean` | 3,212 | 448 | 85 | 184 | 374 | 74 | 448 | 0 |
| `LightLinearLogicExtract.lean` | 1,854 | 256 | 44 | 70 | 221 | 35 | 256 | 0 |
| `LightLinearLogicFPEquiv.lean` | 1,549 | 211 | 22 | 53 | 152 | 59 | 211 | 0 |
| `HofmannLFPLCore.lean` | 3,292 | 1,095 | 581 | 704 | 1,073 | 22 | 1,095 | 0 |
| `HofmannLFPLHeapSemantics.lean` | 1,999 | 910 | 439 | 404 | 880 | 30 | 910 | 0 |
| `HofmannLFPLCostAndMachine.lean` | 3,048 | 761 | 236 | 400 | 714 | 47 | 761 | 0 |
| `HofmannLFPLCharacterization.lean` | 2,804 | 578 | 116 | 118 | 499 | 79 | 578 | 0 |
| `ElementaryLinearLogicCore.lean` | 3,089 | 1,214 | 529 | 839 | 1,214 | 0 | 1,214 | 0 |
| `ElementaryLinearLogicConfluence.lean` | 1,995 | 237 | 71 | 96 | 230 | 7 | 237 | 0 |
| `ElementaryLinearLogicNorm.lean` | 3,479 | 998 | 195 | 450 | 968 | 30 | 998 | 0 |
| `ElementaryLinearLogicCombinators.lean` | 3,387 | 746 | 245 | 385 | 700 | 46 | 746 | 0 |
| `ElementaryLinearLogicComplete.lean` | 3,447 | 508 | 54 | 130 | 399 | 109 | 508 | 0 |
| `ElementaryLinearLogicSoundnessCore.lean` | 3,211 | 600 | 89 | 207 | 557 | 43 | 600 | 0 |
| `ElementaryLinearLogicSoundness.lean` | 2,354 | 430 | 41 | 38 | 383 | 47 | 430 | 0 |
| `ElementaryLinearLogicRoundStep.lean` | 1,484 | 225 | 3 | 56 | 191 | 34 | 225 | 0 |
| `ElementaryLinearLogicEquiv.lean` | 1,743 | 192 | 37 | 46 | 138 | 54 | 192 | 0 |
| `LeivantTieredWordRecCore.lean` | 1,892 | 382 | 114 | 50 | 326 | 56 | 382 | 0 |
| `LeivantTieredWordRecFPEquiv.lean` | 2,207 | 469 | 80 | 147 | 352 | 117 | 469 | 0 |
| `LeivantMarionTieredPSpaceCore.lean` | 2,696 | 607 | 212 | 249 | 547 | 60 | 607 | 0 |
| `LeivantMarionTieredPSpaceTier1.lean` | 3,357 | 534 | 76 | 77 | 512 | 22 | 534 | 0 |
| `LeivantMarionTieredPSpaceDFS.lean` | 3,487 | 546 | 33 | 106 | 519 | 27 | 546 | 0 |
| `LeivantMarionTieredPSpaceSound.lean` | 1,583 | 423 | 113 | 26 | 400 | 23 | 423 | 0 |
| `LeivantMarionTieredPSpaceBridge.lean` | 1,081 | 175 | 3 | 28 | 145 | 30 | 175 | 0 |
| `LeivantMarionTieredPSpace.lean` | 2,889 | 462 | 17 | 99 | 381 | 81 | 461 | 1 |
| `BonfanteMarionSupInterpretationsCore.lean` | 2,561 | 990 | 435 | 512 | 661 | 329 | 990 | 0 |
| `BonfanteMarionSupInterpretationsDP.lean` | 3,225 | 412 | 63 | 101 | 223 | 189 | 411 | 1 |
| `BonfanteMarionSupInterpretationsLinear.lean` | 2,800 | 387 | 123 | 108 | 152 | 235 | 387 | 0 |
| `BonfanteMarionSupInterpretationsComp.lean` | 2,734 | 576 | 158 | 267 | 448 | 128 | 576 | 0 |
| `BonfanteMarionSupInterpretations.lean` | 2,584 | 361 | 20 | 51 | 115 | 246 | 361 | 0 |
| `ImplicitComplexityGrandAtlas.lean` | 340 | 19 | 7 | 1 | 10 | 9 | 19 | 0 |
| `DualLightAffineLogicCore.lean` | 3,364 | 1,286 | 609 | 866 | 1,260 | 26 | 1,286 | 0 |
| `DualLightAffineNormalizationCore.lean` | 3,268 | 1,008 | 273 | 622 | 968 | 40 | 1,008 | 0 |
| `DualLightAffineNormalization.lean` | 3,259 | 621 | 63 | 216 | 605 | 16 | 621 | 0 |
| `DualLightAffineUnstratSep.lean` | 1,105 | 477 | 119 | 313 | 465 | 12 | 477 | 0 |
| `DualLightAffineSoundCore.lean` | 2,484 | 858 | 186 | 415 | 834 | 24 | 858 | 0 |
| `DualLightAffineSoundMid.lean` | 2,430 | 669 | 171 | 368 | 586 | 83 | 669 | 0 |
| `DualLightAffineSoundImp.lean` | 1,623 | 300 | 14 | 135 | 200 | 100 | 300 | 0 |
| `DualLightAffineSound.lean` | 3,389 | 562 | 22 | 172 | 451 | 111 | 562 | 0 |
| `DualLightAffineComplete.lean` | 3,473 | 438 | 155 | 242 | 368 | 70 | 438 | 0 |
| `DualLightAffineKernel.lean` | 3,170 | 296 | 66 | 144 | 234 | 62 | 296 | 0 |
| `DualLightAffineFPEquiv.lean` | 1,511 | 172 | 49 | 30 | 138 | 34 | 172 | 0 |
| `SubstructuralICCGrandAtlas.lean` | 1,024 | 90 | 24 | 17 | 68 | 22 | 90 | 0 |
| **Total (73 modules)** | **173,875** | **39,190** | **10,175** | **17,567** | **35,155** | **4,035** | **39,188** | **2** |

### Exhaustive Enumeration of `noncomputable` Declarations (`2` of `39,190`)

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
