# Artifact Correspondence Map (`papers/implicit-complexity-lean4/`)

- **Audited Repository:** `https://github.com/joshlf/pnp`
- **Snapshot Commit:** `fa43ff9` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)
- **Audited Scope:** 30 modules (`66,584` LoC, `16,109` declarations, `4,909` exported, `7,499` zero-axiom `#[]`, `15,129` [`93.9%`] choice-free, `16,109/16,109` [`100.0%`] computable, `0` `noncomputable`, `0` `sorry`, `0` custom axioms)

## 1. Per-Module Kernel Audit (`Lean.collectAxioms` & `Lean.isNoncomputable`)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` Zero | Choice-Free | Choice | Computable |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `BellantoniCookSafeRecCore.lean` | 2,316 | 752 | 287 | 233 | 752 | 0 | 752 |
| `BellantoniCookFPCharacterization.lean` | 2,496 | 606 | 150 | 191 | 546 | 60 | 606 |
| `SoftLinearLogicCore.lean` | 3,326 | 1,104 | 502 | 707 | 1,104 | 0 | 1,104 |
| `SoftLinearLogicNorm.lean` | 3,496 | 1,053 | 241 | 651 | 1,053 | 0 | 1,053 |
| `SoftLinearLogicComplete.lean` | 3,495 | 790 | 184 | 260 | 735 | 55 | 790 |
| `SoftLinearLogicTokens.lean` | 1,716 | 513 | 123 | 240 | 500 | 13 | 513 |
| `SoftLinearLogicSound.lean` | 2,743 | 490 | 77 | 225 | 331 | 159 | 490 |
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
| **Total (30 modules)** | **66,584** | **16,109** | **4,909** | **7,499** | **15,129** | **980** | **16,109** |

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
| Thm. 5.1 (`LFPL` `♢`-Contraction Rejection) | `HofmannLFPLCore.lean` | 572 | `twiceBad_not_typable` | `[propext]` |
| Thm. 5.1 (`LFPL` Diamond Conservation) | `HofmannLFPLCore.lean` | 1124 | `lfpl_diamond_conservation` | `[propext, Quot.sound]` |
| Thm. 5.1 (`LFPL` Zero-Alloc Heap) | `HofmannLFPLHeapSemantics.lean` | 1323 | `lfpl_closed_word_zero_allocation` | `[propext, Quot.sound]` |
| Thm. 5.1 (`LFPL₁ = FP` & Non-Size-Increasing `FP`) | `HofmannLFPLCharacterization.lean` | 2222, 2240 | `bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`, `lfpl1_computable_iff_nonSizeIncreasing_bmFP` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`HO-LFPL` $2^{\lvert w\rvert}$ LB, $\mathsf{DTIME}(2^{O(\lvert w\rvert)})$ UB, & Synthesis, Fig. 3) | `HofmannLFPLCharacterization.lean` | 2641, 2698, 2753 | `higherOrder_lfpl_computes_exp_steps`, `higherOrder_lfpl_bounded_by_linear_space_exp_time`, `hofmann_lfpl_grand_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Unprovability of Dereliction & Digging) | `ElementaryLinearLogicCore.lean` | 2186, 2195 | `dereliction_unprovable`, `digging_unprovable` | `[propext, Quot.sound]` |
| Thm. 6.1 (`ELL₂` Elementary Normalization & `Tower(n)` Separation) | `ElementaryLinearLogicNorm.lean` | 2935, 3452 | `ell_elementary_normalization_bound`, `ell_vs_ll_tower_separation` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`ELL₂ = FELEMENTARY` & Three-Regime Synthesis) | `ElementaryLinearLogicEquiv.lean` | 1682, 1696 | `ellComputable_iff_bmElementaryFn`, `ell_bounded_arith_three_regimes_synthesis` | `[propext, Classical.choice, Quot.sound]` |
