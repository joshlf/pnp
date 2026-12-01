# Tiered Recursion, Substructural Exponentials, and Zero-Allocation Linear Types for Implicit Computational Complexity in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** POPL / ICFP / LICS / ITP / CPP
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `c26dc50`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, bibliography, artifact correspondence map, and compiled PDF for *Tiered Recursion, Substructural Exponentials, and Zero-Allocation Linear Types for Implicit Computational Complexity in Lean 4*, grounded in 73 kernel-audited Lean 4 modules (`173,875` lines of code, `39,190` declarations, `35,155` [`89.70%`] free of `Classical.choice`, `39,188/39,190` [`99.99%`] computable, `2` isolated private `noncomputable` helpers, `0` `sorry`, `0` custom axioms, `0/73` `set_option maxHeartbeats`):

1. **Tiered Function Algebras (`BellantoniCookSafeRecCore`, `BellantoniCookFPCharacterization` — `4,812` LoC, `1,358` decls, `100.0%` comp.):** Bellantoni–Cook safe recursion `BCFunc`, Leivant word-native `RamifiedRec`, choice-free poly-max bounding (`bc_poly_max_bitLen_bound`), six-way `FP` equivalence (`InBCFunc ↔ InRamifiedRec ↔ InPV1Func ↔ IS12Sigma1bWitnessableFn ↔ S12Sigma1bWitnessableFn ↔ BMPolyTimeFn`), and impredicative `2^x` escape (`bc_strict_subset_unsafeBC`).
2. **Soft Linear Logic (`SoftLinearLogic{Core,Norm,Complete,Tokens,Sound,FPEquiv}` — `17,844` LoC, `4,533` decls, `100.0%` comp.):** Lafont's second-order `SLL₂`, option-masked single-use linear contexts, soft promotion and rank-`r` multiplexing, polynomial strong normalization, `InSLLComputable F ↔ BMPolyTimeFn F` (`lafont_soft_linear_logic_iff_fp`), and `2^n` blowup when unindexed digging `!A ⊸ !!A` is added (`digging_yields_exponential_blowup`).
3. **Bounded Linear Logic (`BoundedLinearLogic{Core,SubjectReduction,Norm,Confluence,Strategy,Complete,Tokens,Sound,FPEquiv}` — `8,451` LoC, `1,656` decls, `100.0%` comp.):** Girard–Scedrov–Scott second-order `BLL₂` (non-dependent `!_{x < p} A` fragment), weighted subject reduction, cubic polynomial strong normalization, Newman confluence (`bllStep_unique_nf`), safe resource-indexed dereliction, contraction, and product digging, `InBLLComputable F ↔ BMPolyTimeFn F` (`girard_scedrov_scott_bll_iff_fp`), and `substructural_exponential_disciplines_atlas`.
4. **Light Linear Logic (`LightLinearLogic{Core,Norm,Confluence,PhaseA,PhaseB,Bound,ExpSep,Complete,Strat,Tokens,Sound,SoundStep,SoundBridge,PolyClock,FPEquivCore,Extract,FPEquiv}` — `43,900` LoC, `10,029` decls, `100.0%` comp.):** Girard and Asperti–Roversi second-order intuitionistic `LLL₂` (`ILAL₂`) with `≤ 1`-premise `!`-promotion (`lightProm`) and neutral paragraph modality `§` (`paraProm`), Newman confluence (`lllSteps_confluent`, `lllSteps_unique_nf`), Girard's contraction-rank-independent `(2S)^{2^{d+1}}` polynomial normalization bound (`lll_poly_normalization_bound`), `LLL₂` vs. `ELL₂` two-premise `!`-promotion separation (`lll_cannot_type_twoPremiseBang`, `ell_types_twoPremiseBang`, `multiPremise_bang_yields_exponential_blowup`), Polish-token `CorePolyTimeFn` soundness, polynomial-clock three-stack compilation at input depth `d_in = 1`, and exact `LLL₂ = SLL₂ = FP` unification (`girard_light_linear_logic_iff_fp`, `lll2_sll2_fp_three_way_equiv`, `girard_lll2_fp_synthesis`).
5. **Zero-Allocation Affine Diamond Calculus (`HofmannLFPL{Core,HeapSemantics,CostAndMachine,Characterization}` — `11,143` LoC, `3,344` decls, `100.0%` comp.):** Hofmann's `LFPL` with allocation-credit diamond `♢`, concrete mutable cell-pool heap `EvalHeapLFPL` with zero fresh allocations (`H'.length = w.length`, `|out| ≤ |w|`), untypability of `♢`-contraction (`twiceBad_not_typable`), `LFPL₁ = FP` (`bmPolyTimeFn_iff_lfpl1_with_poly_diamonds`) and non-size-increasing `FP` (`lfpl1_computable_iff_nonSizeIncreasing_bmFP`), plus higher-order `HO-LFPL` `2^|w|` stepping-up inside `DTIME(2^{O(|w|)})` (`hofmann_lfpl_grand_synthesis`).
6. **Elementary vs. Full Linear Logic (`ElementaryLinearLogic{Core,Confluence,Norm,Combinators,Complete,SoundnessCore,Soundness,RoundStep,Equiv}` — `24,189` LoC, `5,150` decls, `100.0%` comp.):** Girard / Danos–Joinet second-order `ELL₂`, semantic unprovability of dereliction and digging, round-by-round `iterExp d ((fullSize t + 4)^3)` normalization, `ELLComputable f ↔ BMElementaryFn f` (`ellComputable_iff_bmElementaryFn`), and `Tower(n)` non-elementary separation for full `LL` (`ell_vs_ll_tower_separation`).
7. **Predicative `k`-Tier Word Recurrence, Parameter-Substitution `PSPACE`, Sup-Interpretations, & 7-Way ICC Atlas (`LeivantTieredWordRec*`, `LeivantMarionTieredPSpace*`, `BonfanteMarionSupInterpretations*`, `ImplicitComplexityGrandAtlas` — `14` modules, `33,436` LoC, `6,343` decls, `2` private `noncomputable` proof helpers):** Arbitrary finite `k`-tier `TieredWordProg = FP` (`leivant_tiered_word_rec_iff_fp`), tier-0 affine bound (`tier0_only_affine_length`), unstratified `2^|w|` and `wordTower d |w|` escape (`unstratified_rec_strictly_exceeds_fp`), Leivant–Marion `TieredSubstProg = PSPACE` (`inBM_pspace_iff_tieredSubstRec`) via Savitch reachability and zero-growth `CellTM` stack/register compilation, Bonfante–Marion–Moyen `PolySupInterp` + `PredicativePathOrder` `= FP` (`supInterp_predicative_iff_fp`) with witness separations (`expTreeCountProg`, `loopIdProg`), and `implicit_complexity_seven_way_fp_and_pspace_atlas`.
8. **Dual Light Affine Logic & Substructural ICC Grand Atlas (`DualLightAffine*`, `SubstructuralICCGrandAtlas` — `12` modules, `30,100` LoC, `6,777` decls, `6,177` choice-free, `100.0%` comp.):** Baillot–Terui dual-context intuitionistic/affine `DLAL` (`A ⊸ B`, `A ⇒ B`, `§A`, `∀α. A`) without primitive pairs/sums or box commuting conversions, `(fullSize t + 2)^{2^{boxDepth t + 1}}` normalization (`dlal_poly_normalization`), Newman confluence (`dlal_confluent`, `dlal_unique_nf`), dereliction uninhabitability (`dlal_dereliction_uninhabited`) and unstratified `2^n` blowup (`dlal_fixed_depth_vs_unstratified`), Polish-token `CorePolyTimeFn` soundness, three-stack compilation (`dlal_iff_bm_polytime`), `DLAL ⊊ ELL₂` via 15-state `doubleTapeProg` (`dlal_strictly_below_ell2`), and `substructural_icc_grand_atlas`.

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

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
