# Artifact Correspondence Map (`papers/oblivious-unambiguous-complexity-lean4/`)

- **Audited Repository:** `https://github.com/joshlf/pnp`
- **Snapshot Commit:** `a67333c` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)
- **Audited Scope:** 24 modules (`67,024` LoC, `10,408` declarations, `853` exported, `1,011` [`9.7%`] zero-axiom `#[]`, `8,586` [`82.5%`] choice-free, `1,822` [`17.5%`] choice, `10,396/10,408` [`99.88%`] computable, `12` `noncomputable`, `0` `sorry`, `0` custom axioms)

## 1. Per-Module Kernel Audit (`Lean.collectAxioms` & `Lean.isNoncomputable`)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` Zero | Choice-Free | Choice | Computable | Noncomp. |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `UniformOMCollapseCore.lean` | 3,457 | 690 | 101 | 68 | 598 | 92 | 690 | 0 |
| `UniformOMLattice.lean` | 2,478 | 567 | 47 | 40 | 270 | 297 | 567 | 0 |
| `UniformOMCollapse.lean` | 3,475 | 746 | 21 | 91 | 479 | 267 | 746 | 0 |
| **Subtotal (`UniformOM*`, 3 mods)** | **9,410** | **2,003** | **169** | **199** | **1,347** | **656** | **2,003** | **0** |
| `UniformOUPCore.lean` | 3,459 | 552 | 100 | 67 | 446 | 106 | 552 | 0 |
| `UniformOUHHierarchy.lean` | 3,291 | 496 | 74 | 61 | 413 | 83 | 496 | 0 |
| `UniformOUHCollapse.lean` | 3,212 | 751 | 21 | 50 | 650 | 101 | 751 | 0 |
| `UniformOUHMainTheorems.lean` | 3,379 | 554 | 32 | 31 | 495 | 59 | 554 | 0 |
| `UniformOUHTallyCollapse.lean` | 3,188 | 561 | 30 | 22 | 499 | 62 | 561 | 0 |
| `UniformOUHTallyClosure.lean` | 3,245 | 568 | 12 | 17 | 479 | 89 | 567 | 1 |
| `UniformOUHCanonicalCollapse.lean` | 3,014 | 385 | 19 | 23 | 327 | 58 | 384 | 1 |
| `UniformOUHCanonicalOptP.lean` | 3,477 | 439 | 18 | 53 | 375 | 64 | 439 | 0 |
| `UniformOUHCanonicalEquiv.lean` | 3,089 | 323 | 4 | 32 | 240 | 83 | 320 | 3 |
| `UniformOUHLooseOptP.lean` | 3,092 | 606 | 164 | 148 | 505 | 101 | 605 | 1 |
| `UniformOUHLooseOptPSound.lean` | 3,083 | 238 | 14 | 43 | 136 | 102 | 238 | 0 |
| `UniformOUHLooseCollapse.lean` | 3,410 | 553 | 23 | 55 | 522 | 31 | 553 | 0 |
| `UniformOUHLooseEvaluators.lean` | 1,822 | 364 | 25 | 41 | 348 | 16 | 364 | 0 |
| `UniformOUHLooseTreeExtract.lean` | 2,322 | 319 | 9 | 32 | 306 | 13 | 319 | 0 |
| `UniformOUHLooseEvalTrees.lean` | 2,562 | 339 | 15 | 35 | 308 | 31 | 339 | 0 |
| `UniformOUHLooseCertStep.lean` | 3,116 | 394 | 30 | 23 | 337 | 57 | 394 | 0 |
| `UniformOUHLooseCertCompile.lean` | 991 | 113 | 2 | 16 | 105 | 8 | 113 | 0 |
| `UniformOUHLooseMain.lean` | 2,671 | 264 | 54 | 23 | 256 | 8 | 264 | 0 |
| `UniformOUHLooseDecide.lean` | 1,369 | 96 | 4 | 20 | 91 | 5 | 96 | 0 |
| `UniformOUHSynth.lean` | 2,859 | 377 | 8 | 13 | 331 | 46 | 371 | 6 |
| `UniformOUHKarpLipton.lean` | 963 | 113 | 26 | 7 | 70 | 43 | 113 | 0 |
| **Subtotal (`UniformOU*`, 21 mods)** | **57,614** | **8,405** | **684** | **812** | **7,239** | **1,166** | **8,393** | **12** |
| **Grand Total (24 modules)** | **67,024** | **10,408** | **853** | **1,011** | **8,586** | **1,822** | **10,396** | **12** |

*Noncomputable declarations inventory (`12` total):* `UniformOUHTallyClosure.evalCertTallyLang` (`1`), `UniformOUHCanonicalCollapse.oupWitnessBitTally` (`1`), private `UniformOUHCanonicalEquiv.{buildTruthfulRound,buildTruthfulSlot,buildTruthfulOuter}` (`3`), `UniformOUHLooseOptP.canonOracle` (`1`), and private `UniformOUHSynth.{combQueryFn,decSlotLoop,omSynthBody,decWordFn,decSlotsFn,decWordBody}` (`6`). All `BinaryMachine.Program` machines and the finite-window search `uniformOUPWindowCounterexample?` are computable.

## 2. Claim-to-Theorem Correspondence (`main.tex`)

| Paper Item | Lean Module (`PNP/`) | Line | Lean Declaration | Audited Axioms |
| :--- | :--- | ---: | :--- | :--- |
| Thm. 3.1 (`OM` Complement & `O₂^p ↔ ONP^{prONP}`) | `UniformOMLattice.lean` | 799, 2472 | `inBM_OM_compl`, `inBM_O2P_Uniform_iff_inBM_ONP_prONP` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.1 (Uniform `OM` Inclusion Lattice & Synthesis) | `UniformOMCollapse.lean` | 3269, 3451 | `uniform_bm_om_inclusion_lattice`, `uniform_bm_om_synthesis` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.2 (`SAT ∈ P/poly → SAT ∈ ONP` & `PH ⊆ OM`) | `UniformOMCollapse.lean` | 98, 2266 | `satWord_inBM_ONP_of_inPPoly`, `uniform_bm_ultimate_karp_lipton_collapse_to_OM` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.2 (`OM`/`OMA ⊆ P/poly` Ceiling & Dichotomy) | `UniformOMCollapse.lean` | 3247, 3260, 3390 | `uniform_bm_om_ppoly_ceiling`, `uniform_bm_om_ppoly_ceiling_blocks_superpoly`, `constructive_uniform_bm_om_window_dichotomy` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.1 (`OUP`/`SOUP` Containment Lattice) | `UniformOUPCore.lean` | 3446 | `oup_containment_lattice` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.1 (`TR26-352` Thm. 6.5 Single-Query Equivalences) | `UniformOUHCollapse.lean` | 2780, 2850 | `thm_6_5_oup_one_query`, `thm_6_5_up_one_query` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.1 (`TR26-352` Prop. 6.6(2) `SOUP` Self-Lowness) | `UniformOUHMainTheorems.lean` | 2493, 2524 | `inBM_OUP_SOUP_eq_OUP`, `inBM_SOUP_SOUP_eq_SOUP` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`TR26-352` Prop. 2.6 Tally Parallelization) | `UniformOUHTallyCollapse.lean` | 1863 | `prop_2_6_tally_NP_parallel` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (`TR26-352` Thm. 4.1 & Cor. 4.2 `OUH` Collapses) | `UniformOUHCanonicalCollapse.lean` | 1879, 1899 | `thm_4_1_ouh_subset_p_tally_np`, `cor_4_2_ouh_subset_p_parallel_onp` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.2 (`TR26-352` Lem. 3.1 & Cor. 3.2 Canonical 4-Way) | `UniformOUHCanonicalEquiv.lean` | 3067, 3073 | `lem_3_1_ogtd_np_canonical`, `cor_3_2_ogtd_np_eq_p_optp` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.3 (`TR26-352` Thm. 5.1 Loose `OUH_• ⊆ OGTD[NP]`) | `UniformOUHLooseDecide.lean` | 1363 | `thm_5_1_prouh_subset_ogtd_np` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.3 (`OUM ⊆ OM`, Cor. 5.3, & Bundle, Fig. 2) | `UniformOUHSynth.lean` | 649, 2794, 2824 | `inBM_OUM_subset_inBM_OM`, `cor_5_3_ouh_bullet_subset_oum_and_p_onp`, `hirsch_tr26_352_main_theorems` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (Tally `P/poly` & 11-Class Ceiling) | `UniformOUHKarpLipton.lean` | 319, 501, 540 | `inBM_P_Tally_implies_inPPoly`, `uniform_bm_ouh_ppoly_ceiling`, `diagonalHardLang_outside_ouh_lattice` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (`satWordBin` & `NP ⊆ OUH → PH ⊆ OM` Bridges) | `UniformOUHKarpLipton.lean` | 582, 606, 651 | `uniform_bm_satWordBin_karp_lipton_collapse`, `uniform_bm_ouh_karp_lipton_bridge`, `uniform_bm_np_in_ouh_collapses_ph` | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.1 (Strict Choice-Free Window Dichotomy, Fig. 3) | `UniformOUHKarpLipton.lean` | 790, 802 | `uniformOUPWindowCounterexample?`, `choice_free_oup_window_circuit_dichotomy` | `[propext, Quot.sound]` |
| Thm. 6.1 (Constructive `BM` Dichotomy & Unified Synthesis) | `UniformOUHKarpLipton.lean` | 863, 910 | `constructive_uniform_bm_oup_window_dichotomy`, `uniform_bm_hirsch_tr26_352_unified_synthesis` | `[propext, Classical.choice, Quot.sound]` |
