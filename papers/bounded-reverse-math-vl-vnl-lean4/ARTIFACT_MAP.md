# Artifact Map for `bounded-reverse-math-vl-vnl-lean4`

This document maps every numbered Definition and Theorem in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `f7be32c`, Lean `v4.34.0`).

All 29 modules were audited directly against the Lean 4.34.0 kernel environment (loaded via `PNP.CookNguyenSevenTierLatticeAtlas`) using `Lean.collectAxioms` and `Lean.isNoncomputable`, yielding `25,149` environment declarations (`13,364` exported, `4,938` `#[]` zero-axiom, `20,556` choice-free [`81.7%`], `4,593` inheriting `Classical.choice`, `25,149` computable [`100.0%`], `0` `noncomputable`, `0` `sorry`s, and `0` custom axioms).

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `VLVNLSecondOrder{Axioms,Core}` | 2 | 1,780 | 450 | 438 | 140 | 418 | 32 | 450 |
| `VLMulti{RunCore,JobEngine,JobExtractors}` | 3 | 7,481 | 2,693 | 979 | 541 | 2,571 | 122 | 2,693 |
| `VNC1ToVL{WalkCore,WalkExec,TreeWalk*}` | 7 | 20,297 | 7,794 | 5,697 | 1,126 | 5,018 | 2,776 | 7,794 |
| `VNLToVNC2{GraphCore,Savitch}`, `VLVNLUpperInclusions` | 3 | 6,556 | 2,760 | 455 | 763 | 2,664 | 96 | 2,760 |
| `VNLLayeredDagCore`, `VTC0ToVNLCounting`, `VNLImmermanSzelepcsenyi{Core,}` | 4 | 12,565 | 4,782 | 2,105 | 1,076 | 4,648 | 134 | 4,782 |
| `VLAndVNL{MachineCore,MachineOracles,WitnessingBase,SavitchNC2}` | 4 | 12,686 | 3,968 | 2,988 | 661 | 2,908 | 1,060 | 3,968 |
| `VLAndVNL{WitnessExtraction,CompletenessCompilers,GraphPacking,Characterizations,WitnessingCore}` | 5 | 11,039 | 2,691 | 691 | 631 | 2,325 | 366 | 2,691 |
| `CookNguyenSevenTierLatticeAtlas` | 1 | 385 | 11 | 11 | 0 | 4 | 7 | 11 |
| **Total** | **29** | **72,789** | **25,149** | **13,364** | **4,938** | **20,556** | **4,593** | **25,149** |

---

## Per-Module Inventory (All 29 Modules)

| Module (`PNP/<M>.lean`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Choice | Comp. |
|---|---:|---:|---:|---:|---:|---:|---:|
| `VLVNLSecondOrderAxioms` | 1,558 | 429 | 417 | 140 | 411 | 18 | 429 |
| `VLMultiRunCore` | 2,436 | 743 | 519 | 214 | 711 | 32 | 743 |
| `VLMultiJobEngine` | 3,421 | 1,445 | 313 | 229 | 1,383 | 62 | 1,445 |
| `VLMultiJobExtractors` | 1,624 | 505 | 147 | 98 | 477 | 28 | 505 |
| `VNC1ToVLWalkCore` | 2,766 | 1,038 | 785 | 226 | 1,000 | 38 | 1,038 |
| `VNC1ToVLWalkExec` | 3,195 | 1,314 | 868 | 66 | 561 | 753 | 1,314 |
| `VNC1ToVLTreeWalkCore` | 2,501 | 832 | 779 | 182 | 634 | 198 | 832 |
| `VNC1ToVLTreeWalkExec` | 3,291 | 1,136 | 961 | 175 | 754 | 382 | 1,136 |
| `VNC1ToVLTreeWalkLockstep` | 3,329 | 1,333 | 810 | 178 | 774 | 559 | 1,333 |
| `VNC1ToVLTreeWalkInd` | 2,476 | 1,096 | 1,015 | 157 | 561 | 535 | 1,096 |
| `VNC1ToVLTreeWalk` | 2,739 | 1,045 | 479 | 142 | 734 | 311 | 1,045 |
| `VNLToVNC2GraphCore` | 1,178 | 404 | 190 | 140 | 384 | 20 | 404 |
| `VNLToVNC2Savitch` | 2,580 | 1,387 | 73 | 319 | 1,349 | 38 | 1,387 |
| `VLVNLUpperInclusions` | 2,798 | 969 | 192 | 304 | 931 | 38 | 969 |
| `VLVNLSecondOrderCore` | 222 | 21 | 21 | 0 | 7 | 14 | 21 |
| `VNLLayeredDagCore` | 2,408 | 1,128 | 264 | 90 | 1,105 | 23 | 1,128 |
| `VTC0ToVNLCounting` | 3,326 | 1,266 | 702 | 229 | 1,224 | 42 | 1,266 |
| `VNLImmermanSzelepcsenyiCore` | 3,331 | 1,360 | 866 | 339 | 1,322 | 38 | 1,360 |
| `VNLImmermanSzelepcsenyi` | 3,500 | 1,028 | 273 | 418 | 997 | 31 | 1,028 |
| `VLAndVNLMachineCore` | 3,281 | 1,421 | 1,338 | 407 | 1,242 | 179 | 1,421 |
| `VLAndVNLMachineOracles` | 3,387 | 929 | 511 | 54 | 819 | 110 | 929 |
| `VLAndVNLWitnessingBase` | 3,377 | 952 | 601 | 18 | 399 | 553 | 952 |
| `VLAndVNLSavitchNC2` | 2,641 | 666 | 538 | 182 | 448 | 218 | 666 |
| `VLAndVNLWitnessExtraction` | 3,013 | 1,035 | 357 | 256 | 866 | 169 | 1,035 |
| `VLAndVNLCompletenessCompilers` | 3,485 | 846 | 192 | 80 | 683 | 163 | 846 |
| `VLAndVNLGraphPacking` | 1,663 | 491 | 68 | 238 | 478 | 13 | 491 |
| `VLAndVNLCharacterizations` | 2,695 | 306 | 61 | 57 | 296 | 10 | 306 |
| `VLAndVNLWitnessingCore` | 183 | 13 | 13 | 0 | 2 | 11 | 13 |
| `CookNguyenSevenTierLatticeAtlas` | 385 | 11 | 11 | 0 | 4 | 7 | 11 |

---

## Section-by-Section 1-to-1 Declaration Correspondence

All declarations live in `namespace PNP.VLVNLSecondOrder`.

### Section 3 --- Unified Seven-Tier Sequent Calculus and Canonical Axioms

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 (`PATH`, `CONN`, `MATPOW` & validity) | `PNP/VLVNLSecondOrderAxioms.lean` | `pathForm`, `connForm`, `matPowForm`, `pathUniversalSOForm_valid`, `connUniversalSOForm_valid`, `matPowUniversalSOForm_valid` | L293, L495, L700, L473, L669, L941 | `[propext, Classical.choice, Quot.sound]` |
| Def. 3.2 (7-tier `CookNguyenProof` calculus) | `PNP/VLVNLSecondOrderAxioms.lean` | `CookNguyenTheory`, `CookNguyenProof` | L964, L990 | `#[]` |
| Thm. 3.3 (Standard-model soundness) | `PNP/VLVNLSecondOrderAxioms.lean` | `cookNguyenProof_sound`, `vl_sound`, `vnl_sound`, `vnc2_sound` | L1080 | `[propext, Classical.choice, Quot.sound]` |

### Section 4 --- Constructive Syntactic Inclusions Across the Seven-Tier Tower

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| §4.1 (`VL` multi-job engine & `VNC¹ ⊆ VL`) | `PNP/VLMultiJobExtractors.lean`, `PNP/VNC1ToVLTreeWalk.lean` | `vl_multi_run`, `vl_derives_bfv`, `vnc1_sub_vl_cn`, `vnc1_sub_vl` | L433 / L2614, L2707, L2735 | `[propext, Classical.choice, Quot.sound]` |
| §4.2 (`VL ⊆ VNL ⊆ VNC² ⊆ V¹`) | `PNP/VLVNLUpperInclusions.lean`, `PNP/VNLToVNC2Savitch.lean` | `vl_derives_path_in_vnl`, `vl_sub_vnl`, `vnc2_derives_conn`, `vnl_sub_vnc2`, `v1_derives_matPow`, `vnc2_sub_v1`, `vnc2_to_v1Proof` | L1621, L1716, L2662, L2766, L2794 / L2453, L2554 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.1 (7-tier syntactic tower & monotonicity) | `PNP/VLVNLSecondOrderCore.lean` | `v0_sub_vtc0`, `vtc0_sub_vnc1`, `cook_nguyen_seven_tier_syntactic_core` | L55, L67, L180 | `[propext, Quot.sound]` (`v0_sub_vtc0`), `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Proof-Theoretic Immerman--Szelepcsényi Inside $VNL$

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| §5.1 (Layered-DAG counting `VTC⁰ ⊆ VNL`) | `PNP/VTC0ToVNLCounting.lean` | `countDagSpec`, `unaryCountForm`, `vnl_derives_numOnes`, `vtc0_sub_vnl` | L46, L68, L3207, L3316 | `[propext, Classical.choice, Quot.sound]` |
| §5.2 (`V⁰` path refutation & `VNL ⊢ coSTCONN`) | `PNP/VNLImmermanSzelepcsenyi.lean` | `nonReachCertForm`, `v0_nonReachCert_refutes_any_path`, `v0_reachCert_and_nonReachCert_disjoint`, `vnl_proves_immerman_szelepcsenyi`, `vnl_proves_stconn_or_nonreach`, `vnl_proves_coSTCONN_reflection` | L134, L587, L706, L1639, L1762, L1871 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.1 (Immerman--Szelepcsényi synthesis) | `PNP/VNLImmermanSzelepcsenyi.lean` | `vnl_sigmaB1_closed_under_negation`, `vnl_provablyDefinesLang_coStconnQuery`, `vnl_immerman_szelepcsenyi_synthesis` | L3482, L3471, L3489 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Concrete Logspace/$\mathsf{NC}^2$ Models, Exact Witnessing, and Characterizations

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 6.1 (`LSMachine`, `NLMachine`, `NC2Circuit`) | `PNP/VLAndVNLMachineCore.lean`, `PNP/VLAndVNLSavitchNC2.lean`, `PNP/VLAndVNLWitnessingCore.lean` | `LSInstr`, `LSMachine`, `InL`, `LogSpaceWitnessable`, `NLInstr`, `NLMachine`, `InNL`, `NLWitnessable`, `NC2Gate`, `NC2Circuit`, `InNC2Circuit`, `InNC2` | L275, L336, L442, L445, L1519, L1540, L1806, L1808 / L834, L883, L905 / L49 | `#[]` (types) |
| Thm. 6.2 (Witnessing, characterizations, & chain) | `PNP/VLAndVNLWitnessExtraction.lean`, `PNP/VLAndVNLCompletenessCompilers.lean`, `PNP/VLAndVNLCharacterizations.lean`, `PNP/VLAndVNLWitnessingCore.lean` | `extractSOWitnessCN`, `vl_sigmaB1_witnessing_in_L`, `vnl_sigmaB1_witnessing_in_NL`, `vnc2_sigmaB1_witnessing_in_NC2`, `vl_characterizes_L`, `vnl_characterizes_NL`, `vnc2_defines_iff_inNC2`, `inUniformNC1_subset_inL`, `inL_subset_inNL`, `inNL_eq_coNL`, `inNL_subset_inNC2`, `inNC2_subset_inBM_P`, `vl_vnl_vnc2_witnessing_synthesis` | L824 / L2252, L3410, L3463 / L2276, L2519 / L55, L71, L87, L104, L110, L116, L124, L137, L148, L156 | `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Nine-Tier Bounded Reverse Mathematics Atlas and Collapse Transfers

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 7.1 (Collapse transfers & 9-tier grand atlas) | `PNP/CookNguyenSevenTierLatticeAtlas.lean` | `vnl_to_vl_of_conn`, `vl_eq_vnl_implies_l_eq_nl`, `vl_proves_conn_implies_l_eq_nl`, `vnl_eq_v1_implies_nl_eq_p`, `vl_eq_v1_implies_l_eq_p`, `vnc2_eq_v1_implies_nc2_eq_p`, `cook_nguyen_seven_tier_complexity_tower`, `cook_nguyen_seven_tier_lattice_atlas` | L59, L96, L108, L118, L131, L145, L165, L208 | `[propext, Classical.choice, Quot.sound]` |
