# Artifact Map for `bounded-arithmetic-lean4`

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `a370260`, Lean `v4.34.0`).

All 51 primary modules were audited directly against the Lean~4.34.0 kernel environment via `Lean.collectAxioms` and `Lean.isNoncomputable` with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `PV1BoundedArithmetic` | 1 | 3,913 | 1,492 | 1,248 | 630 | 1,492 | 0 | 1,492 |
| `BussS12Witnessing{Core,}` | 2 | 5,237 | 962 | 748 | 333 | 904 | 58 | 962 |
| `S12FreeCutElimination{Core,}` | 2 | 5,596 | 980 | 731 | 425 | 969 | 11 | 980 |
| `RSUV*` (15 RSUV Isomorphism & Transfer files) | 15 | 41,834 | 6,498 | 3,929 | 1,679 | 6,469 | 29 | 6,498 |
| `KPTStudentTeacherCore`, `T12PLSCore`, `KPTStudentTeacherAndT12PLS` | 3 | 7,183 | 1,345 | 1,120 | 341 | 1,274 | 71 | 1,345 |
| `BoundedArithmeticCollapse{Core,Witnessing,KPT,Theorem}` | 4 | 11,252 | 1,935 | 1,135 | 621 | 1,765 | 170 | 1,935 |
| `RelativizedBoundedArithmetic{Core,Witnessing,KPT,Separations}` | 4 | 12,049 | 3,697 | 2,360 | 956 | 3,525 | 172 | 3,697 |
| `APC1ApproxCountingCore`, `APC1RandomizedComplexity` | 2 | 3,189 | 415 | 406 | 72 | 282 | 133 | 415 |
| `TFNPSubclassesCore`, `TFNPBoundedArithLattice` | 2 | 6,501 | 1,623 | 1,345 | 511 | 1,467 | 156 | 1,623 |
| `ExtendedFregeTFNPWitnessing` | 1 | 21,317 | 4,489 | 1,591 | 904 | 3,271 | 1,218 | 4,489 |
| `EFTFNPCanonicalPair{Core,Split,Reflection,}` | 4 | 12,967 | 3,062 | 1,763 | 485 | 2,661 | 401 | 3,062 |
| `EFReflectionPrinciple{Core,}` | 2 | 5,762 | 1,219 | 1,203 | 413 | 1,216 | 3 | 1,219 |
| `BoundedDepthFregeAndInterpolation`, `Pudlak{RealMonotoneCore,CuttingPlanesLowerBound}` | 3 | 7,954 | 1,767 | 1,292 | 742 | 1,643 | 124 | 1,767 |
| `ProofComplexityGenerators{Core,}` | 2 | 3,053 | 598 | 561 | 213 | 546 | 52 | 598 |
| `RazborovUnprovability{Core,Barrier}` | 2 | 1,971 | 330 | 323 | 21 | 292 | 38 | 330 |
| `KrajicekRandomForcing{Core,Models}` | 2 | 5,111 | 998 | 835 | 285 | 927 | 71 | 993 |
| **Total** | **51** | **154,889** | **31,410** | **20,590** | **8,631** | **28,703** | **2,707** | **31,405** |

Note that `PV1BoundedArithmetic.lean` imports Sections 1–2 and Section 4 (`RWPHPDecisionTree`) of `PNP/ProbabilisticBoundedArithmeticAPX1.lean` (`3,967` LoC, `591` decls, `0` `sorry`s, `0` custom axioms); Section 3 (`RelTerm`) of `ProbabilisticBoundedArithmeticAPX1.lean` and the legacy `EfficientAdversary` helper in `ExtendedFregeTFNPWitnessing.lean` are excluded from the claims below.

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 3 --- Base Bounded Arithmetic, Free-Cut Elimination, and Parikh's Theorem

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 3.1 ($PV_1$, $PV_1(\alpha)$, `PV1SeqProof`) | `PNP/PV1BoundedArithmetic.lean` | `PV1Func`, `PV1SeqProof`, `pv1_herbrand_witnessing` | L540, L2084, L2282 | `[propext, Quot.sound]` |
| Thm. 3.2 ($PV_1(\alpha) \nvdash \mathrm{rwPHP}(\alpha)$ & $APX_1 \subsetneq APC_1$) | `PNP/PV1BoundedArithmetic.lean` | `pv1_func_to_rwphp_tree`, `pv1_unprovable_rwphp`, `pv1_apx1_subseteq_apc1`, `pv1_apc1_proves_rwphp`, `pv1_apx1_unprovable_rwphp` | L1532, L2449, L2720, L2801, L3853 | `[propext, Quot.sound]` |
| Def. 3.3 ($S^1_2$ and $IS^1_2$ calculi) | `PNP/BussS12WitnessingCore.lean` | `BussForm`, `S12Proof`, `IS12Proof` | L946, L1419, L1502 | `#[]` |
| Thm. 3.4 (Buss $\Sigma^b_1$ witnessing & `BinaryMachine` extraction) | `PNP/BussS12Witnessing.lean` | `s12_sigma1b_witnessing_pv1`, `s12_witnessing_extracts_bm_fp`, `is12_circuit_lower_bound_extracts_bm_refuter` | L283, L2235, L2311 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.5 (Free-cut elimination for $S^1_2$, $IS^1_2$, $FOS^1_2$) | `PNP/S12FreeCutEliminationCore.lean`, `PNP/S12FreeCutElimination.lean` | `FOS12Proof`, `foS12_free_cut_elimination_to_s12`, `fullS12_free_cut_elimination`, `FullIS12Proof`, `fullIS12_free_cut_elimination` | L1450, L3100, L3115 / L84, L1196 | `[propext, Quot.sound]` (module `fullS12`) |
| Thm. 3.6 (Parikh's bounding theorem) | `PNP/S12FreeCutElimination.lean` | `parikh_bounding_theorem_basic`, `s12_free_cut_elimination_synthesis` | L2211, L2451 | `[propext, Classical.choice, Quot.sound]` |
| Def. 3.7 (RSUV codec, $\Soneone$, & translations) | `PNP/RSUVIsomorphismCore.lean`, `PNP/RSUVS11AndS12Calculi.lean` | `encodeStrNat`, `decodeNatStr`, `rsuvToSingle`, `rsuvToTwoSorted`, `S11SharpProof`, `S11Proof`, `S12RsuvAx` | L168, L229, L1170, L3256 / L1051, L1122, L1935 | `[propext]` / `[propext, Quot.sound]` |
| Thm. 3.8(1) (Level-0 & Level-1 RSUV isomorphisms) | `PNP/RSUVS11AndS12Calculi.lean`, `PNP/RSUVBoundedArithEquiv.lean`, `PNP/RSUVCrossSortTransfers.lean` | `v0_rsuv_iff_s11`, `v1Proof_to_s12_rsuv`, `cookNguyenV1_to_s12_rsuv`, `s12_roundTrip_iff`, `v1_rsuv_biinterpretable_s12` | L1574 / L926, L933, L3461 / L157 | `[propext, Quot.sound]` (`v0`, forward, `roundTrip`), `[propext, Classical.choice, Quot.sound]` (`biinterpretable`) |
| Thm. 3.8(2) ($S^1_1 \subsetneq S^1_2$ separation) | `PNP/RSUVCrossSortTransfers.lean` | `s11_unprovable_bit_php`, `s11_unprovable_bit_parity`, `s11_embeds_into_s12Rsuv`, `s11_strictly_below_s12` | L214, L225, L731, L1031 | `[propext, Quot.sound]` (`parity`, `embeds`), `[propext, Classical.choice, Quot.sound]` (`php`, `strictly_below`) |
| Thm. 3.8(3) ($V^1$ string witnessing in $\BMFP$) | `PNP/RSUVCrossSortTransfers.lean` | `s12Rsuv_witnessing_extracts_bm_fp`, `v1SO_string_witnessing_bm_fp`, `v1_string_witnessing_bm_fp`, `cookNguyenV1_string_witnessing_bm_fp` | L2358, L2438, L2452, L2464 | `[propext, Classical.choice, Quot.sound]` |

### Section 4 --- KPT Witnessing, `T12` and `PLS`, `S22`, and Collapse Criteria

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (KPT student--teacher witnessing) | `PNP/KPTStudentTeacherCore.lean`, `PNP/KPTStudentTeacherAndT12PLS.lean` | `PV1KPTProof`, `kpt_pv1_student_teacher_witnessing`, `kpt_and_t12_pls_synthesis` | L1814, L2264 / L2858 | `[propext, Quot.sound]` (`kpt_pv1_student_teacher_witnessing`) |
| Thm. 4.2 ($T^1_2 \leftrightarrow \mathrm{PLS}$ characterization) | `PNP/T12PLSCore.lean`, `PNP/KPTStudentTeacherAndT12PLS.lean` | `PV1PLSInstance`, `T12Proof`, `t12_iff_pls_witnessing` | L1243, L1464 / L2817 | `[propext, Classical.choice, Quot.sound]` |
| Prop. 4.3 ($T^1_2 \subseteq S^2_2$ binary-search embedding) | `PNP/BoundedArithmeticCollapseCore.lean` | `T12Proof`, `S22Proof`, `t12_embeds_into_s22` | L1697, L1788, L3426 | `[propext, Quot.sound]` |
| Thm. 4.4 ($S^2_2$ $\Sigma^b_2$ witnessing in $FP^{NP}$ & `cnfMaxSAT`) | `PNP/BoundedArithmeticCollapseWitnessing.lean`, `PNP/BoundedArithmeticCollapseTheorem.lean` | `s22_sigma2b_witnessing_fpNP`, `s22_proves_maxSATWitness` | L3458 / L2444 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.5 (KPT Criterion 1 and Criterion 2 collapse) | `PNP/BoundedArithmeticCollapseTheorem.lean` | `kpt_s12_eq_t12_implies_pls_in_fp`, `s12_proves_s22_witnessing_collapses_sigma2p` | L976, L2508 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Relativized Separations, Approximate Counting, and Syntactic `TFNP`

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 5.1 (Relativized $V^0(\alpha) \subsetneq PV_1(\alpha) \subsetneq S^1_2(\alpha) \subsetneq T^1_2(\alpha)$) | `PNP/RelativizedBoundedArithmeticCore.lean`, `PNP/RelativizedBoundedArithmeticSeparations.lean` | `RelPV1Func`, `v0_strictly_below_pv1_parity`, `pv1Alpha_strictly_below_s12Alpha`, `s12Alpha_strictly_below_t12Alpha` | L91 / L2636, L1041, L1676 | `[propext, Quot.sound]` (`v0_strictly_below`) / `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.2 (Relativized `S12(alpha)` independence of `PHP`, `WPHP`, `EndOfLine`) | `PNP/RelativizedBoundedArithmeticSeparations.lean` | `php_unprovable_in_s12Alpha`, `wphp_unprovable_in_s12Alpha`, `endOfLine_unprovable_in_s12Alpha` | L1961, L1981, L2356 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.3 ($APC_1$ approximate counting & randomized complexity) | `PNP/APC1RandomizedComplexity.lean` | `apc1_approx_counting_and_randomized_synthesis` | L949 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.4 (Syntactic `TFNP` lattice & six witnessing equivalences) | `PNP/TFNPBoundedArithLattice.lean` | `PV1PlusAxProof`, `tfnp_bounded_arith_lattice_synthesis` | L103, L3006 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Extended Frege, Reflection, Canonical Pairs, and Cutting Planes

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 6.1 ($\langle \mathrm{EF}, R \rangle$ $\forall\Sigma^b_1$ witnessing & $\mathbb{F}_2$ `WRP`) | `PNP/ExtendedFregeTFNPWitnessing.lean` | `EFProof`, `EFTFNPProof`, `ef_tfnp_witnessing_characterization`, `wrp_total_choice_free`, `j13_choice_free_core_synthesis` | L1206, L9188, L19425, L20409, L21235 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.2 (Unconditional canonical pairs & `m^4` Tseitin bound) | `PNP/EFTFNPCanonicalPair.lean` | `concreteEFTFNPCanonPair_isCanonical`, `efConcreteCanonPair_isCanonical`, `ef_tfnp_canon_pair_and_adversary_synthesis` | L2908, L2916, L3311 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 (`EF` reflection, cubic self-reflection, & optimality) | `PNP/EFReflectionPrincipleCore.lean`, `PNP/EFReflectionPrinciple.lean` | `ef_proves_own_reflection_cubic`, `rfnFormula_tautology_iff_sound`, `ef_p_optimal_iff_ef_proves_all_sound_rfn`, `ef_reflection_grand_synthesis` | L2259, L2557 / L2581, L3021 | `[propext, Classical.choice, Quot.sound]` (`ef_reflection_grand_synthesis`) |
| Thm. 6.4 (Feasible interpolation transfer) | `PNP/BoundedDepthFregeAndInterpolation.lean` | `feasible_interpolation_transfers_circuit_lower_bound` | L3830 | `[propext, Quot.sound]` |
| Thm. 6.5 (Cutting Planes real interpolation, `Clique–Coloring`, `PHP_n`) | `PNP/PudlakRealMonotoneCore.lean`, `PNP/PudlakCuttingPlanesLowerBound.lean` | `cp_extracts_monotone_real_interpolant`, `cutting_planes_clique_coloring_exp_lower_bound`, `pudlak_cutting_planes_synthesis` | L1450 / L1337, L1418 | `[propext, Classical.choice, Quot.sound]` (`pudlak_cutting_planes_synthesis`) |

### Section 7 --- Proof Complexity Generators, Barriers, and Random-Variable Forcing

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 7.1 (Proof complexity generators & KPT games) | `PNP/ProofComplexityGenerators.lean` | `proof_complexity_generators_synthesis` | L1414 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.2 (Razborov unprovability & four-barriers synthesis) | `PNP/RazborovUnprovabilityBarrier.lean` | `bounded_arithmetic_barrier`, `four_barriers_p_vs_np_grand_synthesis` | L311, L337 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.3 (Random-variable forcing, ultrafilter quotient, non-standard model) | `PNP/KrajicekRandomForcingCore.lean`, `PNP/KrajicekRandomForcingModels.lean` | `krajicek_pv1_forcing_soundness`, `krajicek_s12_forcing_witnessing`, `kf_ultrafilter_nonstandard_model_wphp`, `krajicek_random_forcing_synthesis` | L1387, L1481 / L3410, L3458 | `[propext, Classical.choice, Quot.sound]` (`krajicek_random_forcing_synthesis`) |
