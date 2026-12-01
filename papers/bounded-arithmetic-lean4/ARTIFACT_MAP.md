# Artifact Map for `bounded-arithmetic-lean4`

This document maps every numbered Definition, Lemma, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp/commit/43289e0) (public mirror commit `43289e0`, Lean `v4.34.0`).

All 103 primary modules were audited directly against the Lean~4.34.0 kernel environment via `Lean.collectAxioms` and `Lean.isNoncomputable` with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `PV1BoundedArithmetic` | 1 | 3,913 | 1,492 | 1,248 | 630 | 1,492 | 0 | 1,492 |
| `BussS12Witnessing{Core,}` | 2 | 5,237 | 962 | 748 | 333 | 904 | 58 | 962 |
| `S12FreeCutElimination{Core,}` | 2 | 5,596 | 980 | 731 | 425 | 969 | 11 | 980 |
| `RSUV*` (15 RSUV Isomorphism & Transfer files) | 15 | 41,680 | 6,106 | 3,727 | 1,691 | 6,077 | 29 | 6,106 |
| `KPTStudentTeacherCore`, `T12PLSCore`, `KPTStudentTeacherAndT12PLS` | 3 | 7,183 | 1,344 | 1,119 | 341 | 1,273 | 71 | 1,344 |
| `BoundedArithmeticCollapse{Core,Witnessing,KPT,Theorem}` | 4 | 11,252 | 1,934 | 1,134 | 621 | 1,764 | 170 | 1,934 |
| `RelativizedBoundedArithmetic{Core,Witnessing,KPT,Separations}` | 4 | 11,990 | 3,527 | 2,115 | 944 | 3,416 | 111 | 3,527 |
| `APC1ApproxCountingCore`, `APC1RandomizedComplexity` | 2 | 3,189 | 415 | 406 | 72 | 282 | 133 | 415 |
| `TFNPSubclassesCore`, `TFNPBoundedArithLattice` | 2 | 6,501 | 1,623 | 1,345 | 511 | 1,467 | 156 | 1,623 |
| `ExtendedFregeTFNPWitnessing` | 1 | 21,317 | 4,489 | 1,591 | 904 | 3,271 | 1,218 | 4,489 |
| `EFTFNPCanonicalPair{Core,Split,Reflection,}` | 4 | 12,962 | 3,063 | 1,763 | 486 | 2,662 | 401 | 3,063 |
| `EFReflectionPrinciple{Core,}` | 2 | 5,762 | 1,219 | 1,203 | 413 | 1,216 | 3 | 1,219 |
| `BoundedDepthFregeAndInterpolation`, `Pudlak{RealMonotoneCore,CuttingPlanesLowerBound}` | 3 | 7,954 | 1,763 | 1,288 | 739 | 1,639 | 124 | 1,763 |
| `ProofComplexityGenerators{Core,}` | 2 | 3,053 | 598 | 561 | 213 | 546 | 52 | 598 |
| `RazborovUnprovability{Core,Barrier}` | 2 | 1,971 | 330 | 323 | 21 | 292 | 38 | 330 |
| `KrajicekRandomForcing{Core,Models}` | 2 | 5,111 | 998 | 835 | 285 | 925 | 73 | 993 |
| `VTC0ToTC0Frege*`, `VNC1ToFrege*`, `VTC0PKT*`, `VNC1FregeReflection*`, `VTC0AndVNC1FregeReflection` (20 Cook--Nguyen files) | 20 | 57,002 | 15,146 | 8,342 | 3,102 | 11,055 | 4,091 | 15,146 |
| `S12ToG1Star*`, `S12ToEFBridge`, `T12ToG1*`, `S12AndT12ToGProofCompiler` (24 Krajíček--Pudlák compiler files) | 24 | 72,231 | 20,336 | 15,129 | 2,409 | 18,546 | 1,790 | 20,336 |
| `PichCircuitLB{FormulasCore,TTFormulas}`, `VTC0AndVNC1{KPTWitnessingCore,MultiCompilers,KPTWitnessing,KPTStudents}`, `PichVTC0AndVNC1Unprovability`, `BoundedArithUnprovabilityHorizonAtlas` (8 Pich $V^0$/$VTC^0$/$VNC^1$ unprovability files) | 8 | 17,969 | 3,241 | 2,028 | 943 | 2,947 | 294 | 3,241 |
| **Total** | **103** | **301,873** | **69,566** | **45,636** | **15,083** | **60,743** | **8,823** | **69,561** |

Note that `PV1BoundedArithmetic.lean` imports Sections 1–2 and Section 4 (`RWPHPDecisionTree`) of `PNP/ProbabilisticBoundedArithmeticAPX1.lean` (`3,967` LoC, `591` decls, `0` `sorry`s, `0` custom axioms); Section 3 (`RelTerm`) of `ProbabilisticBoundedArithmeticAPX1.lean` and the legacy `EfficientAdversary` helper in `ExtendedFregeTFNPWitnessing.lean` are excluded from the claims below. Total `.olean` footprint across the 103 modules is `945,121,112` bytes (`51,384,168` B across the 8 Pich $V^0$/$VTC^0$/$VNC^1$ unprovability modules). Ten of the 103 modules set `maxHeartbeats` (`TFNPSubclassesCore`, `ExtendedFregeTFNPWitnessing`, `EFTFNPCanonicalPairSplit`, `BoundedDepthFregeAndInterpolation`, `PudlakRealMonotoneCore`, `PudlakCuttingPlanesLowerBound`, `ProofComplexityGeneratorsCore`, `ProofComplexityGenerators`, `VNC1ToFregeBFV`, `VNC1ToFregeFormula`), with `0/8` `maxHeartbeats` in the 8 new Pich modules.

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

### Section 6 --- Extended Frege, Reflection, Canonical Pairs, Interpolation, Cook--Nguyen, & Krajíček--Pudlák Compilers

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 6.1 ($\langle \mathrm{EF}, R \rangle$ $\forall\Sigma^b_1$ witnessing & $\mathbb{F}_2$ `WRP`) | `PNP/ExtendedFregeTFNPWitnessing.lean` | `EFProof`, `EFTFNPProof`, `ef_tfnp_witnessing_characterization`, `wrp_total_choice_free`, `j13_choice_free_core_synthesis` | L1206, L9188, L19425, L20409, L21235 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.2 (Unconditional canonical pairs & `m^4` Tseitin bound) | `PNP/EFTFNPCanonicalPair.lean` | `concreteEFTFNPCanonPair_isCanonical`, `efConcreteCanonPair_isCanonical`, `ef_tfnp_canon_pair_and_adversary_synthesis` | L2908, L2916, L3311 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 (`EF` reflection, cubic self-reflection, & optimality) | `PNP/EFReflectionPrincipleCore.lean`, `PNP/EFReflectionPrinciple.lean` | `ef_proves_own_reflection_cubic`, `rfnFormula_tautology_iff_sound`, `ef_p_optimal_iff_ef_proves_all_sound_rfn`, `ef_reflection_grand_synthesis` | L2259, L2557 / L2581, L3021 | `[propext, Classical.choice, Quot.sound]` (`ef_reflection_grand_synthesis`) |
| Thm. 6.4 (Feasible interpolation transfer) | `PNP/BoundedDepthFregeAndInterpolation.lean` | `feasible_interpolation_transfers_circuit_lower_bound` | L3830 | `[propext, Quot.sound]` |
| Thm. 6.5 (Cutting Planes real interpolation, `Clique–Coloring`, `PHP_n`) | `PNP/PudlakRealMonotoneCore.lean`, `PNP/PudlakCuttingPlanesLowerBound.lean` | `cp_extracts_monotone_real_interpolant`, `cutting_planes_clique_coloring_exp_lower_bound`, `pudlak_cutting_planes_synthesis` | L1450 / L1337, L1418 | `[propext, Classical.choice, Quot.sound]` (`pudlak_cutting_planes_synthesis`) |
| §6.5 Thm. 6.6(1) (Forward $VTC^0 \to \mathsf{PKT}$ & $VNC^1 \to \mathsf{NC}^1\text{-Frege}/\text{Frege}$ translations) | `PNP/VTC0ToTC0FregeTranslation.lean`, `PNP/VNC1ToFregeTranslation.lean` | `vtc0_proof_translates_to_poly_pkt`, `tc0_frege_superpoly_lb_implies_vtc0_unprovable`, `vnc1_proof_translates_to_poly_nc1_frege`, `vnc1_proof_translates_to_poly_frege`, `frege_superpoly_lb_implies_vnc1_unprovable` | L3243, L3416 / L3206, L3280, L3297 | `[propext, Quot.sound]` (`vtc0_proof_translates_to_poly_pkt`) / `[propext, Classical.choice, Quot.sound]` |
| §6.5 Thm. 6.6(2) (Converse $VTC^0 \vdash \mathrm{RFN}_d(\mathsf{PKT})$, $VNC^1 \vdash \mathrm{RFN}(\mathrm{Frege})$, & self-reflections) | `PNP/VTC0PKTReflection.lean`, `PNP/VNC1FregeReflectionTheorem.lean`, `PNP/VTC0AndVNC1FregeReflection.lean` | `vtc0_proves_pkt_reflection`, `pkt_refutation_sound_via_vtc0_rfn`, `vnc1_proves_nc1_frege_reflection`, `vnc1_proves_frege_reflection`, `frege_refutation_sound_via_vnc1_rfn`, `tc0_frege_self_reflection`, `nc1_frege_self_reflection` | L3264 / L3075, L3109 / L102, L157, L1295, L1316 | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |
| §6.5 Thm. 6.6(3) (Conditional $\mathrm{BFV}$ / $\mathrm{RFN}(\text{Frege})$ collapse & Grand Atlas) | `PNP/VTC0AndVNC1FregeReflection.lean` | `vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege`, `vtc0_eq_vnc1_implies_tc0_frege_equiv_frege_reflection`, `vtc0_proves_bfv_implies_nc1_eq_tc0_and_pkt_rfn`, `cook_nguyen_vtc0_vnc1_propositional_correspondence_atlas` | L1563, L1720, L1748, L1799 | `[propext, Classical.choice, Quot.sound]` |
| §6.6 Def./Lem. (Bit-vector circuit & truth-preserving formula translation `BussForm` / `Σ¹ᵇ` → `QForm`) | `PNP/S12ToG1StarCircuitCore.lean`, `PNP/S12ToG1StarTermTrans.lean`, `PNP/S12ToG1StarFormulaTrans.lean` | `QCircuit`, `compileTerm`, `termWidth_le_poly`, `translateBussForm`, `eval_translateBussForm_iff`, `translateSigma1b`, `eval_translateSigma1b_iff` | L1273 / L2765, L2682 / L445, L2501, L2658, L2675 | `[propext, Quot.sound]` (`compileTerm`, `translate*`) / `[propext, Classical.choice, Quot.sound]` |
| §6.6 ($G_1^*$ BASIC axioms & substitution equiv.) | `PNP/S12ToG1StarSubstAndQuant.lean`, `PNP/S12ToG1StarSubstEquiv.lean` | `BussBasicAxData`, `g1StarB_bussBasicAxData`, `g1StarB_translate_subst_equiv` | L1605, L1676 / L1618 | `[propext, Classical.choice, Quot.sound]` |
| §6.6 Thm. 6.7(1) (Recursive $S^1_2 \to G_1^* \equiv_p \mathrm{EF}$ proof compilers) | `PNP/S12ToG1StarCompiler.lean`, `PNP/S12ToEFBridge.lean` | `compileS12ToG1Star`, `s12_proof_compiles_to_poly_g1Star`, `is12_proof_compiles_to_poly_g1Star`, `fullS12_proof_compiles_to_poly_g1Star`, `fullIS12_proof_compiles_to_poly_g1Star`, `foS12_proof_compiles_to_poly_g1Star`, `translateBussFormQFree`, `eval_translateBussFormQFree_iff`, `valid_translateBussFormQFree_iff`, `s12_proof_compiles_to_poly_ef`, `is12_proof_compiles_to_poly_ef`, `fullS12_proof_compiles_to_poly_ef`, `fullIS12_proof_compiles_to_poly_ef`, `foS12_proof_compiles_to_poly_ef`, `s12_seq_proof_compiles_to_poly_ef` | L2819, L3052–L3105 / L958, L1121, L1326, L2548–L2596, L2749 | `[propext, Classical.choice, Quot.sound]` |
| §6.6 Thm. 6.7(2) (DAG substitution, binary-doubling $\Sigma^b_1\text{-IND}$, & $T^1_2 \to G_1 \le_p G_2^*$ compiler) | `PNP/T12ToG1Core.lean`, `PNP/T12ToG1Ind.lean`, `PNP/S12AndT12ToGProofCompiler.lean` | `GDAGState`, `GDAGState.applySubstSimult`, `gDagState_indBase`, `gDagState_indDoubleStep`, `gDagState_indDoubleTable`, `gDagState_indWalk`, `gDag1_sigma1b_ind`, `compileT12ToG1`, `t12_proof_compiles_to_poly_g1`, `t12_formula_compiles_to_poly_g1`, `t12_proof_compiles_to_poly_g2Star` | L228, L2738 / L2969, L3174 / L79, L447, L537, L1993, L2552, L2574, L2584 | `[propext, Classical.choice, Quot.sound]` |
| §6.6 Thm. 6.7(3) (Unconditional LB transfers & Grand Atlas) | `PNP/S12AndT12ToGProofCompiler.lean` | `ef_superpoly_lb_implies_s12_unprovable`, `g1Star_superpoly_lb_implies_s12_unprovable`, `g1_superpoly_lb_implies_t12_unprovable`, `g2Star_superpoly_lb_implies_t12_unprovable`, `s12_t12_quantified_frege_translation_atlas` | L2608, L2634, L2659, L2673, L2689 | `[propext, Classical.choice, Quot.sound]` |

### Section 7 --- Proof Complexity Generators, Barriers, Random-Variable Forcing, and Strong Second-Order Unprovability

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| §7.1 (Proof complexity generators & KPT games) | `PNP/ProofComplexityGenerators.lean` | `proof_complexity_generators_synthesis` | L1414 | `[propext, Classical.choice, Quot.sound]` |
| §7.1 (Razborov unprovability & four-barriers synthesis) | `PNP/RazborovUnprovabilityBarrier.lean` | `bounded_arithmetic_barrier`, `four_barriers_p_vs_np_grand_synthesis` | L311, L337 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 7.1 (Random-variable forcing, ultrafilter quotient, non-standard model) | `PNP/KrajicekRandomForcingCore.lean`, `PNP/KrajicekRandomForcingModels.lean` | `krajicek_pv1_forcing_soundness`, `krajicek_s12_forcing_witnessing`, `kf_ultrafilter_nonstandard_model_wphp`, `krajicek_random_forcing_synthesis` | L1387, L1481 / L3410, L3458 | `[propext, Classical.choice, Quot.sound]` (`krajicek_random_forcing_synthesis`) |
| §7.3 Def. 7.2 (Second-order circuit-LB formulas & adequacy) | `PNP/PichCircuitLBFormulasCore.lean`, `PNP/PichCircuitLBTTFormulas.lean` | `SOForm`, `BoolCircuitDAG`, `circuitLBForm`, `circuitLBWitnessedForm`, `eval_circuitLBForm_iff`, `eval_circuitLBWitnessedForm_iff`, `circuitLBTTForm`, `eval_circuitLBTTForm_iff` | L31, L303, L2911, L2923, L2935, L3045 / L194, L819 | `#[]` (`circuitLBForm*`, `circuitLBTTForm`); `[propext, Classical.choice, Quot.sound]` (`eval_*_iff`) |
| §7.3 Thm. 7.3 (Multi-round `AC⁰`/`TC⁰`/`NC¹` KPT students & TT naturalization) | `PNP/VTC0AndVNC1KPTWitnessingCore.lean`, `PNP/VTC0AndVNC1MultiCompilers.lean`, `PNP/VTC0AndVNC1KPTWitnessing.lean`, `PNP/VTC0AndVNC1KPTStudents.lean` | `so_kpt_witnessing`, `so_kpt_witnessing_s2_singleton`, `compileKPT_AC0_spec`, `compileKPT_TC0_spec`, `compileKPT_NC1_spec`, `{v0,vtc0,vnc1}_kpt_student_witnessing`, `{v0,vtc0,vnc1}_circuitLB_extracts_*_kpt_student`, `{vtc0,vnc1}_tt_lb_induces_*_natural_property` | L999, L1376, L2106, L2719 / L326, L1133, L1290, L1454, L1846, L1932, L2019, L2640, L2683 | `[propext, Classical.choice, Quot.sound]` |
| §7.3 Thm. 7.4 (Unconditional `V⁰` LB impossibility, `VTC⁰`/`VNC¹` PRF unprovability, & 6-tier Horizon Atlas) | `PNP/PichVTC0AndVNC1Unprovability.lean`, `PNP/BoundedArithUnprovabilityHorizonAtlas.lean` | `TC0PRF`, `NC1PRF`, `vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`, `vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`, `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`, `v0_cannot_prove_witnessed_lb_unconditional`, `{vtc0,vnc1}_witnessed_lb_collapses_to_{tc0,nc1}`, `v0_vtc0_vnc1_unconditional_witnessing_contrast`, `bounded_arithmetic_unprovability_horizon_atlas`, `p_vs_np_extended_bounded_arith_barriers_synthesis` | L66, L195, L260, L309, L355, L984, L1109, L1235, L1448 / L494, L514 | `[propext, Quot.sound]` (`TC0PRF`); `[propext]` (`NC1PRF`); `[propext, Classical.choice, Quot.sound]` (theorems) |
