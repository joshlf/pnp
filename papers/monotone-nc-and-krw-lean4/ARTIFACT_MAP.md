# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps one-to-one to verified Lean 4 declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (`leanprover/lean4:v4.34.0`, snapshot `44f47d7`), audited with zero `sorry`s and zero custom axioms (`Lean.collectAxioms`, `bad = 0`).

## 1. Audited Module Inventory (14 Modules, 25,116 LoC)

| Module (`PNP/`) | LoC | Total Decls | Exported | `#[]` | Choice-Free | Uses Choice | Computable | Noncomputable |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `MonotoneKWAndRazborovBarrier.lean` | 3,487 | 555 | 456 | 207 | 381 | 174 | 555 | 0 |
| `SpiraFormulaBalancing.lean` | 1,960 | 727 | 462 | 245 | 682 | 45 | 727 | 0 |
| *Subtotal (KW, Barriers, & Spira)* | *5,447* | *1,282* | *918* | *452* | *1,063* | *219* | *1,282* | *0* |
| `MonotoneNCHierarchyCore.lean` | 2,788 | 635 | 288 | 165 | 450 | 185 | 635 | 0 |
| `PyramidPebblingAndDARTCore.lean` | 890 | 161 | 116 | 41 | 107 | 54 | 161 | 0 |
| `RazMcKenzieLiftingTheorem.lean` | 210 | 28 | 28 | 0 | 18 | 10 | 28 | 0 |
| `MonotoneNCHierarchySeparations.lean` | 811 | 180 | 101 | 12 | 130 | 50 | 180 | 0 |
| *Subtotal (Raz--McKenzie `mNC`)* | *4,699* | *1,004* | *533* | *218* | *705* | *299* | *1,004* | *0* |
| `KRWBlockCompositionCore.lean` | 2,113 | 703 | 529 | 467 | 664 | 39 | 703 | 0 |
| `UniversalRelationKRWLowerBound.lean` | 2,802 | 424 | 251 | 218 | 339 | 85 | 424 | 0 |
| `MultiplexorAndKRWToPNotInNC1.lean` | 1,941 | 327 | 296 | 51 | 267 | 60 | 327 | 0 |
| `KRWMonotoneVsNonMonotoneBarrier.lean` | 768 | 140 | 122 | 70 | 108 | 32 | 140 | 0 |
| *Subtotal (KRW Composition Core)* | *7,624* | *1,594* | *1,198* | *806* | *1,378* | *216* | *1,594* | *0* |
| `PredictabilityAndDeficiencyCore.lean` | 1,410 | 149 | 129 | 3 | 65 | 84 | 149 | 0 |
| `SemiMonotoneKRWComposition.lean` | 3,331 | 554 | 444 | 199 | 360 | 194 | 546 | 8 |
| `DinurMeirTopDownFormulaDepth.lean` | 2,044 | 262 | 188 | 35 | 104 | 158 | 248 | 14 |
| `KRWFormulaDepthHorizonAtlas.lean` | 561 | 76 | 76 | 5 | 13 | 63 | 76 | 0 |
| *Subtotal (Deficiency, Semi-Monotone, Dinur--Meir, & Atlas)* | *7,346* | *1,041* | *837* | *242* | *542* | *499* | *1,019* | *22* |
| **Total (All 14 Modules)** | **25,116** | **4,921** | **3,486** | **1,718** | **3,688** | **1,233** | **4,899** | **22** |

## 2. Exact Inventory of `noncomputable` Declarations (`22` Total)

All `4,899 / 4,921` (`99.55%`) declarations are computable. The `22` (`0.45%`) `noncomputable` declarations are confined strictly to two modules and arise from classical `Nat.find` infima, classical finite-set decidability in simulation gadgets, and rational-valued bipartite edge potentials:

- **`SemiMonotoneKRWComposition.lean` (8 exported):** `minMonoDepth` (L244), `minMonoLeafSize` (L250), `restrictPartial` (L848), `packSupportVec` (L1869), `leafVecA` (L1891), `leafGadgetProto` (L1917), `simProtoRec` (L1932), `leafBudget` (L1964).
- **`DinurMeirTopDownFormulaDepth.lean` (11 exported, 3 private):** `rectEdgeSum` (L258), `weightedKhrapchenkoPotential` (L264), `weightedKhrapchenkoTopDown` (L353), `hammingOnePairs` (L506), `khrapchenkoPotential` (L556), `khrapchenkoTopDownPotential` (L604), `liftCompSet` (L709), `liftVertexMass` (L753), `liftEdgeWeight` (L759), `liftCompEdges` (L796), `maskParitySet` (L1792), plus private helpers `compFiber` (L931), `liftedEdgeSlice` (L1030), `maskedBlockFiber` (L1798).

## 3. Claim-to-Theorem Correspondence

| Paper Item | Lean Module (`PNP/`) | Exact Declaration(s) | Lines | Audited Axioms |
| :--- | :--- | :--- | :--- | :--- |
| Erdős--Rado sunflower lemma | `MonotoneKWAndRazborovBarrier.lean` | `IsSunflower`, `erdos_rado_sunflower` | L104, L286 | `[propext, Classical.choice, Quot.sound]` |
| Razborov--Alon--Boppana `2^Ω(n^{1/8})` `CLIQUE` bound | `MonotoneKWAndRazborovBarrier.lean` | `SeparatesCliqueColoring`, `razborov_alon_boppana_exp_bound` | L481, L1921 | `[propext, Classical.choice, Quot.sound]` |
| Monotone KW depth duality & `CLIQUE` depth bound | `MonotoneKWAndRazborovBarrier.lean` | `kw_monotone_depth_iff`, `kw_min_depth_eq_monoFormula_min_depth`, `kw_clique_depth_lower_bound` | L2540--2599 | `[propext, Quot.sound]` (`iff`), Choice (`clique`) |
| General `DAGRes` Clique--Coloring lower bounds | `MonotoneKWAndRazborovBarrier.lean` | `cliqueColoringSplitCNF`, `dagRes_cliqueColoring_exp_lower_bound`, `dagRes_cliqueColoring_superpoly_lower_bound` | L2702, L3038--3065 | `[propext, Quot.sound]` (`CNF`), Choice (`exp`/`superpoly`) |
| Parity vs. monotone inapproximability & negation barrier | `MonotoneKWAndRazborovBarrier.lean` | `parityInterpCircuit_spec`, `monotone_parity_inapprox`, `parity_linear_interp_vs_monotone_inapprox`, `approximator_cannot_close_under_negation`, `clique_approximator_cannot_negate`, `monotone_kw_razborov_barrier_synthesis` | L3186--3487 | `[propext, Quot.sound]` (`cannot_close`), Choice (synthesis) |
| Spira formula balancing & Bonet--Buss Frege iff | `SpiraFormulaBalancing.lean` | `spiraBalance`, `bEval_spiraBalance`, `bDepth_spiraBalance_le`, `bSize_spiraBalance_le`, `frege_proves_spiraBalance_iff`, `frege_proves_spiraBalance_iff_size` | L302--445, L1834--1900 | `[propext, Quot.sound]`; Choice (`_size`) |
| Non-uniform `mNC^i`, `mNC`, `mP`, `mNL`, Savitch `mNL ⊆ mNC^2` | `MonotoneNCHierarchyCore.lean` | `InMonotoneNCLevel`, `InMonotoneNC`, `InMonotoneP`, `MonoBP.eval`, `InMonotoneNL`, `inMonotoneNL_subset_mNC2` | L683--700, L1006--1014, L1269 | `[propext]` (`InMonotone*`), Choice (`subset_mNC2`) |
| Lifted pyramid generator `PyrGen(h, m)` & KW folding | `MonotoneNCHierarchyCore.lean` | `pyrGenVars`, `pyrGenEval`, `pyrGenCircuit`, `pyrGenCircuit_spec`, `circuitToMonoFormula`, `monotoneCircuit_to_kwProtocol` | L258, L363, L1423, L1578, L2080--2135 | `[propext, Quot.sound]` (`to_kwProtocol`), Choice (`pyrGenCircuit_spec`) |
| Deterministic `DARTState` moment lifting on `pebIndCNF` | `PyramidPebblingAndDARTCore.lean` | `BinCommProtocol`, `kwProtocol_to_binComm`, `pebIndCNF_leaf_contradiction`, `DARTState`, `dart_init_state`, `dart_step_preservation` | L62--70, L233--265, L440--495, L801 | `[propext, Classical.choice, Quot.sound]` |
| Raz--McKenzie lifting theorem on `PyrGen(h, M^5)` | `RazMcKenzieLiftingTheorem.lean` | `dart_walk_contra`, `pebIndCNF_binComm_depth_lb`, `razMcKenzie_kw_pyrGen_depth_lb`, `razMcKenzie_monoFormula_pyrGen_depth_lb`, `razMcKenzie_monotoneCircuit_pyrGen_depth_lb`, `razMcKenzie_lifted_kw_lifting` | L52--209 | `[propext, Classical.choice, Quot.sound]` |
| Monotone strict separations `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP` | `MonotoneNCHierarchySeparations.lean` | `pyrGenHierarchyFamily`, `inMonotoneNCLevel_succ_pyrGenHierarchyFamily`, `not_inMonotoneNCLevel_pyrGenHierarchyFamily`, `monotone_nc_strict_hierarchy`, `pyrGenPolyFamily`, `inMonotoneP_pyrGenPolyFamily`, `not_inMonotoneNCLevel_pyrGenPolyFamily`, `monotone_p_not_subseteq_monotone_nc`, `monotone_nl_strict_subset_monotone_p`, `monotone_vs_nonmonotone_nc_barrier_atlas` | L380--468, L570--810 | `[propext, Classical.choice, Quot.sound]` |
| Non-monotone KW depth/leaf-count dualities & Spira `NC^1` | `KRWBlockCompositionCore.lean` | `kw_nonmonotone_depth_iff`, `kw_nonmonotone_leafCount_iff`, `inNC1_implies_deMorgan_log_depth`, `spira_deMorgan_balance`, `deMorganDepth_le_spira_log_leafSize`, `polyLeafSizeFn_implies_inNC1`, `polyLeafSize_implies_inNC1` | L1107--1173, L1347, L1582--1711 | `[propext, Quot.sound]` (`kw_*`), Choice (Spira `InNC1`) |
| Block composition, iterated trees, relation composition | `KRWBlockCompositionCore.lean` | `blockComp`, `iterTreeComp`, `relComp`, `relComp_protocol_compose`, `kw_blockComp_reduces_to_relComp` | L1775--1920, L2068--2110 | `[propext]` (`protocol_compose`), `[propext, Quot.sound]` (`kw_blockComp`) |
| Khrapchenko bound, `parity ⋄ parity`, GMWW `R_g ⋄ U_n` & `U_m ⋄ U_n` | `UniversalRelationKRWLowerBound.lean` | `khrapchenko_leafSize_lb`, `parity_blockComp_additive_depth_lb`, `UnivRel`, `univRel_depth_lb`, `gmww_leafCount_lower_bound`, `kw_comp_univRel_lower_bound`, `exists_hard_deMorgan_leafSize`, `univCompRel_depth_ub`, `univCompRel_depth_lb` | L161, L515, L1174--1218, L1879, L2382--2800 | `[propext, Classical.choice, Quot.sound]` |
| Multiplexor completeness, `InBM_P` target, conditional `P ⊄ NC^1` | `MultiplexorAndKRWToPNotInNC1.lean` | `muxFn`, `muxLanguage_inNC1`, `kw_comp_mux_reduction`, `krwIteratedTarget_in_BM_P`, `KRWConjecture`, `krw_conjecture_implies_superlog_depth`, `krw_conjecture_implies_target_not_inNC1`, `krw_conjecture_implies_P_not_subseteq_NC1`, `krw_conjecture_implies_superpoly_formula_size` | L382, L628, L745, L1292--1306, L1633, L1831--1940 | `[propext, Quot.sound]` (`KRWConjecture`), Choice (theorems) |
| Monotone 0-bit composition vs. non-monotone cancellation barriers | `KRWMonotoneVsNonMonotoneBarrier.lean` | `monoKW_relComp_reduces_to_blockComp`, `monoKW_outer_projection`, `monoKW_inner_projection`, `kw_clique_blockComp_lower_bound`, `strong_kw_comp_reduction_blocked`, `nonmonotone_zeroBit_padding_fails`, `krw_negation_cancellation_barrier`, `KRWFrontierAtlas`, `krw_direct_sum_and_nc1_frontier_atlas` | L273--453, L553--767 | `[propext, Classical.choice, Quot.sound]` |
| Rectangular min-entropy deficiency & predictability calculus | `PredictabilityAndDeficiencyCore.lean` | `HasDeficiencyAtMost`, `HasRectDeficiencyAtMost`, `hasDeficiencyAtMost_iff_rat_density`, `exists_leafRect_depth_deficiency`, `commProtocol_depth_ge_of_rectangle_density`, `balanced_bit_unpredictable_of_deficiency`, `coord_subset_determined_deficiency_lb`, `conditioning_reduces_deficiency_of_predictable_block`, `product_domain_deficiency_subadditive` | L135, L202, L226, L629, L851, L957, L978, L1256, L1304 | `[propext, Quot.sound]` (`Has*Deficiency*`), Choice (theorems) |
| Monotone leaf-count KW duality, Spira balancing, & unpredictable block fixing | `SemiMonotoneKRWComposition.lean` | `kw_monotone_leafCount_iff`, `kw_min_leafCount_eq_monoLeafSize`, `mono_spira_balance`, `monoDepth_le_spira_log_leafSize`, `exists_unpredictable_block_fixing` | L546, L571, L790, L817, L1054 | `[propext, Classical.choice, Quot.sound]` |
| Semi-monotone `mKW(f) ⋄ U_k` upper/lower bounds (`CLIQUE`, `PyrGen`) & deficiency GMWW | `SemiMonotoneKRWComposition.lean` | `semiMonoUnivRel`, `SolvesSemiMonoUniv`, `semiMonoUniv_upper_bound`, `semiMono_gmww_leafCount_lower_bound`, `semiMono_gmww_depth_lower_bound`, `semiMono_clique_univRel_depth_lb`, `semiMono_pyrGen_univRel_depth_lb`, `gmww_deficiency_leafCount_lb`, `gmww_deficiency_depth_lb` | L1202, L1211, L1458, L2689, L2754, L2785, L2818, L2869, L2938 | `[propext, Classical.choice, Quot.sound]` |
| Arbitrary outer `f` with `PARITY_k` & sharp `OR_2 ⋄ XOR_2` bounds | `SemiMonotoneKRWComposition.lean` | `khrapchenko_blockComp_parity_leafSize_lb`, `khrapchenko_blockComp_parity_depth_lb`, `or2_xor2_khrapchenko_sharp_lb` | L3194, L3231, L3259 | `[propext, Classical.choice, Quot.sound]` |
| Dinur--Meir abstract `TopDownPotential` & weighted Khrapchenko | `DinurMeirTopDownFormulaDepth.lean` | `TopDownPotential`, `topDown_sum_leafRects_le`, `dinur_meir_top_down_leafSize_lb`, `dinur_meir_top_down_depth_lb`, `dinur_meir_depth_shrinkage_lb`, `weightedKhrapchenkoTopDown` (NC), `khrapchenkoTopDownPotential` (NC), `topDown_khrapchenko_formula_depth_lb` | L69, L106, L141, L162, L174, L353, L604, L664 | `[propext, Classical.choice, Quot.sound]` |
| Arbitrary-`(f, g)` compositional Khrapchenko, variable restriction, & noise-resilient parity | `DinurMeirTopDownFormulaDepth.lean` | `khrapchenkoPotential_blockComp_ge`, `khrapchenko_blockComp_leafSize_lb`, `khrapchenko_blockComp_depth_lb`, `exists_var_restrict_shrink`, `blockComp_parity_noise_resilient_lb` | L1368, L1475, L1492, L1761, L1888 | `[propext, Classical.choice, Quot.sound]` |
| Grand 5-pillar formula-depth horizon atlas & dichotomy corollary | `KRWFormulaDepthHorizonAtlas.lean` | `MonotoneVsNonMonotoneKWHorizon`, `GMWWSemiMonotoneCompositionPackage`, `TopDownKRWFormulaComplexityPackage`, `KRWGMWWHorizonAtlas`, `krw_gmww_monotone_depth_horizon_atlas`, `monotone_vs_nonmonotone_composition_dichotomy` | L99, L205, L369, L476, L506, L523 | `[propext, Classical.choice, Quot.sound]` |
