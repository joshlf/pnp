# Artifact Map for `clocked-complexity-barriers`

This document maps every numbered Definition, Theorem, Proposition, and Corollary in `main.tex` one-to-one to the verified Lean 4 source declarations in [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `6bff8b1`, Lean `v4.34.0`).

All 30 primary modules were audited directly via `Lean.collectAxioms` with zero `sorry`s and zero custom axioms (`allowed = [propext, Quot.sound, Classical.choice]`).

---

## Module Cluster Summary (Audited Metrics)

| Cluster (Modules in `PNP/`) | Files | LoC | Total Decls | Exported | `#[]` Zero-Ax | Choice-Free | Choice | Comp. |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `BinarySATCodec{Core,Forward,Reverse,Bridge}` | 4 | 13,561 | 374 | 359 | 91 | 273 | 101 | 374 |
| `UniformOMCollapse{Core,Lattice,}` | 3 | 9,410 | 260 | 247 | 34 | 148 | 112 | 260 |
| `NearMaxCircuitAndLinearBounds` | 1 | 9,498 | 544 | 524 | 260 | 510 | 34 | 544 |
| `UniformEPrMANearMax{VM,Core,Shamir,Check,Kannan,Synth,Bounds}` | 7 | 19,486 | 824 | 790 | 301 | 550 | 274 | 823 |
| `ClockedAlternation{Core,Hierarchy,Evaluators,PureTables,CookLevin,CookLevinCompiler,SelfReduce,Sigma3,Kannan}` | 9 | 30,151 | 711 | 671 | 256 | 523 | 188 | 711 |
| `ClockedGST{RefuterCore,TableauEmitter,ListRefuter,Refuter}` | 4 | 10,718 | 631 | 608 | 302 | 446 | 185 | 631 |
| `MachineAlgebrization{Core,Barrier}` | 2 | 6,961 | 666 | 639 | 313 | 455 | 211 | 664 |
| **Total** | **30** | **99,785** | **4,010** | **3,838** | **1,557** | **2,905** | **1,105** | **4,007** |

All 30 modules have zero references to legacy `InPoly*` abstractions (`AvoidBootstrapSpec` in `NearMaxCircuitAndLinearBounds` is excluded).

---

## Section-by-Section 1-to-1 Declaration Correspondence

### Section 3 --- Binary-Indexed SAT and Uniform Clocked Oblivious Collapse (`OM`)

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 3.1 (`satWordBin` $\leftrightarrow$ `satWord` in `P` and `P/poly`) | `PNP/BinarySATCodecCore.lean`, `PNP/BinarySATCodecBridge.lean` | `satWordBin`, `inP_satWordBin_iff_inP_satWord`, `inPPoly_satWordBin_iff_inPPoly_satWord`, `eight_way_not_inP_binary_sat_equivalence` | L834 / L2984, L2991, L3416 | `[propext, Classical.choice, Quot.sound]` |
| Def. 3.2 (Uniform clocked oblivious hierarchy) | `PNP/UniformOMCollapseCore.lean` | `InBM_ONP`, `InBM_OMA`, `InBM_OM`, `InBM_PH` | L121, L163, L188, L324 | `#[]` |
| Thm. 3.3 (Inclusion lattice, `P/poly` ceiling, & ultimate collapse) | `PNP/UniformOMCollapse.lean` | `uniform_bm_om_inclusion_lattice`, `uniform_bm_ultimate_karp_lipton_collapse_to_OM`, `uniform_bm_om_synthesis` | L3269, L2266, L3451 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 3.4 (Zero-`LEM` constructive window dichotomy) | `PNP/UniformOMCollapse.lean` | `constructive_uniform_bm_om_window_dichotomy` | L3390 | `[propext, Classical.choice, Quot.sound]` |

### Section 4 --- Uniform Clocked `MA/1`, `E^{prMA}`, `Sigma_3^E`, and Kannan Alternation

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Thm. 4.1 (Clocked `MA/1` & `E^{prMA}/1` Santhanam lower bounds) | `PNP/UniformEPrMANearMaxSynth.lean` | `santhanam_inBM_ma_advice1_lower_bound`, `santhanam_inBM_expPrMA_advice1_lower_bound` | L2435, L2453 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.2 (`KannanShamirBMRealizable`, easy-PSPACE `E^{prMA}`, `Sigma_3^E` near-max) | `PNP/UniformEPrMANearMaxSynth.lean`, `PNP/UniformEPrMANearMaxBounds.lean` | `kannanShamirBMRealizable_holds`, `easy_pspace_e_prma_near_max_lower_bound_unconditional`, `diagonalHardLang_inBM_sigma3Exp_near_max`, `b2NearMaxHardLang_inBM_sigma3Exp_near_max`, `uniform_eprma_and_exp_hierarchy_synthesis` | L1797, L1804 / L543, L1493, L2363 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.3 (Conditional `B_2` PRG bootstrapping) | `PNP/UniformEPrMANearMaxBounds.lean` | `AvoidDistinguisherReconstruction`, `near_max_b2_of_firstHard_and_reconstruction` | L2292, L2341 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 4.4 (Clocked alternation hierarchy & constructive Kannan ladder) | `PNP/ClockedAlternationSigma3.lean`, `PNP/ClockedAlternationKannan.lean` | `inBM_sigma3_circuit_lower_bound`, `inBM_s2p_kannan_circuit_lower_bound`, `inBM_o2p_kannan_double_neg_dichotomy`, `constructive_inBM_sigma2_kannan_io`, `constructive_inBM_sigma2_advice1_kannan` | L2182 / L1021, L1009, L2336, L2353 | `[propext, Classical.choice, Quot.sound]` |

### Section 5 --- Clocked `BinaryMachine` Gutfreund--Shaltiel--Ta-Shma SAT Refuters

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 5.1 (Clocked list and single-formula GST refuters) | `PNP/ClockedGSTListRefuter.lean`, `PNP/ClockedGSTRefuter.lean` | `gst_clocked_candidate_list_refuter`, `HasClockedSingleGSTRefuter`, `HasClockedListGSTRefuter` | L2865 / L1337, L1350 | `#[]` / `[propext, Classical.choice, Quot.sound]` |
| Thm. 5.2 (Nine-way `SAT ∉ P` clocked-refuter equivalences) | `PNP/ClockedGSTRefuter.lean` | `singleGSTRefuterProg_infinitely_often`, `not_inP_satWord_iff_clocked_single_gst_refuter`, `not_inP_satWord_iff_clocked_list_gst_refuter`, `upgraded_not_inP_satWord_equivalence` | L1280, L1399, L1421, L1445 | `[propext, Classical.choice, Quot.sound]` |

### Section 6 --- Machine-Grounded Aaronson--Wigderson Algebrization

| Paper Item (`main.tex`) | Lean Module | Lean Declaration | Line | Audited Axioms |
|---|---|---|---:|---|
| Def. 6.1 (Fixed per-length prime MLE and clocked `AlgOracleMachine`) | `PNP/MachineAlgebrizationCore.lean` | `mleExtFixed`, `AlgOracleMachine`, `InAlgP`, `InAlgNP`, `InAlgCoNP`, `InAlgIP`, `InAlgPPoly` | L155, L487, L680, L687, L695, L711, L1217 | `#[]` |
| Thm. 6.2 (Algebrizing collapse & `NP^O`/`coNP^O` separations) | `PNP/MachineAlgebrizationBarrier.lean` | `machine_algebrizing_collapse_np_eq_p`, `machine_algebrizing_separation_np_not_in_ppoly_tilde`, `machine_algebrizing_separation_np_not_in_p_tilde`, `machine_algebrizing_separation_conp_not_in_ppoly_tilde` | L510, L2450, L2485, L2530 | `[propext, Classical.choice, Quot.sound]` |
| Thm. 6.3 (Clocked `AlgOracleMachine` Sumcheck & three-barriers synthesis) | `PNP/MachineAlgebrizationBarrier.lean` | `sumcheck_algOracleMachine_algebrizes`, `machine_three_barriers_grand_synthesis` | L3221, L3421 | `[propext, Classical.choice, Quot.sound]` |
