# Artifact Map for Intuitionistic, Normal Modal, and Classical Propositional Proof Complexity in Lean 4

> *Authored by an AI agent acting on joshlf's behalf.*

- **Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, audited public commit `63f350b`)
- **Upstream Imported Modules (not authored in this package):**
  - `PNP.ExtendedAndSubstitutionFregeCore` (`PForm`)
  - `PNP.BoundedDepthFregeAndInterpolation` (`MonotoneCircuit`, `Assignment`, `FiniteSearch`)
  - `PNP.MonotoneKWAndRazborovBarrier` (`SeparatesCliqueColoring`, `razborov_alon_boppana_exp_bound`)
  - `PNP.BussFregePHPCountingCore` (`AC02Formula`, `AC0Sequent`, `CNF`, `FregeDerivation`, `FregeRefutation`, `phpCNF`)
  - `PNP.BussFregePHPPolyProof` (polynomial `FregeRefutation (phpCNF m)`)
  - `PNP.BonetPitassiRazFregeBarrier` (`DiffieHellmanBitHardness`, `feasible_interpolation_horizon_grand_synthesis`)

## 1. Module Inventory Summary (Lean `v4.34.0`, `63f350b`)

| # | Module (`PNP/*.lean`) | LoC | `.olean` Decls | Exported | `#[]` Zero | Choice-Free | Comp. | NC | `maxHeartbeats` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `ImplicationalNaturalDeductionCore` | 3,498 | 1,089 | 795 | 607 | 1,034 | 1,089 | 0 | `1,600,000` |
| 2 | `IntuitionisticFregeAndExtCore` | 2,233 | 747 | 585 | 414 | 713 | 747 | 0 | default |
| 3 | `DisjunctionFreeMonotoneInterpolation` | 3,346 | 519 | 117 | 189 | 459 | 519 | 0 | default |
| 4 | `IntuitionisticFregeLowerBounds` | 2,070 | 384 | 125 | 70 | 236 | 383 | 1 (priv) | default |
| 5 | `ClassicalFregeCore` | 2,186 | 513 | 408 | 131 | 435 | 513 | 0 | `1,600,000` |
| 6 | `ClassicalFregeAndBussTranslation` | 2,634 | 1,020 | 473 | 97 | 473 | 1,020 | 0 | `1,600,000` |
| 7 | `IntuitionisticVsClassicalFregeSeparation` | 2,019 | 501 | 19 | 30 | 258 | 501 | 0 | default |
| — | **Subtotal (Intuitionistic + Classical, 7 mods)** | **17,986** | **4,773** | **2,522** | **1,538** | **3,608 (75.59%)** | **4,772** | **1** | **3/7** |
| 8 | `ModalFregeCalculiCore` | 1,896 | 865 | 773 | 554 | 824 | 865 | 0 | `1,600,000` |
| 9 | `ModalMonotoneFeasibleInterpolation` | 1,746 | 284 | 67 | 125 | 254 | 284 | 0 | `1,600,000` |
| 10 | `HrubesModalFregeLowerBounds` | 1,795 | 240 | 53 | 40 | 131 | 240 | 0 | default |
| 11 | `NonClassicalFregeFrontierAtlas` | 350 | 5 | 5 | 0 | 0 | 5 | 0 | default |
| — | **Subtotal (Normal Modal Frege, 4 mods)** | **5,787** | **1,394** | **898** | **719** | **1,209 (86.73%)** | **1,394** | **0** | **2/4** |
| **Total** | **11 Modules** | **23,773** | **6,167** | **3,420** | **2,257** | **4,817 (78.11%)** | **6,166 (99.98%)** | **1 (priv)** | **5/11** |

All `6,167` compiled `.olean` declarations depend exclusively on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` with `0` `sorryAx` and `0` custom axioms. Across all `3,420` non-private exported declarations, `2,924` (`85.50%`) are choice-free and `0` are `noncomputable` (`1` private helper `cliqueVal` in `IntuitionisticFregeLowerBounds` is `noncomputable`).

## 2. Claim-to-Declaration Correspondence (`PNP.IntuitionisticFrege.*` & `PNP.Modal.*`)

### Intuitionistic & Classical Stack (Sections 2–5)

| Manuscript Reference | Lean 4 Declaration (`PNP.IntuitionisticFrege.*`) | Module | Lines | Verified Axioms |
|---|---|---|---|---|
| Sec. 2 (Syntax) | `ImpForm`, `IPCForm`, `IPCForm.neg`, `IPCForm.top`, `ImpForm.toIPCForm` | `ImplicationalNaturalDeductionCore` | 66–295, 486–510 | `[propext]` |
| Sec. 2 (Semantics) | `KripkeModel`, `forces`, `forcesImp`, `FinKripkeModel`, `KripkeModel.singleton` | `ImplicationalNaturalDeductionCore` | 542–635 | `[propext]` |
| Sec. 2 (`NM_→`, `NM_→*`) | `NMImpDAG`, `NMImpTree`, `IPCImpAxiom`, `IPCImpFrege` | `ImplicationalNaturalDeductionCore` | 870–885, 1177–1205, 1406–1515 | `[propext]` |
| Sec. 2 (Soundness, Implicational) | `nmImpTree_sound` (`[propext]`), `nmImpDAG_sound`, `ipcImpFrege_sound` | `ImplicationalNaturalDeductionCore` | 1019–1030, 1260–1274, 1567–1577 | `[propext]` / `[propext, Quot.sound]` |
| Sec. 2 (`IPC_→ ≡_p NM_→`, `NM_→*`) | `ipcImpFrege_to_nmImpDAG` (`≤ 9t`), `ipcImpFrege_to_nmImpTree` (`≤ 12t`), `nmImpDAG_to_ipcImpFrege` (`≤ t(100(t+1)^2+10)+6`) | `ImplicationalNaturalDeductionCore` | 2110–2143, 2247–2258, 3468–3496 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 2 (`NM_IPC`, `IPC-Frege`, `IPC-EF`) | `NMIPCDAG`, `IPCAxiom`, `IPCFrege`, `IPCExtDef`, `IPCEF` | `IntuitionisticFregeAndExtCore` | 192–202, 608–727, 1853–1884 | `[propext]` |
| Sec. 2 (Full Soundness) | `ipcFrege_sound` (`[propext, Quot.sound]`), `ipcEF_sound` | `IntuitionisticFregeAndExtCore` | 780–790, 2223–2227 | `[propext, Quot.sound]` / `+ Choice` |
| Sec. 2 (Full Embeddings & Elim.) | `nmImpDAG_to_nmIPCDAG`, `ipcImpFrege_to_ipcFrege`, `ipcFrege_to_nmIPCDAG` (`≤ 11t`), `ipcEF_to_ipcFrege` (`≤ 5t`), `ipcEF_to_nmIPCDAG` (`≤ 55t`) | `IntuitionisticFregeAndExtCore` | 569–603, 997–1018, 1819–1848, 2192–2221 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 3 (`Π`-Closure & Slash) | `ClPiRule`, `nmImpRules`, `nmIPCRules`, `clPiMem`, `clPiCircuit`, `slashedImp`, `slashedIPC` | `DisjunctionFreeMonotoneInterpolation` | 49–65, 343–395, 1116–1127 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 3 (Feasible Disjunction) | `nmIPC_feasible_disjunction` (`≤ 4(t+1)^2` lines) | `DisjunctionFreeMonotoneInterpolation` | 2285–2297 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 3 (Monotone Interpolation) | `nmIPC_monotone_interpolation`, `nmImp_monotone_interpolation`, `ipcImpFrege_monotone_interpolation`, `ipcFrege_monotone_interpolation`, `ipcEF_monotone_interpolation` | `DisjunctionFreeMonotoneInterpolation` | 3038–3268, 3270–3344 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 4 (`Φ_{n, k}` & Clique Val.) | `alphaColoringImp`, `betaCliqueImp`, `cliqueColorImp`, `cliqueColorIPC`, `cliqueVal` (`private noncomputable`), `separatesCliqueColoring_of_interpolator` | `IntuitionisticFregeLowerBounds` | 187–228, 1019–1034, 1147–1159 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 4 (Exp. Lower Bounds) | `nmImp_exponential_line_lower_bound`, `nmImpTree_exponential_lower_bound`, `ipcImpFrege_exponential_lower_bound`, `ipcFrege_exponential_lower_bound`, `ipcEF_exponential_line_lower_bound`, `ipcFrege_emptyCtx_exponential_lower_bound`, `ipcEF_emptyCtx_exponential_lower_bound` | `IntuitionisticFregeLowerBounds` | 1171–1250, 1726–1763 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 4 (Refutations, `NM_→`, `IPC_→`) | `no_polysize_nmImp_proofs_for_ipcImp_tautologies`, `no_polysize_ipcImpFrege_proofs_for_ipcImp_tautologies` | `IntuitionisticFregeLowerBounds` | 1997–2065 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 5 (`Classical-Frege` & `IPC ≤_p CF`) | `ClassicalAxiom`, `ClassicalFrege`, `classicalFrege_sound`, `ipcFrege_to_classicalFrege`, `cfDeduction` | `ClassicalFregeCore` | 37–155, 277–350, 1032–1102 | `cf_sound`: `[propext, Quot.sound]`; `ipc->cf`: `[propext]`; `cfDed`: `+ Choice` |
| Sec. 5 (`PK → Classical-Frege`) | `ac0ToIPC`, `seqToIPC`, `fregeDerivation_to_classicalFrege`, `fregeRefutation_to_classicalFrege_bot` | `ClassicalFregeAndBussTranslation` | 1327–1390, 2547–2631 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 5 (Classical Upper Bound & Separation) | `phpMatIPC`, `cliqueColorImp_classicalFrege_poly_proof`, `no_polysize_ipcFrege_proofs_for_ipcImp_tautologies`, `no_polysize_ipcEF_line_proofs_for_ipcImp_tautologies`, `ipcFrege_strictly_p_dominated_by_classicalFrege`, `excluded_middle_exponential_speedup_atlas` | `IntuitionisticVsClassicalFregeSeparation` | 299–314, 1849–2017 | `[propext, Classical.choice, Quot.sound]` |

### Normal Modal Frege (`K`/`K4`/`S4`/`GL`) & Unified Frontier Stack (Section 6)

| Manuscript Reference | Lean 4 Declaration (`PNP.Modal.*`) | Module | Lines | Verified Axioms |
|---|---|---|---|---|
| Sec. 6.1 (Modal Syntax & Tautology Checker) | `ModalForm`, `dropBox`, `isPropTaut`, `isPropTaut_iff` | `ModalFregeCalculiCore` | 54, 218, 419, 424 | `#[]` (`isPropTaut_iff`) |
| Sec. 6.1 (Modal Calculi & Kripke Soundness) | `FinKripkeModel`, `KripkeModel`, `ModalFrege`, `KFrege`, `K4Frege`, `S4Frege`, `GLFrege`, `{k,k4,s4,gl}Frege_fin_sound`, `{k,k4,s4,gl}Frege_sound` | `ModalFregeCalculiCore` | 574, 731, 1014–1030, 1227–1248, 1369–1389 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 6.1 (Embeddings, De Jongh–Sambin `4`, `dropBox`) | `kFrege_to_k4Frege`, `k4Frege_to_glFrege`, `kFrege_to_glFrege`, `k4Frege_to_s4Frege`, `glPure_derives_four`, `dropBox_sound`, `gl_dropBox_unsound` | `ModalFregeCalculiCore` | 1444–1459, 1488, 1529, 1819 | `[propext]` (embeddings, `gl_dropBox_unsound`) / `+ Choice, Quot.sound` |
| Sec. 6.2 (Modal Monotone Interpolation & Disjunction) | `modalSplitGoal`, `{gl,k4,k}Frege_monotone_interpolation` (`≤ 32(t+1)^3 + 4`), `{gl,k4,k}Frege_feasible_disjunction` (`≤ 6t^2 + 4t + 2`) | `ModalMonotoneFeasibleInterpolation` | 430, 694, 764, 786, 1708–1736 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 6.3 (`modalCliqueColor` & Exponential LBs) | `modalCliqueColor`, `modalCliqueColor_size_le`, `modalCliqueColor_kFrege_provable`, `modalCliqueColor_valid_K`, `{gl,k4,k}Frege_exponential_line_lower_bound`, `no_polysize_{gl,k4,k}Frege_proofs` | `HrubesModalFregeLowerBounds` | 58, 124, 687–758, 831–847 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 6.3 (`dropBox` Classical Speedup & Separation) | `dropBox_modalCliqueColor_classicalFrege_poly_proof`, `modal_vs_classical_frege_separation` | `HrubesModalFregeLowerBounds` | 1526, 1757 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 6.3 (Unified Non-Classical Frontier & BPR Atlas) | `nonclassical_proof_calculus_hierarchy_and_semantics`, `nonclassical_monotone_feasible_interpolation_bridge`, `nonclassical_exponential_lower_bounds_unified`, `classical_collapse_and_bpr_interpolation_horizon`, `hrubes_nonclassical_frege_frontier_grand_atlas` | `NonClassicalFregeFrontierAtlas` | 70, 114, 201, 260, 299 | `[propext, Classical.choice, Quot.sound]` |
