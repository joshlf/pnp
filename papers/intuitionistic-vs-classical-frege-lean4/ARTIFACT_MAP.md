# Artifact Map: Intuitionistic vs. Classical Propositional Proof Complexity in Lean 4

- **Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, commit `8960d71`; `pnp-public` mirror `b1727da`)
- **Upstream Imported Modules (not authored in this package):**
  - `PNP.ExtendedAndSubstitutionFregeCore` (`PForm`)
  - `PNP.BoundedDepthFregeAndInterpolation` (`MonotoneCircuit`, `Assignment`, `FiniteSearch`)
  - `PNP.MonotoneKWAndRazborovBarrier` (`SeparatesCliqueColoring`, `razborov_alon_boppana_exp_bound`)
  - `PNP.BussFregePHPCountingCore` (`AC02Formula`, `AC0Sequent`, `CNF`, `FregeDerivation`, `FregeRefutation`, `phpCNF`)
  - `PNP.BussFregePHPPolyProof` (polynomial `FregeRefutation (phpCNF m)`)

## 1. Module Inventory Summary

| # | Module (`PNP/*.lean`) | LoC | Public Decls | Choice-Free (Pub.) | Public Noncomp. | Explicit Source Decls (Thms) | Raw `.olean` Consts | Docstrings (Pub.) |
|---|---|---|---|---|---|---|---|---|
| 1 | `ImplicationalNaturalDeductionCore` | 3,498 | 283 | 273 | 0 | 195 (107) | 1,089 | 148 |
| 2 | `IntuitionisticFregeAndExtCore` | 2,234 | 191 | 183 | 0 | 88 (43) | 747 | 59 |
| 3 | `DisjunctionFreeMonotoneInterpolation` | 3,346 | 50 | 36 | 0 | 105 (74) | 519 | 35 |
| 4 | `IntuitionisticFregeLowerBounds` | 2,070 | 50 | 20 | 0 (`1` priv `cliqueVal`) | 93 (62) | 384 | 49 |
| 5 | `ClassicalFregeCore` | 2,186 | 133 | 85 | 0 | 114 (71) | 513 | 97 |
| 6 | `ClassicalFregeAndBussTranslation` | 2,634 | 124 | 65 | 0 | 173 (111) | 1,020 | 113 |
| 7 | `IntuitionisticVsClassicalFregeSeparation` | 2,198 | 9 | 4 | 0 | 44 (32) | 521 | 8 |
| **Total** | **7 Modules** | **18,166** | **840** | **666 (79.3%)** | **0 (`1` priv total)** | **812 (500)** | **4,793** | **509** |

All `4,793` `.olean` constants (including `2,271` `_private` declarations and compiler auxiliaries) depend exclusively on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` with `0` `sorryAx` and `0` custom axioms.

## 2. Claim-to-Declaration Correspondence (`PNP.IntuitionisticFrege.*`)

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
| Sec. 5 (Classical Upper Bound) | `phpMatIPC`, `cliqueColorImp_classicalFrege_poly_proof` (`≤ 2^260 (n+k+2)^80`) | `IntuitionisticVsClassicalFregeSeparation` | 299–314, 2028–2043 | `[propext, Classical.choice, Quot.sound]` |
| Sec. 5 (Refutations & Synthesis) | `no_polysize_ipcFrege_proofs_for_ipcImp_tautologies`, `no_polysize_ipcEF_line_proofs_for_ipcImp_tautologies`, `ipcFrege_strictly_p_dominated_by_classicalFrege`, `excluded_middle_exponential_speedup_atlas` | `IntuitionisticVsClassicalFregeSeparation` | 2047–2196 | `[propext, Classical.choice, Quot.sound]` |
