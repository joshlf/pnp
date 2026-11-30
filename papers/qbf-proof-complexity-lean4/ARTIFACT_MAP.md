# Artifact Correspondence Map — Quantified Boolean Formula Proof Complexity, Strategy Extraction, and Quantified Frege in Lean 4

- **Audited Public Snapshot:** `https://github.com/joshlf/pnp` commit `4cf86c8` (Lean `v4.34.0`)
- **Audit Summary (`Lean.collectAxioms`, `Lean.isNoncomputable`):** `26` modules, `68,843` LoC, `13,892` declarations (`3,076` exported, `4,066` `#[]` zero-axiom), `12,216` choice-free (`87.9%`), `13,889/13,892` computable (`99.98%`), `3` `noncomputable` (`PNP.IRMStrategySoundness.extractIRCalcStrategy` plus `2` internal `Decidable` instances `decidable_lqpHasT` and `decidable_lqpHasZStarAndT` in `PNP.QBFExpansionAndLDQResBounds`), `0` `sorry`, `0` custom axioms.

## 1. Core QBF Resolution, Expansion, & Separations (`3` Modules — `8,059` LoC, `1,505` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| Prenex `PCNF` & Skolem–Herbrand game duality | `PCNF`, `evalPCNF`, `UnivStrategy`, `evalPCNF_eq_false_iff_exists_strategy` | [`QBFProofComplexityCore.lean`](../../PNP/QBFProofComplexityCore.lean#L275) (`#L275`, `#L373`, `#L403`, `#L691`) | `#[propext, Quot.sound]` / `#[]` |
| `Q-Res`, `QU-Res`, `∀Exp+Res` & soundness | `QResProof`, `QUResProof`, `qures_sound`, `qres_sound`, `ForallExpResProof` | [`QBFProofComplexityCore.lean`](../../PNP/QBFProofComplexityCore.lean#L769) (`#L769`, `#L785`, `#L1003`, `#L1016`, `#L1099`) | `#[propext, Quot.sound]` |
| `Q-Res` decision list & `∀Exp+Res` DT extraction | `extractQResDecisionList`, `qres_extracts_poly_strategy`, `forallExpRes_extracts_dt_strategy` | [`QBFProofComplexityCore.lean`](../../PNP/QBFProofComplexityCore.lean#L3018) (`#L3018`, `#L3066`, `#L3388`) | `#[propext, Quot.sound]` |
| `AC⁰` strategy & `QParity_n` / `QPrefixParity_n` LBs | `qres_extracts_ac0_strategy`, `Sigma3Split`, `qres_qparity_superpoly_lower_bound`, `forallExpRes_qparity_poly_refutation`, `forallExpRes_qparity_exp_lower_bound` | [`QBFStrategyLowerBounds.lean`](../../PNP/QBFStrategyLowerBounds.lean#L616) (`#L616`, `#L635`, `#L1618`, `#L2051`, `#L2396`) | `#[propext, Classical.choice, Quot.sound]` |
| `Eq_n`, `JMS_n` (`Q-Res ⋈ ∀Exp+Res`), `KBKF_n` (`Q-Res ⊊_p QU-Res`), & synthesis | `qres_eq_exp_lower_bound`, `qres_jms_poly_refutation`, `forallExpRes_jms_exp_lower_bound`, `qres_and_forallExpRes_incomparable`, `qures_kbkf_poly_refutation`, `qres_kbkf_exp_lower_bound`, `splitCNF_interpCircuit_strategy`, `qbf_proof_complexity_synthesis` | [`QBFStrategyAndSeparations.lean`](../../PNP/QBFStrategyAndSeparations.lean#L335) (`#L335`–`#L2147`) | `#[propext, Classical.choice, Quot.sound]` |

## 2. Complete 6-System QBF Resolution–Expansion Lattice (`13` Modules — `32,563` LoC, `3,980` Decls, `3` NC)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms / Comp |
| :--- | :--- | :--- | :--- |
| Balabanov–Jiang `LD-Q-Res`, `Q-Res ≤_p LD-Q-Res`, soundness | `LDQResProof`, `ldQRes_p_simulates_qRes`, `extractLDQResStrategy`, `ldQRes_extracts_winning_strategy`, `ldQRes_sound` | [`LongDistanceQResCore.lean`](../../PNP/LongDistanceQResCore.lean#L164) (`#L164`, `#L714`, `#L1173`, `#L3473`, `#L3486`) | `100.0%` comp |
| `IR-calc`, `IR(M)-calc`, circuit extraction, simulations | `ldQResToCircuit`, `ldQRes_extracts_poly_circuit_strategy`, `IRCalcProof`, `irCalc_p_simulates_forallExpRes`, `irCalc_p_simulates_qRes`, `IRMCalcProof`, `irmCalc_p_simulates_irCalc` | [`IRMCalcCore.lean`](../../PNP/IRMCalcCore.lean#L429) (`#L429`–`#L2872`) + `IRCalcCore`, `IRMStrategyExtraction`, `IRMRoundInv`, `IRMCircuitExtraction` | `100.0%` comp |
| `IR-calc` / `IR(M)-calc` soundness & strategy extraction | `extractIRCalcStrategy` (`noncomputable`), `irmCalc_extracts_winning_strategy`, `irmCalc_sound`, `irCalc_extracts_winning_strategy`, `irCalc_sound` | [`IRMStrategySoundness.lean`](../../PNP/IRMStrategySoundness.lean#L896) (`#L896`–`#L923`) | `extractIRCalcStrategy` is `noncomputable` |
| `LD-Q-Res` `QParity_n` UB vs. `LQParity_n` LB | `ldQRes_qparity_poly_refutation`, `lqparityPCNF`, `irCalc_lqparity_poly_refutation`, `ldQRes_lqparity_exp_lower_bound`, `ldQRes_lqparity_superpoly_lower_bound` | [`QBFExpansionAndLDQResBounds.lean`](../../PNP/QBFExpansionAndLDQResBounds.lean#L1641) (`#L1641`–`#L3001`) | `2` internal `Decidable` `noncomputable` instances |
| `KBKF_n` `LD-Q-Res` UB & `KBKF-lq_n` | `ldQRes_kbkf_poly_refutation`, `kbkflqPCNF`, `qures_kbkflq_poly_refutation` | [`QBFKBKFAndIRCalcBounds.lean`](../../PNP/QBFKBKFAndIRCalcBounds.lean#L996) (`#L996`, `#L1254`, `#L1848`) + `QBFKBKFLqCore` | `100.0%` comp |
| `2^n` `LD-Q-Res` `KBKF-lq_n` LB & `2^n` `IR-calc` `KBKF_n` LB | `ldQRes_kbkflq_exp_lower_bound`, `irCalc_kbkf_exp_lower_bound` | [`QBFKBKFLqLowerBound.lean`](../../PNP/QBFKBKFLqLowerBound.lean#L2335) / [`QBFIRCalcKBKFLowerBound.lean`](../../PNP/QBFIRCalcKBKFLowerBound.lean#L1726) | `#[propext, Classical.choice, Quot.sound]` |
| Full 6-system lattice, strict dominations, & incomparabilities | `irmCalc_kbkf_poly_refutation`, `qbf_six_systems_soundness_and_strategy`, `qbf_six_systems_p_simulations`, `qbf_resolution_expansion_complete_lattice_atlas` | [`QBFLatticeCompleteSeparations.lean`](../../PNP/QBFLatticeCompleteSeparations.lean#L601) (`#L601`–`#L701`) | `#[propext, Classical.choice, Quot.sound]` |

## 3. Line-Based QBF Frege (`C-Frege + ∀-red`) & Genuine Transfer (`7` Modules — `18,132` LoC, `3,131` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| `QTC0FregeProof`, `QAC0FregeProof`, `QFregeProof`, `QEFProof`, soundness, & `AC⁰` strategy | `QTC0FregeProof`, `QAC0FregeProof`, `QEFProof`, `QFregeProof`, `qAC0Frege_sound`, `qEF_sound`, `qAC0Frege_extracts_ac0_strategy` | [`QBFFregeStrategyCore.lean`](../../PNP/QBFFregeStrategyCore.lean#L594) (`#L594`–`#L3385`) | `100.0%` comp |
| Unconditional `AC⁰-Frege + ∀-red ⊊_p TC⁰-Frege + ∀-red` on `QParity_n` | `qac0Frege_qparity_exp_lower_bound`, `qtc0Frege_qparity_poly_refutation`, `qtc0Frege_exponentially_separates_from_qac0Frege` | [`QBFFregeParitySeparation.lean`](../../PNP/QBFFregeParitySeparation.lean#L1777) (`#L1777`, `#L2510`, `#L2820`) + `QBFFregeAC0Compile` | `#[propext, Classical.choice, Quot.sound]` |
| Complete `C-Frege + ∀-red` `p`-simulation hierarchy | `qTC0Frege_p_simulates_in_qFrege`, `qbf_frege_hierarchy_p_simulations` | [`QBFFregeHierarchySim.lean`](../../PNP/QBFFregeHierarchySim.lean#L1802) (`#L1802`, `#L2174`) | `#[propext, Classical.choice, Quot.sound]` |
| Linear-size circuit `∀`-strategy extraction | `extractQEFCircuitStrategy`, `qEF_extracts_circuit_strategy`, `qFrege_extracts_circuit_strategy` | [`QBFFregeCircuitStrategy.lean`](../../PNP/QBFFregeCircuitStrategy.lean#L1886) (`#L1886`, `#L1902`, `#L1928`) | `#[propext, Classical.choice, Quot.sound]` |
| Reverse transfer & exact BBCP dichotomy (`EF + ∀-red`) | `qef_to_strategy_pefDeriv`, `qef_from_circuit_strategy_and_ef`, `qef_superpoly_iff_ef_hard_or_strategy_not_in_ppoly`, `qbf_frege_genuine_transfer_master` | [`QBFFregeReverseTransfer.lean`](../../PNP/QBFFregeReverseTransfer.lean#L2962) / [`QBFFregeGenuineTransfer.lean`](../../PNP/QBFFregeGenuineTransfer.lean#L1247) (`#L1247`, `#L1296`) | `100.0%` comp |

## 4. Quantified Propositional Calculi `G`, `G_i`, & `G_i^*` (`3` Modules — `10,089` LoC, `5,276` Decls, `100.0%` Comp)

| Paper Claim | Lean 4 Declaration | Module & Line | Axioms |
| :--- | :--- | :--- | :--- |
| `QForm`, `G_i^*`, `G_i`, `G` calculi & soundness | `QForm`, `GStarProof`, `GDAGProofBound`, `gStarProof_sound`, `gDagProof_sound` | [`QuantifiedFregeGCore.lean`](../../PNP/QuantifiedFregeGCore.lean#L46) (`#L46`–`#L1917`) | `100.0%` CF `[propext, Quot.sound]` |
| `G_0 ≡_p Frege` & forward `EF ≤_p G_1^*` | `g0_p_equiv_ef_frege`, `g1Star_p_simulates_ef`, `g1Star_p_simulates_efProof` | [`QuantifiedFregeG0AndG1Star.lean`](../../PNP/QuantifiedFregeG0AndG1Star.lean#L1779) (`#L1779`, `#L2116`, `#L2147`) | `#[propext, Classical.choice, Quot.sound]` |
| `G_1^* ≡_p EF`, `S¹₂`/`T¹₂` translations, & grand synthesis | `g1Star_p_equiv_ef`, `s12_translates_to_g1Star_and_ef`, `t12_translates_to_g1_and_g2Star`, `g_hierarchy_and_bounded_arith_synthesis` | [`QuantifiedFregeGEquiv.lean`](../../PNP/QuantifiedFregeGEquiv.lean#L2635) (`#L2635`, `#L3006`, `#L3151`, `#L3229`) | `100.0%` comp |
