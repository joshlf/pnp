/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.JancarSima21SimpleDPDACore
import PNP.JancarSima21RamseyPumpingBridge
import PNP.JancarSima21SimpleDCFLTheorem
import PNP.GJLZ24HDPDAAndExpressivenessCore
import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem

/-!
# Simple Deterministic Context-Free Languages & Chomsky–HD–LL Hierarchy Atlas

Unified hierarchy atlas for **Petr Jančar & Jiří Šíma**, *The Simplest Non-Regular Deterministic
Context-Free Language* (*MFCS '21*, `10.4230/LIPIcs.MFCS.2021.63`, `arXiv:2102.10416v1`), bridged
directly with the existing `PNP.GJLZ24` history-deterministic PDA formalization and the
`PNP.BinaryDCFL` deterministic / `LL(k)` / context-free separation modules:

- **Equivalence & reduction layer:** `Lemma 2` (`PartialMealyTTReduces ↔ MealyTTReduces`),
  `DCFL_S` (`MealyTTReduces · L_#`), `GJLZ24.IsDCFL ↔ BinaryDCFL.IsDeterministicContextFree`.
- **Main pumping & universality theorems:** `Theorem 1` (`jancar_sima_thm1` for total JSDPDAs)
  and `Corollary 3` (every non-regular DCFL `≤_tt^A`-computes `L_#` via a `3`-state partial
  Mealy transducer).
- **Strict containment & non-closure hierarchy:**
  `REG ⊊ DCFL_S ⊊ DCFL ⊊ HDCFL ⊆ PDA_CFL`, `DCFL ⊊ CFL`, `⋃_k LL(k) ⊊ DCFL`, positive closure of
  `DCFL_S` (`Prop 4.1`, `Prop 4.3`), and non-closure of `DCFL_S` and `DCFL` under `*`, `∩`, `∪`
  (`Prop 4.4`, with `L1_4_4 ∩ L2_4_4 = L_0n1n0n ∉ CFL ⊇ HDCFL`).
- **Concrete witnesses & negative controls:** `cor3PartialReducer` (`Fin 3`), binary witnesses,
  and non-reducibility of `L_#` to any regular language.
-/

namespace PNP.SimpleDCFLHierarchyAtlas

open PNP.JancarSima21

/-! ## 1. Alphabet Class Aliases & Deterministic/HD/CFG Bridges -/

section Bridges

/-- Regular languages (`Mathlib` DFA-recognizable class `REG`). -/
abbrev IsRegularLang {α : Type} (L : Language α) : Prop :=
  Language.IsRegular L

/-- Simple deterministic context-free languages (`DCFL_S`: `L ≤_tt^A L_#`). -/
abbrev IsSimpleDCFL {α : Type} (L : Language α) : Prop :=
  PNP.JancarSima21.IsDCFLSimple L

/-- Deterministic context-free languages (`GJLZ24.IsDCFL` DPDA model). -/
abbrev IsDeterministicCFL {α : Type} (L : Language α) : Prop :=
  PNP.GJLZ24.IsDCFL L

/-- History-deterministic context-free languages (`GJLZ24.IsHDCFL`). -/
abbrev IsHistoryDetCFL {α : Type} (L : Language α) : Prop :=
  PNP.GJLZ24.IsHDCFL L

/-- Context-free languages recognized by finite-state/stack PDAs (`GJLZ24.IsPDA_CFL`). -/
abbrev IsContextFreePDA {α : Type} (L : Language α) : Prop :=
  PNP.GJLZ24.IsPDA_CFL L

/-- Bridge equating the `GJLZ24` and `BinaryDCFL` deterministic context-free classes
on finite decidable alphabets. -/
theorem gjlz24_dcfl_iff_binary_dcfl {α : Type} [Fintype α] [DecidableEq α] (L : Language α) :
    PNP.GJLZ24.IsDCFL L ↔ PNP.BinaryDCFL.IsDeterministicContextFree L :=
  PNP.JancarSima21.gjlz24_isDCFL_iff_atlasDCFL L

/-- Every simple DCFL is a `BinaryDCFL` deterministic context-free language
(`Proposition 4.2(a)` transported to the `BinaryDCFL` PDA interface). -/
theorem isSimpleDCFL_implies_binary_dcfl {α : Type} [Fintype α] [DecidableEq α] {L : Language α}
    (hL : IsSimpleDCFL L) : PNP.BinaryDCFL.IsDeterministicContextFree L :=
  PNP.JancarSima21.gjlz24_isDCFL_to_atlasDCFL L
    (PNP.JancarSima21.isDCFLSimple_implies_gjlz24_isDCFL hL)

/-- Every `GJLZ24` deterministic context-free language is history-deterministic (`DCFL ⊆ HDCFL`). -/
theorem dcfl_subset_hdcfl {α : Type} [Fintype α] [DecidableEq α] {L : Language α}
    (hL : PNP.GJLZ24.IsDCFL L) : PNP.GJLZ24.IsHDCFL L :=
  PNP.GJLZ24.gjlz24_lemma_3_1_dcfl_subset_hdcfl hL

/-- Every history-deterministic context-free language is context-free (`HDCFL ⊆ PDA_CFL`). -/
theorem hdcfl_subset_pda_cfl {α : Type} {L : Language α}
    (hL : PNP.GJLZ24.IsHDCFL L) : PNP.GJLZ24.IsPDA_CFL L :=
  PNP.GJLZ24.gjlz24_lemma_3_1_hdcfl_subset_cfl hL

/-- Every history-deterministic context-free language over a finite alphabet is Ogden context-free. -/
theorem hdcfl_subset_ogden_cfl {α : Type} [Fintype α] {L : Language α}
    (hL : PNP.GJLZ24.IsHDCFL L) : PNP.Ogden68.IsCFL L :=
  PNP.GJLZ24.isPDA_CFL_imp_ogden_isCFL (PNP.GJLZ24.gjlz24_lemma_3_1_hdcfl_subset_cfl hL)

end Bridges

/-! ## 2. Lemma 2, Theorem 1, and Corollary 3 Universality -/

section UniversalityAndReductions

/-- `Lemma 2` (Jančar–Šíma, MFCS '21): partial and total Mealy truth-table reductions coincide. -/
theorem partial_iff_total_mealyTT {α β : Type} (A : Language α) (B : Language β) :
    PartialMealyTTReduces A B ↔ MealyTTReduces A B :=
  PNP.JancarSima21.partialMealyTTReduces_iff_mealyTTReduces A B

/-- Characterization of `DCFL_S` as languages reducible to `L_#` under both total and partial
Mealy truth-table reductions. -/
theorem simple_dcfl_iff_reduces_to_L_hash {α : Type} (L : Language α) :
    IsSimpleDCFL L ↔ MealyTTReduces L L_hash ∧ PartialMealyTTReduces L L_hash :=
  PNP.JancarSima21.dcflSimple_iff_reduces_L_hash L

/-- `Theorem 1` (Jančar–Šíma, MFCS '21): any non-regular language accepted by a total JSDPDA
admits an ultimately periodic two-block pumping/complement witness `u x^m y v^n z`. -/
theorem thm1_jsdpda_pumping_witness {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (M : JSDPDA Q α Γ) (htot : M.IsTotal) (hbot : M.BotInvariant M.initSym) {L : Language α}
    (hNReg : ¬ L.IsRegular) (hlang : ∀ w : List α, w ∈ M.lang ↔ L w) :
    ∃ (u x y v z : List α) (flip : Bool) (cmp : Cor3Cmp),
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (L (u ++ repeatList m x ++ y ++ repeatList n v ++ z) ↔ (cmp.eval m n ^^ flip) = true) :=
  PNP.JancarSima21.jancar_sima_thm1 M htot hbot hNReg hlang

/-- `Corollary 3` (Jančar–Šíma, MFCS '21) for `GJLZ24.IsDCFL`: every non-regular DCFL computes
`L_#` via a `3`-state partial (and totalized `4`-state) Mealy truth-table reduction. -/
theorem nonregular_gjlz24_dcfl_reduces_L_hash {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hDCFL : PNP.GJLZ24.IsDCFL L) (hNReg : ¬ Language.IsRegular L) :
    PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L :=
  PNP.JancarSima21.cor3_of_gjlz24_isDCFL_not_isRegular hDCFL hNReg

/-- `Corollary 3` (Jančar–Šíma, MFCS '21) for `BinaryDCFL.IsDeterministicContextFree`. -/
theorem nonregular_binary_dcfl_reduces_L_hash {α : Type} [Fintype α] [DecidableEq α]
    {L : Language α} (hDCFL : PNP.BinaryDCFL.IsDeterministicContextFree L)
    (hNReg : ¬ Language.IsRegular L) :
    PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L :=
  PNP.JancarSima21.cor3_of_atlasDCFL_not_isRegular hDCFL hNReg

end UniversalityAndReductions

/-! ## 3. Strict Hierarchy Separations (`REG ⊊ DCFL_S ⊊ DCFL ⊊ HDCFL ⊆ CFL`, `⋃ LL(k) ⊊ DCFL`) -/

section HierarchySeparations

/-- Strict separation `DCFL ⊊ HDCFL`: the `GJLZ24` separation language `langB2` is history-
deterministic (`gjlz24_lemma_4_2`) yet not deterministic (`gjlz24_lemma_4_3` + DCFL complement). -/
theorem langB2_hdcfl_not_dcfl :
    PNP.GJLZ24.IsHDCFL PNP.GJLZ24.langB2 ∧ ¬ PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2 := by
  refine ⟨PNP.GJLZ24.gjlz24_lemma_4_2, fun hdcfl => ?_⟩
  have hcompl : PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2ᶜ :=
    PNP.JancarSima21.gjlz24_isDCFL_compl hdcfl
  have hhdcfl : PNP.GJLZ24.IsHDCFL PNP.GJLZ24.langB2ᶜ :=
    PNP.GJLZ24.gjlz24_lemma_3_1_dcfl_subset_hdcfl hcompl
  exact PNP.GJLZ24.gjlz24_lemma_4_3
    (show PNP.GJLZ24.IsPDA_CFL (fun w => ¬ PNP.GJLZ24.langB2 w) from
      PNP.GJLZ24.gjlz24_lemma_3_1_hdcfl_subset_cfl hhdcfl)

/-- Stronger non-membership for `Proposition 4.4`: `L_0n1n0n = L1_4_4 ∩ L2_4_4` is neither a
PDA context-free language nor history-deterministic context-free. -/
theorem L_0n1n0n_not_isPDA_CFL_and_not_isHDCFL :
    ¬ PNP.GJLZ24.IsPDA_CFL L_0n1n0n ∧ ¬ PNP.GJLZ24.IsHDCFL L_0n1n0n :=
  ⟨fun h => L_0n1n0n_not_ogdenCFL (PNP.GJLZ24.isPDA_CFL_imp_ogden_isCFL h),
    fun h => L_0n1n0n_not_ogdenCFL
      (PNP.GJLZ24.isPDA_CFL_imp_ogden_isCFL (PNP.GJLZ24.gjlz24_lemma_3_1_hdcfl_subset_cfl h))⟩

/-- Master strict language hierarchy combining Jančar–Šíma (`REG ⊊ DCFL_S ⊊ DCFL`), `GJLZ24`
(`DCFL ⊊ HDCFL ⊆ PDA_CFL`), and `BinaryDCFL` (`DCFL ⊊ CFL` and `⋃_k LL(k) ⊊ DCFL`). -/
theorem strict_hierarchy_reg_dcflSimple_dcfl_hdcfl_cfl :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsSimpleDCFL L) ∧
    (IsSimpleDCFL L_hash ∧ ¬ Language.IsRegular L_hash) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsSimpleDCFL L → PNP.GJLZ24.IsDCFL L) ∧
    (PNP.GJLZ24.IsDCFL L_R ∧ ¬ IsSimpleDCFL L_R) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      PNP.GJLZ24.IsDCFL L → PNP.GJLZ24.IsHDCFL L) ∧
    (PNP.GJLZ24.IsHDCFL PNP.GJLZ24.langB2 ∧ ¬ PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2) ∧
    (∀ {α : Type} {L : Language α}, PNP.GJLZ24.IsHDCFL L → PNP.GJLZ24.IsPDA_CFL L) ∧
    (PNP.BinaryDCFL.L_n2n.IsContextFree ∧
      ¬ PNP.BinaryDCFL.IsDeterministicContextFree PNP.BinaryDCFL.L_n2n) ∧
    (∀ m : ℕ, PNP.Knuth65LRkDPDAHelpers.IsDCFL (PNP.BinaryDCFL.L_sep m) ∧
      PNP.Knuth65LRkDPDAHelpers.IsLR1Language (PNP.BinaryDCFL.L_sep m) ∧
      ∀ K : ℕ, ¬ PNP.BinaryDCFL.IsLLkLanguage K (PNP.BinaryDCFL.L_sep m)) :=
  ⟨fun h => prop_4_1_isRegular_implies_isDCFLSimple h,
    ⟨mealyTTReduces_refl L_hash, L_hash_not_isRegular⟩,
    fun h => isDCFLSimple_implies_gjlz24_isDCFL h,
    ⟨L_R_gjlz24_isDCFL, L_R_not_isDCFLSimple⟩,
    fun h => PNP.GJLZ24.gjlz24_lemma_3_1_dcfl_subset_hdcfl h,
    langB2_hdcfl_not_dcfl,
    fun h => PNP.GJLZ24.gjlz24_lemma_3_1_hdcfl_subset_cfl h,
    ⟨PNP.BinaryDCFL.isContextFree_L_n2n, PNP.BinaryDCFL.not_isDeterministicContextFree_L_n2n⟩,
    PNP.BinaryDCFL.union_llk_strict_subset_dcfl⟩

end HierarchySeparations

/-! ## 4. Closure & Non-Closure Summary (`Propositions 4.1–4.4`) -/

section ClosureSummary

/-- `Proposition 4.3` (Jančar–Šíma, MFCS '21): `DCFL_S` is closed under complement and under
intersection and union with regular languages. -/
theorem dcflSimple_positive_closure :
    (∀ {α : Type} {L : Language α}, IsSimpleDCFL L → IsSimpleDCFL Lᶜ) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsSimpleDCFL L → Language.IsRegular R_lang → IsSimpleDCFL (fun w => L w ∧ R_lang w)) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsSimpleDCFL L → Language.IsRegular R_lang → IsSimpleDCFL (L + R_lang)) :=
  ⟨fun h => prop_4_3_compl h, fun hL hR => prop_4_3_inter_regular hL hR,
    fun hL hR => prop_4_3_add_regular hL hR⟩

/-- `Proposition 4.4` (Jančar–Šíma, MFCS '21): neither `DCFL_S` nor `DCFL` is closed under
concatenation, intersection, or union (plus `L_0n1n0n ∉ HDCFL`). -/
theorem dcfl_and_dcflSimple_negative_closure :
    ¬ IsSimpleDCFL L_hash_sq ∧
    (IsSimpleDCFL A_cat_4_4 ∧ IsSimpleDCFL B_cat_4_4 ∧
      ¬ PNP.GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧ ¬ IsSimpleDCFL (A_cat_4_4 * B_cat_4_4)) ∧
    (IsSimpleDCFL L1_4_4 ∧ IsSimpleDCFL L2_4_4 ∧
      ¬ PNP.GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧
      ¬ IsSimpleDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧
      ¬ PNP.GJLZ24.IsHDCFL (fun w => L1_4_4 w ∧ L2_4_4 w)) ∧
    (IsSimpleDCFL L1_4_4ᶜ ∧ IsSimpleDCFL L2_4_4ᶜ ∧
      ¬ PNP.GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ) ∧ ¬ IsSimpleDCFL (L1_4_4ᶜ + L2_4_4ᶜ)) :=
  let h44 := prop_4_4_nonclosure
  let hcat := h44.2.1
  let hinter := h44.2.2.1
  let hunion := h44.2.2.2
  ⟨h44.1.2,
    ⟨hcat.1, hcat.2.1, hcat.2.2.2.2.1, hcat.2.2.2.2.2⟩,
    ⟨hinter.1, hinter.2.1, hinter.2.2.2.2.1, hinter.2.2.2.2.2,
      by rw [L1_4_4_inter_L2_4_4_eq]; exact L_0n1n0n_not_isPDA_CFL_and_not_isHDCFL.2⟩,
    ⟨hunion.1, hunion.2.1, hunion.2.2.2.2.1, hunion.2.2.2.2.2⟩⟩

/-- Combined `Proposition 4.1–4.4` summary exported from `PNP.JancarSima21`. -/
theorem dcfl_and_dcflSimple_prop4_bundle :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsSimpleDCFL L) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsSimpleDCFL L → PNP.GJLZ24.IsDCFL L) ∧
    (PNP.GJLZ24.IsDCFL L_R ∧ ¬ IsSimpleDCFL L_R) ∧
    (∀ {α : Type} {L : Language α}, IsSimpleDCFL L → IsSimpleDCFL Lᶜ) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsSimpleDCFL L → Language.IsRegular R_lang → IsSimpleDCFL (fun w => L w ∧ R_lang w)) ∧
    (∀ {α : Type} {L R_lang : Language α},
      IsSimpleDCFL L → Language.IsRegular R_lang → IsSimpleDCFL (L + R_lang)) ∧
    (¬ IsSimpleDCFL L_hash_sq ∧ ¬ PNP.GJLZ24.IsDCFL (A_cat_4_4 * B_cat_4_4) ∧
      ¬ PNP.GJLZ24.IsDCFL (fun w => L1_4_4 w ∧ L2_4_4 w) ∧ ¬ PNP.GJLZ24.IsDCFL (L1_4_4ᶜ + L2_4_4ᶜ)) :=
  PNP.JancarSima21.prop_4_bundle

end ClosureSummary

/-! ## 5. Concrete Witnesses, Negative Controls, and Unified Atlas Record -/

section AtlasRecord

/-- Concrete `3`-state `Corollary 3` witness together with explicit word membership and
non-membership checks for `L_#`, `L_#^2`, and `L_R`. -/
theorem atlas_concrete_witnesses :
    (MealyTTReduces L_hash L_hash ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (L_hash ([] ++ repeatList m [0] ++ [] ++ repeatList n [1] ++ []) ↔
          (Cor3Cmp.eq.eval m n ^^ false) = true)) ∧
    (L_hash [0, 1] ∧ L_hash [0, 0, 1, 1] ∧ ¬ L_hash [0, 0, 1] ∧
      L_hash_sq [0, 1, 0, 1] ∧ L_R [0, 1, 2, 1, 0]) :=
  ⟨PNP.JancarSima21.cor3_concrete_3state_L_hash_witness, PNP.JancarSima21.concrete_word_witnesses⟩

/-- Negative controls across the hierarchy: `L_#` does not Mealy-TT-reduce to any regular
language, `L_#^2 ∉ DCFL_S`, `L_R ∉ DCFL_S`, `L_0n1n0n ∉ CFL`, and `langB2 ∉ DCFL`. -/
theorem atlas_negative_controls :
    (∀ {β : Type} {R_lang : Language β},
      Language.IsRegular R_lang → ¬ MealyTTReduces L_hash R_lang) ∧
    ¬ IsSimpleDCFL L_hash_sq ∧ ¬ IsSimpleDCFL L_R ∧
    ¬ PNP.Ogden68.IsCFL L_0n1n0n ∧ ¬ PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2 :=
  ⟨fun hR => L_hash_not_reduces_to_regular hR, L_hash_sq_not_isDCFLSimple,
    L_R_not_isDCFLSimple, L_0n1n0n_not_ogdenCFL, langB2_hdcfl_not_dcfl.2⟩

/-- Master hierarchy atlas bundling Jančar–Šíma (`MFCS '21`), `GJLZ24`, and `BinaryDCFL`. -/
structure JancarSima21HierarchyAtlasBundle : Prop where
  -- Scope record for `Lemma 2`, `Theorem 1` / `Corollary 3`, `GJLZ24 ↔ BinaryDCFL`, `Prop 4.1–4.4`.
  jancarSima21 : JancarSima21ScopeRecord
  -- Full strict separation `REG ⊊ DCFL_S ⊊ DCFL ⊊ HDCFL ⊆ PDA_CFL` and `⋃_k LL(k) ⊊ DCFL`.
  strictHierarchy :
    (∀ {α : Type} {L : Language α}, Language.IsRegular L → IsSimpleDCFL L) ∧
    (IsSimpleDCFL L_hash ∧ ¬ Language.IsRegular L_hash) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      IsSimpleDCFL L → PNP.GJLZ24.IsDCFL L) ∧
    (PNP.GJLZ24.IsDCFL L_R ∧ ¬ IsSimpleDCFL L_R) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      PNP.GJLZ24.IsDCFL L → PNP.GJLZ24.IsHDCFL L) ∧
    (PNP.GJLZ24.IsHDCFL PNP.GJLZ24.langB2 ∧ ¬ PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2) ∧
    (∀ {α : Type} {L : Language α}, PNP.GJLZ24.IsHDCFL L → PNP.GJLZ24.IsPDA_CFL L) ∧
    (PNP.BinaryDCFL.L_n2n.IsContextFree ∧
      ¬ PNP.BinaryDCFL.IsDeterministicContextFree PNP.BinaryDCFL.L_n2n) ∧
    (∀ m : ℕ, PNP.Knuth65LRkDPDAHelpers.IsDCFL (PNP.BinaryDCFL.L_sep m) ∧
      PNP.Knuth65LRkDPDAHelpers.IsLR1Language (PNP.BinaryDCFL.L_sep m) ∧
      ∀ K : ℕ, ¬ PNP.BinaryDCFL.IsLLkLanguage K (PNP.BinaryDCFL.L_sep m))
  -- Corollary 3 on `BinaryDCFL.IsDeterministicContextFree`.
  cor3BinaryDCFL :
    ∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α},
      PNP.BinaryDCFL.IsDeterministicContextFree L → ¬ Language.IsRegular L →
        PartialMealyTTReduces L_hash L ∧ MealyTTReduces L_hash L
  -- Concrete `3`-state witness and word separations.
  concreteWitnesses :
    (MealyTTReduces L_hash L_hash ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (L_hash ([] ++ repeatList m [0] ++ [] ++ repeatList n [1] ++ []) ↔
          (Cor3Cmp.eq.eval m n ^^ false) = true)) ∧
    (L_hash [0, 1] ∧ L_hash [0, 0, 1, 1] ∧ ¬ L_hash [0, 0, 1] ∧
      L_hash_sq [0, 1, 0, 1] ∧ L_R [0, 1, 2, 1, 0])
  -- Negative controls across `REG`, `DCFL_S`, `DCFL`, `HDCFL`, and `CFL`.
  negativeControls :
    (∀ {β : Type} {R_lang : Language β},
      Language.IsRegular R_lang → ¬ MealyTTReduces L_hash R_lang) ∧
    ¬ IsSimpleDCFL L_hash_sq ∧ ¬ IsSimpleDCFL L_R ∧
    ¬ PNP.Ogden68.IsCFL L_0n1n0n ∧ ¬ PNP.GJLZ24.IsDCFL PNP.GJLZ24.langB2

/-- Canonical inhabitant proving `JancarSima21HierarchyAtlasBundle`. -/
theorem jancarSima21HierarchyAtlasBundle_witness : JancarSima21HierarchyAtlasBundle :=
  ⟨jancarSima21ScopeRecord_witness,
    strict_hierarchy_reg_dcflSimple_dcfl_hdcfl_cfl,
    fun hDCFL hNReg => nonregular_binary_dcfl_reduces_L_hash hDCFL hNReg,
    atlas_concrete_witnesses,
    atlas_negative_controls⟩

end AtlasRecord

end PNP.SimpleDCFLHierarchyAtlas
