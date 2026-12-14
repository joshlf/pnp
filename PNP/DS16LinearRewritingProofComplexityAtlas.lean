/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DS16LinearRewritingMintermsCore
import PNP.DS16LinearTerminationAndCoNPCore
import PNP.DS16MedialCanonicityAndBoundsTheorem

/-!
# Linear Rewriting Systems for Boolean Logic — Proof Complexity Atlas (Das–Straßburger 2016)

Master atlas (`0` direct `import Mathlib.*`) completing and unifying our `0`-black-box
formalization of Sections 1–7 and 9 (explicitly excluding Section 8 atomic flows) of:

- Anupam Das and Lutz Straßburger, *On linear rewriting systems for Boolean logic and some
  applications to proof theory*, *LMCS* 12(4:9):1–27, 2016 (`doi:10.2168/LMCS-12(4:9)2016`,
  `arXiv:1610.08772`; conference version *RTA 2015*, `doi:10.4230/LIPIcs.RTA.2015.127`),
- companion trivialisation, supermix, and 10-variable non-`MS`-derivability results from
  Anupam Das, *Rewriting with Linear Inferences in Propositional Logic*, *RTA 2013*,
  `doi:10.4230/LIPIcs.RTA.2013.158`.

## Contents

1. **Section 1:** `10`-variable non-switch and non-`MS` witnesses (`ds16_eq1_7_properties`,
   `ds16_eq1_7_not_switch_derivable`, `das13_thm31_not_ms_derivable`).
2. **Section 2:** Graph-theoretic entailment beyond `P_4`-free webs (DS16 Section 9:
   `ds16_prop9_1`, `graphEntails_sound_on_terms`, `ds16_rem9_2_p4_disjoint_maxcliques`, and
   `ds16_sec9_andEntails_ne_orEntails` separating `→_∧` from `→_∨` on `P_5` vs `C_5`).
3. **Section 3:** Master atlas theorems (`ds16_linear_rewriting_master_atlas` and
   `ds16_published_errata_and_repairs_atlas` recording all six caught errata `[DS16-E1..E6]`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DS16LinearRewriting

open PNP.DeepInference
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems

/-! ## Section 1: Switch / `MS` Modulo `AC` and `10`-Variable Witnesses (DS16 Eq. (1.7) & Das 2013 Thm. 31) -/

/-- A single constant-free binary `switch` step modulo `AC`:
`s =_{AC} C[a ∧ (b ∨ c)] →_s C[(a ∧ b) ∨ c] =_{AC} t`. -/
inductive SwitchStepAC : LTerm → LTerm → Prop where
  | mk (C : LCtx) (a b c s t : LTerm) :
      ACEq s (C.fill (.and a (.or b c))) →
      ACEq (C.fill (.or (.and a b) c)) t →
      SwitchStepAC s t

/-- Multi-step derivation in `switch` modulo `AC` (`s →*_s t`). -/
inductive SwitchDerivAC : LTerm → LTerm → Prop where
  | ofAC {s t : LTerm} : ACEq s t → SwitchDerivAC s t
  | step {s u t : LTerm} : SwitchStepAC s u → SwitchDerivAC u t → SwitchDerivAC s t

/-- A single step in `{switch, medial}` modulo `AC`. -/
def MSStepAC (s t : LTerm) : Prop := SwitchStepAC s t ∨ MedialStepAC s t

/-- Multi-step derivation in `MS = {switch, medial}` modulo `AC` (`s →*_{s,m} t`). -/
inductive MSDerivAC : LTerm → LTerm → Prop where
  | ofAC {s t : LTerm} : ACEq s t → MSDerivAC s t
  | step {s u t : LTerm} : MSStepAC s u → MSDerivAC u t → MSDerivAC s t

/-- Every `SwitchStepAC` preserves `vars` and is semantically sound (`FnLe`). -/
theorem SwitchStepAC.sound {s t : LTerm} (h : SwitchStepAC s t) :
    s.vars = t.vars ∧ (∀ Y, s.evalSet Y = true → t.evalSet Y = true) := by
  cases h with
  | mk C a b c _ _ hl hr =>
      have hv_sub : (LTerm.and a (.or b c)).vars = (LTerm.or (.and a b) c).vars := by
        ext x; simp only [LTerm.vars, Finset.mem_union]; tauto
      refine ⟨hl.vars_eq.trans ((LCtx.fill_replace_vars_linear C hv_sub).1.trans hr.vars_eq),
        fun Y hsY => ?_⟩
      rw [← hr.evalSet_eq]
      refine LCtx.evalSet_fill_mono C (fun hsub => ?_) (hl.evalSet_eq Y ▸ hsY)
      simp only [LTerm.evalSet_and, LTerm.evalSet_or, Bool.and_eq_true, Bool.or_eq_true] at hsub ⊢
      tauto

/-- Every `SwitchDerivAC` preserves `vars` and is semantically sound (`FnLe`). -/
theorem SwitchDerivAC.sound {s t : LTerm} (h : SwitchDerivAC s t) :
    s.vars = t.vars ∧ FnLe s.vars s.evalSet t.evalSet := by
  induction h with
  | ofAC hac => exact ⟨hac.vars_eq, fun Y _ hY => hac.evalSet_eq Y ▸ hY⟩
  | step hs _ ih =>
      have ⟨hv1, he1⟩ := hs.sound
      exact ⟨hv1.trans ih.1, fun Y hY h1 => ih.2 Y (hv1 ▸ hY) (he1 Y h1)⟩

/-- Every `MSDerivAC` preserves `vars` and is semantically sound (`FnLe`). -/
theorem MSDerivAC.sound {s t : LTerm} (h : MSDerivAC s t) :
    s.vars = t.vars ∧ FnLe s.vars s.evalSet t.evalSet := by
  induction h with
  | ofAC hac => exact ⟨hac.vars_eq, fun Y _ hY => hac.evalSet_eq Y ▸ hY⟩
  | step hs _ ih =>
      rcases hs with hsw | hmed
      · have ⟨hv1, he1⟩ := hsw.sound
        exact ⟨hv1.trans ih.1, fun Y hY h1 => ih.2 Y (hv1 ▸ hY) (he1 Y h1)⟩
      · have ⟨hv1, _, he1, _, _, _⟩ := hmed.props
        exact ⟨hv1.trans ih.1, fun Y hY h1 => ih.2 Y (hv1 ▸ hY) (he1 Y h1)⟩

/-- Extract the LAST `MSStepAC` of any non-`ACEq` `MSDerivAC`. -/
theorem MSDerivAC.last_step {s t : LTerm} (h : MSDerivAC s t) (hne : ¬ ACEq s t) :
    ∃ u : LTerm, FnLe s.vars s.evalSet u.evalSet ∧ u.vars = t.vars ∧ MSStepAC u t := by
  induction h with
  | ofAC hac => exact (hne hac).elim
  | step hs hrest ih =>
      rename_i a b c
      by_cases hbc : ACEq b c
      · refine ⟨a, fun _ _ h => h, ?_, ?_⟩
        · rcases hs with hsw | hmed
          · exact hsw.sound.1.trans hbc.vars_eq
          · exact hmed.props.1.trans hbc.vars_eq
        · rcases hs with hsw | hmed
          · left; cases hsw with | mk C x y z _ _ hl hr => exact .mk C x y z _ _ hl (.trans hr hbc)
          · right; exact hmed.ofAC_right hbc
      · obtain ⟨u, hbu, huv, hst⟩ := ih hbc
        have ⟨hv1, hle1⟩ : a.vars = b.vars ∧ FnLe a.vars a.evalSet b.evalSet := by
          rcases hs with hsw | hmed
          · exact ⟨hsw.sound.1, fun Y _ h => hsw.sound.2 Y h⟩
          · exact ⟨hmed.props.1, fun Y _ h => hmed.props.2.2.1 Y h⟩
        exact ⟨u, fun Y hY h1 => hbu Y (hv1 ▸ hY) (hle1 Y hY h1), huv, hst⟩

/-- Left-hand side of DS16 Eq. (1.7) and Das 2013 Theorem 31 (`10` variables `{0..9}`). -/
def ds16Eq17LHS : LTerm :=
  .and (.or (.var 0) (.and (.var 1) (.var 2)))
       (.and (.or (.and (.var 3) (.var 4)) (.and (.var 5) (.var 6)))
             (.or (.and (.var 7) (.var 8)) (.var 9)))

/-- Right-hand side of DS16 Eq. (1.7) (`10` variables `{0..9}`): satisfies `(*)` while `#_∧`
drops from `6` to `4`. -/
def ds16Eq17RHS : LTerm :=
  .or (.and (.var 0) (.or (.var 3) (.var 7)))
      (.or (.and (.var 4) (.var 8))
           (.or (.and (.var 2) (.var 6))
                (.and (.or (.var 1) (.var 5)) (.var 9))))

/-- Right-hand side of Das 2013 Theorem 31 (`10` variables `{0..9}`): sound, nontrivial, and
underivable in `MS = {switch, medial}` modulo `AC`. -/
def das13Thm31RHS : LTerm :=
  .or (.and (.or (.var 3) (.var 7)) (.or (.var 0) (.and (.var 4) (.var 8))))
      (.and (.or (.var 1) (.var 5)) (.or (.var 9) (.and (.var 2) (.var 6))))

/-- Fast truth-table soundness of `ds16Eq17LHS ≤ ds16Eq17RHS` and `ds16Eq17LHS ≤ das13Thm31RHS`. -/
private theorem eq17_thm31_bool_sound :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      ((b0 || (b1 && b2)) && (((b3 && b4) || (b5 && b6)) && ((b7 && b8) || b9))) = true →
      (((b0 && (b3 || b7)) || ((b4 && b8) || ((b2 && b6) || ((b1 || b5) && b9)))) = true ∧
       ((((b3 || b7) && (b0 || (b4 && b8))) || ((b1 || b5) && (b9 || (b2 && b6)))) = true)) := by
  decide

private theorem ds16Eq17LHS_vars : ds16Eq17LHS.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
private theorem ds16Eq17LHS_isLinear : ds16Eq17LHS.IsLinear :=
  (LTerm.isLinearB_eq_true_iff _).mp (by decide)
private theorem das13Thm31RHS_vars : das13Thm31RHS.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
private theorem das13Thm31RHS_isLinear : das13Thm31RHS.IsLinear :=
  (LTerm.isLinearB_eq_true_iff _).mp (by decide)

private theorem switch_vars_eq (a b c : LTerm) :
    (LTerm.and a (.or b c)).vars = (LTerm.or (.and a b) c).vars := by
  ext x; simp only [LTerm.vars, Finset.mem_union]; tauto

private theorem medial_vars_eq (a b c d : LTerm) :
    (LTerm.or (.and a b) (.and c d)).vars = (LTerm.and (.or a c) (.or b d)).vars := by
  ext x; simp only [LTerm.vars, Finset.mem_union]; tauto

private theorem das13Thm31RHS_and_pair :
    ∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
    ∀ y ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
    das13Thm31RHS.andEdge x y →
    (x = 4 ∧ y = 8) ∨ (x = 8 ∧ y = 4) ∨ (x = 2 ∧ y = 6) ∨ (x = 6 ∧ y = 2) ∨
    (x ∈ ({3, 7} : Finset Nat) ∧ y ∈ ({0, 4, 8} : Finset Nat)) ∨
    (x ∈ ({0, 4, 8} : Finset Nat) ∧ y ∈ ({3, 7} : Finset Nat)) ∨
    (x ∈ ({1, 5} : Finset Nat) ∧ y ∈ ({9, 2, 6} : Finset Nat)) ∨
    (x ∈ ({9, 2, 6} : Finset Nat) ∧ y ∈ ({1, 5} : Finset Nat)) := by decide

/-- **DS16 Equation (1.7) Structural Properties:** `ds16Eq17LHS → ds16Eq17RHS` is linear on `10`
variables, sound (`1024/1024`), strictly increasing, nontrivial (`0` trivial variables), satisfies
`(*)` (`W_∨(LHS) ⊆ W_∨(RHS)`), and strictly decreases `#_∧` (`6 → 4`). -/
theorem ds16_eq1_7_properties :
    ds16Eq17LHS.IsLinear ∧ ds16Eq17RHS.IsLinear ∧
    ds16Eq17LHS.vars = ds16Eq17RHS.vars ∧
    FnLt ds16Eq17LHS.vars ds16Eq17LHS.evalSet ds16Eq17RHS.evalSet ∧
    ¬ IsTrivial ds16Eq17LHS ds16Eq17RHS ∧
    (∀ x y, ds16Eq17LHS.orEdge x y → ds16Eq17RHS.orEdge x y) ∧
    ds16Eq17LHS.numAnd = 6 ∧ ds16Eq17RHS.numAnd = 4 := by
  have hvL : ds16Eq17LHS.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := ds16Eq17LHS_vars
  have hvR : ds16Eq17RHS.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  refine ⟨ds16Eq17LHS_isLinear,
    (LTerm.isLinearB_eq_true_iff _).mp (by decide), hvL.trans hvR.symm, ?_, ?_, ?_, rfl, rfl⟩
  · refine ⟨fun Y _ hY => ?_, ⟨{0, 3}, by rw [hvL]; decide, by decide, by decide⟩⟩
    exact (eq17_thm31_bool_sound (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y))
      (decide (3 ∈ Y)) (decide (4 ∈ Y)) (decide (5 ∈ Y)) (decide (6 ∈ Y))
      (decide (7 ∈ Y)) (decide (8 ∈ Y)) (decide (9 ∈ Y))
      (by simpa [ds16Eq17LHS, LTerm.evalSet, LTerm.eval] using hY)).1
  · rintro ⟨x, hx, htr⟩
    rw [hvL] at hx htr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (htr {5, 6, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2, 3, 4, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 5, 6, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 4, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 6, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 5, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 5, 6, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 4, 7} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 4} (by decide) (by decide)) (by decide)
  · intro x y hxy
    have ⟨hx, hy⟩ := LTerm.orEdge_mem_vars hxy
    rw [hvL] at hx hy
    have h : ∀ p ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        ∀ q ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        ds16Eq17LHS.orEdge p q → ds16Eq17RHS.orEdge p q := by decide
    exact h x hx y hy hxy

/-- **DS16 Section 7 Non-Switch-Derivability of Eq. (1.7):** `ds16Eq17LHS → ds16Eq17RHS` satisfies
`(*)` and is nontrivial, yet CANNOT be derived by `switch` modulo `AC` (`¬ SwitchDerivAC`). -/
theorem ds16_eq1_7_not_switch_derivable : ¬ SwitchDerivAC ds16Eq17LHS ds16Eq17RHS := by
  intro hd
  have hne : ¬ ACEq ds16Eq17LHS ds16Eq17RHS := fun hac =>
    absurd (hac.evalSet_eq {0, 3}) (by decide)
  cases hd with
  | ofAC hac => exact hne hac
  | step hsw hrest =>
      rename_i u
      have hle_u : FnLe _ _ ds16Eq17RHS.evalSet := hrest.sound.2
      cases hsw with
      | mk C a b c _ _ hl hr =>
          have hvL : ds16Eq17LHS.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := ds16Eq17LHS_vars
          have hs0L : (C.fill (.and a (.or b c))).IsLinear :=
            (hl.isLinear_iff).mp ds16Eq17LHS_isLinear
          have hs0V : (C.fill (.and a (.or b c))).vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} :=
            hl.vars_eq.symm.trans hvL
          have hsubL := LCtx.isLinear_of_fill C hs0L
          rcases hsubL with ⟨haL, ⟨hbL, hcL, hdbc⟩, hdabc⟩
          -- All `(y, z) ∈ b.vars × c.vars` have `ds16Eq17LHS.orEdge y z`, and `b.vars ∪ c.vars` is a module!
          have hor_bc : ∀ y ∈ b.vars, ∀ z ∈ c.vars, ds16Eq17LHS.orEdge y z := fun y hy z hz => by
            have h1 : (LTerm.and a (.or b c)).orEdge y z := by
              simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq]
              exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hy, hz⟩)))
            exact (LTerm.orEdge_of_acEq hl y z).mpr ((LCtx.edge_of_sub C _ y z).2 h1)
          have hand_a_bc : ∀ x ∈ a.vars, ∀ y ∈ b.vars ∪ c.vars, ds16Eq17LHS.andEdge x y :=
            fun x hx y hy => by
              have h1 : (LTerm.and a (.or b c)).andEdge x y := by
                simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
              exact (LTerm.andEdge_of_acEq hl x y).mpr ((LCtx.edge_of_sub C _ x y).1 h1)
          have hmod_bc : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ b.vars ∪ c.vars →
              (∀ x ∈ b.vars ∪ c.vars, ds16Eq17LHS.andEdge x w) ∨
              (∀ x ∈ b.vars ∪ c.vars, ds16Eq17LHS.orEdge x w) := by
            intro w hw hnw
            have hfill : C.fill (.and a (.or b c)) = (C.comp (.andR a .hole)).fill (.or b c) := by
              rw [LCtx.fill_comp]; rfl
            have hmod := LCtx.fill_sub_module (C.comp (.andR a .hole)) (sub := .or b c) (hfill ▸ hs0L) w
              (hfill ▸ hs0V.symm ▸ hw) hnw
            rcases hmod with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hl x w).mpr (hfill ▸ hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hl x w).mpr (hfill ▸ hO x hx)
          have hmod_abc : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ a.vars ∪ (b.vars ∪ c.vars) →
              (∀ x ∈ a.vars ∪ (b.vars ∪ c.vars), ds16Eq17LHS.andEdge x w) ∨
              (∀ x ∈ a.vars ∪ (b.vars ∪ c.vars), ds16Eq17LHS.orEdge x w) := by
            intro w hw hnw
            have hmod := LCtx.fill_sub_module C hs0L w (hs0V.symm ▸ hw) hnw
            rcases hmod with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hl x w).mpr (hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hl x w).mpr (hO x hx)
          have hsub_all : a.vars ∪ (b.vars ∪ c.vars) ⊆ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) :=
            hs0V ▸ LCtx.subset_fill_vars C (.and a (.or b c))
          -- Helper: refute a concrete `(A, B, C)` via witness `Y` (`C ⊆ Y`, `LHS(Y ∪ A ∪ B ∪ C) = T`, `RHS(Y) = F`)
          have hrefute : ∀ Y : Finset Nat, Y ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              c.vars ⊆ Y →
              ds16Eq17LHS.evalSet (Y ∪ (a.vars ∪ (b.vars ∪ c.vars))) = true →
              ds16Eq17RHS.evalSet Y = false → False := by
            intro Y hYX hcY hLY hRY
            have hc1 : (LTerm.or (.and a b) c).evalSet Y = true := by
              simp [LTerm.evalSet_or, LTerm.evalSet_of_vars_subset hcY]
            have hv_eq : (LTerm.or (.and a b) c).vars = (LTerm.and a (.or b c)).vars :=
              (switch_vars_eq a b c).symm
            have hu1 : u.evalSet Y = true := by
              rw [← hr.evalSet_eq, LCtx.evalSet_fill_replace C hs0L hv_eq Y, hc1]
              simp only [↓reduceIte, ← hl.evalSet_eq]
              exact hLY
            have hvu : u.vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
              rw [← hr.vars_eq, (LCtx.fill_replace_vars_linear C hv_eq.symm).1.symm, hs0V]
            have hR1 := hle_u Y (hvu.symm ▸ hYX) hu1
            rw [hRY] at hR1; cases hR1
          -- Identify `(b.vars, c.vars)` as one of the `6` exact `∨`-splits of `ds16Eq17LHS`!
          have hbc_cases : (b.vars = {0} ∧ c.vars = {1, 2}) ∨ (b.vars = {1, 2} ∧ c.vars = {0}) ∨
              (b.vars = {3, 4} ∧ c.vars = {5, 6}) ∨ (b.vars = {5, 6} ∧ c.vars = {3, 4}) ∨
              (b.vars = {7, 8} ∧ c.vars = {9}) ∨ (b.vars = {9} ∧ c.vars = {7, 8}) := by
            have h_or_pair : ∀ y ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ds16Eq17LHS.orEdge y z →
                (y ∈ ({0} : Finset Nat) ∧ z ∈ ({1, 2} : Finset Nat)) ∨
                (y ∈ ({1, 2} : Finset Nat) ∧ z ∈ ({0} : Finset Nat)) ∨
                (y ∈ ({3, 4} : Finset Nat) ∧ z ∈ ({5, 6} : Finset Nat)) ∨
                (y ∈ ({5, 6} : Finset Nat) ∧ z ∈ ({3, 4} : Finset Nat)) ∨
                (y ∈ ({7, 8} : Finset Nat) ∧ z ∈ ({9} : Finset Nat)) ∨
                (y ∈ ({9} : Finset Nat) ∧ z ∈ ({7, 8} : Finset Nat)) := by decide
            have hlock : ∀ (P Q : Finset Nat),
                P ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} → Q ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
                (∀ p ∈ P, ∀ q ∈ Q, ds16Eq17LHS.orEdge p q) →
                (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ds16Eq17LHS.andEdge p₁ p₂) →
                (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ds16Eq17LHS.andEdge q₁ q₂) →
                (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                  ∀ p ∈ P, ds16Eq17LHS.orEdge p x → x ∈ Q) →
                (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                  ∀ q ∈ Q, ds16Eq17LHS.orEdge q x → x ∈ P) →
                (∃ y ∈ b.vars, y ∈ P) → (∃ z ∈ c.vars, z ∈ Q) →
                b.vars = P ∧ c.vars = Q := by
              intro P Q hPX hQX hPQ hPP hQQ hcloP hcloQ ⟨y₀, hy₀b, hy₀P⟩ ⟨z₀, hz₀c, hz₀Q⟩
              have hbP : b.vars ⊆ P := fun y hy =>
                hcloQ y (hsub_all (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
                  z₀ hz₀Q (LTerm.orEdge_symm (hor_bc y hy z₀ hz₀c))
              have hcQ : c.vars ⊆ Q := fun z hz =>
                hcloP z (hsub_all (Finset.mem_union_right _ (Finset.mem_union_right _ hz)))
                  y₀ hy₀P (hor_bc y₀ hy₀b z hz)
              have hPb : P ⊆ b.vars := fun p hp => by
                by_contra hnp
                have hnp' : p ∉ b.vars ∪ c.vars := by
                  intro hmem; rcases Finset.mem_union.mp hmem with hb' | hc'
                  · exact hnp hb'
                  · have hne : p ≠ y₀ := fun h => hnp (h ▸ hy₀b)
                    have ha := hPP p hp y₀ hy₀P hne
                    have ho := hor_bc y₀ hy₀b p hc'
                    exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                      (hvL.symm ▸ hPX hy₀P) (hvL.symm ▸ hPX hp) hne.symm).mp ho (LTerm.andEdge_symm ha)
                have hne : p ≠ y₀ := fun h => hnp (h ▸ hy₀b)
                rcases hmod_bc p (hPX hp) hnp' with hA | hO
                · have ha := hA z₀ (Finset.mem_union_right _ hz₀c)
                  have ho := hPQ p hp z₀ hz₀Q
                  have hnez : z₀ ≠ p := fun h => LTerm.orEdge_irrefl
                    ((LTerm.isLinearB_eq_true_iff _).mp (by decide)) p (h ▸ ho)
                  exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                    (hvL.symm ▸ hQX hz₀Q) (hvL.symm ▸ hPX hp) hnez).mp (LTerm.orEdge_symm ho) ha
                · have ho := hO y₀ (Finset.mem_union_left _ hy₀b)
                  have ha := hPP y₀ hy₀P p hp hne.symm
                  exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                    (hvL.symm ▸ hPX hy₀P) (hvL.symm ▸ hPX hp) hne.symm).mp ho ha
              have hQc : Q ⊆ c.vars := fun q hq => by
                by_contra hnq
                have hnq' : q ∉ b.vars ∪ c.vars := by
                  intro hmem; rcases Finset.mem_union.mp hmem with hb' | hc'
                  · have hne : q ≠ z₀ := fun h => hnq (h ▸ hz₀c)
                    have ha := hQQ q hq z₀ hz₀Q hne
                    have ho := hor_bc q hb' z₀ hz₀c
                    exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                      (hvL.symm ▸ hQX hq) (hvL.symm ▸ hQX hz₀Q) hne).mp ho ha
                  · exact hnq hc'
                have hne : q ≠ z₀ := fun h => hnq (h ▸ hz₀c)
                rcases hmod_bc q (hQX hq) hnq' with hA | hO
                · have ha := hA y₀ (Finset.mem_union_left _ hy₀b)
                  have ho := hPQ y₀ hy₀P q hq
                  have hney : y₀ ≠ q := fun h => LTerm.orEdge_irrefl
                    ((LTerm.isLinearB_eq_true_iff _).mp (by decide)) q (h ▸ ho)
                  exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                    (hvL.symm ▸ hPX hy₀P) (hvL.symm ▸ hQX hq) hney).mp ho ha
                · have ho := hO z₀ (Finset.mem_union_right _ hz₀c)
                  have ha := hQQ z₀ hz₀Q q hq hne.symm
                  exact (LTerm.orEdge_iff_not_andEdge ((LTerm.isLinearB_eq_true_iff _).mp (by decide))
                    (hvL.symm ▸ hQX hz₀Q) (hvL.symm ▸ hQX hq) hne.symm).mp ho ha
              exact ⟨Finset.Subset.antisymm hbP hPb, Finset.Subset.antisymm hcQ hQc⟩
            obtain ⟨y₀, hy₀⟩ := b.vars_nonempty
            obtain ⟨z₀, hz₀⟩ := c.vars_nonempty
            have hy₀X := hsub_all (Finset.mem_union_right _ (Finset.mem_union_left _ hy₀))
            have hz₀X := hsub_all (Finset.mem_union_right _ (Finset.mem_union_right _ hz₀))
            rcases h_or_pair y₀ hy₀X z₀ hz₀X (hor_bc y₀ hy₀ z₀ hz₀) with
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (hlock {0} {1, 2} (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩)
            · exact Or.inr (Or.inl (hlock {1, 2} {0} (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩))
            · exact Or.inr (Or.inr (Or.inl (hlock {3, 4} {5, 6} (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hlock {5, 6} {3, 4} (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlock {7, 8} {9} (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlock {9} {7, 8} (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) ⟨y₀, hy₀, h1⟩ ⟨z₀, hz₀, h2⟩)))))
          -- Helper: any external component `L_j` touched by `a.vars` is wholly contained in `a.vars`!
          have hswallow : ∀ (Lj : Finset Nat),
              Lj ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              Disjoint Lj (b.vars ∪ c.vars) →
              (∀ w ∈ Lj, ∀ y ∈ b.vars ∪ c.vars, ds16Eq17LHS.andEdge y w) →
              (∀ x ∈ Lj, ∀ w ∈ Lj, ds16Eq17LHS.orEdge x w ∨
                ∃ r ∈ Lj, ds16Eq17LHS.orEdge x r ∧ ds16Eq17LHS.orEdge r w) →
              (∃ x ∈ a.vars, x ∈ Lj) → Lj ⊆ a.vars := by
            intro Lj hLjX hdisj hLj_and hLj_conn ⟨x₀, hx₀a, hx₀L⟩
            have hstep_or : ∀ p ∈ Lj, p ∈ a.vars → ∀ q ∈ Lj, ds16Eq17LHS.orEdge p q → q ∈ a.vars := by
              intro p _ hpa q hqL hpq
              by_contra hnq
              have hnq' : q ∉ a.vars ∪ (b.vars ∪ c.vars) := by
                intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
                · exact hnq h1
                · exact Finset.disjoint_left.mp hdisj hqL h2
              obtain ⟨y₀, hy₀⟩ := b.vars_nonempty
              rcases hmod_abc q (hLjX hqL) hnq' with hA | hO
              · have ha := hA p (Finset.mem_union_left _ hpa)
                have hne : p ≠ q := fun h => LTerm.orEdge_irrefl ds16Eq17LHS_isLinear p (h ▸ hpq)
                exact (LTerm.orEdge_iff_not_andEdge ds16Eq17LHS_isLinear
                  (hvL.symm ▸ hsub_all (Finset.mem_union_left _ hpa)) (hvL.symm ▸ hLjX hqL) hne).mp
                  hpq ha
              · have ho := hO y₀ (Finset.mem_union_right _ (Finset.mem_union_left _ hy₀))
                have ha := hLj_and q hqL y₀ (Finset.mem_union_left _ hy₀)
                have hne : y₀ ≠ q := fun h => Finset.disjoint_left.mp hdisj hqL
                  (h ▸ Finset.mem_union_left _ hy₀)
                exact (LTerm.orEdge_iff_not_andEdge ds16Eq17LHS_isLinear
                  (hvL.symm ▸ hsub_all (Finset.mem_union_right _ (Finset.mem_union_left _ hy₀)))
                  (hvL.symm ▸ hLjX hqL) hne).mp ho ha
            intro w hwL
            rcases hLj_conn x₀ hx₀L w hwL with hor | ⟨r, hrL, h1, h2⟩
            · exact hstep_or x₀ hx₀L hx₀a w hwL hor
            · exact hstep_or r hrL (hstep_or x₀ hx₀L hx₀a r hrL h1) w hwL h2
          -- Helper: given `b.vars ∪ c.vars = Lk` and the other two components `L1, L2`, `a.vars ∈ {L1, L2, L1 ∪ L2}`!
          have ha_split : ∀ (Lk L1 L2 : Finset Nat),
              b.vars ∪ c.vars = Lk →
              L1 ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} → L2 ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) \ Lk = L1 ∪ L2 →
              Disjoint L1 Lk → Disjoint L2 Lk →
              (∀ w ∈ L1, ∀ y ∈ Lk, ds16Eq17LHS.andEdge y w) →
              (∀ w ∈ L2, ∀ y ∈ Lk, ds16Eq17LHS.andEdge y w) →
              (∀ x ∈ L1, ∀ w ∈ L1, ds16Eq17LHS.orEdge x w ∨
                ∃ r ∈ L1, ds16Eq17LHS.orEdge x r ∧ ds16Eq17LHS.orEdge r w) →
              (∀ x ∈ L2, ∀ w ∈ L2, ds16Eq17LHS.orEdge x w ∨
                ∃ r ∈ L2, ds16Eq17LHS.orEdge x r ∧ ds16Eq17LHS.orEdge r w) →
              a.vars = L1 ∨ a.vars = L2 ∨ a.vars = L1 ∪ L2 := by
            intro Lk L1 L2 hLk h1X h2X hcomp hd1 hd2 ha1 ha2 hc1 hc2
            have ha_sub : a.vars ⊆ L1 ∪ L2 := by
              rw [← hcomp]; intro x hx
              exact Finset.mem_sdiff.mpr ⟨hsub_all (Finset.mem_union_left _ hx),
                hLk ▸ Finset.disjoint_left.mp hdabc hx⟩
            by_cases h1 : ∃ x ∈ a.vars, x ∈ L1
            · have hL1a : L1 ⊆ a.vars := hswallow L1 h1X (hLk ▸ hd1) (hLk ▸ ha1) hc1 h1
              by_cases h2 : ∃ x ∈ a.vars, x ∈ L2
              · exact Or.inr (Or.inr (Finset.Subset.antisymm ha_sub
                  (Finset.union_subset hL1a (hswallow L2 h2X (hLk ▸ hd2) (hLk ▸ ha2) hc2 h2))))
              · left; refine Finset.Subset.antisymm (fun x hx => ?_) hL1a
                exact (Finset.mem_union.mp (ha_sub hx)).resolve_right fun hx2 => h2 ⟨x, hx, hx2⟩
            · right; left
              obtain ⟨x₀, hx₀⟩ := a.vars_nonempty
              have hx₀2 : x₀ ∈ L2 := (Finset.mem_union.mp (ha_sub hx₀)).resolve_left fun hx1 => h1 ⟨x₀, hx₀, hx1⟩
              have hL2a : L2 ⊆ a.vars := hswallow L2 h2X (hLk ▸ hd2) (hLk ▸ ha2) hc2 ⟨x₀, hx₀, hx₀2⟩
              refine Finset.Subset.antisymm (fun x hx => ?_) hL2a
              exact (Finset.mem_union.mp (ha_sub hx)).resolve_left fun hx1 => h1 ⟨x, hx, hx1⟩
          -- Refute all `6 × 3 = 18` exact cases!
          rcases hbc_cases with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
          · rcases ha_split {0, 1, 2} {3, 4, 5, 6} {7, 8, 9} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {1, 2, 7, 8} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {1, 2, 3, 4} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {1, 2} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)
          · rcases ha_split {0, 1, 2} {3, 4, 5, 6} {7, 8, 9} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {0, 9} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {0, 5, 6} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {0} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)
          · rcases ha_split {3, 4, 5, 6} {0, 1, 2} {7, 8, 9} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {5, 6, 7, 8} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {0, 5, 6} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {5, 6} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)
          · rcases ha_split {3, 4, 5, 6} {0, 1, 2} {7, 8, 9} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {3, 4, 9} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {1, 2, 3, 4} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {3, 4} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)
          · rcases ha_split {7, 8, 9} {0, 1, 2} {3, 4, 5, 6} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {3, 4, 9} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {0, 9} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {9} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)
          · rcases ha_split {7, 8, 9} {0, 1, 2} {3, 4, 5, 6} (by rw [hb, hc]; decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) with ha | ha | ha
            · exact hrefute {5, 6, 7, 8} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {1, 2, 7, 8} (by decide) (by rw [hc]; decide) (by rw [ha, hb, hc]; decide) (by decide)
            · exact hrefute {7, 8} (by decide) (by rw [hc]) (by rw [ha, hb, hc]; decide) (by decide)

/-- Helper: any linear term whose variable set is an `∧`-clique evaluates to `false` whenever
some variable in `t.vars` is absent from `Y`. -/
private theorem evalSet_eq_false_of_andClique : ∀ {t : LTerm}, t.IsLinear →
    (∀ x ∈ t.vars, ∀ y ∈ t.vars, x ≠ y → t.andEdge x y) →
    ∀ {Y : Finset Nat}, ¬ (t.vars ⊆ Y) → t.evalSet Y = false
  | .var v, _, _, Y, hnsub => by
      have hv : v ∉ Y := fun h => hnsub (Finset.singleton_subset_iff.mpr h)
      simp [LTerm.evalSet_var, hv]
  | .and a b, ⟨haL, hbL, hdisj⟩, hcl, Y, hnsub => by
      have hcla : ∀ x ∈ a.vars, ∀ y ∈ a.vars, x ≠ y → a.andEdge x y := fun x hx y hy hne => by
        have h := hcl x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hne
        simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at h
        rcases h with ((⟨_, hyb⟩ | ⟨hxb, _⟩) | h1) | h2
        · exact (Finset.disjoint_left.mp hdisj hy hyb).elim
        · exact (Finset.disjoint_left.mp hdisj hx hxb).elim
        · exact h1
        · exact (Finset.disjoint_left.mp hdisj hx (LTerm.andEdge_mem_vars h2).1).elim
      have hclb : ∀ x ∈ b.vars, ∀ y ∈ b.vars, x ≠ y → b.andEdge x y := fun x hx y hy hne => by
        have h := hcl x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hne
        simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at h
        rcases h with ((⟨hxa, _⟩ | ⟨_, hya⟩) | h1) | h2
        · exact (Finset.disjoint_right.mp hdisj hx hxa).elim
        · exact (Finset.disjoint_right.mp hdisj hy hya).elim
        · exact (Finset.disjoint_right.mp hdisj hx (LTerm.andEdge_mem_vars h1).1).elim
        · exact h2
      rw [LTerm.vars, Finset.union_subset_iff, not_and_or] at hnsub
      rcases hnsub with hna | hnb
      · simp [LTerm.evalSet_and, evalSet_eq_false_of_andClique haL hcla hna]
      · simp [LTerm.evalSet_and, evalSet_eq_false_of_andClique hbL hclb hnb]
  | .or a b, ⟨haL, hbL, hdisj⟩, hcl, _, _ => by
      exfalso
      obtain ⟨x, hx⟩ := a.vars_nonempty
      obtain ⟨y, hy⟩ := b.vars_nonempty
      have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
      have ha := hcl x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) hne
      have ho : (LTerm.or a b).orEdge x y := by
        simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
      exact (LTerm.orEdge_iff_not_andEdge (t := .or a b) ⟨haL, hbL, hdisj⟩
        (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy) hne).mp ho ha

/-- Pre-computed `das13Thm31RHS` block edge facts for the left (`{0,3,4,7,8}`) and right
(`{1,2,5,6,9}`) halves, keeping `das13_thm31_no_rev_switch` well under default heartbeats. -/
private theorem das13_block_left_facts :
    (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      ∀ s ∈ ({3, 7} : Finset Nat), das13Thm31RHS.andEdge s x → x ∈ ({0, 4, 8} : Finset Nat)) ∧
    (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 0 x → x ∈ ({3, 7} : Finset Nat)) ∧
    (∀ s ∈ ({0, 4, 8} : Finset Nat), ¬ das13Thm31RHS.andEdge s 0) ∧
    (∀ s ∈ ({3, 7} : Finset Nat), das13Thm31RHS.andEdge s 0) ∧
    (∀ p ∈ ({0, 4, 8} : Finset Nat), ∀ q ∈ ({3, 7} : Finset Nat), das13Thm31RHS.andEdge p q) ∧
    (∀ p ∈ ({3, 7} : Finset Nat), ∀ q ∈ ({0, 4, 8} : Finset Nat), das13Thm31RHS.andEdge p q) ∧
    (∀ p₁ ∈ ({0, 4, 8} : Finset Nat), ∀ p₂ ∈ ({0, 4, 8} : Finset Nat), p₁ ≠ p₂ →
      das13Thm31RHS.orEdge p₁ p₂ ∨
        ∃ p₃ ∈ ({0, 4, 8} : Finset Nat),
          das13Thm31RHS.orEdge p₁ p₃ ∧ das13Thm31RHS.orEdge p₃ p₂) ∧
    (∀ q₁ ∈ ({3, 7} : Finset Nat), ∀ q₂ ∈ ({3, 7} : Finset Nat), q₁ ≠ q₂ →
      das13Thm31RHS.orEdge q₁ q₂ ∨
        ∃ q₃ ∈ ({3, 7} : Finset Nat),
          das13Thm31RHS.orEdge q₁ q₃ ∧ das13Thm31RHS.orEdge q₃ q₂) ∧
    (∀ x ∈ ({0, 3, 4, 7, 8} : Finset Nat), ∀ z ∈ ({1, 2, 5, 6, 9} : Finset Nat),
      das13Thm31RHS.orEdge x z) ∧
    (∀ z₁ ∈ ({1, 2, 5, 6, 9} : Finset Nat), ∀ z₂ ∈ ({1, 2, 5, 6, 9} : Finset Nat), z₁ ≠ z₂ →
      das13Thm31RHS.andEdge z₁ z₂ ∨
        ∃ z₃ ∈ ({1, 2, 5, 6, 9} : Finset Nat),
          das13Thm31RHS.andEdge z₁ z₃ ∧ das13Thm31RHS.andEdge z₃ z₂) := by decide

private theorem das13_block_right_facts :
    (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      ∀ s ∈ ({1, 5} : Finset Nat), das13Thm31RHS.andEdge s x → x ∈ ({9, 2, 6} : Finset Nat)) ∧
    (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 9 x → x ∈ ({1, 5} : Finset Nat)) ∧
    (∀ s ∈ ({9, 2, 6} : Finset Nat), ¬ das13Thm31RHS.andEdge s 9) ∧
    (∀ s ∈ ({1, 5} : Finset Nat), das13Thm31RHS.andEdge s 9) ∧
    (∀ p ∈ ({9, 2, 6} : Finset Nat), ∀ q ∈ ({1, 5} : Finset Nat), das13Thm31RHS.andEdge p q) ∧
    (∀ p ∈ ({1, 5} : Finset Nat), ∀ q ∈ ({9, 2, 6} : Finset Nat), das13Thm31RHS.andEdge p q) ∧
    (∀ p₁ ∈ ({9, 2, 6} : Finset Nat), ∀ p₂ ∈ ({9, 2, 6} : Finset Nat), p₁ ≠ p₂ →
      das13Thm31RHS.orEdge p₁ p₂ ∨
        ∃ p₃ ∈ ({9, 2, 6} : Finset Nat),
          das13Thm31RHS.orEdge p₁ p₃ ∧ das13Thm31RHS.orEdge p₃ p₂) ∧
    (∀ q₁ ∈ ({1, 5} : Finset Nat), ∀ q₂ ∈ ({1, 5} : Finset Nat), q₁ ≠ q₂ →
      das13Thm31RHS.orEdge q₁ q₂ ∨
        ∃ q₃ ∈ ({1, 5} : Finset Nat),
          das13Thm31RHS.orEdge q₁ q₃ ∧ das13Thm31RHS.orEdge q₃ q₂) ∧
    (∀ x ∈ ({1, 2, 5, 6, 9} : Finset Nat), ∀ z ∈ ({0, 3, 4, 7, 8} : Finset Nat),
      das13Thm31RHS.orEdge x z) ∧
    (∀ z₁ ∈ ({0, 3, 4, 7, 8} : Finset Nat), ∀ z₂ ∈ ({0, 3, 4, 7, 8} : Finset Nat), z₁ ≠ z₂ →
      das13Thm31RHS.andEdge z₁ z₂ ∨
        ∃ z₃ ∈ ({0, 3, 4, 7, 8} : Finset Nat),
          das13Thm31RHS.andEdge z₁ z₃ ∧ das13Thm31RHS.andEdge z₃ z₂) := by decide

/-- Pre-computed `das13Thm31RHS` edge facts for the four small pairs `(4,8), (8,4), (2,6), (6,2)`. -/
private theorem das13_small_pair_facts :
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge v 8 → v = 4 ∨ v ∈ ({3, 7} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 4 v → v = 8 ∨ v ∈ ({3, 7} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge v 4 → v = 8 ∨ v ∈ ({3, 7} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 8 v → v = 4 ∨ v ∈ ({3, 7} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge v 6 → v = 2 ∨ v ∈ ({1, 5} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 2 v → v = 6 ∨ v ∈ ({1, 5} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge v 2 → v = 6 ∨ v ∈ ({1, 5} : Finset Nat)) ∧
    (∀ v ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
      das13Thm31RHS.andEdge 6 v → v = 2 ∨ v ∈ ({1, 5} : Finset Nat)) ∧
    (das13Thm31RHS.andEdge 4 3 ∧
      ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        das13Thm31RHS.orEdge 4 z → z ≠ 0 → das13Thm31RHS.orEdge z 3) ∧
    (das13Thm31RHS.andEdge 8 3 ∧
      ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        das13Thm31RHS.orEdge 8 z → z ≠ 0 → das13Thm31RHS.orEdge z 3) ∧
    (das13Thm31RHS.andEdge 2 1 ∧
      ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        das13Thm31RHS.orEdge 2 z → z ≠ 9 → das13Thm31RHS.orEdge z 1) ∧
    (das13Thm31RHS.andEdge 6 1 ∧
      ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
        das13Thm31RHS.orEdge 6 z → z ≠ 9 → das13Thm31RHS.orEdge z 1) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Helper (Case 1 of Das 2013 Thm. 31): no valid intermediate term `u ≥ ds16Eq17LHS` can reach
`das13Thm31RHS` by a single reverse `switch` step modulo `AC`. -/
private theorem das13_thm31_no_rev_switch {u : LTerm}
    (hle_u : FnLe ds16Eq17LHS.vars ds16Eq17LHS.evalSet u.evalSet)
    (hsw : SwitchStepAC u das13Thm31RHS) : False := by
  have hvL := ds16Eq17LHS_vars
  have hvR := das13Thm31RHS_vars
  have hRL := das13Thm31RHS_isLinear
  cases hsw with
  | mk C a b c _ _ hl hr =>
          have ht0L : (C.fill (.or (.and a b) c)).IsLinear := (hr.isLinear_iff).mpr hRL
          have ht0V : (C.fill (.or (.and a b) c)).vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} :=
            hr.vars_eq.trans hvR
          have hsubL := LCtx.isLinear_of_fill C ht0L
          rcases hsubL with ⟨⟨haL, hbL, hdab⟩, hcL, hdabc⟩
          have hand_ab : ∀ x ∈ a.vars, ∀ y ∈ b.vars, das13Thm31RHS.andEdge x y := fun x hx y hy => by
            have h1 : (LTerm.or (.and a b) c).andEdge x y := by
              simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq]
              exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, hy⟩)))
            exact (LTerm.andEdge_of_acEq hr x y).mp ((LCtx.edge_of_sub C _ x y).1 h1)
          have hor_abc : ∀ x ∈ a.vars ∪ b.vars, ∀ z ∈ c.vars, das13Thm31RHS.orEdge x z :=
            fun x hx z hz => by
              have h1 : (LTerm.or (.and a b) c).orEdge x z := by
                simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact Or.inl (Or.inl (Or.inl ⟨hx, hz⟩))
              exact (LTerm.orEdge_of_acEq hr x z).mp ((LCtx.edge_of_sub C _ x z).2 h1)
          have hmod_ab : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ a.vars ∪ b.vars →
              (∀ x ∈ a.vars ∪ b.vars, das13Thm31RHS.andEdge x w) ∨
              (∀ x ∈ a.vars ∪ b.vars, das13Thm31RHS.orEdge x w) := by
            intro w hw hnw
            have hfill : C.fill (.or (.and a b) c) = (C.comp (.orL .hole c)).fill (.and a b) := by
              rw [LCtx.fill_comp]; rfl
            rcases LCtx.fill_sub_module (C.comp (.orL .hole c)) (sub := .and a b) (hfill ▸ ht0L) w
                (hfill ▸ ht0V.symm ▸ hw) hnw with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hr x w).mp (hfill ▸ hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hr x w).mp (hfill ▸ hO x hx)
          have hmod_abc : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ (a.vars ∪ b.vars) ∪ c.vars →
              (∀ x ∈ (a.vars ∪ b.vars) ∪ c.vars, das13Thm31RHS.andEdge x w) ∨
              (∀ x ∈ (a.vars ∪ b.vars) ∪ c.vars, das13Thm31RHS.orEdge x w) := by
            intro w hw hnw
            rcases LCtx.fill_sub_module C ht0L w (ht0V.symm ▸ hw) hnw with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hr x w).mp (hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hr x w).mp (hO x hx)
          have hsub_all : (a.vars ∪ b.vars) ∪ c.vars ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} :=
            ht0V ▸ LCtx.subset_fill_vars C (.or (.and a b) c)
          have hrefute : ∀ Y : Finset Nat, Y ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              Disjoint a.vars Y → ds16Eq17LHS.evalSet Y = true →
              das13Thm31RHS.evalSet (Y \ ((a.vars ∪ b.vars) ∪ c.vars)) = false → False := by
            intro Y hYX hdisj hLY hRY
            have ha0 : a.evalSet Y = false := by
              have h1 : a.evalSet Y = a.evalSet ∅ := by
                rw [← LTerm.evalSet_inter_vars a Y, ← LTerm.evalSet_inter_vars a ∅,
                  Finset.inter_comm Y a.vars, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.empty_inter]
              rw [h1]
              have h0 : ∀ t : LTerm, t.evalSet ∅ = false := fun t => by
                induction t with
                | var _ => simp [LTerm.evalSet_var]
                | and p q ihp ihq => simp [LTerm.evalSet_and, ihp, ihq]
                | or p q ihp ihq => simp [LTerm.evalSet_or, ihp, ihq]
              exact h0 a
            have hsub0 : (LTerm.and a (.or b c)).evalSet Y = false := by simp [LTerm.evalSet_and, ha0]
            have hv_eq : (LTerm.and a (.or b c)).vars = (LTerm.or (.and a b) c).vars :=
              switch_vars_eq a b c
            have hu0 : u.evalSet Y = false := by
              rw [hl.evalSet_eq, LCtx.evalSet_fill_replace C ht0L hv_eq Y, hsub0]
              simp only [Bool.false_eq_true, ↓reduceIte, hr.evalSet_eq]
              exact hRY
            have hu1 := hle_u Y (hvL.symm ▸ hYX) hLY
            rw [hu0] at hu1; cases hu1
          -- Identify `(a.vars, b.vars)` as one of the `8` exact `∧`-splits of `das13Thm31RHS`!
          have h_and_pair := das13Thm31RHS_and_pair
          -- Helper: lock `(a.vars, b.vars) = (P, Q)` given `a.vars ⊆ P`, `b.vars ⊆ Q` and `∨`-connectivity
          have hlock_ab : ∀ (P Q : Finset Nat),
              P ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} → Q ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              a.vars ⊆ P → b.vars ⊆ Q →
              (∀ p ∈ P, ∀ q ∈ Q, das13Thm31RHS.andEdge p q) →
              (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → das13Thm31RHS.orEdge p₁ p₂ ∨
                ∃ p₃ ∈ P, das13Thm31RHS.orEdge p₁ p₃ ∧ das13Thm31RHS.orEdge p₃ p₂) →
              (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → das13Thm31RHS.orEdge q₁ q₂ ∨
                ∃ q₃ ∈ Q, das13Thm31RHS.orEdge q₁ q₃ ∧ das13Thm31RHS.orEdge q₃ q₂) →
              (∃ x ∈ a.vars, x ∈ P) → (∃ y ∈ b.vars, y ∈ Q) →
              a.vars = P ∧ b.vars = Q := by
            intro P Q hPX hQX haP hbQ hPQ hPconn hQconn ⟨x₀, hx₀a, hx₀P⟩ ⟨y₀, hy₀b, hy₀Q⟩
            have hstep_P : ∀ p₁ ∈ P, p₁ ∈ a.vars → ∀ p₂ ∈ P, das13Thm31RHS.orEdge p₁ p₂ → p₂ ∈ a.vars := by
              intro p₁ hp₁ h1a p₂ hp₂ ho
              by_contra hnp
              have hnp' : p₂ ∉ a.vars ∪ b.vars := by
                intro hm; rcases Finset.mem_union.mp hm with h | h
                · exact hnp h
                · have hne : p₁ ≠ p₂ := fun he => LTerm.orEdge_irrefl hRL p₁ (he ▸ ho)
                  exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hPX hp₁) (hvR.symm ▸ hPX hp₂) hne).mp
                    ho (hand_ab p₁ h1a p₂ h)
              rcases hmod_ab p₂ (hPX hp₂) hnp' with hA | hO
              · have ha := hA p₁ (Finset.mem_union_left _ h1a)
                have hne : p₁ ≠ p₂ := fun he => LTerm.orEdge_irrefl hRL p₁ (he ▸ ho)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hPX hp₁) (hvR.symm ▸ hPX hp₂) hne).mp ho ha
              · have ho' := hO y₀ (Finset.mem_union_right _ hy₀b)
                have ha := hPQ p₂ hp₂ y₀ hy₀Q
                have hne : y₀ ≠ p₂ := fun he => LTerm.andEdge_irrefl hRL p₂ (he ▸ ha)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hQX hy₀Q) (hvR.symm ▸ hPX hp₂) hne).mp
                  ho' (LTerm.andEdge_symm ha)
            have hstep_Q : ∀ q₁ ∈ Q, q₁ ∈ b.vars → ∀ q₂ ∈ Q, das13Thm31RHS.orEdge q₁ q₂ → q₂ ∈ b.vars := by
              intro q₁ hq₁ h1b q₂ hq₂ ho
              by_contra hnq
              have hnq' : q₂ ∉ a.vars ∪ b.vars := by
                intro hm; rcases Finset.mem_union.mp hm with h | h
                · have hne : q₁ ≠ q₂ := fun he => LTerm.orEdge_irrefl hRL q₁ (he ▸ ho)
                  exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hQX hq₁) (hvR.symm ▸ hQX hq₂) hne).mp
                    ho (LTerm.andEdge_symm (hand_ab q₂ h q₁ h1b))
                · exact hnq h
              rcases hmod_ab q₂ (hQX hq₂) hnq' with hA | hO
              · have ha := hA q₁ (Finset.mem_union_right _ h1b)
                have hne : q₁ ≠ q₂ := fun he => LTerm.orEdge_irrefl hRL q₁ (he ▸ ho)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hQX hq₁) (hvR.symm ▸ hQX hq₂) hne).mp ho ha
              · have ho' := hO x₀ (Finset.mem_union_left _ hx₀a)
                have ha := hPQ x₀ hx₀P q₂ hq₂
                have hne : x₀ ≠ q₂ := fun he => LTerm.andEdge_irrefl hRL q₂ (he ▸ ha)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hPX hx₀P) (hvR.symm ▸ hQX hq₂) hne).mp
                  ho' ha
            have hPa : P ⊆ a.vars := fun p hp => by
              by_cases heq : x₀ = p
              · exact heq ▸ hx₀a
              · rcases hPconn x₀ hx₀P p hp heq with ho | ⟨r, hr, h1, h2⟩
                · exact hstep_P x₀ hx₀P hx₀a p hp ho
                · exact hstep_P r hr (hstep_P x₀ hx₀P hx₀a r hr h1) p hp h2
            have hQb : Q ⊆ b.vars := fun q hq => by
              by_cases heq : y₀ = q
              · exact heq ▸ hy₀b
              · rcases hQconn y₀ hy₀Q q hq heq with ho | ⟨r, hr, h1, h2⟩
                · exact hstep_Q y₀ hy₀Q hy₀b q hq ho
                · exact hstep_Q r hr (hstep_Q y₀ hy₀Q hy₀b r hr h1) q hq h2
            exact ⟨Finset.Subset.antisymm haP hPa, Finset.Subset.antisymm hbQ hQb⟩
          -- Helper: lock `c.vars = R_c` when `a.vars ∪ b.vars = U` and `Rc` is `∧`-connected
          have hlock_c_big : ∀ (U Rc : Finset Nat),
              a.vars ∪ b.vars = U →
              ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) \ U = Rc →
              Rc ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              (∀ x ∈ U, ∀ z ∈ Rc, das13Thm31RHS.orEdge x z) →
              (∀ z₁ ∈ Rc, ∀ z₂ ∈ Rc, z₁ ≠ z₂ → das13Thm31RHS.andEdge z₁ z₂ ∨
                ∃ z₃ ∈ Rc, das13Thm31RHS.andEdge z₁ z₃ ∧ das13Thm31RHS.andEdge z₃ z₂) →
              c.vars = Rc := by
            intro U Rc hU hcomp hRcX hURc hconn
            have hcRc : c.vars ⊆ Rc := by
              rw [← hcomp]; intro z hz
              exact Finset.mem_sdiff.mpr ⟨hsub_all (Finset.mem_union_right _ hz),
                hU ▸ Finset.disjoint_right.mp hdabc hz⟩
            obtain ⟨z₀, hz₀⟩ := c.vars_nonempty
            have hz₀R : z₀ ∈ Rc := hcRc hz₀
            obtain ⟨x₀, hx₀⟩ := a.vars_nonempty
            have hx₀U : x₀ ∈ U := hU ▸ Finset.mem_union_left _ hx₀
            have hstep : ∀ p ∈ Rc, p ∈ c.vars → ∀ q ∈ Rc, das13Thm31RHS.andEdge p q → q ∈ c.vars := by
              intro p hp hpc q hq ha
              by_contra hnq
              have hnq' : q ∉ (a.vars ∪ b.vars) ∪ c.vars := by
                intro hm; rcases Finset.mem_union.mp hm with h | h
                · rw [hU] at h; rw [← hcomp] at hq; exact (Finset.mem_sdiff.mp hq).2 h
                · exact hnq h
              rcases hmod_abc q (hRcX hq) hnq' with hA | hO
              · have ha' := hA x₀ (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀))
                have ho' := hURc x₀ hx₀U q hq
                have hne : x₀ ≠ q := fun he => LTerm.orEdge_irrefl hRL q (he ▸ ho')
                exact (LTerm.orEdge_iff_not_andEdge hRL
                  (hvR.symm ▸ hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀)))
                  (hvR.symm ▸ hRcX hq) hne).mp ho' ha'
              · have ho' := hO p (Finset.mem_union_right _ hpc)
                have hne : p ≠ q := fun he => LTerm.andEdge_irrefl hRL p (he ▸ ha)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hRcX hp) (hvR.symm ▸ hRcX hq) hne).mp
                  ho' ha
            refine Finset.Subset.antisymm hcRc fun z hz => ?_
            by_cases heq : z₀ = z
            · exact heq ▸ hz₀
            · rcases hconn z₀ hz₀R z hz heq with ha | ⟨r, hr, h1, h2⟩
              · exact hstep z₀ hz₀R hz₀ z hz ha
              · exact hstep r hr (hstep z₀ hz₀R hz₀ r hr h1) z hz h2
          -- Helper for small `{4,8}` / `{2,6}` cases: `c.vars` MUST be `{0}` / `{9}`!
          have hlock_c_small : ∀ (p q r sep : Nat),
              a.vars ∪ b.vars = {p, q} → r ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              sep ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              sep ∉ ({p, q} : Finset Nat) →
              das13Thm31RHS.andEdge p sep →
              (∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.orEdge p z → z ≠ r → das13Thm31RHS.orEdge z sep) →
              c.vars = {r} := by
            intro p q r sep hab hrX hsepX hsep_out hpsep hor_sep
            have hsep_nc : sep ∉ c.vars := fun hsc => by
              have ho := hor_abc p (hab ▸ Finset.mem_insert_self p {q}) sep hsc
              have hne : p ≠ sep := fun he => LTerm.andEdge_irrefl hRL p (he ▸ hpsep)
              exact (LTerm.orEdge_iff_not_andEdge hRL
                (hvR.symm ▸ hsub_all (Finset.mem_union_left _ (hab ▸ Finset.mem_insert_self p {q})))
                (hvR.symm ▸ hsepX) hne).mp ho hpsep
            have hsep_not : sep ∉ (a.vars ∪ b.vars) ∪ c.vars := by
              intro hm; rcases Finset.mem_union.mp hm with h | h
              · exact hsep_out (hab ▸ h)
              · exact hsep_nc h
            have hc_sub : c.vars ⊆ {r} := fun z hz => by
              rw [Finset.mem_singleton]
              by_contra hzr
              have hzX := hsub_all (Finset.mem_union_right _ hz)
              have hopz := hor_abc p (hab ▸ Finset.mem_insert_self p {q}) z hz
              have hozs := hor_sep z hzX hopz hzr
              rcases hmod_abc sep hsepX hsep_not with hA | hO
              · have ha := hA z (Finset.mem_union_right _ hz)
                have hne : z ≠ sep := fun he => LTerm.orEdge_irrefl hRL z (he ▸ hozs)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hzX) (hvR.symm ▸ hsepX) hne).mp hozs ha
              · have ho := hO p (Finset.mem_union_left _ (hab ▸ Finset.mem_insert_self p {q}))
                have hne : p ≠ sep := fun he => LTerm.andEdge_irrefl hRL p (he ▸ hpsep)
                exact (LTerm.orEdge_iff_not_andEdge hRL
                  (hvR.symm ▸ hsub_all (Finset.mem_union_left _ (hab ▸ Finset.mem_insert_self p {q})))
                  (hvR.symm ▸ hsepX) hne).mp ho hpsep
            obtain ⟨z₀, hz₀⟩ := c.vars_nonempty
            have heq := Finset.mem_singleton.mp (hc_sub hz₀)
            exact Finset.Subset.antisymm hc_sub (Finset.singleton_subset_iff.mpr (heq ▸ hz₀))
          -- Helper: derive `a.vars ⊆ S3 ∧ b.vars ⊆ S2` (and swapped) using the apex `r0 ∈ S3` via `hmod_ab`
          have hsub_32 : ∀ (S3 S2 : Finset Nat) (r0 : Nat),
              S2 ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} → r0 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ∀ s ∈ S2, das13Thm31RHS.andEdge s x → x ∈ S3) →
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.andEdge r0 x → x ∈ S2) →
              (∀ s ∈ S3, ¬ das13Thm31RHS.andEdge s r0) →
              (∀ s ∈ S2, das13Thm31RHS.andEdge s r0) →
              (∃ x ∈ a.vars, x ∈ S3) → (∃ y ∈ b.vars, y ∈ S2) →
              a.vars ⊆ S3 ∧ b.vars ⊆ S2 := by
            intro S3 S2 r0 hS2X hr0X hS2_and hr0_and hS3_nr0 hS2_r0 ⟨x1, hx1a, hx13⟩ ⟨y1, hy1b, hy12⟩
            have ha3 : a.vars ⊆ S3 := fun x hx =>
              hS2_and x (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) y1 hy12
                (LTerm.andEdge_symm (hand_ab x hx y1 hy1b))
            have hr0_ab : r0 ∈ a.vars ∪ b.vars := by
              by_contra hnr
              rcases hmod_ab r0 hr0X hnr with hA | hO
              · exact hS3_nr0 x1 hx13 (hA x1 (Finset.mem_union_left _ hx1a))
              · have ho := hO y1 (Finset.mem_union_right _ hy1b)
                have ha := hS2_r0 y1 hy12
                have hne : y1 ≠ r0 := fun h => LTerm.andEdge_irrefl hRL r0 (h ▸ ha)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hS2X hy12) (hvR.symm ▸ hr0X) hne).mp ho ha
            have hr0_a : r0 ∈ a.vars := (Finset.mem_union.mp hr0_ab).resolve_right fun hr0b =>
              hS3_nr0 x1 hx13 (hand_ab x1 hx1a r0 hr0b)
            exact ⟨ha3, fun y hy => hr0_and y (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
              (hand_ab r0 hr0_a y hy)⟩
          have hsub_23 : ∀ (S2 S3 : Finset Nat) (r0 : Nat),
              S2 ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} → r0 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ∀ s ∈ S2, das13Thm31RHS.andEdge s x → x ∈ S3) →
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.andEdge r0 x → x ∈ S2) →
              (∀ s ∈ S3, ¬ das13Thm31RHS.andEdge s r0) →
              (∀ s ∈ S2, das13Thm31RHS.andEdge s r0) →
              (∃ x ∈ a.vars, x ∈ S2) → (∃ y ∈ b.vars, y ∈ S3) →
              a.vars ⊆ S2 ∧ b.vars ⊆ S3 := by
            intro S2 S3 r0 hS2X hr0X hS2_and hr0_and hS3_nr0 hS2_r0 ⟨x1, hx1a, hx12⟩ ⟨y1, hy1b, hy13⟩
            have hb3 : b.vars ⊆ S3 := fun y hy =>
              hS2_and y (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy))) x1 hx12
                (hand_ab x1 hx1a y hy)
            have hr0_ab : r0 ∈ a.vars ∪ b.vars := by
              by_contra hnr
              rcases hmod_ab r0 hr0X hnr with hA | hO
              · exact hS3_nr0 y1 hy13 (hA y1 (Finset.mem_union_right _ hy1b))
              · have ho := hO x1 (Finset.mem_union_left _ hx1a)
                have ha := hS2_r0 x1 hx12
                have hne : x1 ≠ r0 := fun h => LTerm.andEdge_irrefl hRL r0 (h ▸ ha)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hS2X hx12) (hvR.symm ▸ hr0X) hne).mp ho ha
            have hr0_b : r0 ∈ b.vars := (Finset.mem_union.mp hr0_ab).resolve_left fun hr0a =>
              hS3_nr0 y1 hy13 (LTerm.andEdge_symm (hand_ab r0 hr0a y1 hy1b))
            exact ⟨fun x hx => hr0_and x (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
              (LTerm.andEdge_symm (hand_ab x hx r0 hr0_b)), hb3⟩
          -- Factored refutations for the `4` large blocks (reusing pre-computed block facts!)
          have hL := das13_block_left_facts
          have hR := das13_block_right_facts
          have href_048_37 : (∃ x ∈ a.vars, x ∈ ({0, 4, 8} : Finset Nat)) →
              (∃ y ∈ b.vars, y ∈ ({3, 7} : Finset Nat)) → False := fun hA hB => by
            have ⟨haS, hbS⟩ := hsub_32 {0, 4, 8} {3, 7} 0 (by decide) (by decide)
              hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hA hB
            have ⟨ha, hb⟩ := hlock_ab {0, 4, 8} {3, 7} (by decide) (by decide) haS hbS
              hL.2.2.2.2.1 hL.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.1 hA hB
            have hc := hlock_c_big {0, 3, 4, 7, 8} {1, 2, 5, 6, 9} (by rw [ha, hb]; decide)
              (by decide) (by decide) hL.2.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.2
            exact hrefute {1, 2, 5, 6, 9} (by decide) (by rw [ha]; decide) (by decide)
              (by rw [ha, hb, hc]; decide)
          have href_37_048 : (∃ x ∈ a.vars, x ∈ ({3, 7} : Finset Nat)) →
              (∃ y ∈ b.vars, y ∈ ({0, 4, 8} : Finset Nat)) → False := fun hA hB => by
            have ⟨haS, hbS⟩ := hsub_23 {3, 7} {0, 4, 8} 0 (by decide) (by decide)
              hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hA hB
            have ⟨ha, hb⟩ := hlock_ab {3, 7} {0, 4, 8} (by decide) (by decide) haS hbS
              hL.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.1 hA hB
            have hc := hlock_c_big {0, 3, 4, 7, 8} {1, 2, 5, 6, 9} (by rw [ha, hb]; decide)
              (by decide) (by decide) hL.2.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.2
            exact hrefute {0, 5, 6, 9} (by decide) (by rw [ha]; decide) (by decide)
              (by rw [ha, hb, hc]; decide)
          have href_15_926 : (∃ x ∈ a.vars, x ∈ ({1, 5} : Finset Nat)) →
              (∃ y ∈ b.vars, y ∈ ({9, 2, 6} : Finset Nat)) → False := fun hA hB => by
            have ⟨haS, hbS⟩ := hsub_23 {1, 5} {9, 2, 6} 9 (by decide) (by decide)
              hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hA hB
            have ⟨ha, hb⟩ := hlock_ab {1, 5} {9, 2, 6} (by decide) (by decide) haS hbS
              hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.1 hA hB
            have hc := hlock_c_big {1, 2, 5, 6, 9} {0, 3, 4, 7, 8} (by rw [ha, hb]; decide)
              (by decide) (by decide) hR.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2
            exact hrefute {0, 3, 4, 7, 8} (by decide) (by rw [ha]; decide) (by decide)
              (by rw [ha, hb, hc]; decide)
          have href_926_15 : (∃ x ∈ a.vars, x ∈ ({9, 2, 6} : Finset Nat)) →
              (∃ y ∈ b.vars, y ∈ ({1, 5} : Finset Nat)) → False := fun hA hB => by
            have ⟨haS, hbS⟩ := hsub_32 {9, 2, 6} {1, 5} 9 (by decide) (by decide)
              hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 hA hB
            have ⟨ha, hb⟩ := hlock_ab {9, 2, 6} {1, 5} (by decide) (by decide) haS hbS
              hR.2.2.2.2.1 hR.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.1 hA hB
            have hc := hlock_c_big {1, 2, 5, 6, 9} {0, 3, 4, 7, 8} (by rw [ha, hb]; decide)
              (by decide) (by decide) hR.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2
            exact hrefute {0, 3, 4, 7, 8} (by decide) (by rw [ha]; decide) (by decide)
              (by rw [ha, hb, hc]; decide)
          have hS := das13_small_pair_facts
          obtain ⟨x₀, hx₀⟩ := a.vars_nonempty
          obtain ⟨y₀, hy₀⟩ := b.vars_nonempty
          have hx₀X := hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀))
          have hy₀X := hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy₀))
          rcases h_and_pair x₀ hx₀X y₀ hy₀X (hand_ab x₀ hx₀ y₀ hy₀) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- `(x₀, y₀) = (4, 8)`
            by_cases hbig : ∃ y ∈ b.vars, y ∈ ({3, 7} : Finset Nat)
            · exact href_048_37 ⟨4, hx₀, by decide⟩ hbig
            · by_cases hbigA : ∃ x ∈ a.vars, x ∈ ({3, 7} : Finset Nat)
              · exact href_37_048 hbigA ⟨8, hy₀, by decide⟩
              · have ha : a.vars = {4} := Finset.Subset.antisymm (fun x hx =>
                  Finset.mem_singleton.mpr ((hS.1 x
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
                    (hand_ab x hx 8 hy₀)).resolve_right fun hm => hbigA ⟨x, hx, hm⟩))
                  (Finset.singleton_subset_iff.mpr hx₀)
                have hb : b.vars = {8} := Finset.Subset.antisymm (fun y hy =>
                  Finset.mem_singleton.mpr ((hS.2.1 y
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
                    (hand_ab 4 hx₀ y hy)).resolve_right fun hm => hbig ⟨y, hy, hm⟩))
                  (Finset.singleton_subset_iff.mpr hy₀)
                have hc := hlock_c_small 4 8 0 3 (by rw [ha, hb]; decide)
                  (by decide) (by decide) (by decide) hS.2.2.2.2.2.2.2.2.1.1 hS.2.2.2.2.2.2.2.2.1.2
                exact hrefute {0, 5, 6, 7, 8} (by decide) (by rw [ha]; decide) (by decide)
                  (by rw [ha, hb, hc]; decide)
          · -- `(x₀, y₀) = (8, 4)`
            by_cases hbig : ∃ y ∈ b.vars, y ∈ ({3, 7} : Finset Nat)
            · exact href_048_37 ⟨8, hx₀, by decide⟩ hbig
            · by_cases hbigA : ∃ x ∈ a.vars, x ∈ ({3, 7} : Finset Nat)
              · exact href_37_048 hbigA ⟨4, hy₀, by decide⟩
              · have ha : a.vars = {8} := Finset.Subset.antisymm (fun x hx =>
                  Finset.mem_singleton.mpr ((hS.2.2.1 x
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
                    (hand_ab x hx 4 hy₀)).resolve_right fun hm => hbigA ⟨x, hx, hm⟩))
                  (Finset.singleton_subset_iff.mpr hx₀)
                have hb : b.vars = {4} := Finset.Subset.antisymm (fun y hy =>
                  Finset.mem_singleton.mpr ((hS.2.2.2.1 y
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
                    (hand_ab 8 hx₀ y hy)).resolve_right fun hm => hbig ⟨y, hy, hm⟩))
                  (Finset.singleton_subset_iff.mpr hy₀)
                have hc := hlock_c_small 8 4 0 3 (by rw [ha, hb]; decide)
                  (by decide) (by decide) (by decide) hS.2.2.2.2.2.2.2.2.2.1.1 hS.2.2.2.2.2.2.2.2.2.1.2
                exact hrefute {0, 3, 4, 9} (by decide) (by rw [ha]; decide) (by decide)
                  (by rw [ha, hb, hc]; decide)
          · -- `(x₀, y₀) = (2, 6)`
            by_cases hbig : ∃ y ∈ b.vars, y ∈ ({1, 5} : Finset Nat)
            · exact href_926_15 ⟨2, hx₀, by decide⟩ hbig
            · by_cases hbigA : ∃ x ∈ a.vars, x ∈ ({1, 5} : Finset Nat)
              · exact href_15_926 hbigA ⟨6, hy₀, by decide⟩
              · have ha : a.vars = {2} := Finset.Subset.antisymm (fun x hx =>
                  Finset.mem_singleton.mpr ((hS.2.2.2.2.1 x
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
                    (hand_ab x hx 6 hy₀)).resolve_right fun hm => hbigA ⟨x, hx, hm⟩))
                  (Finset.singleton_subset_iff.mpr hx₀)
                have hb : b.vars = {6} := Finset.Subset.antisymm (fun y hy =>
                  Finset.mem_singleton.mpr ((hS.2.2.2.2.2.1 y
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
                    (hand_ab 2 hx₀ y hy)).resolve_right fun hm => hbig ⟨y, hy, hm⟩))
                  (Finset.singleton_subset_iff.mpr hy₀)
                have hc := hlock_c_small 2 6 9 1 (by rw [ha, hb]; decide)
                  (by decide) (by decide) (by decide) hS.2.2.2.2.2.2.2.2.2.2.1.1
                  hS.2.2.2.2.2.2.2.2.2.2.1.2
                exact hrefute {0, 5, 6, 9} (by decide) (by rw [ha]; decide) (by decide)
                  (by rw [ha, hb, hc]; decide)
          · -- `(x₀, y₀) = (6, 2)`
            by_cases hbig : ∃ y ∈ b.vars, y ∈ ({1, 5} : Finset Nat)
            · exact href_926_15 ⟨6, hx₀, by decide⟩ hbig
            · by_cases hbigA : ∃ x ∈ a.vars, x ∈ ({1, 5} : Finset Nat)
              · exact href_15_926 hbigA ⟨2, hy₀, by decide⟩
              · have ha : a.vars = {6} := Finset.Subset.antisymm (fun x hx =>
                  Finset.mem_singleton.mpr ((hS.2.2.2.2.2.2.1 x
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
                    (hand_ab x hx 2 hy₀)).resolve_right fun hm => hbigA ⟨x, hx, hm⟩))
                  (Finset.singleton_subset_iff.mpr hx₀)
                have hb : b.vars = {2} := Finset.Subset.antisymm (fun y hy =>
                  Finset.mem_singleton.mpr ((hS.2.2.2.2.2.2.2.1 y
                    (hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
                    (hand_ab 6 hx₀ y hy)).resolve_right fun hm => hbig ⟨y, hy, hm⟩))
                  (Finset.singleton_subset_iff.mpr hy₀)
                have hc := hlock_c_small 6 2 9 1 (by rw [ha, hb]; decide)
                  (by decide) (by decide) (by decide) hS.2.2.2.2.2.2.2.2.2.2.2.1
                  hS.2.2.2.2.2.2.2.2.2.2.2.2
                exact hrefute {1, 2, 3, 4, 9} (by decide) (by rw [ha]; decide) (by decide)
                  (by rw [ha, hb, hc]; decide)
          · exact href_37_048 ⟨x₀, hx₀, h1⟩ ⟨y₀, hy₀, h2⟩
          · exact href_048_37 ⟨x₀, hx₀, h1⟩ ⟨y₀, hy₀, h2⟩
          · exact href_15_926 ⟨x₀, hx₀, h1⟩ ⟨y₀, hy₀, h2⟩
          · exact href_926_15 ⟨x₀, hx₀, h1⟩ ⟨y₀, hy₀, h2⟩
/-- Helper (Case 2 of Das 2013 Thm. 31): no valid intermediate term `u ≥ ds16Eq17LHS` can reach
`das13Thm31RHS` by a single reverse `medial` step modulo `AC`. -/
private theorem das13_thm31_no_rev_medial {u : LTerm}
    (hle_u : FnLe ds16Eq17LHS.vars ds16Eq17LHS.evalSet u.evalSet)
    (hmed : MedialStepAC u das13Thm31RHS) : False := by
  have hvL := ds16Eq17LHS_vars
  have hvR := das13Thm31RHS_vars
  have hRL := das13Thm31RHS_isLinear
  cases hmed with
  | mk C a b c d _ _ hl hr =>
          have ht0L : (C.fill (.and (.or a c) (.or b d))).IsLinear := (hr.isLinear_iff).mpr hRL
          have ht0V : (C.fill (.and (.or a c) (.or b d))).vars = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} :=
            hr.vars_eq.trans hvR
          have hsubL := LCtx.isLinear_of_fill C ht0L
          rcases hsubL with ⟨⟨haL, hcL, hdac⟩, ⟨hbL, hdL, hdbd⟩, hd_lr⟩
          have hand_lr : ∀ x ∈ a.vars ∪ c.vars, ∀ y ∈ b.vars ∪ d.vars, das13Thm31RHS.andEdge x y :=
            fun x hx y hy => by
              have h1 : (LTerm.and (.or a c) (.or b d)).andEdge x y := by
                simp only [LTerm.andEdge, LTerm.andEdgeB, Bool.or_eq_true,
                  Bool.and_eq_true, decide_eq_true_eq]
                exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
              exact (LTerm.andEdge_of_acEq hr x y).mp ((LCtx.edge_of_sub C _ x y).1 h1)
          have hor_ac : ∀ x ∈ a.vars, ∀ z ∈ c.vars, das13Thm31RHS.orEdge x z := fun x hx z hz => by
            have h1 : (LTerm.and (.or a c) (.or b d)).orEdge x z := by
              simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq]
              exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, hz⟩)))
            exact (LTerm.orEdge_of_acEq hr x z).mp ((LCtx.edge_of_sub C _ x z).2 h1)
          have hor_bd : ∀ y ∈ b.vars, ∀ w ∈ d.vars, das13Thm31RHS.orEdge y w := fun y hy w hw => by
            have h1 : (LTerm.and (.or a c) (.or b d)).orEdge y w := by
              simp only [LTerm.orEdge, LTerm.orEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq]
              exact Or.inr (Or.inl (Or.inl (Or.inl ⟨hy, hw⟩)))
            exact (LTerm.orEdge_of_acEq hr y w).mp ((LCtx.edge_of_sub C _ y w).2 h1)
          have hsub_all : (a.vars ∪ c.vars) ∪ (b.vars ∪ d.vars) ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} :=
            ht0V ▸ LCtx.subset_fill_vars C (.and (.or a c) (.or b d))
          have hcl_sub : ∀ (p : LTerm) (D : LCtx),
              (D.fill p).IsLinear → ACEq (D.fill p) das13Thm31RHS →
              (∀ x ∈ p.vars, ∀ y ∈ p.vars, x ≠ y → das13Thm31RHS.andEdge x y) →
              ∀ x ∈ p.vars, ∀ y ∈ p.vars, x ≠ y → p.andEdge x y := by
            intro p D hDL hDac hpa x hx y hy hne
            have hpL := LCtx.isLinear_of_fill D hDL
            rcases LTerm.andEdge_or_orEdge hpL hx hy hne with ha | ho
            · exact ha.1
            · exfalso
              have hro := (LTerm.orEdge_of_acEq hDac x y).mp ((LCtx.edge_of_sub D p x y).2 ho.1)
              have ⟨hxR, hyR⟩ := LTerm.orEdge_mem_vars hro
              exact (LTerm.orEdge_iff_not_andEdge hRL hxR hyR hne).mp hro (hpa x hx y hy hne)
          have hrefute : ∀ Y : Finset Nat, Y ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} →
              (∀ x ∈ a.vars, ∀ y ∈ a.vars, x ≠ y → das13Thm31RHS.andEdge x y) →
              (∀ x ∈ b.vars, ∀ y ∈ b.vars, x ≠ y → das13Thm31RHS.andEdge x y) →
              (∀ x ∈ c.vars, ∀ y ∈ c.vars, x ≠ y → das13Thm31RHS.andEdge x y) →
              (∀ x ∈ d.vars, ∀ y ∈ d.vars, x ≠ y → das13Thm31RHS.andEdge x y) →
              (¬ a.vars ⊆ Y ∨ ¬ b.vars ⊆ Y) → (¬ c.vars ⊆ Y ∨ ¬ d.vars ⊆ Y) →
              ds16Eq17LHS.evalSet Y = true →
              das13Thm31RHS.evalSet (Y \ ((a.vars ∪ c.vars) ∪ (b.vars ∪ d.vars))) = false →
              False := by
            intro Y hYX hca hcb hcc hcd hab0 hcd0 hLY hRY
            have hfa : ¬ a.vars ⊆ Y → a.evalSet Y = false := fun h =>
              evalSet_eq_false_of_andClique haL
                (hcl_sub a (C.comp (.andL (.orL .hole c) (.or b d)))
                  (by rw [LCtx.fill_comp]; exact ht0L) (by rw [LCtx.fill_comp]; exact hr) hca) h
            have hfb : ¬ b.vars ⊆ Y → b.evalSet Y = false := fun h =>
              evalSet_eq_false_of_andClique hbL
                (hcl_sub b (C.comp (.andR (.or a c) (.orL .hole d)))
                  (by rw [LCtx.fill_comp]; exact ht0L) (by rw [LCtx.fill_comp]; exact hr) hcb) h
            have hfc : ¬ c.vars ⊆ Y → c.evalSet Y = false := fun h =>
              evalSet_eq_false_of_andClique hcL
                (hcl_sub c (C.comp (.andL (.orR a .hole) (.or b d)))
                  (by rw [LCtx.fill_comp]; exact ht0L) (by rw [LCtx.fill_comp]; exact hr) hcc) h
            have hfd : ¬ d.vars ⊆ Y → d.evalSet Y = false := fun h =>
              evalSet_eq_false_of_andClique hdL
                (hcl_sub d (C.comp (.andR (.or a c) (.orR b .hole)))
                  (by rw [LCtx.fill_comp]; exact ht0L) (by rw [LCtx.fill_comp]; exact hr) hcd) h
            have h1 : (LTerm.and a b).evalSet Y = false := by
              rcases hab0 with h | h <;> simp [LTerm.evalSet_and, hfa, hfb, h]
            have h2 : (LTerm.and c d).evalSet Y = false := by
              rcases hcd0 with h | h <;> simp [LTerm.evalSet_and, hfc, hfd, h]
            have hsub0 : (LTerm.or (.and a b) (.and c d)).evalSet Y = false := by
              simp [LTerm.evalSet_or, h1, h2]
            have hv_eq : (LTerm.or (.and a b) (.and c d)).vars =
                (LTerm.and (.or a c) (.or b d)).vars := medial_vars_eq a b c d
            have hu0 : u.evalSet Y = false := by
              rw [hl.evalSet_eq, LCtx.evalSet_fill_replace C ht0L hv_eq Y, hsub0]
              simp only [Bool.false_eq_true, ↓reduceIte, hr.evalSet_eq]
              exact hRY
            have hu1 := hle_u Y (hvL.symm ▸ hYX) hLY
            rw [hu0] at hu1; cases hu1
          -- Each of `a.vars ∪ c.vars` and `b.vars ∪ d.vars` has an `∨`-edge, ruling out `{4,8}`/`{2,6}`
          obtain ⟨xa, hxa⟩ := a.vars_nonempty; obtain ⟨xc, hxc⟩ := c.vars_nonempty
          obtain ⟨yb, hyb⟩ := b.vars_nonempty; obtain ⟨yd, hyd⟩ := d.vars_nonempty
          have hxaX := hsub_all (Finset.mem_union_left _ (Finset.mem_union_left _ hxa))
          have hxcX := hsub_all (Finset.mem_union_left _ (Finset.mem_union_right _ hxc))
          have hybX := hsub_all (Finset.mem_union_right _ (Finset.mem_union_left _ hyb))
          have hydX := hsub_all (Finset.mem_union_right _ (Finset.mem_union_right _ hyd))
          have hquad_pos :
              (xa ∈ ({3, 7} : Finset Nat) ∧ yb ∈ ({0, 4, 8} : Finset Nat)) ∨
              (xa ∈ ({0, 4, 8} : Finset Nat) ∧ yb ∈ ({3, 7} : Finset Nat)) ∨
              (xa ∈ ({1, 5} : Finset Nat) ∧ yb ∈ ({9, 2, 6} : Finset Nat)) ∨
              (xa ∈ ({9, 2, 6} : Finset Nat) ∧ yb ∈ ({1, 5} : Finset Nat)) := by
            have h48 : ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.orEdge 4 z → ¬ das13Thm31RHS.andEdge z 8 := by decide
            have h84 : ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.orEdge 8 z → ¬ das13Thm31RHS.andEdge z 4 := by decide
            have h26 : ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.orEdge 2 z → ¬ das13Thm31RHS.andEdge z 6 := by decide
            have h62 : ∀ z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.orEdge 6 z → ¬ das13Thm31RHS.andEdge z 2 := by decide
            have hab := hand_lr xa (Finset.mem_union_left _ hxa) yb (Finset.mem_union_left _ hyb)
            have hcb := hand_lr xc (Finset.mem_union_right _ hxc) yb (Finset.mem_union_left _ hyb)
            have hac := hor_ac xa hxa xc hxc
            rcases das13Thm31RHS_and_pair xa hxaX yb hybX hab with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h | h | h
            · exact (h48 xc hxcX hac hcb).elim
            · exact (h84 xc hxcX hac hcb).elim
            · exact (h26 xc hxcX hac hcb).elim
            · exact (h62 xc hxcX hac hcb).elim
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          -- Module property for `a ∨ c` and `b ∨ d` forces `{p0, q0}` to be whole (`= {p0, q0}`, not a singleton)!
          have hmod_ac : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ a.vars ∪ c.vars →
              (∀ x ∈ a.vars ∪ c.vars, das13Thm31RHS.andEdge x w) ∨
              (∀ x ∈ a.vars ∪ c.vars, das13Thm31RHS.orEdge x w) := by
            intro w hw hnw
            have hfill : C.fill (.and (.or a c) (.or b d)) =
                (C.comp (.andL .hole (.or b d))).fill (.or a c) := by rw [LCtx.fill_comp]; rfl
            rcases LCtx.fill_sub_module (C.comp (.andL .hole (.or b d))) (sub := .or a c) (hfill ▸ ht0L) w
                (hfill ▸ ht0V.symm ▸ hw) hnw with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hr x w).mp (hfill ▸ hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hr x w).mp (hfill ▸ hO x hx)
          have hmod_bd : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
              w ∉ b.vars ∪ d.vars →
              (∀ x ∈ b.vars ∪ d.vars, das13Thm31RHS.andEdge x w) ∨
              (∀ x ∈ b.vars ∪ d.vars, das13Thm31RHS.orEdge x w) := by
            intro w hw hnw
            have hfill : C.fill (.and (.or a c) (.or b d)) =
                (C.comp (.andR (.or a c) .hole)).fill (.or b d) := by rw [LCtx.fill_comp]; rfl
            rcases LCtx.fill_sub_module (C.comp (.andR (.or a c) .hole)) (sub := .or b d) (hfill ▸ ht0L) w
                (hfill ▸ ht0V.symm ▸ hw) hnw with hA | hO
            · exact Or.inl fun x hx => (LTerm.andEdge_of_acEq hr x w).mp (hfill ▸ hA x hx)
            · exact Or.inr fun x hx => (LTerm.orEdge_of_acEq hr x w).mp (hfill ▸ hO x hx)
          -- Helper: lock a `2`-var `∨`-pair `{u0, v0}` (`p ∨ q` inside `{u0, v0}`)
          have hlock2 : ∀ (p q : LTerm) (u0 v0 : Nat),
              Disjoint p.vars q.vars → p.vars ∪ q.vars ⊆ {u0, v0} → u0 ≠ v0 →
              (p.vars = {u0} ∧ q.vars = {v0}) ∨ (p.vars = {v0} ∧ q.vars = {u0}) := by
            intro p q u0 v0 hdpq hpq huv
            obtain ⟨xp, hxp⟩ := p.vars_nonempty; obtain ⟨xq, hxq⟩ := q.vars_nonempty
            have hpS : p.vars ⊆ {u0, v0} := Finset.subset_union_left.trans hpq
            have hqS : q.vars ⊆ {u0, v0} := Finset.subset_union_right.trans hpq
            have h1 := hpS hxp; have h2 := hqS hxq
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (Finset.disjoint_left.mp hdpq hxp hxq).elim
            · left; refine ⟨Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hxp),
                Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hxq)⟩
              · rcases Finset.mem_insert.mp (hpS hx) with rfl | h
                · exact Finset.mem_singleton_self _
                · exact (Finset.disjoint_left.mp hdpq hx (Finset.mem_singleton.mp h ▸ hxq)).elim
              · rcases Finset.mem_insert.mp (hqS hx) with rfl | h
                · exact (Finset.disjoint_left.mp hdpq hxp hx).elim
                · exact h
            · right; refine ⟨Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hxp),
                Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr hxq)⟩
              · rcases Finset.mem_insert.mp (hpS hx) with rfl | h
                · exact (Finset.disjoint_left.mp hdpq hx hxq).elim
                · exact h
              · rcases Finset.mem_insert.mp (hqS hx) with rfl | h
                · exact Finset.mem_singleton_self _
                · exact (Finset.disjoint_left.mp hdpq (Finset.mem_singleton.mp h ▸ hxp) hx).elim
            · exact (Finset.disjoint_left.mp hdpq hxp hxq).elim
          -- Helper: lock a `3`-var `r0 ∨ (p0 ∧ q0)` module `(p, q)` to `({r0}, {p0, q0})` or `({p0, q0}, {r0})`!
          have hlock3 : ∀ (p q : LTerm) (r0 p0 q0 : Nat),
              Disjoint p.vars q.vars → p.vars ∪ q.vars ⊆ {r0, p0, q0} →
              (∀ x ∈ p.vars, ∀ y ∈ q.vars, das13Thm31RHS.orEdge x y) →
              (∀ w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat), w ∉ p.vars ∪ q.vars →
                (∀ x ∈ p.vars ∪ q.vars, das13Thm31RHS.andEdge x w) ∨
                (∀ x ∈ p.vars ∪ q.vars, das13Thm31RHS.orEdge x w)) →
              r0 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              p0 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              q0 ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) →
              r0 ∉ ({p0, q0} : Finset Nat) → p0 ≠ q0 →
              das13Thm31RHS.andEdge p0 q0 →
              das13Thm31RHS.orEdge r0 p0 → das13Thm31RHS.orEdge r0 q0 →
              (∀ x ∈ ({r0, p0, q0} : Finset Nat), ∀ y ∈ ({r0, p0, q0} : Finset Nat),
                das13Thm31RHS.orEdge x y →
                (x = r0 ∧ y ∈ ({p0, q0} : Finset Nat)) ∨ (x ∈ ({p0, q0} : Finset Nat) ∧ y = r0)) →
              (p.vars = {r0} ∧ q.vars = {p0, q0}) ∨ (p.vars = {p0, q0} ∧ q.vars = {r0}) := by
            intro p q r0 p0 q0 hdpq hpq hor_pq hmod hrX hpX hqX hrpq hpq_ne hapq horp horq hS3or
            obtain ⟨xp, hxp⟩ := p.vars_nonempty; obtain ⟨xq, hxq⟩ := q.vars_nonempty
            have hpS : p.vars ⊆ {r0, p0, q0} := Finset.subset_union_left.trans hpq
            have hqS : q.vars ⊆ {r0, p0, q0} := Finset.subset_union_right.trans hpq
            have hfull : ∀ (u w : Nat), u ∈ p.vars ∪ q.vars → r0 ∈ p.vars ∪ q.vars →
                (u = p0 ∧ w = q0 ∨ u = q0 ∧ w = p0) → w ∈ p.vars ∪ q.vars := by
              intro u w hu hr_in hpair
              by_contra hnw
              have hwX : w ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) := by
                rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
              have huX : u ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat) := by
                rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
              have hauw : das13Thm31RHS.andEdge u w := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hapq
                · exact LTerm.andEdge_symm hapq
              have horw : das13Thm31RHS.orEdge r0 w := by
                rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact horq
                · exact horp
              rcases hmod w hwX hnw with hA | hO
              · have ha := hA r0 hr_in
                have hne : r0 ≠ w := fun he => LTerm.orEdge_irrefl hRL w (he ▸ horw)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ hrX) (hvR.symm ▸ hwX) hne).mp horw ha
              · have ho := hO u hu
                have hne : u ≠ w := fun he => LTerm.andEdge_irrefl hRL u (he ▸ hauw)
                exact (LTerm.orEdge_iff_not_andEdge hRL (hvR.symm ▸ huX) (hvR.symm ▸ hwX) hne).mp ho hauw
            rcases hS3or xp (hpS hxp) xq (hqS hxq) (hor_pq xp hxp xq hxq) with ⟨hxp_r, hxq_pq⟩ | ⟨hxp_pq, hxq_r⟩
            · left
              have hp_eq : p.vars = {r0} := Finset.Subset.antisymm (fun x hx => Finset.mem_singleton.mpr <| by
                rcases hS3or x (hpS hx) xq (hqS hxq) (hor_pq x hx xq hxq) with ⟨h, _⟩ | ⟨_, h⟩
                · exact h
                · exact (hrpq (h ▸ hxq_pq)).elim) (Finset.singleton_subset_iff.mpr (hxp_r ▸ hxp))
              have hq_sub : q.vars ⊆ {p0, q0} := fun y hy => by
                rcases hS3or xp (hpS hxp) y (hqS hy) (hor_pq xp hxp y hy) with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact (hrpq (hxp_r ▸ h)).elim
              have hq_sup : {p0, q0} ⊆ q.vars := by
                have hp0_or_q0 : xq = p0 ∨ xq = q0 := by simpa using hxq_pq
                rcases hp0_or_q0 with h | h
                · have hq0_in : q0 ∈ p.vars ∪ q.vars :=
                    hfull p0 q0 (Finset.mem_union_right _ (h ▸ hxq)) (Finset.mem_union_left _ (hxp_r ▸ hxp))
                      (Or.inl ⟨rfl, rfl⟩)
                  have hq0_q : q0 ∈ q.vars := (Finset.mem_union.mp hq0_in).resolve_left fun hm => by
                    have hqr : q0 = r0 := Finset.mem_singleton.mp (hp_eq ▸ hm)
                    exact hrpq (by rw [← hqr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q0))
                  exact Finset.insert_subset (h ▸ hxq) (Finset.singleton_subset_iff.mpr hq0_q)
                · have hp0_in : p0 ∈ p.vars ∪ q.vars :=
                    hfull q0 p0 (Finset.mem_union_right _ (h ▸ hxq)) (Finset.mem_union_left _ (hxp_r ▸ hxp))
                      (Or.inr ⟨rfl, rfl⟩)
                  have hp0_q : p0 ∈ q.vars := (Finset.mem_union.mp hp0_in).resolve_left fun hm =>
                    hrpq ((Finset.mem_singleton.mp (hp_eq ▸ hm)).symm ▸ Finset.mem_insert_self p0 {q0})
                  exact Finset.insert_subset hp0_q (Finset.singleton_subset_iff.mpr (h ▸ hxq))
              exact ⟨hp_eq, Finset.Subset.antisymm hq_sub hq_sup⟩
            · right
              have hq_eq : q.vars = {r0} := Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr <| by
                rcases hS3or xp (hpS hxp) y (hqS hy) (hor_pq xp hxp y hy) with ⟨h, _⟩ | ⟨_, h⟩
                · exact (hrpq (h ▸ hxp_pq)).elim
                · exact h) (Finset.singleton_subset_iff.mpr (hxq_r ▸ hxq))
              have hp_sub : p.vars ⊆ {p0, q0} := fun x hx => by
                rcases hS3or x (hpS hx) xq (hqS hxq) (hor_pq x hx xq hxq) with ⟨_, h2⟩ | ⟨h, _⟩
                · exact (hrpq (hxq_r ▸ h2)).elim
                · exact h
              have hp_sup : {p0, q0} ⊆ p.vars := by
                have hp0_or_q0 : xp = p0 ∨ xp = q0 := by simpa using hxp_pq
                rcases hp0_or_q0 with h | h
                · have hq0_in : q0 ∈ p.vars ∪ q.vars :=
                    hfull p0 q0 (Finset.mem_union_left _ (h ▸ hxp)) (Finset.mem_union_right _ (hxq_r ▸ hxq))
                      (Or.inl ⟨rfl, rfl⟩)
                  have hq0_p : q0 ∈ p.vars := (Finset.mem_union.mp hq0_in).resolve_right fun hm => by
                    have hqr : q0 = r0 := Finset.mem_singleton.mp (hq_eq ▸ hm)
                    exact hrpq (by rw [← hqr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q0))
                  exact Finset.insert_subset (h ▸ hxp) (Finset.singleton_subset_iff.mpr hq0_p)
                · have hp0_in : p0 ∈ p.vars ∪ q.vars :=
                    hfull q0 p0 (Finset.mem_union_left _ (h ▸ hxp)) (Finset.mem_union_right _ (hxq_r ▸ hxq))
                      (Or.inr ⟨rfl, rfl⟩)
                  have hp0_p : p0 ∈ p.vars := (Finset.mem_union.mp hp0_in).resolve_right fun hm =>
                    hrpq ((Finset.mem_singleton.mp (hq_eq ▸ hm)).symm ▸ Finset.mem_insert_self p0 {q0})
                  exact Finset.insert_subset hp0_p (Finset.singleton_subset_iff.mpr (h ▸ hxp))
              exact ⟨Finset.Subset.antisymm hp_sub hp_sup, hq_eq⟩
          have hsub_from_23 : ∀ (S2 S3 : Finset Nat) (r0 : Nat),
              (∀ y ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ∀ s ∈ S2, das13Thm31RHS.andEdge s y → y ∈ S3) →
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.andEdge x r0 → x ∈ S2) →
              (∀ u ∈ S3, ∀ v ∈ S3, das13Thm31RHS.orEdge u v → u = r0 ∨ v = r0) →
              xa ∈ S2 → a.vars ∪ c.vars ⊆ S2 ∧ b.vars ∪ d.vars ⊆ S3 := by
            intro S2 S3 r0 h23 hr0 horS3 hxa2
            have hbdS : b.vars ∪ d.vars ⊆ S3 := fun y hy =>
              h23 y (hsub_all (Finset.mem_union_right _ hy)) xa hxa2
                (hand_lr xa (Finset.mem_union_left _ hxa) y hy)
            have hr0_bd : r0 ∈ b.vars ∪ d.vars := by
              rcases horS3 yb (hbdS (Finset.mem_union_left _ hyb)) yd
                  (hbdS (Finset.mem_union_right _ hyd)) (hor_bd yb hyb yd hyd) with rfl | rfl
              · exact Finset.mem_union_left _ hyb
              · exact Finset.mem_union_right _ hyd
            exact ⟨fun x hx => hr0 x (hsub_all (Finset.mem_union_left _ hx)) (hand_lr x hx r0 hr0_bd), hbdS⟩
          have hsub_from_32 : ∀ (S3 S2 : Finset Nat) (r0 : Nat),
              (∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                ∀ s ∈ S2, das13Thm31RHS.andEdge x s → x ∈ S3) →
              (∀ y ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset Nat),
                das13Thm31RHS.andEdge r0 y → y ∈ S2) →
              (∀ u ∈ S3, ∀ v ∈ S3, das13Thm31RHS.orEdge u v → u = r0 ∨ v = r0) →
              yb ∈ S2 → a.vars ∪ c.vars ⊆ S3 ∧ b.vars ∪ d.vars ⊆ S2 := by
            intro S3 S2 r0 h23 hr0 horS3 hyb2
            have hacS : a.vars ∪ c.vars ⊆ S3 := fun x hx =>
              h23 x (hsub_all (Finset.mem_union_left _ hx)) yb hyb2
                (hand_lr x hx yb (Finset.mem_union_left _ hyb))
            have hr0_ac : r0 ∈ a.vars ∪ c.vars := by
              rcases horS3 xa (hacS (Finset.mem_union_left _ hxa)) xc
                  (hacS (Finset.mem_union_right _ hxc)) (hor_ac xa hxa xc hxc) with rfl | rfl
              · exact Finset.mem_union_left _ hxa
              · exact Finset.mem_union_right _ hxc
            exact ⟨hacS, fun y hy => hr0 y (hsub_all (Finset.mem_union_right _ hy)) (hand_lr r0 hr0_ac y hy)⟩
          have hcl_s : ∀ (p : LTerm) (S : Finset Nat), p.vars = S →
              (∀ x ∈ S, ∀ y ∈ S, x ≠ y → das13Thm31RHS.andEdge x y) →
              ∀ x ∈ p.vars, ∀ y ∈ p.vars, x ≠ y → das13Thm31RHS.andEdge x y :=
            fun _ _ hS hcl x hx y hy hne => hcl x (hS ▸ hx) y (hS ▸ hy) hne
          -- All 4 symmetric blocks (`{3,7}×{0,4,8}`, `{0,4,8}×{3,7}`, `{1,5}×{9,2,6}`, `{9,2,6}×{1,5}`)!
          rcases hquad_pos with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
          · have ⟨hacS, hbdS⟩ := hsub_from_23 {3, 7} {0, 4, 8} 0 (by decide) (by decide) (by decide) h1
            have hacC := hlock2 a c 3 7 hdac hacS (by decide)
            have hbdC := hlock3 b d 0 4 8 hdbd hbdS hor_bd hmod_bd (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rcases hacC with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> rcases hbdC with ⟨hb, hd⟩ | ⟨hb, hd⟩
            · exact hrefute {0, 5, 6, 7, 8} (by decide)
                (hcl_s a {3} ha (by decide)) (hcl_s b {0} hb (by decide))
                (hcl_s c {7} hc (by decide)) (hcl_s d {4, 8} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 3, 4, 9} (by decide)
                (hcl_s a {3} ha (by decide)) (hcl_s b {4, 8} hb (by decide))
                (hcl_s c {7} hc (by decide)) (hcl_s d {0} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 3, 4, 9} (by decide)
                (hcl_s a {7} ha (by decide)) (hcl_s b {0} hb (by decide))
                (hcl_s c {3} hc (by decide)) (hcl_s d {4, 8} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 5, 6, 7, 8} (by decide)
                (hcl_s a {7} ha (by decide)) (hcl_s b {4, 8} hb (by decide))
                (hcl_s c {3} hc (by decide)) (hcl_s d {0} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
          · have ⟨hacS, hbdS⟩ := hsub_from_32 {0, 4, 8} {3, 7} 0 (by decide) (by decide) (by decide) h3
            have hacC := hlock3 a c 0 4 8 hdac hacS hor_ac hmod_ac (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hbdC := hlock2 b d 3 7 hdbd hbdS (by decide)
            rcases hacC with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> rcases hbdC with ⟨hb, hd⟩ | ⟨hb, hd⟩
            · exact hrefute {0, 5, 6, 7, 8} (by decide)
                (hcl_s a {0} ha (by decide)) (hcl_s b {3} hb (by decide))
                (hcl_s c {4, 8} hc (by decide)) (hcl_s d {7} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 3, 4, 9} (by decide)
                (hcl_s a {0} ha (by decide)) (hcl_s b {7} hb (by decide))
                (hcl_s c {4, 8} hc (by decide)) (hcl_s d {3} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 3, 4, 9} (by decide)
                (hcl_s a {4, 8} ha (by decide)) (hcl_s b {3} hb (by decide))
                (hcl_s c {0} hc (by decide)) (hcl_s d {7} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 5, 6, 7, 8} (by decide)
                (hcl_s a {4, 8} ha (by decide)) (hcl_s b {7} hb (by decide))
                (hcl_s c {0} hc (by decide)) (hcl_s d {3} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
          · have ⟨hacS, hbdS⟩ := hsub_from_23 {1, 5} {9, 2, 6} 9 (by decide) (by decide) (by decide) h1
            have hacC := hlock2 a c 1 5 hdac hacS (by decide)
            have hbdC := hlock3 b d 9 2 6 hdbd hbdS hor_bd hmod_bd (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            rcases hacC with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> rcases hbdC with ⟨hb, hd⟩ | ⟨hb, hd⟩
            · exact hrefute {0, 5, 6, 9} (by decide)
                (hcl_s a {1} ha (by decide)) (hcl_s b {9} hb (by decide))
                (hcl_s c {5} hc (by decide)) (hcl_s d {2, 6} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {1, 2, 3, 4, 9} (by decide)
                (hcl_s a {1} ha (by decide)) (hcl_s b {2, 6} hb (by decide))
                (hcl_s c {5} hc (by decide)) (hcl_s d {9} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {1, 2, 3, 4, 9} (by decide)
                (hcl_s a {5} ha (by decide)) (hcl_s b {9} hb (by decide))
                (hcl_s c {1} hc (by decide)) (hcl_s d {2, 6} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 5, 6, 9} (by decide)
                (hcl_s a {5} ha (by decide)) (hcl_s b {2, 6} hb (by decide))
                (hcl_s c {1} hc (by decide)) (hcl_s d {9} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
          · have ⟨hacS, hbdS⟩ := hsub_from_32 {9, 2, 6} {1, 5} 9 (by decide) (by decide) (by decide) h3
            have hacC := hlock3 a c 9 2 6 hdac hacS hor_ac hmod_ac (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hbdC := hlock2 b d 1 5 hdbd hbdS (by decide)
            rcases hacC with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> rcases hbdC with ⟨hb, hd⟩ | ⟨hb, hd⟩
            · exact hrefute {0, 5, 6, 9} (by decide)
                (hcl_s a {9} ha (by decide)) (hcl_s b {1} hb (by decide))
                (hcl_s c {2, 6} hc (by decide)) (hcl_s d {5} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {1, 2, 3, 4, 9} (by decide)
                (hcl_s a {9} ha (by decide)) (hcl_s b {5} hb (by decide))
                (hcl_s c {2, 6} hc (by decide)) (hcl_s d {1} hd (by decide))
                (Or.inr (by rw [hb]; decide)) (Or.inl (by rw [hc]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {1, 2, 3, 4, 9} (by decide)
                (hcl_s a {2, 6} ha (by decide)) (hcl_s b {1} hb (by decide))
                (hcl_s c {9} hc (by decide)) (hcl_s d {5} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)
            · exact hrefute {0, 5, 6, 9} (by decide)
                (hcl_s a {2, 6} ha (by decide)) (hcl_s b {5} hb (by decide))
                (hcl_s c {9} hc (by decide)) (hcl_s d {1} hd (by decide))
                (Or.inl (by rw [ha]; decide)) (Or.inr (by rw [hd]; decide))
                (by decide) (by rw [ha, hb, hc, hd]; decide)

/-- **Das 2013 Theorem 31 & Corollary 32:** The `10`-variable inference
`ds16Eq17LHS → das13Thm31RHS` is linear, sound (`1024/1024`), nontrivial (`0` trivial variables),
and NOT derivable in `MS = {switch, medial}` modulo `AC`. -/
theorem das13_thm31_not_ms_derivable :
    ds16Eq17LHS.IsLinear ∧ das13Thm31RHS.IsLinear ∧
    ds16Eq17LHS.vars = das13Thm31RHS.vars ∧
    FnLe ds16Eq17LHS.vars ds16Eq17LHS.evalSet das13Thm31RHS.evalSet ∧
    ¬ IsTrivial ds16Eq17LHS das13Thm31RHS ∧
    ¬ MSDerivAC ds16Eq17LHS das13Thm31RHS := by
  have hvL := ds16Eq17LHS_vars
  have hvR := das13Thm31RHS_vars
  refine ⟨ds16Eq17LHS_isLinear, das13Thm31RHS_isLinear, hvL.trans hvR.symm, ?_, ?_, ?_⟩
  · intro Y _ hY
    exact (eq17_thm31_bool_sound (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y))
      (decide (3 ∈ Y)) (decide (4 ∈ Y)) (decide (5 ∈ Y)) (decide (6 ∈ Y))
      (decide (7 ∈ Y)) (decide (8 ∈ Y)) (decide (9 ∈ Y))
      (by simpa [ds16Eq17LHS, LTerm.evalSet, LTerm.eval] using hY)).2
  · rintro ⟨x, hx, htr⟩
    rw [hvL] at hx htr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (htr {5, 6, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {2, 3, 4, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 5, 6, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 4, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 6, 9} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 5, 7, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {0, 5, 6, 8} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 4, 7} (by decide) (by decide)) (by decide)
    · exact absurd (htr {1, 2, 3, 4} (by decide) (by decide)) (by decide)
  · intro hd
    have hne : ¬ ACEq ds16Eq17LHS das13Thm31RHS := fun hac =>
      absurd (hac.evalSet_eq {0, 3}) (by decide)
    obtain ⟨u, hle_u, _, hlast⟩ := hd.last_step hne
    exact hlast.elim (das13_thm31_no_rev_switch hle_u) (das13_thm31_no_rev_medial hle_u)


/-! ## Section 2: Graph-Theoretic Entailment Beyond `P_4`-Free Webs (DS16 Section 9) -/

/-- Graph-theoretic `∧`-maxclique entailment `G →_∧ G'` on vertex set `X` (DS16 Section 9):
every maximal `E`-clique of `G` contains a maximal `E'`-clique of `G'`. -/
def GraphAndEntails (X : Finset Nat) (E E' : Nat → Nat → Prop) : Prop :=
  ∀ C : Finset Nat, IsMaxCliqueOn X E C → ∃ C' : Finset Nat, IsMaxCliqueOn X E' C' ∧ C' ⊆ C

/-- Graph-theoretic `∨`-maxclique entailment `G →_∨ G'` on vertex set `X` (DS16 Section 9):
every maximal `E'^c`-clique of `G'` contains a maximal `E^c`-clique of `G`. -/
def GraphOrEntails (X : Finset Nat) (E E' : Nat → Nat → Prop) : Prop :=
  ∀ C : Finset Nat,
    IsMaxCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ E' x y) C →
    ∃ C' : Finset Nat,
      IsMaxCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ E x y) C' ∧ C' ⊆ C

/-- **DS16 Proposition 9.1:** Both graph entailment relations `→_∧` and `→_∨` are reflexive and
transitive on arbitrary `{∧, ∨}`-labelled complete graphs on `X`. -/
theorem ds16_prop9_1 (X : Finset Nat) :
    (∀ E, GraphAndEntails X E E) ∧
    (∀ E₁ E₂ E₃, GraphAndEntails X E₁ E₂ → GraphAndEntails X E₂ E₃ → GraphAndEntails X E₁ E₃) ∧
    (∀ E, GraphOrEntails X E E) ∧
    (∀ E₁ E₂ E₃, GraphOrEntails X E₁ E₂ → GraphOrEntails X E₂ E₃ → GraphOrEntails X E₁ E₃) := by
  refine ⟨fun _ C hC => ⟨C, hC, Finset.Subset.refl _⟩,
    fun _ _ _ h12 h23 C hC => ?_,
    fun _ C hC => ⟨C, hC, Finset.Subset.refl _⟩,
    fun _ _ _ h12 h23 C hC => ?_⟩
  · obtain ⟨C₁, hC₁, h1⟩ := h12 C hC
    obtain ⟨C₂, hC₂, h2⟩ := h23 C₁ hC₁
    exact ⟨C₂, hC₂, h2.trans h1⟩
  · obtain ⟨C₁, hC₁, h1⟩ := h23 C hC
    obtain ⟨C₂, hC₂, h2⟩ := h12 C₁ hC₁
    exact ⟨C₂, hC₂, h2.trans h1⟩

/-- Soundness of graph entailment chains with `P_4`-free (term) endpoints: if `W(s) →_∧ W(t)` or
`W(s) →_∨ W(t)` (even through arbitrary non-`P_4`-free intermediate graphs), then `s ≤ t`. -/
theorem graphEntails_sound_on_terms {s t : LTerm} (hs : s.IsLinear) (ht : t.IsLinear)
    (hvars : s.vars = t.vars) :
    (GraphAndEntails s.vars s.andEdge t.andEdge → FnLe s.vars s.evalSet t.evalSet) ∧
    (GraphOrEntails s.vars s.andEdge t.andEdge → FnLe s.vars s.evalSet t.evalSet) := by
  have hms : IsMonotoneOn s.vars s.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
  have hmt : IsMonotoneOn s.vars t.evalSet := fun _ _ h1 _ h2 => LTerm.evalSet_mono h1 h2
  constructor
  · intro hand
    refine (ds16_prop4_4 hms hmt).1.mpr fun S hS => ?_
    obtain ⟨S', hS'c, hS'S⟩ := hand S ((ds16_thm4_6_minterm hs S).mp hS)
    exact ⟨S', hvars ▸ (ds16_thm4_6_minterm ht S').mpr (hvars ▸ hS'c), hS'S⟩
  · intro hor
    have hcomp : ∀ (u : LTerm), u.IsLinear →
        ∀ C, IsMaxCliqueOn u.vars (fun x y => x ∈ u.vars ∧ y ∈ u.vars ∧ x ≠ y ∧ ¬ u.andEdge x y) C ↔
          IsMaxCliqueOn u.vars u.orEdge C := by
      intro u hu C
      have hcl : ∀ D, IsCliqueOn u.vars (fun x y => x ∈ u.vars ∧ y ∈ u.vars ∧ x ≠ y ∧ ¬ u.andEdge x y) D ↔
          IsCliqueOn u.vars u.orEdge D := fun D =>
        ⟨fun ⟨hD, he⟩ => ⟨hD, fun x hx y hy hne =>
          (LTerm.orEdge_iff_not_andEdge hu (hD hx) (hD hy) hne).mpr (he x hx y hy hne).2.2.2⟩,
         fun ⟨hD, he⟩ => ⟨hD, fun x hx y hy hne =>
          ⟨hD hx, hD hy, hne, (LTerm.orEdge_iff_not_andEdge hu (hD hx) (hD hy) hne).mp (he x hx y hy hne)⟩⟩⟩
      simp only [IsMaxCliqueOn, hcl]
    refine (ds16_prop4_4 hms hmt).2.mpr fun T hT => ?_
    have hTcl : IsMaxCliqueOn s.vars (fun x y => x ∈ s.vars ∧ y ∈ s.vars ∧ x ≠ y ∧ ¬ t.andEdge x y) T := by
      rw [hvars, hcomp t ht]; exact (ds16_thm4_6_maxterm ht T).mp (hvars ▸ hT)
    obtain ⟨T', hT'cl, hT'T⟩ := hor T hTcl
    exact ⟨T', (ds16_thm4_6_maxterm hs T').mpr ((hcomp s hs T').mp hT'cl), hT'T⟩

/-- Explicit `P_4` graph `(3.1)` on `{0, 1, 2, 3}` with `∧`-edges `{0,1}, {0,3}, {2,3}` (path
`1 - 0 - 3 - 2`). -/
def p4GraphEdge (x y : Nat) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- **DS16 Remark 9.2 (`P_4` Counterexample):** On the `4`-vertex `P_4` graph `1 - 0 - 3 - 2`,
`{0, 3}` is a maximal `∧`-clique and `{1, 2}` is a maximal `∨`-clique, yet `{0, 3} ∩ {1, 2} = ∅`.
Hence the maxclique-intersection relation is NOT even reflexive on arbitrary graphs, and `P_4` is
not the relation web of any linear term. -/
theorem ds16_rem9_2_p4_disjoint_maxcliques :
    let X : Finset Nat := {0, 1, 2, 3}
    IsMaxCliqueOn X p4GraphEdge {0, 3} ∧
    IsMaxCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ p4GraphEdge x y) {1, 2} ∧
    Disjoint ({0, 3} : Finset Nat) {1, 2} ∧
    ¬ IsP4Free X p4GraphEdge := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · refine ⟨⟨by decide, fun x hx y hy hne => ?_⟩, fun S' ⟨hS'sub, hS'e⟩ hsub => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p4GraphEdge] at hne ⊢
    · refine Finset.Subset.antisymm (fun a ha => ?_) hsub
      have haX := hS'sub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at haX ⊢
      rcases haX with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have h := hS'e 1 ha 3 (hsub (by decide)) (by decide)
        simp [p4GraphEdge] at h
      · exfalso
        have h := hS'e 2 ha 0 (hsub (by decide)) (by decide)
        simp [p4GraphEdge] at h
      · exact Or.inr rfl
  · refine ⟨⟨by decide, fun x hx y hy hne => ?_⟩, fun S' ⟨hS'sub, hS'e⟩ hsub => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p4GraphEdge] at hne ⊢
    · refine Finset.Subset.antisymm (fun a ha => ?_) hsub
      have haX := hS'sub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at haX ⊢
      rcases haX with rfl | rfl | rfl | rfl
      · exfalso
        have h := (hS'e 0 ha 1 (hsub (by decide)) (by decide)).2.2.2
        exact h (by simp [p4GraphEdge])
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have h := (hS'e 3 ha 2 (hsub (by decide)) (by decide)).2.2.2
        exact h (by simp [p4GraphEdge])
  · intro hp4
    have h := hp4 1 (by decide) 0 (by decide) 3 (by decide) 2 (by decide)
      (by decide) (by decide) (by decide)
      (by simp [p4GraphEdge]) (by simp [p4GraphEdge]) (by simp [p4GraphEdge])
    simp [p4GraphEdge] at h

/-- `5`-vertex path `P_5` (`0 - 1 - 2 - 3 - 4`) on `{0, 1, 2, 3, 4}` (DS16 Section 9, p. 24). -/
def p5GraphEdge (x y : Nat) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
  (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)

/-- `5`-vertex cycle `C_5` (`0 - 1 - 2 - 3 - 4 - 0`) on `{0, 1, 2, 3, 4}` (DS16 Section 9, p. 24). -/
def c5GraphEdge (x y : Nat) : Prop :=
  p5GraphEdge x y ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)

/-- **DS16 Section 9 Separation (`→_∧ ≠ →_∨`, p. 24):** On `X = {0, 1, 2, 3, 4}`, closing the
`5`-path `P_5` into the `5`-cycle `C_5` adds the single new `∧`-maxclique `{0, 4}`, giving
`P_5 →_∧ C_5` and `C_5 →_∨ P_5`, while `¬ (P_5 →_∨ C_5)` (and `¬ (C_5 →_∧ P_5)`). Thus `→_∧` and
`→_∨` are genuinely distinct outside `P_4`-free graphs. -/
theorem ds16_sec9_andEntails_ne_orEntails :
    let X : Finset Nat := {0, 1, 2, 3, 4}
    GraphAndEntails X p5GraphEdge c5GraphEdge ∧
    GraphOrEntails X c5GraphEdge p5GraphEdge ∧
    ¬ GraphOrEntails X p5GraphEdge c5GraphEdge ∧
    ¬ GraphAndEntails X c5GraphEdge p5GraphEdge := by
  let X : Finset Nat := {0, 1, 2, 3, 4}
  have hc5_no_tri : ∀ C : Finset Nat, IsCliqueOn X c5GraphEdge C →
      ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a = b ∨ a = c ∨ b = c := by
    intro C ⟨hCX, hCe⟩ a ha b hb c hc
    have haX := hCX ha; have hbX := hCX hb; have hcX := hCX hc
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at haX hbX hcX
    rcases haX with rfl | rfl | rfl | rfl | rfl <;>
      rcases hbX with rfl | rfl | rfl | rfl | rfl <;>
      rcases hcX with rfl | rfl | rfl | rfl | rfl <;> try (simp; done)
    all_goals
      first
      | (exfalso; have h := hCe 0 (by assumption) 2 (by assumption) (by decide); simp [c5GraphEdge, p5GraphEdge] at h)
      | (exfalso; have h := hCe 0 (by assumption) 3 (by assumption) (by decide); simp [c5GraphEdge, p5GraphEdge] at h)
      | (exfalso; have h := hCe 1 (by assumption) 3 (by assumption) (by decide); simp [c5GraphEdge, p5GraphEdge] at h)
      | (exfalso; have h := hCe 1 (by assumption) 4 (by assumption) (by decide); simp [c5GraphEdge, p5GraphEdge] at h)
      | (exfalso; have h := hCe 2 (by assumption) 4 (by assumption) (by decide); simp [c5GraphEdge, p5GraphEdge] at h)
  have hc5_02_maxOr : IsMaxCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ c5GraphEdge x y) {0, 2} := by
    refine ⟨⟨by decide, fun x hx y hy hne => ?_⟩, fun S' ⟨hS'sub, hS'e⟩ hsub => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [X, c5GraphEdge, p5GraphEdge] at hne ⊢
    · refine Finset.Subset.antisymm (fun a ha => ?_) hsub
      have haX := hS'sub ha
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at haX ⊢
      rcases haX with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; exact (hS'e 1 ha 0 (hsub (by decide)) (by decide)).2.2.2 (by simp [c5GraphEdge, p5GraphEdge])
      · exact Or.inr rfl
      · exfalso; exact (hS'e 3 ha 2 (hsub (by decide)) (by decide)).2.2.2 (by simp [c5GraphEdge, p5GraphEdge])
      · exfalso; exact (hS'e 4 ha 0 (hsub (by decide)) (by decide)).2.2.2 (by simp [c5GraphEdge, p5GraphEdge])
  have hc5_04_maxAnd : IsMaxCliqueOn X c5GraphEdge {0, 4} := by
    refine ⟨⟨by decide, fun x hx y hy hne => ?_⟩, fun S' hS' hsub => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [c5GraphEdge] at hne ⊢
    · refine Finset.Subset.antisymm (fun c hc => ?_) hsub
      rcases hc5_no_tri S' hS' 0 (hsub (by decide)) 4 (hsub (by decide)) c hc with h1 | h2 | h3
      · exact absurd h1 (by decide)
      · exact h2 ▸ (by decide)
      · exact h3 ▸ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- P_5 →_∧ C_5
    intro C hC
    refine ⟨C, ⟨⟨hC.1.1, fun x hx y hy hne => Or.inl (hC.1.2 x hx y hy hne)⟩, fun S' hS' hCS' => ?_⟩,
      Finset.Subset.refl _⟩
    have hC_ge2 : ∃ a ∈ C, ∃ b ∈ C, a ≠ b := by
      have hCne : C.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
        have h1 := hC.2 {0} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim⟩ (Finset.empty_subset _)
        exact Finset.singleton_ne_empty 0 h1
      obtain ⟨a, haC⟩ := hCne
      by_contra hno; push Not at hno
      have hCeq : C = {a} := Finset.Subset.antisymm
        (fun b hb => Finset.mem_singleton.mpr (hno a haC b hb).symm)
        (Finset.singleton_subset_iff.mpr haC)
      have haX := hC.1.1 haC
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at haX
      rcases haX with rfl | rfl | rfl | rfl | rfl
      · have h1 := hC.2 {0, 1} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hCeq]; decide)
        rw [hCeq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
      · have h1 := hC.2 {0, 1} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hCeq]; decide)
        rw [hCeq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
      · have h1 := hC.2 {1, 2} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hCeq]; decide)
        rw [hCeq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
      · have h1 := hC.2 {2, 3} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hCeq]; decide)
        rw [hCeq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
      · have h1 := hC.2 {3, 4} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hCeq]; decide)
        rw [hCeq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
    obtain ⟨a, haC, b, hbC, hab⟩ := hC_ge2
    refine Finset.Subset.antisymm (fun c hcS' => ?_) hCS'
    rcases hc5_no_tri S' hS' a (hCS' haC) b (hCS' hbC) c hcS' with h1 | h2 | h3
    · exact (hab h1).elim
    · exact h2 ▸ haC
    · exact h3 ▸ hbC
  · -- C_5 →_∨ P_5: every max independent set C of P_5 contains a max independent set of C_5
    intro C hC
    by_cases h04 : 0 ∈ C ∧ 4 ∈ C
    · have h2C : 2 ∈ C := by
        by_contra h2n
        have hcl : IsCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ p5GraphEdge x y) (insert 2 C) := by
          refine ⟨Finset.insert_subset (by decide) hC.1.1, fun x hx y hy hne => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxC <;> rcases Finset.mem_insert.mp hy with rfl | hyC
          · exact (hne rfl).elim
          · refine ⟨by decide, hC.1.1 hyC, hne, fun hp => ?_⟩
            have hyX := hC.1.1 hyC
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hyX
            rcases hyX with rfl | rfl | rfl | rfl | rfl
            · simp [p5GraphEdge] at hp
            · exact (hC.1.2 0 h04.1 1 hyC (by decide)).2.2.2 (by simp [p5GraphEdge])
            · exact hne rfl
            · exact (hC.1.2 3 hyC 4 h04.2 (by decide)).2.2.2 (by simp [p5GraphEdge])
            · simp [p5GraphEdge] at hp
          · refine ⟨hC.1.1 hxC, by decide, hne, fun hp => ?_⟩
            have hxX := hC.1.1 hxC
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hxX
            rcases hxX with rfl | rfl | rfl | rfl | rfl
            · simp [p5GraphEdge] at hp
            · exact (hC.1.2 0 h04.1 1 hxC (by decide)).2.2.2 (by simp [p5GraphEdge])
            · exact hne rfl
            · exact (hC.1.2 3 hxC 4 h04.2 (by decide)).2.2.2 (by simp [p5GraphEdge])
            · simp [p5GraphEdge] at hp
          · exact hC.1.2 x hxC y hyC hne
        have heq := hC.2 (insert 2 C) hcl (Finset.subset_insert 2 C)
        exact h2n (heq ▸ Finset.mem_insert_self 2 C)
      exact ⟨{0, 2}, hc5_02_maxOr, Finset.insert_subset h04.1 (Finset.singleton_subset_iff.mpr h2C)⟩
    · refine ⟨C, ⟨⟨hC.1.1, fun x hx y hy hne => ?_⟩, fun S' hS' hCS' => ?_⟩, Finset.Subset.refl _⟩
      · refine ⟨hC.1.1 hx, hC.1.1 hy, hne, fun hc5 => ?_⟩
        rcases hc5 with hp5 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hC.1.2 x hx y hy hne).2.2.2 hp5
        · exact h04 ⟨hx, hy⟩
        · exact h04 ⟨hy, hx⟩
      · exact hC.2 S' ⟨hS'.1, fun x hx y hy hne =>
          let h := hS'.2 x hx y hy hne
          ⟨h.1, h.2.1, h.2.2.1, fun hp5 => h.2.2.2 (Or.inl hp5)⟩⟩ hCS'
  · -- ¬ (P_5 →_∨ C_5): {0, 2} is a max ∨-clique of C_5, but every subset C' ⊆ {0, 2} extends by 4 in P_5!
    intro hor
    obtain ⟨C', hC'max, hC'sub⟩ := hor {0, 2} hc5_02_maxOr
    have h4n : 4 ∉ C' := fun h4 => absurd (hC'sub h4) (by decide)
    have hcl4 : IsCliqueOn X (fun x y => x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ ¬ p5GraphEdge x y) (insert 4 C') := by
      refine ⟨Finset.insert_subset (by decide) hC'max.1.1, fun x hx y hy hne => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxC <;> rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact (hne rfl).elim
      · have hy02 := hC'sub hyC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy02
        rcases hy02 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by simp [p5GraphEdge]⟩
      · have hx02 := hC'sub hxC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx02
        rcases hx02 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by simp [p5GraphEdge]⟩
      · exact hC'max.1.2 x hxC y hyC hne
    have heq := hC'max.2 (insert 4 C') hcl4 (Finset.subset_insert 4 C')
    exact h4n (heq ▸ Finset.mem_insert_self 4 C')
  · -- ¬ (C_5 →_∧ P_5): {0, 4} is a max ∧-clique of C_5, but neither {0} nor {4} nor {0, 4} is a max ∧-clique of P_5!
    intro hand
    obtain ⟨C', hC'max, hC'sub⟩ := hand {0, 4} hc5_04_maxAnd
    have hnot04 : ¬ (0 ∈ C' ∧ 4 ∈ C') := fun ⟨h0, h4⟩ => by
      have h := hC'max.1.2 0 h0 4 h4 (by decide); simp [p5GraphEdge] at h
    by_cases h0 : 0 ∈ C'
    · have hC'eq : C' = {0} := Finset.Subset.antisymm (fun x hx => by
        rcases Finset.mem_insert.mp (hC'sub hx) with rfl | hx4
        · exact Finset.mem_singleton_self 0
        · exact (hnot04 ⟨h0, (Finset.mem_singleton.mp hx4) ▸ hx⟩).elim)
        (Finset.singleton_subset_iff.mpr h0)
      have h1 := hC'max.2 {0, 1} ⟨by decide, fun x hx y hy hne => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
        (by rw [hC'eq]; decide)
      rw [hC'eq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
    · by_cases h4 : 4 ∈ C'
      · have hC'eq : C' = {4} := Finset.Subset.antisymm (fun x hx => by
          rcases Finset.mem_insert.mp (hC'sub hx) with rfl | hx4
          · exact (h0 hx).elim
          · exact hx4)
          (Finset.singleton_subset_iff.mpr h4)
        have h1 := hC'max.2 {3, 4} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [p5GraphEdge] at hne ⊢⟩
          (by rw [hC'eq]; decide)
        rw [hC'eq] at h1; exact absurd (congrArg Finset.card h1) (by decide)
      · have hC'eq : C' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          rcases Finset.mem_insert.mp (hC'sub hx) with rfl | hx4
          · exact h0 hx
          · exact h4 ((Finset.mem_singleton.mp hx4) ▸ hx)
        have h1 := hC'max.2 {0} ⟨by decide, fun x hx y hy hne => by
          simp only [Finset.mem_singleton] at hx hy; exact (hne (hx.trans hy.symm)).elim⟩
          (hC'eq ▸ Finset.empty_subset _)
        rw [hC'eq] at h1; exact Finset.singleton_ne_empty 0 h1



/-! ## Section 3: Master Proof Complexity Atlas and Caught Errata `[DS16-E1..E6]` -/

/-- **DS16 Master Atlas (Sections 3–7 & 9, `0`-BB):** Unifies the core structural, termination,
`coNP`-completeness, medial canonicity, `10`-variable separation, and graph-entailment results
formalized across the four `DS16` modules (explicitly excluding Section 8 atomic flows). -/
theorem ds16_linear_rewriting_master_atlas :
    -- (1) Section 3–4: `AC` = Boolean equivalence, `0`-BB Gurvich read-once criterion, `Ex. 4.11`
    (∀ {s t : LTerm}, s.IsLinear → t.IsLinear → s.vars = t.vars →
      ((∀ Y ⊆ s.vars, s.evalSet Y = t.evalSet Y) ↔ ACEq s t)) ∧
    (∀ {X : Finset Nat} {f : Finset Nat → Bool}, IsMonotoneOn X f →
      (IsReadOnceOn X f ↔ GurvichProp X f)) ∧
    (∀ {φ ψ : KSForm}, ksIsLinearForm φ → ksIsNegFree φ → ksIsLinearForm ψ → ksIsNegFree ψ →
      ((∀ α, φ.eval α = ψ.eval α) ↔ ACU'Eq φ ψ)) ∧
    -- (2) Section 5 & Cor. 7.7: `O(n^4)` and sharpened `O(n^3)` termination of nontrivial chains
    (∀ {X : Finset Nat} {l : Nat} {t : Nat → LTerm},
      (∀ i ≤ l, (t i).IsLinear ∧ (t i).vars = X) →
      (∀ i < l, FnLt X (t i).evalSet (t (i + 1)).evalSet) →
      ¬ IsTrivialFn X (t 0).evalSet (t l).evalSet →
      l ≤ (X.card ^ 2 - X.card + 1) * (X.card * (X.card - 1) / 2 + 1) - 1 ∧
      l ≤ (X.card ^ 2 - X.card + 1) * X.card - 1) ∧
    -- (3) Section 6: `coNP`-completeness (`Prop. 6.1`) & conditional collapse (`Cor. 6.9`)
    SATCertificate.PolyPrimrecReduces OptimalProofSystems.unSatWord linValidWord ∧
    SATCertificate.PolyPrimrecReduces OptimalProofSystems.coSatWord linValidWord ∧
    (OptimalProofSystems.PolyPrimrecInNP linValidWord →
      OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.coSatWord ∧
      OptimalProofSystems.PolyPrimrecInNP OptimalProofSystems.unSatWord ∧
      (∀ L : List Bool → Bool, SATCertificate.InNP L →
        OptimalProofSystems.PolyPrimrecInNP (fun x => !L x))) ∧
    -- (4) Section 7: minimality (`Prop. 7.2`), `0`-BB `Thm. 7.5`, medial canonicity (`Cor. 7.6`)
    (IsMinimalLinearRule ds16SwitchLHS ds16SwitchRHS ∧
      IsMinimalLinearRule ds16MedialLHS ds16MedialRHS) ∧
    (∀ {s t : LTerm}, s.IsLinear → t.IsLinear → s.vars = t.vars →
      ((FnLe s.vars s.evalSet t.evalSet ∧ ∀ x y, s.andEdge x y → t.andEdge x y) ↔
        MedialDerivAC s t)) ∧
    (∀ {s t : LTerm}, IsMinimalLinearRule s t →
      (∀ x y, s.andEdge x y → t.andEdge x y) → MedialStepAC s t) ∧
    -- (5) `10`-variable witnesses (`Eq. (1.7)` non-switch, `Das13 Thm. 31` non-`MS`)
    (¬ SwitchDerivAC ds16Eq17LHS ds16Eq17RHS ∧ ¬ MSDerivAC ds16Eq17LHS das13Thm31RHS) ∧
    -- (6) Section 9: graph entailment beyond `P_4`-free webs (`P_4` & `P_5`/`C_5`)
    (let X4 : Finset Nat := {0, 1, 2, 3}
     let X5 : Finset Nat := {0, 1, 2, 3, 4}
     ¬ IsP4Free X4 p4GraphEdge ∧
     GraphAndEntails X5 p5GraphEdge c5GraphEdge ∧
     ¬ GraphOrEntails X5 p5GraphEdge c5GraphEdge) := by
  refine ⟨fun hs ht hv => ds16_thm4_8 hs ht hv,
    fun hm => ds16_thm4_10 hm,
    fun h1 h2 h3 h4 => ds16_cor4_9 h2 h4 h1 h3,
    fun hlin hstr hnt => ⟨ds16_thm5_9 hlin hstr hnt, ds16_cor7_7 hlin hstr hnt⟩,
    ds16_prop6_1_unSat, ds16_prop6_1_coSat, fun hL => ds16_cor6_9_polyPrimrec hL,
    ds16_prop7_2,
    fun hs ht hv => (ds16_thm7_5 hs ht hv).1.trans (ds16_thm7_5 hs ht hv).2,
    fun hmin hpres => ds16_cor7_6 hmin hpres,
    ⟨ds16_eq1_7_not_switch_derivable, das13_thm31_not_ms_derivable.2.2.2.2.2⟩,
    ⟨ds16_rem9_2_p4_disjoint_maxcliques.2.2.2,
     ds16_sec9_andEntails_ne_orEntails.1,
     ds16_sec9_andEntails_ne_orEntails.2.2.1⟩⟩

/-- **Published Errata Refutations & Repairs Atlas (`[DS16-E1..E6]`):** Bundles all six formal
refutations and repaired statements discovered during cover-to-cover formalization of DS16 and
Das 2013:
- `[DS16-E1]` (`Def. 4.2`): literal `MAX(f)` degenerates to `{∅}`;
- `[DS16-E2]` (`Ex. 4.11`): `MAJ_3` refutes `k = |X| - 1`, repaired iff `k ∈ {0, 1, |X|}` (`|X| ≥ 3`);
- `[DS16-E3]` (`Prop. 4.5`): nonlinear `x ∨ (x ∧ y)` violates literal composition formula;
- `[DS16-E4]` (`Lem. 5.13`): `n = 8` nontrivial witness with equal `e_∧ = 5 → 5`;
- `[DS16-E5]` (`Lem. 6.3(1)`): literal `t' ∨ u →* t` is unsound on `0 ∧ (1 ∧ 2) ≤ (0 ∨ 1) ∧ 2`;
- `[DS16-E6]` (`Das13 Def. 20`): swapped `∨`/`∧` supermix is unsound at `(1, 0, 0)`. -/
theorem ds16_published_errata_and_repairs_atlas :
    -- [DS16-E1]: literal MAX(f) collapses to {∅}
    (∀ {X : Finset Nat} {f : Finset Nat → Bool}, f ∅ = false →
      ∀ T : Finset Nat, (T ⊆ X ∧ f T = false ∧ ∀ T' ⊂ T, f T' = true) ↔ T = ∅) ∧
    -- [DS16-E2]: MAJ_3 not read-once
    ¬ IsReadOnceOn ({0, 1, 2} : Finset Nat) (thresholdFn {0, 1, 2} 2) ∧
    -- [DS16-E3]: nonlinear counterexample to literal Prop. 4.5
    (let t := LTerm.or (.var 0) (.and (.var 0) (.var 1))
     IsMinterm (LTerm.and (.var 0) (.var 1)).vars (LTerm.and (.var 0) (.var 1)).evalSet {0, 1} ∧
     ¬ IsMinterm t.vars t.evalSet {0, 1}) ∧
    -- [DS16-E4]: n = 8 nontrivial witness with equal e_∧ (5 -> 5)
    (∃ s t : LTerm, s.IsLinear ∧ t.IsLinear ∧ s.vars = t.vars ∧ s.vars.card = 8 ∧
      s.eAnd = 5 ∧ t.eAnd = 5 ∧ FnLt s.vars s.evalSet t.evalSet ∧ ¬ IsTrivial s t) ∧
    -- [DS16-E5]: literal Lem. 6.3(1) t' ∨ u ≤ t unsound
    (let s := LTerm.and (.var 0) (.and (.var 1) (.var 2))
     let t := LTerm.and (.or (.var 0) (.var 1)) (.var 2)
     let t' := LTerm.and (.var 1) (.var 2)
     FnLe s.vars s.evalSet t.evalSet ∧ IsTrivialAt s t 0 ∧
     ∀ u : LTerm, u.vars = {0} → ¬ FnLe s.vars (LTerm.or t' u).evalSet t.evalSet) ∧
    -- [DS16-E6]: Das 2013 Def. 20 swapped supermix unsound
    ¬ FnLe ({0, 1, 2} : Finset Nat)
      (LTerm.or (.var 0) (.and (.var 1) (.var 2))).evalSet
      (LTerm.and (.var 0) (.or (.var 1) (.var 2))).evalSet := by
  exact ⟨fun h0 => ds16_E1_literal_maxterm_degenerate h0,
    ds16_E2_maj3_not_readOnce,
    ds16_E3_prop4_5_nonlinear_counterexample,
    ⟨_, _, ds16_E4_equal_eAnd_nontrivial_witness⟩,
    ds16_E5_lem6_3_literal_unsound,
    ds16_E6_das13_def20_supermix_unsound⟩

end PNP.DS16LinearRewriting
