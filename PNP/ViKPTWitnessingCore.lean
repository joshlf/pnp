/-
Copyright (c) 2026 P=NP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: P=NP Formalization Team
-/
import PNP.ViHierarchyWitnessing

/-!
# KPT Witnessing Core: `checkWitD` Completeness, `LinearKPT`, and Sequent Combinators

This module lays the core foundation for Krajíček–Pudlák–Takeuti (KPT) interactive witnessing
of `Σ^B_{i+1}` theorems in `V^i` (`1 ≤ i`), extracted from `ViProof (lvl + 1)`:

1. **Canonical Checker Completeness & `SameGEnv` Invariance (`CheckWitDCompletenessAndEnv`):**
   - `checkWitDVec_complete`, `checkWitD_complete`, `checkWitD_congr_freeStr`, `SameGEnv`,
     and filtered goal output slots `outSlotsKPT`.
2. **Bounded-Round `SOKPTProtocol` & Linear Extraction Trees (`LinearKPTCombinators`):**
   - `SOKPTProtocol lvl r`, `Wins`, `WinsDelta`, `adaptHistAux_to_delta`, `LinearKPT`,
     `seqCompose`, `altChoose`, and `LinearKPT.compileAux`.
3. **KPT Sequent Adapters & Structural/Negation Combinators (`KPTSequentExtraction`):**
   - `KPTExtractor`, generic adapters (`kpt_transform`, `kpt_guardStepU`, `kpt_altBranch`,
     `kpt_seqSlotCombine`), `kpt_adaptRightNeg`/`kpt_adaptLeftPos`, structural rules, `S0Lift`,
     negation rules, and `kpt_andL`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

section CheckWitDCompletenessAndEnv

/-- Bounded vector completeness helper for `checkWitDVec`. -/
theorem checkWitDVec_complete (x : Nat) (chk : (Nat → Nat) → (Nat → Word) → Word → Bool)
    (P : (Nat → Nat) → (Nat → Word) → Prop)
    (hchk : ∀ ρ σ, P ρ σ → ∃ w : Word, chk ρ σ w = true) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word) (idx rem : Nat),
      (∀ k, idx ≤ k → k < idx + rem → P (updateEnv ρ x k) σ) →
      ∃ w : Word, checkWitDVec x chk ρ σ idx rem w = true
  | _, _, _, 0, _ => ⟨[], by simp [checkWitDVec]⟩
  | ρ, σ, idx, rem + 1, hP => by
      obtain ⟨w₀, hw₀⟩ := hchk (updateEnv ρ x idx) σ (hP idx (Nat.le_refl _) (by omega))
      obtain ⟨wt, hwt⟩ := checkWitDVec_complete x chk P hchk ρ σ (idx + 1) rem
        (fun k hk1 hk2 => hP k (Nat.le_of_succ_le hk1) (by omega))
      refine ⟨pairWord w₀ wt, ?_⟩
      dsimp only [checkWitDVec]
      simp only [fstWord_pairWord, sndWord_pairWord, decide_true, Bool.true_and, hw₀, hwt]

/-- Completeness of `checkWitD`: every true `Σ^B_{lvl+1}` formula (for `pol = true`) and every
false `Π^B_{lvl+1}` formula (for `pol = false`) admits a canonical witness accepted by
`checkWitD lvl pol`. -/
theorem checkWitD_complete (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word),
      (if pol then IsSigmaB (lvl + 1) φ = true ∧ satSO ρ σ φ
       else IsPiB (lvl + 1) φ = true ∧ ¬ satSO ρ σ φ) →
      ∃ w : Word, checkWitD lvl pol ρ σ φ w = true
  | φ, pol, ρ, σ, h => by
      by_cases hlow : IsDeltaB (lvl + 1) φ = true
      · refine ⟨[], ?_⟩
        rw [checkWitD.eq_def]
        simp only [hlow, ↓reduceIte, decide_true, Bool.true_and]
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [Bool.not_eq_true']
          by_contra ht
          exact h.2 ((evalSOBool_iff_satSO φ ρ σ).mp (Bool.eq_true_of_not_eq_false ht))
        · simp only [↓reduceIte] at h ⊢
          exact (evalSOBool_iff_satSO φ ρ σ).mpr h.2
      · have hlowF : IsDeltaB (lvl + 1) φ = false := Bool.eq_false_iff.mpr hlow
        cases φ with
        | s0 φ₀ =>
            have : IsDeltaB (lvl + 1) (.s0 φ₀) = true := by simp [IsDeltaB]
            exact absurd this hlow
        | neg ψ =>
            have h' : if !pol then IsSigmaB (lvl + 1) ψ = true ∧ satSO ρ σ ψ
                else IsPiB (lvl + 1) ψ = true ∧ ¬ satSO ρ σ ψ := by
              cases pol
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  isPiB_neg, satSO] at h ⊢
                exact ⟨h.1, not_not.mp h.2⟩
              · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
                  isSigmaB_neg, satSO] at h ⊢
                exact h
            obtain ⟨w, hw⟩ := checkWitD_complete lvl ψ (!pol) ρ σ h'
            refine ⟨w, ?_⟩
            rw [checkWitD.eq_def]
            simpa [hlowF] using hw
        | and a b =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_and,
                Bool.and_eq_true, satSO, not_and] at h
              by_cases ha : satSO ρ σ a
              · have hb : ¬ satSO ρ σ b := fun hbt => h.2 ha hbt
                obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b false ρ σ ⟨h.1.2, hb⟩
                refine ⟨pairWord [true] wb, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwb]
              · obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a false ρ σ ⟨h.1.1, ha⟩
                refine ⟨pairWord [false] wa, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwa]
            · simp only [↓reduceIte, isSigmaB_succ_and, Bool.and_eq_true, satSO] at h
              obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a true ρ σ ⟨h.1.1, h.2.1⟩
              obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b true ρ σ ⟨h.1.2, h.2.2⟩
              refine ⟨pairWord wa wb, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hwa, hwb]
        | or a b =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_or,
                Bool.and_eq_true, satSO, not_or] at h
              obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a false ρ σ ⟨h.1.1, h.2.1⟩
              obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b false ρ σ ⟨h.1.2, h.2.2⟩
              refine ⟨pairWord wa wb, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hwa, hwb]
            · simp only [↓reduceIte, isSigmaB_succ_or, Bool.and_eq_true, satSO] at h
              rcases h.2 with ha | hb
              · obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a true ρ σ ⟨h.1.1, ha⟩
                refine ⟨pairWord [false] wa, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwa]
              · obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b true ρ σ ⟨h.1.2, hb⟩
                refine ⟨pairWord [true] wb, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwb]
        | imp a b =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_imp,
                Bool.and_eq_true, satSO, not_imp] at h
              obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a true ρ σ ⟨h.1.1, h.2.1⟩
              obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b false ρ σ ⟨h.1.2, h.2.2⟩
              refine ⟨pairWord wa wb, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hwa, hwb]
            · simp only [↓reduceIte, isSigmaB_succ_imp, Bool.and_eq_true, satSO] at h
              by_cases ha : satSO ρ σ a
              · obtain ⟨wb, hwb⟩ := checkWitD_complete lvl b true ρ σ ⟨h.1.2, h.2 ha⟩
                refine ⟨pairWord [true] wb, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwb]
              · obtain ⟨wa, hwa⟩ := checkWitD_complete lvl a false ρ σ ⟨h.1.1, ha⟩
                refine ⟨pairWord [false] wa, ?_⟩
                rw [checkWitD.eq_def]
                simp [hlowF, hwa]
        | bAll x b ψ =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_bAll, satSO] at h
              have hex : ∃ m < b.eval ρ σ, ¬ satSO (updateEnv ρ x m) σ ψ := by
                by_contra hnone
                exact h.2 fun m hm => by
                  by_contra hns; exact hnone ⟨m, hm, hns⟩
              obtain ⟨m, hm, hns⟩ := hex
              obtain ⟨ws, hws⟩ := checkWitD_complete lvl ψ false (updateEnv ρ x m) σ ⟨h.1, hns⟩
              refine ⟨pairWord (List.replicate m true) ws, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hm, hws]
            · simp only [↓reduceIte, isSigmaB_succ_bAll, satSO] at h
              obtain ⟨w, hw⟩ := checkWitDVec_complete x (checkWitD lvl true · · ψ)
                (fun ρ' σ' => IsSigmaB (lvl + 1) ψ = true ∧ satSO ρ' σ' ψ)
                (fun ρ' σ' hp => checkWitD_complete lvl ψ true ρ' σ' hp)
                ρ σ 0 (b.eval ρ σ) (fun k _ hk => ⟨h.1, h.2 k (by omega)⟩)
              refine ⟨w, ?_⟩
              rw [checkWitD.eq_def]
              simpa [hlowF] using hw
        | bEx x b ψ =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_bEx, satSO] at h
              obtain ⟨w, hw⟩ := checkWitDVec_complete x (checkWitD lvl false · · ψ)
                (fun ρ' σ' => IsPiB (lvl + 1) ψ = true ∧ ¬ satSO ρ' σ' ψ)
                (fun ρ' σ' hp => checkWitD_complete lvl ψ false ρ' σ' hp)
                ρ σ 0 (b.eval ρ σ) (fun k _ hk => ⟨h.1, fun hs => h.2 ⟨k, by omega, hs⟩⟩)
              refine ⟨w, ?_⟩
              rw [checkWitD.eq_def]
              simpa [hlowF] using hw
            · simp only [↓reduceIte, isSigmaB_succ_bEx, satSO] at h
              obtain ⟨m, hm, hsat⟩ := h.2
              obtain ⟨ws, hws⟩ := checkWitD_complete lvl ψ true (updateEnv ρ x m) σ ⟨h.1, hsat⟩
              refine ⟨pairWord (List.replicate m true) ws, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hm, hws]
        | exStr Y t ψ =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hs : IsSigmaB (lvl + 1) (.exStr Y t ψ) = true :=
                isSigmaB_mono (Nat.le_succ lvl) (.exStr Y t ψ)
                  (by simpa [isPiB_succ_exStr] using h.1)
              have hd : IsDeltaB (lvl + 1) (.exStr Y t ψ) = true := by
                simp [IsDeltaB, hs, h.1]
              exact absurd hd hlow
            · simp only [↓reduceIte, isSigmaB_succ_exStr, satSO] at h
              obtain ⟨W, hWlen, hWsat⟩ := h.2
              obtain ⟨ws, hws⟩ := checkWitD_complete lvl ψ true ρ (updateEnv σ Y W) ⟨h.1, hWsat⟩
              refine ⟨pairWord W ws, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hWlen, hws]
        | allStr Y t ψ =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_allStr, satSO] at h
              have hex : ∃ W : Word, W.length = t.eval ρ σ ∧ ¬ satSO ρ (updateEnv σ Y W) ψ := by
                by_contra hnone
                exact h.2 fun W hW => by
                  by_contra hns; exact hnone ⟨W, hW, hns⟩
              obtain ⟨W, hWlen, hWnsat⟩ := hex
              obtain ⟨ws, hws⟩ := checkWitD_complete lvl ψ false ρ (updateEnv σ Y W) ⟨h.1, hWnsat⟩
              refine ⟨pairWord W ws, ?_⟩
              rw [checkWitD.eq_def]
              simp [hlowF, hWlen, hws]
            · simp only [↓reduceIte] at h
              have hp : IsPiB (lvl + 1) (.allStr Y t ψ) = true :=
                isPiB_mono (Nat.le_succ lvl) (.allStr Y t ψ)
                  (by simpa [isSigmaB_succ_allStr] using h.1)
              have hd : IsDeltaB (lvl + 1) (.allStr Y t ψ) = true := by
                simp [IsDeltaB, h.1, hp]
              exact absurd hd hlow
termination_by φ _ _ _ _ => sizeOf φ

/-- Canonical goal formula shape for second-order KPT witnessing: `∃ Y ≤ t₁, ∀ Z ≤ t₂, ψ`. -/
def kptGoal (Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula) : SOFormula :=
  .exStr Y t₁ (.allStr Z t₂ ψ)

/-- Invariance of `NumTerm.eval` under two string environments agreeing on all variables with
`t.hasStrVar X = true`. -/
theorem numTerm_eval_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) :
    ∀ (t : NumTerm), (∀ X, t.hasStrVar X = true → σ₁ X = σ₂ X) →
      t.eval ρ σ₁ = t.eval ρ σ₂
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len X, h => by
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg List.length (h X (by simp [NumTerm.hasStrVar]))
  | .add a b, h => by
      have ha := numTerm_eval_congr_str ρ σ₁ σ₂ a fun X hX =>
        h X (by simp [NumTerm.hasStrVar, hX])
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [NumTerm.hasStrVar, hX])
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      omega
  | .mul a b, h => by
      have ha := numTerm_eval_congr_str ρ σ₁ σ₂ a fun X hX =>
        h X (by simp [NumTerm.hasStrVar, hX])
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [NumTerm.hasStrVar, hX])
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      rw [ha, hb]

/-- Invariance of `satSigmaB0` under string environments agreeing on free variables. -/
theorem satSigmaB0_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) :
    ∀ (φ : SigmaB0Form), (∀ X, φ.hasStrVar X = true → σ₁ X = σ₂ X) →
      satSigmaB0 ρ σ₁ φ = satSigmaB0 ρ σ₂ φ
  | .eq t₁ t₂, h => by
      have h1 := numTerm_eval_congr_str ρ σ₁ σ₂ t₁ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      have h2 := numTerm_eval_congr_str ρ σ₁ σ₂ t₂ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      simp only [satSigmaB0]; rw [h1, h2]
  | .le t₁ t₂, h => by
      have h1 := numTerm_eval_congr_str ρ σ₁ σ₂ t₁ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      have h2 := numTerm_eval_congr_str ρ σ₁ σ₂ t₂ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      simp only [satSigmaB0]; rw [h1, h2]
  | .lt t₁ t₂, h => by
      have h1 := numTerm_eval_congr_str ρ σ₁ σ₂ t₁ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      have h2 := numTerm_eval_congr_str ρ σ₁ σ₂ t₂ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      simp only [satSigmaB0]; rw [h1, h2]
  | .mem t X, h => by
      have ht := numTerm_eval_congr_str ρ σ₁ σ₂ t fun Y hY =>
        h Y (by simp [SigmaB0Form.hasStrVar, hY])
      have hX := h X (by simp [SigmaB0Form.hasStrVar])
      dsimp only [satSigmaB0]
      rw [ht, hX]
  | .const _, _ => rfl
  | .neg φ, h => congrArg (!·) (satSigmaB0_congr_str ρ σ₁ σ₂ φ h)
  | .and φ ψ, h => by
      have h1 := satSigmaB0_congr_str ρ σ₁ σ₂ φ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      have h2 := satSigmaB0_congr_str ρ σ₁ σ₂ ψ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      dsimp only [satSigmaB0]
      rw [h1, h2]
  | .or φ ψ, h => by
      have h1 := satSigmaB0_congr_str ρ σ₁ σ₂ φ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      have h2 := satSigmaB0_congr_str ρ σ₁ σ₂ ψ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      dsimp only [satSigmaB0]
      rw [h1, h2]
  | .bAll x b φ, h => by
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      dsimp only [satSigmaB0]
      rw [hb]
      congr 1; funext k
      exact satSigmaB0_congr_str (updateEnv ρ x k) σ₁ σ₂ φ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
  | .bEx x b φ, h => by
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])
      dsimp only [satSigmaB0]
      rw [hb]
      congr 1; funext k
      exact satSigmaB0_congr_str (updateEnv ρ x k) σ₁ σ₂ φ fun X hX =>
        h X (by simp [SigmaB0Form.hasStrVar, hX])

/-- Invariance of `evalSOBool` under string environments agreeing on all free string variables. -/
theorem evalSOBool_congr_freeStr :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ X, φ.hasFreeStrVar X = true → σ₁ X = σ₂ X) →
      evalSOBool ρ σ₁ φ = evalSOBool ρ σ₂ φ
  | .s0 φ₀, ρ, σ₁, σ₂, h => satSigmaB0_congr_str ρ σ₁ σ₂ φ₀ h
  | .neg φ, ρ, σ₁, σ₂, h => congrArg (!·) (evalSOBool_congr_freeStr φ ρ σ₁ σ₂ h)
  | .and a b, ρ, σ₁, σ₂, h => by
      have ha := evalSOBool_congr_freeStr a ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      have hb := evalSOBool_congr_freeStr b ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [ha, hb]
  | .or a b, ρ, σ₁, σ₂, h => by
      have ha := evalSOBool_congr_freeStr a ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      have hb := evalSOBool_congr_freeStr b ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [ha, hb]
  | .imp a b, ρ, σ₁, σ₂, h => by
      have ha := evalSOBool_congr_freeStr a ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      have hb := evalSOBool_congr_freeStr b ρ σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [ha, hb]
  | .bAll x b φ, ρ, σ₁, σ₂, h => by
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [hb]
      congr 1; funext k
      exact evalSOBool_congr_freeStr φ (updateEnv ρ x k) σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
  | .bEx x b φ, ρ, σ₁, σ₂, h => by
      have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [hb]
      congr 1; funext k
      exact evalSOBool_congr_freeStr φ (updateEnv ρ x k) σ₁ σ₂ fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
  | .exStr W t φ, ρ, σ₁, σ₂, h => by
      have ht := numTerm_eval_congr_str ρ σ₁ σ₂ t fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [ht]
      congr 1; funext w
      exact evalSOBool_congr_freeStr φ ρ (updateEnv σ₁ W w) (updateEnv σ₂ W w) fun X hX => by
        by_cases hXW : X = W
        · subst hXW; simp [updateEnv]
        · simp only [updateEnv, hXW, ↓reduceIte]
          exact h X (by simp [SOFormula.hasFreeStrVar, Ne.symm hXW, hX])
  | .allStr W t φ, ρ, σ₁, σ₂, h => by
      have ht := numTerm_eval_congr_str ρ σ₁ σ₂ t fun X hX =>
        h X (by simp [SOFormula.hasFreeStrVar, hX])
      dsimp only [evalSOBool]; rw [ht]
      congr 1; funext w
      exact evalSOBool_congr_freeStr φ ρ (updateEnv σ₁ W w) (updateEnv σ₂ W w) fun X hX => by
        by_cases hXW : X = W
        · subst hXW; simp [updateEnv]
        · simp only [updateEnv, hXW, ↓reduceIte]
          exact h X (by simp [SOFormula.hasFreeStrVar, Ne.symm hXW, hX])

private theorem checkWitDVec_congr (ρ' : Nat → Nat) (x : Nat)
    (chk : (Nat → Nat) → (Nat → Word) → Word → Bool) (σ₁ σ₂ : Nat → Word) :
    ∀ (idx rem : Nat) (w : Word),
      (∀ k, ∀ w', chk (updateEnv ρ' x k) σ₁ w' = chk (updateEnv ρ' x k) σ₂ w') →
      checkWitDVec x chk ρ' σ₁ idx rem w = checkWitDVec x chk ρ' σ₂ idx rem w
  | _, 0, _, _ => rfl
  | idx, rem + 1, w, hchk => by
      dsimp only [checkWitDVec]
      rw [hchk idx (fstWord w), checkWitDVec_congr ρ' x chk σ₁ σ₂ (idx + 1) rem (sndWord w) hchk]

/-- Invariance of `checkWitD` under two string environments agreeing on all free string
variables of `φ`. -/
theorem checkWitD_congr_freeStr (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (w : Word),
      (∀ X, φ.hasFreeStrVar X = true → σ₁ X = σ₂ X) →
      checkWitD lvl pol ρ σ₁ φ w = checkWitD lvl pol ρ σ₂ φ w
  | φ, pol, ρ, σ₁, σ₂, w, h => by
      by_cases hlow : IsDeltaB (lvl + 1) φ = true
      · rw [checkWitD.eq_def, checkWitD.eq_def]
        simp only [hlow, ↓reduceIte, evalSOBool_congr_freeStr φ ρ σ₁ σ₂ h]
      · have hlowF : IsDeltaB (lvl + 1) φ = false := Bool.eq_false_iff.mpr hlow
        rw [checkWitD.eq_def, checkWitD.eq_def]
        simp only [hlowF, Bool.false_eq_true, ↓reduceIte]
        cases φ with
        | s0 _ => rfl
        | neg ψ => exact checkWitD_congr_freeStr lvl ψ (!pol) ρ σ₁ σ₂ w h
        | and a b =>
            have ha : ∀ p' w', checkWitD lvl p' ρ σ₁ a w' = checkWitD lvl p' ρ σ₂ a w' :=
              fun p' w' => checkWitD_congr_freeStr lvl a p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            have hb : ∀ p' w', checkWitD lvl p' ρ σ₁ b w' = checkWitD lvl p' ρ σ₂ b w' :=
              fun p' w' => checkWitD_congr_freeStr lvl b p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol <;> simp [ha, hb]
        | or a b =>
            have ha : ∀ p' w', checkWitD lvl p' ρ σ₁ a w' = checkWitD lvl p' ρ σ₂ a w' :=
              fun p' w' => checkWitD_congr_freeStr lvl a p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            have hb : ∀ p' w', checkWitD lvl p' ρ σ₁ b w' = checkWitD lvl p' ρ σ₂ b w' :=
              fun p' w' => checkWitD_congr_freeStr lvl b p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol <;> simp [ha, hb]
        | imp a b =>
            have ha : ∀ p' w', checkWitD lvl p' ρ σ₁ a w' = checkWitD lvl p' ρ σ₂ a w' :=
              fun p' w' => checkWitD_congr_freeStr lvl a p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            have hb : ∀ p' w', checkWitD lvl p' ρ σ₁ b w' = checkWitD lvl p' ρ σ₂ b w' :=
              fun p' w' => checkWitD_congr_freeStr lvl b p' ρ σ₁ σ₂ w' fun X hX =>
                h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol <;> simp [ha, hb]
        | bAll x b ψ =>
            have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
              h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol
            · dsimp only; rw [hb]
              congr 1
              exact checkWitD_congr_freeStr lvl ψ false (updateEnv ρ x (fstWord w).length)
                σ₁ σ₂ (sndWord w) fun X hX => h X (by simp [SOFormula.hasFreeStrVar, hX])
            · dsimp only; rw [hb]
              exact checkWitDVec_congr ρ x (checkWitD lvl true · · ψ) σ₁ σ₂ 0 (b.eval ρ σ₂) w
                fun k w' => checkWitD_congr_freeStr lvl ψ true (updateEnv ρ x k) σ₁ σ₂ w'
                  fun X hX => h X (by simp [SOFormula.hasFreeStrVar, hX])
        | bEx x b ψ =>
            have hb := numTerm_eval_congr_str ρ σ₁ σ₂ b fun X hX =>
              h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol
            · dsimp only; rw [hb]
              exact checkWitDVec_congr ρ x (checkWitD lvl false · · ψ) σ₁ σ₂ 0 (b.eval ρ σ₂) w
                fun k w' => checkWitD_congr_freeStr lvl ψ false (updateEnv ρ x k) σ₁ σ₂ w'
                  fun X hX => h X (by simp [SOFormula.hasFreeStrVar, hX])
            · dsimp only; rw [hb]
              congr 1
              exact checkWitD_congr_freeStr lvl ψ true (updateEnv ρ x (fstWord w).length)
                σ₁ σ₂ (sndWord w) fun X hX => h X (by simp [SOFormula.hasFreeStrVar, hX])
        | exStr W t ψ =>
            have ht := numTerm_eval_congr_str ρ σ₁ σ₂ t fun X hX =>
              h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol
            · rfl
            · dsimp only; rw [ht]
              congr 1
              exact checkWitD_congr_freeStr lvl ψ true ρ
                (updateEnv σ₁ W (fstWord w)) (updateEnv σ₂ W (fstWord w)) (sndWord w)
                fun X hX => by
                  by_cases hXW : X = W
                  · subst hXW; simp [updateEnv]
                  · simp only [updateEnv, hXW, ↓reduceIte]
                    exact h X (by simp [SOFormula.hasFreeStrVar, Ne.symm hXW, hX])
        | allStr W t ψ =>
            have ht := numTerm_eval_congr_str ρ σ₁ σ₂ t fun X hX =>
              h X (by simp [SOFormula.hasFreeStrVar, hX])
            cases pol
            · dsimp only; rw [ht]
              congr 1
              exact checkWitD_congr_freeStr lvl ψ false ρ
                (updateEnv σ₁ W (fstWord w)) (updateEnv σ₂ W (fstWord w)) (sndWord w)
                fun X hX => by
                  by_cases hXW : X = W
                  · subst hXW; simp [updateEnv]
                  · simp only [updateEnv, hXW, ↓reduceIte]
                    exact h X (by simp [SOFormula.hasFreeStrVar, Ne.symm hXW, hX])
            · rfl
termination_by φ _ _ _ _ _ => sizeOf φ

/-- Free-variable agreement predicate linking a working environment `u` to the root input `u₀`
for the non-low goal formula `G`. -/
def SameGEnv (G : SOFormula) (u₀ u : Word) : Prop :=
  numEnvOf u = numEnvOf u₀ ∧ ∀ X, G.hasFreeStrVar X = true → strEnvOf u X = strEnvOf u₀ X

/-- Reflexivity of `SameGEnv`. -/
theorem sameGEnv_refl (G : SOFormula) (u : Word) : SameGEnv G u u :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Updating an unused string variable `Z` (`G.hasFreeStrVar Z = false`) preserves `SameGEnv`. -/
theorem sameGEnv_updStrEnv_unused {G : SOFormula} {Z : Nat} (hZ : G.hasFreeStrVar Z = false)
    {u₀ u : Word} (s : Word) (h : SameGEnv G u₀ u) :
    SameGEnv G u₀ (updStrEnv Z s u) := by
  refine ⟨by simp [h.1], fun X hX => ?_⟩
  simp only [strEnvOf_updStrEnv]
  have hXZ : X ≠ Z := fun heq => by subst heq; simp [hZ] at hX
  rw [updateEnv_ne _ s hXZ]
  exact h.2 X hX

/-- Transfer `t₁` evaluation across `SameGEnv` for `kptGoal Y t₁ Z t₂ ψ`. -/
theorem sameGEnv_len1_eq {Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {u₀ u : Word} (h : SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u) :
    t₁.eval (numEnvOf u) (strEnvOf u) = t₁.eval (numEnvOf u₀) (strEnvOf u₀) := by
  rw [h.1]
  exact numTerm_eval_congr_str (numEnvOf u₀) (strEnvOf u) (strEnvOf u₀) t₁ fun X hX =>
    h.2 X (by simp [kptGoal, SOFormula.hasFreeStrVar, hX])

/-- Transfer `checkWitD lvl false ... (.allStr Z t₂ ψ)` across `SameGEnv`. -/
theorem sameGEnv_checkWitD_allStr_eq (lvl : Nat) {Y : Nat} {t₁ : NumTerm} {Z : Nat}
    {t₂ : NumTerm} {ψ : SOFormula} {u₀ u : Word} (S W : Word)
    (h : SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u) :
    checkWitD lvl false (numEnvOf u) (updateEnv (strEnvOf u) Y S) (.allStr Z t₂ ψ) W =
      checkWitD lvl false (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S) (.allStr Z t₂ ψ) W := by
  rw [h.1]
  exact checkWitD_congr_freeStr lvl (.allStr Z t₂ ψ) false (numEnvOf u₀)
    (updateEnv (strEnvOf u) Y S) (updateEnv (strEnvOf u₀) Y S) W fun X hX => by
      by_cases hXY : X = Y
      · subst hXY; simp [updateEnv]
      · simp only [updateEnv, hXY, ↓reduceIte]
        exact h.2 X (by
          dsimp only [kptGoal]
          rw [SOFormula.hasFreeStrVar]
          simp only [Ne.symm hXY, ↓reduceIte, hX, Bool.or_true])

/-- Filtered output slots for KPT sequent extraction: drops occurrences of the non-low goal `G`
from `Δ` while keeping all remaining output slots in order. -/
def outSlotsKPT (lvl : Nat) (G : SOFormula) (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  (Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)

/-- Input slots ignore occurrences of `G` when `G` is not strict `Π^B_{lvl+1}`. -/
@[simp] theorem filterMap_inRight_filter_ne {lvl : Nat} {G : SOFormula}
    (hP : isStrictPiD lvl G = false) :
    ∀ Δ : List SOFormula,
      (Δ.filter (fun δ => decide (δ ≠ G))).filterMap (inRightSlotD lvl) =
        Δ.filterMap (inRightSlotD lvl)
  | [] => rfl
  | δ :: rest => by
      have ih := filterMap_inRight_filter_ne hP rest
      rw [List.filter_cons]
      by_cases hδ : δ = G
      · subst hδ
        have hf : decide (δ ≠ δ) = false := decide_eq_false (not_not.mpr rfl)
        simp only [hf, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, inRightSlotD, hP, ih]
      · have ht : decide (δ ≠ G) = true := decide_eq_true hδ
        simp only [ht, ↓reduceIte, List.filterMap_cons]
        cases hopt : inRightSlotD lvl δ
        · exact ih
        · exact congrArg (_ :: ·) ih

/-- When `G ∉ Δ`, `outSlotsKPT` coincides identically with `outSlotsD`. -/
theorem outSlotsKPT_eq_outSlotsD_of_not_mem {lvl : Nat} {G : SOFormula} {Γ Δ : List SOFormula}
    (h : G ∉ Δ) : outSlotsKPT lvl G Γ Δ = outSlotsD lvl Γ Δ := by
  dsimp only [outSlotsKPT, outSlotsD]
  have hfilt : Δ.filter (fun δ => decide (δ ≠ G)) = Δ := by
    refine List.filter_eq_self.mpr fun δ hδ => ?_
    exact decide_eq_true (fun heq => h (heq ▸ hδ))
  rw [hfilt]

/-- `AllSigmaOrPiB (lvl + 1) Δ = true` implies `G ∉ Δ` whenever `IsSigmaOrPiB (lvl + 1) G = false`. -/
theorem not_mem_of_allSigmaOrPiB {r : Nat} {G : SOFormula} {Δ : List SOFormula}
    (hG : IsSigmaOrPiB r G = false) (hΔ : AllSigmaOrPiB r Δ = true) : G ∉ Δ := by
  intro hmem
  have h1 := List.all_eq_true.mp hΔ G hmem
  rw [hG] at h1
  cases h1

/-- Head `G` cancels in `outSlotsKPT`. -/
@[simp] theorem outSlotsKPT_cons_goal (lvl : Nat) (G : SOFormula) (Γ Δ : List SOFormula) :
    outSlotsKPT lvl G Γ (G :: Δ) = outSlotsKPT lvl G Γ Δ := by
  simp [outSlotsKPT]

/-- Head `φ ≠ G` unfolds `outSlotsKPT`. -/
theorem outSlotsKPT_cons_ne {lvl : Nat} {G φ : SOFormula} (hne : φ ≠ G)
    (Γ Δ : List SOFormula) :
    outSlotsKPT lvl G Γ (φ :: Δ) =
      match outRightSlotD lvl φ with
      | none => outSlotsKPT lvl G Γ Δ
      | some s => s :: outSlotsKPT lvl G Γ Δ := by
  dsimp only [outSlotsKPT]
  rw [List.filter_cons, decide_eq_true hne]
  simp only [↓reduceIte, List.filterMap_cons]
  cases hopt : outRightSlotD lvl φ <;> simp

/-- Swapping adjacent elements `φ ψ` in `Δ` swaps/preserves `outSlotsKPT` symmetrically with `exchR`. -/
theorem filter_ne_swap (G φ ψ : SOFormula) (Δ₁ Δ₂ : List SOFormula) :
    (Δ₁ ++ ψ :: φ :: Δ₂).filter (fun δ => decide (δ ≠ G)) =
      (Δ₁.filter (fun δ => decide (δ ≠ G))) ++
        (if decide (ψ ≠ G) then [ψ] else []) ++
        (if decide (φ ≠ G) then [φ] else []) ++
        (Δ₂.filter (fun δ => decide (δ ≠ G))) := by
  simp only [List.filter_append, List.filter_cons, List.filter_nil, List.append_assoc]
  split_ifs <;> simp

end CheckWitDCompletenessAndEnv

section LinearKPTCombinators

/-- Bounded-round interactive Student–Teacher KPT protocol in `FP^{Σᵖ_{lvl}}`. -/
inductive SOKPTProtocol (lvl : Nat) : Nat → Type where
  | single (f : Word → Word) (hf : InBM_FP_SigmaP lvl f) : SOKPTProtocol lvl 1
  | step (f : Word → Word) (hf : InBM_FP_SigmaP lvl f) {r : Nat}
      (next : SOKPTProtocol lvl r) : SOKPTProtocol lvl (r + 1)

/-- Auxiliary winning semantics for `SOKPTProtocol` against a general `checkWitD lvl false`
Teacher on `(.allStr Z t₂ ψ)`, parameterized by input `u₀` and accumulated Teacher history `hist`. -/
def SOKPTProtocol.WinsAux (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula)
    (u₀ hist : Word) : {r : Nat} → SOKPTProtocol lvl r → Prop
  | _, .single f _ =>
      let S := f hist
      S.length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧
      ∀ W : Word, W.length = t₂.eval (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S) →
        satSO (numEnvOf u₀) (updateEnv (updateEnv (strEnvOf u₀) Y S) Z W) ψ
  | _, .step f _ next =>
      let S := f hist
      S.length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧
      ∀ W_full : Word,
        checkWitD lvl false (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S)
          (.allStr Z t₂ ψ) W_full = true →
        next.WinsAux lvl Y t₁ Z t₂ ψ u₀ (pairWord hist W_full)

/-- Winning semantics of `P : SOKPTProtocol lvl r` starting at `hist = u₀`. -/
def SOKPTProtocol.Wins (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula)
    (u₀ : Word) {r : Nat} (P : SOKPTProtocol lvl r) : Prop :=
  P.WinsAux lvl Y t₁ Z t₂ ψ u₀ u₀

/-- Bare-word Teacher winning semantics for `SOKPTProtocol` when `ψ ∈ Δ^B_{lvl+1}` (`W : Word`
only, without inner `checkWitD` subwitnesses). -/
def SOKPTProtocol.WinsDeltaAux (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm)
    (ψ : SOFormula) (u₀ hist : Word) : {r : Nat} → SOKPTProtocol lvl r → Prop
  | _, .single f _ =>
      let S := f hist
      S.length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧
      ∀ W : Word, W.length = t₂.eval (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S) →
        satSO (numEnvOf u₀) (updateEnv (updateEnv (strEnvOf u₀) Y S) Z W) ψ
  | _, .step f _ next =>
      let S := f hist
      S.length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧
      ∀ W : Word,
        W.length = t₂.eval (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S) →
        ¬ satSO (numEnvOf u₀) (updateEnv (updateEnv (strEnvOf u₀) Y S) Z W) ψ →
        next.WinsDeltaAux lvl Y t₁ Z t₂ ψ u₀ (pairWord hist W)

/-- Top-level bare-word Teacher winning semantics starting from `hist = u₀`. -/
def SOKPTProtocol.WinsDelta (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm)
    (ψ : SOFormula) (u₀ : Word) {r : Nat} (P : SOKPTProtocol lvl r) : Prop :=
  P.WinsDeltaAux lvl Y t₁ Z t₂ ψ u₀ u₀

/-- Transform Teacher replies in `SOKPTProtocol` by precomposing history transformation `tr`
satisfying `tr (pairWord h W) = ...` on step transitions; used to adapt `W_full = pairWord W []`
for `IsDeltaB` formulas. -/
def SOKPTProtocol.adaptHistAux {lvl : Nat} (tr : Word → Word)
    (htr : InBM_FP_SigmaP lvl tr) :
    {r : Nat} → SOKPTProtocol lvl r → SOKPTProtocol lvl r
  | _, .single f hf => .single (fun h => f (tr h)) (inBM_FP_SigmaP_comp hf htr)
  | _, .step f hf next =>
      let tr' : Word → Word := fun q => pairWord (tr (fstWord q)) (pairWord (sndWord q) [])
      have htr' : InBM_FP_SigmaP lvl tr' :=
        inBM_FP_SigmaP_pair
          (inBM_FP_SigmaP_comp htr (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
            (inBM_FP_SigmaP_const []))
      .step (fun h => f (tr h)) (inBM_FP_SigmaP_comp hf htr) (next.adaptHistAux tr' htr')

/-- Convert any `SOKPTProtocol` winning against `checkWitD` into one winning under bare-word
`WinsDelta` whenever `IsDeltaB (lvl + 1) ψ = true` and `IsDeltaB (lvl + 1) (.allStr Z t₂ ψ) = false`. -/
theorem SOKPTProtocol.adaptHistAux_to_delta {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat}
    {t₂ : NumTerm} {ψ : SOFormula}
    (hDψ : IsDeltaB (lvl + 1) ψ = true)
    (hDall : IsDeltaB (lvl + 1) (.allStr Z t₂ ψ) = false)
    (u₀ : Word) :
    ∀ {r : Nat} (P : SOKPTProtocol lvl r) (tr : Word → Word) (htr : InBM_FP_SigmaP lvl tr)
      (h : Word),
      P.WinsAux lvl Y t₁ Z t₂ ψ u₀ (tr h) →
      (P.adaptHistAux tr htr).WinsDeltaAux lvl Y t₁ Z t₂ ψ u₀ h
  | _, .single _ _, _, _, _, hwin => hwin
  | _, .step f hf next, tr, htr, h, hwin => by
      dsimp only [SOKPTProtocol.adaptHistAux, SOKPTProtocol.WinsDeltaAux]
      dsimp only [SOKPTProtocol.WinsAux] at hwin
      refine ⟨hwin.1, fun W hWlen hWns => ?_⟩
      have hchk : checkWitD lvl false (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y (f (tr h)))
          (.allStr Z t₂ ψ) (pairWord W []) = true := by
        rw [checkWitD.eq_def]
        simp only [hDall, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          Bool.and_eq_true, decide_eq_true_eq, true_and, hWlen]
        rw [checkWitD.eq_def]
        simp only [hDψ, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true,
          Bool.not_eq_true']
        by_contra ht
        exact hWns ((evalSOBool_iff_satSO ψ _ _).mp (Bool.eq_true_of_not_eq_false ht))
      have hnext := hwin.2 (pairWord W []) hchk
      exact SOKPTProtocol.adaptHistAux_to_delta hDψ hDall u₀ next _ _ (pairWord h W)
        (by simpa [fstWord_pairWord, sndWord_pairWord] using hnext)

/-- Linear multi-round KPT extraction state machine in `FP^{Σᵖ_{lvl}}`. Input words have the form
`pairWord st hist` where `st` holds `(u₀, (u, rawIn))` (or a guarded state) and `hist` accumulates
nested `pairWord W_full ...` Teacher counterexamples. -/
inductive LinearKPT (lvl : Nat) : Nat → Type where
  | done (outFn : Word → Word) (hout : InBM_FP_SigmaP lvl outFn) : LinearKPT lvl 0
  | ask (propFn : Word → Word) (hprop : InBM_FP_SigmaP lvl propFn) {r : Nat}
      (next : LinearKPT lvl r) : LinearKPT lvl (r + 1)

/-- Execution semantics of `LinearKPT lvl r` relative to root `u₀`, goal target
`(.exStr Y t₁ (.allStr Z t₂ ψ))`, and leaf winning predicate `Q : Word → Prop`. -/
def LinearKPT.Runs {lvl : Nat} (Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula)
    (Q : Word → Prop) (u₀ : Word) : {r : Nat} → LinearKPT lvl r → Word → Prop
  | 0, .done outFn _, p => Q (outFn p)
  | _ + 1, .ask propFn _ next, p =>
      let S := propFn p
      S.length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧
      ∀ W_full : Word,
        checkWitD lvl false (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y S)
          (.allStr Z t₂ ψ) W_full = true →
        next.Runs Y t₁ Z t₂ ψ Q u₀ (pairWord (fstWord p) (pairWord W_full (sndWord p)))

/-- Precompose the state component `fstWord p` by `f : Word → Word` while keeping `hist` untouched. -/
def LinearKPT.precompSt {lvl : Nat} (f : Word → Word) (hf : InBM_FP_SigmaP lvl f) :
    {r : Nat} → LinearKPT lvl r → LinearKPT lvl r
  | 0, .done outFn hout =>
      .done (fun p => outFn (pairWord (f (fstWord p)) (sndWord p)))
        (inBM_FP_SigmaP_comp hout
          (inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_comp hf (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
            (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)))
  | _ + 1, .ask propFn hprop next =>
      .ask (fun p => propFn (pairWord (f (fstWord p)) (sndWord p)))
        (inBM_FP_SigmaP_comp hprop
          (inBM_FP_SigmaP_pair
            (inBM_FP_SigmaP_comp hf (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
            (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)))
        (next.precompSt f hf)

/-- Soundness of `LinearKPT.precompSt`. -/
theorem LinearKPT.precompSt_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q : Word → Prop} {u₀ : Word} (f : Word → Word) (hf : InBM_FP_SigmaP lvl f) :
    ∀ {r : Nat} (k : LinearKPT lvl r) (st hist : Word),
      k.Runs Y t₁ Z t₂ ψ Q u₀ (pairWord (f st) hist) →
      (k.precompSt f hf).Runs Y t₁ Z t₂ ψ Q u₀ (pairWord st hist)
  | 0, .done _ _, st, hist, h => by simpa [LinearKPT.precompSt, LinearKPT.Runs] using h
  | _ + 1, .ask _ _ next, st, hist, h => by
      simp only [LinearKPT.precompSt, LinearKPT.Runs, fstWord_pairWord, sndWord_pairWord] at h ⊢
      refine ⟨h.1, fun W hW => ?_⟩
      exact LinearKPT.precompSt_runs f hf next st (pairWord W hist) (h.2 W hW)

/-- Precompose an entire `(st, hist)` pair transformation `tr` through a `LinearKPT` machine,
forwarding Teacher replies across `ask` steps without index tracking. -/
def LinearKPT.precomp {lvl : Nat} (tr : Word → Word) (htr : InBM_FP_SigmaP lvl tr) :
    {r : Nat} → LinearKPT lvl r → LinearKPT lvl r
  | 0, .done outFn hout =>
      .done (fun p => outFn (tr p)) (inBM_FP_SigmaP_comp hout htr)
  | _ + 1, .ask propFn hprop next =>
      let tr' : Word → Word := fun q =>
        let prev := tr (pairWord (fstWord q) (sndWord (sndWord q)))
        pairWord (fstWord prev) (pairWord (fstWord (sndWord q)) (sndWord prev))
      have hprev : InBM_FP_SigmaP lvl (fun q => tr (pairWord (fstWord q) (sndWord (sndWord q)))) :=
        inBM_FP_SigmaP_comp htr
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair core_fst (core_snd_of core_snd)))
      have htr' : InBM_FP_SigmaP lvl tr' :=
        inBM_FP_SigmaP_pair (inBM_FP_SigmaP_fst hprev)
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of core_snd))
            (inBM_FP_SigmaP_snd hprev))
      .ask (fun p => propFn (tr p)) (inBM_FP_SigmaP_comp hprop htr) (next.precomp tr' htr')

/-- Soundness of `LinearKPT.precomp`. -/
theorem LinearKPT.precomp_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q : Word → Prop} {u₀ : Word} :
    ∀ {r : Nat} (k : LinearKPT lvl r) (tr : Word → Word) (htr : InBM_FP_SigmaP lvl tr)
      (st hist : Word),
      k.Runs Y t₁ Z t₂ ψ Q u₀ (tr (pairWord st hist)) →
      (k.precomp tr htr).Runs Y t₁ Z t₂ ψ Q u₀ (pairWord st hist)
  | 0, .done _ _, tr, htr, st, hist, h => by simpa [LinearKPT.precomp, LinearKPT.Runs] using h
  | _ + 1, .ask _ _ next, tr, htr, st, hist, h => by
      simp only [LinearKPT.precomp, LinearKPT.Runs] at h ⊢
      refine ⟨h.1, fun W hW => ?_⟩
      have hnext := h.2 W hW
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine LinearKPT.precomp_runs next _ _ st (pairWord W hist) ?_
      simpa [fstWord_pairWord, sndWord_pairWord] using hnext

/-- Postcompose leaf outputs using `(st, rawOut)` via `g : Word → Word`. -/
def LinearKPT.mapOutWithSt {lvl : Nat} (g : Word → Word) (hg : InBM_FP_SigmaP lvl g) :
    {r : Nat} → LinearKPT lvl r → LinearKPT lvl r
  | 0, .done outFn hout =>
      .done (fun p => g (pairWord (fstWord p) (outFn p)))
        (inBM_FP_SigmaP_comp hg
          (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) hout))
  | _ + 1, .ask propFn hprop next => .ask propFn hprop (next.mapOutWithSt g hg)

/-- Soundness of `LinearKPT.mapOutWithSt`. -/
theorem LinearKPT.mapOutWithSt_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q₁ Q₂ : Word → Prop} {u₀ : Word} (g : Word → Word)
    (hg : InBM_FP_SigmaP lvl g) :
    ∀ {r : Nat} (k : LinearKPT lvl r) (st hist : Word),
      (∀ rawOut, Q₁ rawOut → Q₂ (g (pairWord st rawOut))) →
      k.Runs Y t₁ Z t₂ ψ Q₁ u₀ (pairWord st hist) →
      (k.mapOutWithSt g hg).Runs Y t₁ Z t₂ ψ Q₂ u₀ (pairWord st hist)
  | 0, .done _ _, st, hist, himp, h => by
      simp only [LinearKPT.mapOutWithSt, LinearKPT.Runs, fstWord_pairWord] at h ⊢
      exact himp _ h
  | _ + 1, .ask _ _ next, st, hist, himp, h => by
      simp only [LinearKPT.mapOutWithSt, LinearKPT.Runs, fstWord_pairWord, sndWord_pairWord] at h ⊢
      exact ⟨h.1, fun W hW =>
        LinearKPT.mapOutWithSt_runs g hg next st (pairWord W hist) himp (h.2 W hW)⟩

/-- Postcompose leaf outputs without reading `st`. -/
def LinearKPT.mapOut {lvl : Nat} (g : Word → Word) (hg : InBM_FP_SigmaP lvl g) {r : Nat}
    (k : LinearKPT lvl r) : LinearKPT lvl r :=
  k.mapOutWithSt (fun q => g (sndWord q))
    (inBM_FP_SigmaP_comp hg (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))

/-- Soundness of `LinearKPT.mapOut`. -/
theorem LinearKPT.mapOut_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q₁ Q₂ : Word → Prop} {u₀ : Word} (g : Word → Word)
    (hg : InBM_FP_SigmaP lvl g) {r : Nat} (k : LinearKPT lvl r) (st hist : Word)
    (himp : ∀ rawOut, Q₁ rawOut → Q₂ (g rawOut))
    (h : k.Runs Y t₁ Z t₂ ψ Q₁ u₀ (pairWord st hist)) :
    (k.mapOut g hg).Runs Y t₁ Z t₂ ψ Q₂ u₀ (pairWord st hist) :=
  LinearKPT.mapOutWithSt_runs _ _ k st hist (fun w hw => by simpa [sndWord_pairWord] using himp w hw) h

/-- Guard a `LinearKPT` machine by a state predicate `condFn (fstWord p)`: when `true`, short-circuit
all queries via valid-length `dummyProp (fstWord p)` and return `fallbackFn (fstWord p)`. -/
def LinearKPT.guard {lvl : Nat} (condFn : Word → Bool)
    (hcond : InBM_FP_SigmaP lvl (fun st => [condFn st]))
    (fallbackFn : Word → Word) (hfallback : InBM_FP_SigmaP lvl fallbackFn)
    (dummyProp : Word → Word) (hdummy : InBM_FP_SigmaP lvl dummyProp) :
    {r : Nat} → LinearKPT lvl r → LinearKPT lvl r
  | 0, .done outFn hout =>
      .done (fun p => if condFn (fstWord p) then fallbackFn (fstWord p) else outFn p)
        (inBM_FP_SigmaP_ite
          (inBM_FP_SigmaP_comp hcond (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (inBM_FP_SigmaP_comp hfallback (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          hout)
  | _ + 1, .ask propFn hprop next =>
      .ask (fun p => if condFn (fstWord p) then dummyProp (fstWord p) else propFn p)
        (inBM_FP_SigmaP_ite
          (inBM_FP_SigmaP_comp hcond (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          (inBM_FP_SigmaP_comp hdummy (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
          hprop)
        (next.guard condFn hcond fallbackFn hfallback dummyProp hdummy)

/-- Soundness of `LinearKPT.guard`. -/
theorem LinearKPT.guard_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q : Word → Prop} {u₀ : Word}
    (condFn : Word → Bool) (hcond : InBM_FP_SigmaP lvl (fun st => [condFn st]))
    (fallbackFn : Word → Word) (hfallback : InBM_FP_SigmaP lvl fallbackFn)
    (dummyProp : Word → Word) (hdummy : InBM_FP_SigmaP lvl dummyProp) :
    ∀ {r : Nat} (k : LinearKPT lvl r) (st hist : Word),
      (condFn st = true →
        (dummyProp st).length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) ∧ Q (fallbackFn st)) →
      (condFn st = false → k.Runs Y t₁ Z t₂ ψ Q u₀ (pairWord st hist)) →
      (k.guard condFn hcond fallbackFn hfallback dummyProp hdummy).Runs Y t₁ Z t₂ ψ Q u₀
        (pairWord st hist)
  | 0, .done _ _, st, hist, hT, hF => by
      simp only [LinearKPT.guard, LinearKPT.Runs, fstWord_pairWord] at hF ⊢
      cases hc : condFn st
      · simp [hF hc]
      · simp [(hT hc).2]
  | _ + 1, .ask _ _ next, st, hist, hT, hF => by
      simp only [LinearKPT.guard, LinearKPT.Runs, fstWord_pairWord, sndWord_pairWord] at hF ⊢
      cases hc : condFn st
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hF' := hF hc
        refine ⟨hF'.1, fun W hW => ?_⟩
        exact LinearKPT.guard_runs condFn hcond fallbackFn hfallback dummyProp hdummy
          next st (pairWord W hist) (fun ht => by rw [hc] at ht; cases ht)
          (fun _ => hF'.2 W hW)
      · simp only [↓reduceIte]
        have hT' := hT hc
        refine ⟨hT'.1, fun W _ => ?_⟩
        exact LinearKPT.guard_runs condFn hcond fallbackFn hfallback dummyProp hdummy
          next st (pairWord W hist) (fun _ => hT')
          (fun hf => by rw [hc] at hf; cases hf)

/-- Sequential composition of two linear KPT machines: run `k₁` (`r₁` rounds), pass
`(fstWord p_leaf, out₁ p_leaf)` through `bridge` to form the initial state of `k₂`, and run
`k₂` (`r₂` rounds), with structural recursion on `r₁` giving definitional round count `r₂ + r₁`. -/
def LinearKPT.seqCompose {lvl : Nat} :
    {r₁ r₂ : Nat} → LinearKPT lvl r₁ → (bridge : Word → Word) → InBM_FP_SigmaP lvl bridge →
      LinearKPT lvl r₂ → LinearKPT lvl (r₂ + r₁)
  | 0, _, .done out₁ hout₁, bridge, hbridge, k₂ =>
      k₂.precomp (fun q => pairWord (bridge (pairWord (fstWord q) (out₁ q))) [])
        (inBM_FP_SigmaP_pair
          (inBM_FP_SigmaP_comp hbridge
            (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) hout₁))
          (inBM_FP_SigmaP_const []))
  | _ + 1, _, .ask prop₁ hprop₁ next₁, bridge, hbridge, k₂ =>
      .ask prop₁ hprop₁ (LinearKPT.seqCompose next₁ bridge hbridge k₂)

/-- Soundness of `LinearKPT.seqCompose`. -/
theorem LinearKPT.seqCompose_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q₁ Q₂ : Word → Prop} {u₀ : Word} :
    ∀ {r₁ r₂ : Nat} (k₁ : LinearKPT lvl r₁) (bridge : Word → Word)
      (hbridge : InBM_FP_SigmaP lvl bridge) (k₂ : LinearKPT lvl r₂) (st hist : Word),
      (∀ out₁, Q₁ out₁ → k₂.Runs Y t₁ Z t₂ ψ Q₂ u₀ (pairWord (bridge (pairWord st out₁)) [])) →
      k₁.Runs Y t₁ Z t₂ ψ Q₁ u₀ (pairWord st hist) →
      (k₁.seqCompose bridge hbridge k₂).Runs Y t₁ Z t₂ ψ Q₂ u₀ (pairWord st hist)
  | 0, _, .done out₁ hout₁, bridge, hbridge, k₂, st, hist, hcont, h1 => by
      simp only [LinearKPT.seqCompose]
      dsimp only [LinearKPT.Runs] at h1
      exact LinearKPT.precomp_runs k₂ _ _ st hist
        (by simpa [fstWord_pairWord] using hcont (out₁ (pairWord st hist)) h1)
  | _ + 1, _, .ask prop₁ hprop₁ next₁, bridge, hbridge, k₂, st, hist, hcont, h1 => by
      simp only [LinearKPT.seqCompose, LinearKPT.Runs, fstWord_pairWord,
        sndWord_pairWord] at h1 ⊢
      refine ⟨h1.1, fun W hW => ?_⟩
      exact LinearKPT.seqCompose_runs next₁ bridge hbridge k₂ st (pairWord W hist) hcont (h1.2 W hW)

/-- Two-branch static-choice combinator running `k₁` when `useLeft st = true` and `k₂` when
`useLeft st = false` in `r₂ + r₁` total steps. -/
def LinearKPT.altChoose {lvl : Nat} {r₁ r₂ : Nat}
    (useLeft : Word → Bool) (huse : InBM_FP_SigmaP lvl (fun st => [useLeft st]))
    (dummyProp : Word → Word) (hdummy : InBM_FP_SigmaP lvl dummyProp)
    (k₁ : LinearKPT lvl r₁) (k₂ : LinearKPT lvl r₂) : LinearKPT lvl (r₂ + r₁) :=
  let gk₁ := k₁.guard (fun st => !useLeft st) (inBM_FP_SigmaP_notBool huse)
    (fun _ => []) (inBM_FP_SigmaP_const []) dummyProp hdummy
  let k₂' := k₂.precompSt fstWord (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
  let gk₂ := k₂'.guard (fun p2 => useLeft (fstWord p2))
    (inBM_FP_SigmaP_comp huse (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
    (fun p2 => sndWord p2) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun p2 => dummyProp (fstWord p2))
    (inBM_FP_SigmaP_comp hdummy (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
  gk₁.seqCompose (fun q => q) inBM_FP_SigmaP_id gk₂

/-- Helper monotonicity lemma for `LinearKPT.Runs`. -/
theorem LinearKPT.runs_mono {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {P₁ P₂ : Word → Prop} {u₀ : Word}
    (htr : ∀ w, P₁ w → P₂ w) :
    ∀ {r : Nat} {k : LinearKPT lvl r} {p : Word},
      k.Runs Y t₁ Z t₂ ψ P₁ u₀ p → k.Runs Y t₁ Z t₂ ψ P₂ u₀ p
  | 0, .done _ _, _, h => htr _ h
  | _ + 1, .ask _ _ _, _, h => ⟨h.1, fun W hW => LinearKPT.runs_mono htr (h.2 W hW)⟩

/-- Soundness of `LinearKPT.altChoose`. -/
theorem LinearKPT.altChoose_runs {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} {Q : Word → Prop} {u₀ : Word}
    (useLeft : Word → Bool) (huse : InBM_FP_SigmaP lvl (fun st => [useLeft st]))
    (dummyProp : Word → Word) (hdummy : InBM_FP_SigmaP lvl dummyProp)
    {r₁ r₂ : Nat} (k₁ : LinearKPT lvl r₁) (k₂ : LinearKPT lvl r₂) (st hist : Word)
    (hdum : (dummyProp st).length = t₁.eval (numEnvOf u₀) (strEnvOf u₀))
    (hL : useLeft st = true → k₁.Runs Y t₁ Z t₂ ψ Q u₀ (pairWord st hist))
    (hR : useLeft st = false → k₂.Runs Y t₁ Z t₂ ψ Q u₀ (pairWord st [])) :
    (LinearKPT.altChoose useLeft huse dummyProp hdummy k₁ k₂).Runs Y t₁ Z t₂ ψ Q u₀
      (pairWord st hist) := by
  let Q₁ : Word → Prop := fun out₁ => useLeft st = true → Q out₁
  refine LinearKPT.seqCompose_runs (Q₁ := Q₁) _ _ _ _ st hist ?_ ?_
  · intro out₁ hQ₁
    refine LinearKPT.guard_runs _ _ _ _ _ _ _ (pairWord st out₁) [] ?_ ?_
    · intro huseT
      simp only [fstWord_pairWord, sndWord_pairWord] at huseT ⊢
      exact ⟨hdum, hQ₁ huseT⟩
    · intro huseF
      simp only [fstWord_pairWord] at huseF
      refine LinearKPT.precompSt_runs fstWord (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
        k₂ (pairWord st out₁) [] ?_
      simpa [fstWord_pairWord] using hR huseF
  · refine LinearKPT.guard_runs _ _ _ _ _ _ k₁ st hist ?_ ?_
    · intro hnot
      simp only [Bool.not_eq_true'] at hnot
      exact ⟨hdum, fun ht => by rw [hnot] at ht; cases ht⟩
    · intro huseF
      simp only [Bool.not_eq_false'] at huseF
      exact LinearKPT.runs_mono (fun _ hw _ => hw) (hL huseF)

/-- Extract the root word `u₀` after `d` nested `pairWord hist W` Teacher replies. -/
def decodeRoot : Nat → Word → Word
  | 0, h => h
  | d + 1, h => decodeRoot d (fstWord h)

/-- Extract the inner Teacher-reply stack `pairWord W_d (... [])` after `d` replies. -/
def decodeInner : Nat → Word → Word
  | 0, _ => []
  | d + 1, h => pairWord (sndWord h) (decodeInner d (fstWord h))

/-- Polynomial-time computability of `decodeRoot d`. -/
theorem core_decodeRoot : ∀ d : Nat, CorePolyTimeFn (decodeRoot d)
  | 0 => core_id
  | d + 1 => (core_comp (core_decodeRoot d) core_fst).of_eq fun _ => rfl

/-- Polynomial-time computability of `decodeInner d`. -/
theorem core_decodeInner : ∀ d : Nat, CorePolyTimeFn (decodeInner d)
  | 0 => core_const []
  | d + 1 => (core_pair core_snd (core_comp (core_decodeInner d) core_fst)).of_eq fun _ => rfl

/-- Step invariance of `decodeRoot` across `pairWord hist W`. -/
@[simp] theorem decodeRoot_step (d : Nat) (hist W : Word) :
    decodeRoot (d + 1) (pairWord hist W) = decodeRoot d hist := by
  simp [decodeRoot]

/-- Step invariance of `decodeInner` across `pairWord hist W`. -/
@[simp] theorem decodeInner_step (d : Nat) (hist W : Word) :
    decodeInner (d + 1) (pairWord hist W) = pairWord W (decodeInner d hist) := by
  simp [decodeInner]

/-- Protocol round count for `compileAux`: `0 ↦ 1`, `n + 1 ↦ n + 1`. -/
@[simp] def kptRounds : Nat → Nat
  | 0 => 1
  | n + 1 => n + 1

/-- Evaluate a `LinearKPT` proposal function `propFn` at compile depth `d` on Teacher history
`hist`, reconstructing `(u₀, (u₀, []), decodeInner d hist)`. -/
def kptPropAt (d : Nat) (propFn : Word → Word) (hist : Word) : Word :=
  let r0 := decodeRoot d hist
  propFn (pairWord (pairWord r0 (pairWord r0 [])) (decodeInner d hist))

/-- `kptPropAt d propFn` preserves `InBM_FP_SigmaP lvl`. -/
theorem kptPropAt_inBM {lvl : Nat} (d : Nat) {propFn : Word → Word}
    (hprop : InBM_FP_SigmaP lvl propFn) : InBM_FP_SigmaP lvl (kptPropAt d propFn) :=
  (inBM_FP_SigmaP_comp hprop
    (corePolyTimeFn_to_inBM_FP_SigmaP
      (core_pair (core_pair (core_decodeRoot d)
        (core_pair (core_decodeRoot d) (core_const []))) (core_decodeInner d)))).of_eq
    fun _ => rfl

/-- Compile a `LinearKPT lvl r` whose `done` leaves are unreachable (`Q = False`) into a
`SOKPTProtocol lvl (kptRounds r)` starting at `d = 0`. -/
def LinearKPT.compileAux {lvl : Nat} (d : Nat) (dummy : Word → Word)
    (hdum : InBM_FP_SigmaP lvl dummy) :
    {r : Nat} → LinearKPT lvl r → SOKPTProtocol lvl (kptRounds r)
  | _, .done _ _ => .single dummy hdum
  | _, .ask propFn hprop next =>
      match next with
      | .done _ _ => .single (kptPropAt d propFn) (kptPropAt_inBM d hprop)
      | .ask p2 h2 n2 =>
          .step (kptPropAt d propFn) (kptPropAt_inBM d hprop)
            (LinearKPT.compileAux (d + 1) dummy hdum (.ask p2 h2 n2))

/-- Soundness of `LinearKPT.compileAux`: turns any `False`-leaf `LinearKPT.Runs` invariant
into `SOKPTProtocol.WinsAux` whenever `IsPiB (lvl + 1) ψ = true`. -/
theorem LinearKPT.compileAux_winsAux {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm}
    {ψ : SOFormula} (hψ : IsPiB (lvl + 1) ψ = true) (dummy : Word → Word)
    (hdum : InBM_FP_SigmaP lvl dummy) :
    ∀ {r : Nat} (d : Nat) (k : LinearKPT lvl r) (u₀ inner hist : Word),
      decodeRoot d hist = u₀ →
      decodeInner d hist = inner →
      k.Runs Y t₁ Z t₂ ψ (fun _ => False) u₀ (pairWord (pairWord u₀ (pairWord u₀ [])) inner) →
      (LinearKPT.compileAux d dummy hdum k).WinsAux lvl Y t₁ Z t₂ ψ u₀ hist
  | _, _, .done _ _, _, _, _, _, _, hRuns => False.elim hRuns
  | _, d, .ask propFn hprop next, u₀, inner, hist, hr, hi, hRuns => by
      cases next with
      | done _ _ =>
          simp only [LinearKPT.compileAux, SOKPTProtocol.WinsAux, kptPropAt]
          simp only [LinearKPT.Runs] at hRuns
          rw [hr, hi]
          refine ⟨hRuns.1, fun W hW => ?_⟩
          by_contra hnsat
          have hPi : IsPiB (lvl + 1) (.allStr Z t₂ ψ) = true := by
            simpa [isPiB_succ_allStr] using hψ
          have hEx : ¬ satSO (numEnvOf u₀) (updateEnv (strEnvOf u₀) Y
              (propFn (pairWord (pairWord u₀ (pairWord u₀ [])) inner))) (.allStr Z t₂ ψ) :=
            fun hall => hnsat (hall W hW)
          obtain ⟨W_full, hW_full⟩ :=
            checkWitD_complete lvl (.allStr Z t₂ ψ) false _ _ ⟨hPi, hEx⟩
          exact hRuns.2 W_full hW_full
      | ask p2 h2 n2 =>
          simp only [LinearKPT.compileAux, SOKPTProtocol.WinsAux, kptPropAt]
          rcases hRuns with ⟨hR1, hR2⟩
          rw [hr, hi]
          refine ⟨hR1, fun W_full hW_full => ?_⟩
          have hnext := hR2 W_full hW_full
          simp only [fstWord_pairWord, sndWord_pairWord] at hnext
          exact LinearKPT.compileAux_winsAux hψ dummy hdum (d + 1) (.ask p2 h2 n2) u₀
            (pairWord W_full inner) (pairWord hist W_full)
            (by rw [decodeRoot_step, hr]) (by rw [decodeInner_step, hi]) hnext

end LinearKPTCombinators

section KPTSequentExtraction

/-- State-projection helper: original root input word `u₀` inside `st = (u₀, (u, rawIn))`. -/
@[simp] def kptU0 (st : Word) : Word := fstWord st

/-- State-projection helper: current working environment `u` inside `st = (u₀, (u, rawIn))`. -/
@[simp] def kptU (st : Word) : Word := fstWord (sndWord st)

/-- State-projection helper: current input witness stack `rawIn` inside `st = (u₀, (u, rawIn))`. -/
@[simp] def kptRaw (st : Word) : Word := sndWord (sndWord st)

/-- Polynomial-time state-projection `kptU0`. -/
theorem core_kptU0 : CorePolyTimeFn kptU0 := core_fst

/-- Polynomial-time state-projection `kptU`. -/
theorem core_kptU : CorePolyTimeFn kptU := core_fst_of core_snd

/-- Polynomial-time state-projection `kptRaw`. -/
theorem core_kptRaw : CorePolyTimeFn kptRaw := core_snd_of core_snd

/-- Valid-length dummy candidate string `List.replicate (t₁ u₀) true` used in guarded branches. -/
def kptDummy (t₁ : NumTerm) (st : Word) : Word :=
  List.replicate (t₁.eval (numEnvOf (kptU0 st)) (strEnvOf (kptU0 st))) true

/-- `kptDummy t₁` lies in `InBM_FP_SigmaP lvl`. -/
theorem kptDummy_inBM (lvl : Nat) (t₁ : NumTerm) : InBM_FP_SigmaP lvl (kptDummy t₁) :=
  corePolyTimeFn_to_inBM_FP_SigmaP
    (core_numTerm_eval t₁
      (fun y => (core_comp (core_numEnvOf y) core_kptU0).of_eq fun _ => rfl)
      (fun Y => (core_comp (core_strEnvOf Y) core_kptU0).of_eq fun _ => rfl))

/-- Unconditional output length of `kptDummy t₁`. -/
theorem kptDummy_len (t₁ : NumTerm) (u₀ rest : Word) :
    (kptDummy t₁ (pairWord u₀ rest)).length = t₁.eval (numEnvOf u₀) (strEnvOf u₀) := by
  simp [kptDummy]

/-- Bundled `FP^{Σᵖ_{lvl}}` linear KPT extractor for `ViProof (lvl + 1) L Γ Δ` targeting a
non-low goal `kptGoal Y t₁ Z t₂ ψ = .exStr Y t₁ (.allStr Z t₂ ψ)`. -/
structure KPTExtractor (lvl Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula)
    (L : List (Nat × NumTerm)) (Γ Δ : List SOFormula) where
  rounds : Nat
  machine : LinearKPT lvl rounds
  sound : ∀ (u₀ u rawIn : Word),
    satSOLenCtx (numEnvOf u) (strEnvOf u) L →
    (kptGoal Y t₁ Z t₂ ψ ∈ Δ → SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u) →
    AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
    machine.Runs Y t₁ Z t₂ ψ
      (fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ Δ) rawOut = true)
      u₀ (pairWord (pairWord u₀ (pairWord u rawIn)) [])

/-- Lift any low `ViExtractor` (where `G ∉ Δ`) to a `0`-round `KPTExtractor`. -/
def kpt_ofViExtractor {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hnotMem : kptGoal Y t₁ Z t₂ ψ ∉ Δ)
    (ext : ViExtractor lvl L Γ Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ where
  rounds := 0
  machine := .done (fun p => ext.fn (sndWord (fstWord p)))
    (inBM_FP_SigmaP_comp ext.poly (corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_fst)))
  sound := fun u₀ u rawIn hLen _ hIn => by
    simp only [LinearKPT.Runs, fstWord_pairWord, sndWord_pairWord,
      outSlotsKPT_eq_outSlotsD_of_not_mem hnotMem]
    exact ext.sound u rawIn hLen hIn

/-- Length axiom leaf (`L; Γ ⊢ .s0 (.eq (.len X) t) :: Δ`). -/
def kpt_lenAx {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ (.s0 (.eq (.len X) t) :: Δ) where
  rounds := 0
  machine := .done (fun _ => []) (inBM_FP_SigmaP_const [])
  sound := fun u₀ u rawIn hLen _ _ => by
    have hne : SOFormula.s0 (.eq (.len X) t) ≠ kptGoal Y t₁ Z t₂ ψ := by
      intro h; cases h
    have hs0 : isStrictPiD lvl (.s0 (.eq (.len X) t)) = false := by simp [isStrictPiD]
    have hout : outRightSlotD lvl (.s0 (.eq (.len X) t)) =
        some (true, .s0 (.eq (.len X) t)) := by
      simp [outRightSlotD, hs0]
    simp only [LinearKPT.Runs]
    rw [outSlotsKPT_cons_ne hne, hout]
    dsimp only [ExistsWitCheck, existsWitCheckFrom]
    rw [Bool.or_eq_true]
    left
    rw [checkWitD.eq_def]
    simp only [IsDeltaB, isSigmaB_s0, isPiB_s0, Bool.and_self, ↓reduceIte, getSlot_nil,
      decide_true, Bool.true_and]
    rw [evalSOBool_iff_satSO]
    dsimp only [satSO, satSigmaB0, NumTerm.eval, NumTerm.evalLen]
    exact decide_eq_true (hLen (X, t) hL)

/-- Comprehension axiom leaf (`L; Γ ⊢ compForm :: Δ`). -/
def kpt_comp {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (Yc : Nat) (tc : NumTerm) (φ : SigmaB0Form) (x : Nat)
    (hx : tc.maxVar < x) (hYt : tc.hasStrVar Yc = false) (hYφ : φ.hasStrVar Yc = false) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ
      (.exStr Yc tc (.s0 (.bAll x tc (.iff (.mem (.var x) Yc) φ))) :: Δ) := by
  let compF : SOFormula := .exStr Yc tc (.s0 (.bAll x tc (.iff (.mem (.var x) Yc) φ)))
  have hne : compF ≠ kptGoal Y t₁ Z t₂ ψ := by
    dsimp only [compF, kptGoal]
    intro h
    injection h with _ _ hbody
    cases hbody
  have hPi : isStrictPiD lvl compF = false := by
    have h1 : IsSigmaB 1 compF = true := by simp [compF]
    have hsucc : IsSigmaB (lvl + 1) compF = true := isSigmaB_mono (by omega) compF h1
    simp [isStrictPiD, hsucc]
  have houtSlot : outRightSlotD lvl compF = some (true, compF) := by
    simp [outRightSlotD, hPi]
  let ext0 := extract_comp lvl (L := L) (Γ := []) (Δ := []) Yc tc φ x hx hYt hYφ
  refine ⟨0, .done (fun p => ext0.fn (pairWord (kptU (fstWord p)) []))
      (inBM_FP_SigmaP_comp ext0.poly
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair (core_comp core_kptU core_fst) (core_const [])))),
    ?_⟩
  intro u₀ u rawIn hLen _ _
  simp only [LinearKPT.Runs, fstWord_pairWord, kptU, sndWord_pairWord]
  have hin0 : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl [] [compF]) [] = true := by
    simp [inSlotsD, inRightSlotD, hPi, AllWitCheck, allWitCheckFrom]
  have hout := ext0.sound u [] hLen hin0
  dsimp only [outSlotsD] at hout
  rw [List.filterMap_cons, houtSlot] at hout
  simp only [List.filterMap_nil, List.append_nil, ExistsWitCheck,
    existsWitCheckFrom, Bool.or_false] at hout
  rw [outSlotsKPT_cons_ne hne, houtSlot]
  dsimp only [ExistsWitCheck, existsWitCheckFrom]
  rw [Bool.or_eq_true]
  exact Or.inl hout

/-- Context weakening on `L`. -/
def kpt_weakLen {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (p : Nat × NumTerm) (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψ (p :: L) Γ Δ where
  rounds := ext.rounds
  machine := ext.machine
  sound := fun u₀ u rawIn hLen hG hIn =>
    ext.sound u₀ u rawIn (fun q hq => hLen q (List.mem_cons_of_mem _ hq)) hG hIn

/-- Left weakening (`φ :: Γ ⊢ Δ` from `Γ ⊢ Δ`). -/
def kpt_weakL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L (φ :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψ
  let dlenK := ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl)).length
  by_cases hS : isStrictSigmaD lvl φ = true
  · refine ⟨ext.rounds, ext.machine.precompSt (fun st =>
        pairWord (kptU0 st) (pairWord (kptU st) (sndWord (kptRaw st))))
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_pair core_kptU0 (core_pair core_kptU (core_snd_of core_kptRaw)))),
      ?_⟩
    intro u₀ u rawIn hLen hG hIn
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
    dsimp only [AllWitCheck, allWitCheckFrom] at hIn
    rw [allWitCheckFrom_shift, Bool.and_eq_true] at hIn
    have houtEq : outSlotsKPT lvl G (φ :: Γ) Δ = outSlotsKPT lvl G Γ Δ := by
      dsimp only [outSlotsKPT]
      simp [List.filterMap_cons, outLeftSlotD, hS]
    rw [houtEq]
    refine LinearKPT.precompSt_runs _ _ ext.machine _ _ ?_
    simpa [kptU0, kptU, kptRaw] using ext.sound u₀ u (sndWord rawIn) hLen hG hIn.2
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    refine ⟨ext.rounds,
      ext.machine.mapOut (insertAtSlot dlenK []) (inBM_FP_SigmaP_insertAtSlot dlenK
        (inBM_FP_SigmaP_const []) inBM_FP_SigmaP_id),
      ?_⟩
    intro u₀ u rawIn hLen hG hIn
    dsimp only [inSlotsD] at hIn
    simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn
    refine LinearKPT.mapOut_runs _ _ ext.machine _ _ ?_ (ext.sound u₀ u rawIn hLen hG hIn)
    intro rawOut hOut
    dsimp only [outSlotsKPT] at hOut ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte]
    rw [existsWitCheck_insertAtSlot, hOut, Bool.or_true]

/-- Right weakening (`Γ ⊢ φ :: Δ` from `Γ ⊢ Δ`), handling both `φ = G` and `φ ≠ G`. -/
def kpt_weakR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hGPi : isStrictPiD lvl (kptGoal Y t₁ Z t₂ ψ) = false)
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ (φ :: Δ) := by
  by_cases hφG : φ = kptGoal Y t₁ Z t₂ ψ
  · subst hφG
    refine ⟨ext.rounds, ext.machine, fun u₀ u rawIn hLen hG hIn => ?_⟩
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hGPi, Bool.false_eq_true, ↓reduceIte] at hIn
      exact hIn
    have hG' : kptGoal Y t₁ Z t₂ ψ ∈ Δ → SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u :=
      fun hmem => hG (List.mem_cons_of_mem _ hmem)
    simpa [outSlotsKPT_cons_goal] using ext.sound u₀ u rawIn hLen hG' hIn'
  · let G := kptGoal Y t₁ Z t₂ ψ
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    by_cases hP : isStrictPiD lvl φ = true
    · refine ⟨ext.rounds, ext.machine.precompSt (fun st =>
          pairWord (kptU0 st) (pairWord (kptU st) (removeAtSlot glen (kptRaw st))))
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair core_kptU0 (core_pair core_kptU (core_removeAtSlot glen core_kptRaw)))),
        ?_⟩
      intro u₀ u rawIn hLen hGc hIn
      have hGpre : G ∈ Δ → SameGEnv G u₀ u := fun hm => hGc (List.mem_cons_of_mem _ hm)
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn
      rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
      refine LinearKPT.precompSt_runs _ _ ext.machine _ _ ?_
      have hsub := ext.sound u₀ u (removeAtSlot glen rawIn) hLen hGpre hIn.2
      rw [outSlotsKPT_cons_ne hφG]
      simp only [outRightSlotD, hP, ↓reduceIte]
      simpa [kptU0, kptU, kptRaw] using hsub
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      refine ⟨ext.rounds,
        ext.machine.mapOut (fun w => pairWord [] w)
          (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const []) inBM_FP_SigmaP_id),
        ?_⟩
      intro u₀ u rawIn hLen hGc hIn
      have hGpre : G ∈ Δ → SameGEnv G u₀ u := fun hm => hGc (List.mem_cons_of_mem _ hm)
      have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true := by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inRightSlotD, hPf] using hIn
      refine LinearKPT.mapOut_runs _ _ ext.machine _ _ ?_ (ext.sound u₀ u rawIn hLen hGpre hIn')
      intro rawOut hOut
      rw [outSlotsKPT_cons_ne hφG]
      simp only [outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte]
      have hins := existsWitCheck_insertAtSlot lvl (numEnvOf u) (strEnvOf u) []
        (outSlotsKPT lvl G Γ Δ) (true, φ) [] rawOut
      simp only [List.nil_append, List.length_nil, insertAtSlot, packAppend, dropSlots] at hins
      rw [hins]
      simp [G, hOut]

/-- Local helper for inserting a valid slot at `xs.length` in `ExistsWitCheck`. -/
theorem kpt_existsWitCheck_here (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (v z : Word)
    (hs : checkWitD lvl s.1 ρ σ s.2 v = true) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length v z) = true := by
  rw [existsWitCheck_insertAtSlot, hs, Bool.true_or]

/-- Local helper for inserting a dummy word alongside an existing valid `ExistsWitCheck`. -/
theorem kpt_existsWitCheck_there (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (v z : Word)
    (hz : ExistsWitCheck lvl ρ σ (xs ++ ys) z = true) :
    ExistsWitCheck lvl ρ σ (xs ++ s :: ys) (insertAtSlot xs.length v z) = true := by
  rw [existsWitCheck_insertAtSlot, hz, Bool.or_true]

/-- Local helper for dropping an invalid output slot in `ExistsWitCheck`. -/
theorem kpt_existsWitCheck_drop (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (xs ys : List (Bool × SOFormula)) (s : Bool × SOFormula) (w : Word)
    (hs : checkWitD lvl s.1 ρ σ s.2 (getSlot xs.length w) = false)
    (h : ExistsWitCheck lvl ρ σ (xs ++ s :: ys) w = true) :
    ExistsWitCheck lvl ρ σ (xs ++ ys) (removeAtSlot xs.length w) = true := by
  rw [existsWitCheck_splitAt, hs, Bool.false_or] at h
  exact h

/-- Head unfolding for `allWitCheckFrom`. -/
theorem kpt_allWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    allWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) &&
       allWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

/-- Head unfolding for `existsWitCheckFrom`. -/
theorem kpt_existsWitCheckFrom_cons (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (k : Nat) (s : Bool × SOFormula) (rest : List (Bool × SOFormula)) (w : Word) :
    existsWitCheckFrom lvl ρ σ k (s :: rest) w =
      (checkWitD lvl s.1 ρ σ s.2 (getSlot k w) ||
       existsWitCheckFrom lvl ρ σ (k + 1) rest w) := rfl

/-- Negation flips `isStrictSigmaD` into `isStrictPiD`. -/
@[simp] theorem kpt_isStrictSigmaD_neg (lvl : Nat) (φ : SOFormula) :
    isStrictSigmaD lvl (.neg φ) = isStrictPiD lvl φ := by
  simp only [isStrictSigmaD, isStrictPiD, isSigmaB_neg, isPiB_neg, Bool.and_comm]

/-- Negation flips `isStrictPiD` into `isStrictSigmaD`. -/
@[simp] theorem kpt_isStrictPiD_neg (lvl : Nat) (φ : SOFormula) :
    isStrictPiD lvl (.neg φ) = isStrictSigmaD lvl φ := by
  simp only [isStrictPiD, isStrictSigmaD, isPiB_neg, isSigmaB_neg, Bool.and_comm]

/-- Check whether `kpt_s0Lift` target formula is strict `Σ`/`Π`. -/
@[simp] theorem kpt_isDeltaB_neg (lvl : Nat) (φ : SOFormula) :
    IsDeltaB (lvl + 1) (.neg φ) = IsDeltaB (lvl + 1) φ := by
  simp only [IsDeltaB, isSigmaB_neg, isPiB_neg, Bool.and_comm]

/-- Unused string-variable transfer from `Γ` / `Δ` to `outSlotsKPT`. -/
theorem hasFreeStrVar_false_of_mem_outSlotsKPT {lvl Z : Nat} {G : SOFormula}
    {Γ Δ : List SOFormula}
    (hΓ : ∀ γ ∈ Γ, γ.hasFreeStrVar Z = false)
    (hΔ : ∀ δ ∈ Δ, δ.hasFreeStrVar Z = false) :
    ∀ s ∈ outSlotsKPT lvl G Γ Δ, s.2.hasFreeStrVar Z = false := by
  intro s hs
  dsimp only [outSlotsKPT] at hs
  rcases List.mem_append.mp hs with h1 | h2
  · obtain ⟨δ, hδ, hopt⟩ := List.mem_filterMap.mp h1
    have hδΔ := (List.mem_filter.mp hδ).1
    dsimp only [outRightSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΔ δ hδΔ
  · obtain ⟨γ, hγ, hopt⟩ := List.mem_filterMap.mp h2
    dsimp only [outLeftSlotD] at hopt
    split_ifs at hopt
    cases hopt; exact hΓ γ hγ

/-- Goal-guarded sequent invariant predicate: every formula in `Δ` is either `G` or rank `≤ r`. -/
def AllGoalOrLow (G : SOFormula) (r : Nat) (Δ : List SOFormula) : Prop :=
  ∀ δ ∈ Δ, δ = G ∨ IsSigmaOrPiB r δ = true

/-- Extract `AllGoalOrLow` on the tail of a list. -/
theorem allGoalOrLow_tail {G : SOFormula} {r : Nat} {φ : SOFormula} {Δ : List SOFormula}
    (h : AllGoalOrLow G r (φ :: Δ)) : AllGoalOrLow G r Δ :=
  fun δ hδ => h δ (List.mem_cons_of_mem _ hδ)

/-- Prepend a formula to an `AllGoalOrLow` sequent. -/
theorem allGoalOrLow_cons {G : SOFormula} {r : Nat} {φ : SOFormula} {Δ : List SOFormula}
    (h1 : φ = G ∨ IsSigmaOrPiB r φ = true) (h2 : AllGoalOrLow G r Δ) :
    AllGoalOrLow G r (φ :: Δ) := fun δ hδ => by
  rcases List.mem_cons.mp hδ with rfl | hr
  · exact h1
  · exact h2 δ hr

/-- Swap two adjacent formulas in an `AllGoalOrLow` sequent. -/
theorem allGoalOrLow_swap {G : SOFormula} {r : Nat} {Δ₁ Δ₂ : List SOFormula}
    {φ ψ : SOFormula} (h : AllGoalOrLow G r (Δ₁ ++ ψ :: φ :: Δ₂)) :
    AllGoalOrLow G r (Δ₁ ++ φ :: ψ :: Δ₂) := fun δ hδ => by
  apply h
  simp only [List.mem_append, List.mem_cons] at hδ ⊢
  rcases hδ with h1 | rfl | rfl | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr h2))

/-- Any `AllSigmaOrPiB` list automatically satisfies `AllGoalOrLow`. -/
theorem allGoalOrLow_of_allSigmaOrPiB {G : SOFormula} {r : Nat} {Δ : List SOFormula}
    (h : AllSigmaOrPiB r Δ = true) : AllGoalOrLow G r Δ :=
  fun δ hδ => Or.inr (List.all_eq_true.mp h δ hδ)

/-- Extract rank bound of head formula when `φ ≠ G`. -/
theorem isSigmaOrPiB_of_head_ne {G : SOFormula} {r : Nat} {φ : SOFormula} {Δ : List SOFormula}
    (hne : φ ≠ G) (h : AllGoalOrLow G r (φ :: Δ)) : IsSigmaOrPiB r φ = true :=
  (h φ List.mem_cons_self).elim (fun he => absurd he hne) id

/-- RHS prefix length of `outSlotsKPT lvl G Γ Δ` (`outRightSlotD` over `Δ.filter (· ≠ G)`). -/
def kptOutPrefixLen (lvl : Nat) (G : SOFormula) (Δ : List SOFormula) : Nat :=
  ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl)).length

/-- Generic 1-premise `KPTExtractor` adapter preserving the working environment `u`. -/
def kpt_transform {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ₁ Δ₁ Γ₂ Δ₂ : List SOFormula}
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₁ Δ₁)
    (inFn : Word → Word) (hinFn : InBM_FP_SigmaP lvl inFn)
    (outFn : Word → Word) (houtFn : InBM_FP_SigmaP lvl outFn)
    (hGmem : kptGoal Y t₁ Z t₂ ψ ∈ Δ₁ → kptGoal Y t₁ Z t₂ ψ ∈ Δ₂)
    (hinSound : ∀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂) rawIn = true →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₁ Δ₁)
        (inFn (pairWord u rawIn)) = true)
    (houtSound : ∀ u rawIn rawOut, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂) rawIn = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂)
        (outFn (pairWord (pairWord u rawIn) rawOut)) = true) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₂ Δ₂ where
  rounds := ext.rounds
  machine :=
    let k1 := ext.machine.precompSt (fun st =>
        pairWord (kptU0 st) (pairWord (kptU st) (inFn (sndWord st))))
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
        (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
          (inBM_FP_SigmaP_comp hinFn (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
    k1.mapOutWithSt (fun q => outFn (pairWord (sndWord (fstWord q)) (sndWord q)))
      (inBM_FP_SigmaP_comp houtFn
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))
  sound := fun u₀ u rawIn hLen hG hIn => by
    refine LinearKPT.mapOutWithSt_runs
      (Q₁ := fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true)
      _ _ _ (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
    · intro rawOut hOut
      simpa [fstWord_pairWord, sndWord_pairWord] using houtSound u rawIn rawOut hLen hIn hOut
    · refine LinearKPT.precompSt_runs _ _ ext.machine _ _ ?_
      simpa [kptU0, kptU] using
        ext.sound u₀ u (inFn (pairWord u rawIn)) hLen (fun hm => hG (hGmem hm))
          (hinSound u rawIn hLen hIn)

/-- Generic 1-premise `KPTExtractor` adapter with guarded short-circuit and environment map
`u' = uFn st`. -/
def kpt_guardStepU {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L₁ L₂ : List (Nat × NumTerm)} {Γ₁ Δ₁ Γ₂ Δ₂ : List SOFormula}
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L₁ Γ₁ Δ₁)
    (condFn : Word → Bool) (hcond : InBM_FP_SigmaP lvl (fun p => [condFn p]))
    (fallback : Word → Word) (hfallback : InBM_FP_SigmaP lvl fallback)
    (uFn : Word → Word) (huFn : InBM_FP_SigmaP lvl uFn)
    (inFn : Word → Word) (hinFn : InBM_FP_SigmaP lvl inFn)
    (outFn : Word → Word) (houtFn : InBM_FP_SigmaP lvl outFn)
    (hShort : ∀ u₀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L₂ →
      (kptGoal Y t₁ Z t₂ ψ ∈ Δ₂ → SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u) →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂) rawIn = true →
      condFn (pairWord u rawIn) = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂) (fallback (pairWord u rawIn)) = true)
    (hStep : ∀ u₀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L₂ →
      (kptGoal Y t₁ Z t₂ ψ ∈ Δ₂ → SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u) →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂) rawIn = true →
      condFn (pairWord u rawIn) = false →
      let u' := uFn (pairWord u rawIn)
      let rawIn' := inFn (pairWord u rawIn)
      satSOLenCtx (numEnvOf u') (strEnvOf u') L₁ ∧
      (kptGoal Y t₁ Z t₂ ψ ∈ Δ₁ → SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u') ∧
      AllWitCheck lvl (numEnvOf u') (strEnvOf u') (inSlotsD lvl Γ₁ Δ₁) rawIn' = true ∧
      ∀ rawOut,
        ExistsWitCheck lvl (numEnvOf u') (strEnvOf u')
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂)
          (outFn (pairWord (pairWord u rawIn) rawOut)) = true) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L₂ Γ₂ Δ₂ where
  rounds := ext.rounds
  machine :=
    let k1 := ext.machine.precompSt (fun st =>
        pairWord (kptU0 st) (pairWord (uFn (sndWord st)) (inFn (sndWord st))))
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
        (inBM_FP_SigmaP_pair
          (inBM_FP_SigmaP_comp huFn (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))
          (inBM_FP_SigmaP_comp hinFn (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
    let k2 := k1.mapOutWithSt (fun q => outFn (pairWord (sndWord (fstWord q)) (sndWord q)))
      (inBM_FP_SigmaP_comp houtFn
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))
    k2.guard (fun st => condFn (sndWord st))
      (inBM_FP_SigmaP_comp hcond (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))
      (fun st => fallback (sndWord st))
      (inBM_FP_SigmaP_comp hfallback (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))
      (kptDummy t₁) (kptDummy_inBM lvl t₁)
  sound := fun u₀ u rawIn hLen hG hIn => by
    refine LinearKPT.guard_runs _ _ _ _ _ _ _ (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
    · intro hct
      simp only [sndWord_pairWord] at hct ⊢
      exact ⟨kptDummy_len t₁ u₀ (pairWord u rawIn), hShort u₀ u rawIn hLen hG hIn hct⟩
    · intro hcf
      simp only [sndWord_pairWord] at hcf
      have hs := hStep u₀ u rawIn hLen hG hIn hcf
      refine LinearKPT.mapOutWithSt_runs
        (Q₁ := fun rawOut => ExistsWitCheck lvl (numEnvOf (uFn (pairWord u rawIn)))
          (strEnvOf (uFn (pairWord u rawIn)))
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true)
        _ _ _ (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
      · intro rawOut hOut
        simpa [fstWord_pairWord, sndWord_pairWord] using hs.2.2.2 rawOut hOut
      · refine LinearKPT.precompSt_runs _ _ ext.machine _ _ ?_
        simpa [kptU0] using ext.sound u₀ (uFn (pairWord u rawIn)) (inFn (pairWord u rawIn))
          hs.1 hs.2.1 hs.2.2.1

/-- Generic 2-branch static-choice combinator over `LinearKPT.altChoose`. -/
def kpt_altBranch {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List SOFormula}
    (useLeft : Word → Bool) (huse : InBM_FP_SigmaP lvl (fun p => [useLeft p]))
    (ext₁ : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₁ Δ₁)
    (ext₂ : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₂ Δ₂)
    (in₁ : Word → Word) (hin₁ : InBM_FP_SigmaP lvl in₁)
    (out₁ : Word → Word) (hout₁ : InBM_FP_SigmaP lvl out₁)
    (in₂ : Word → Word) (hin₂ : InBM_FP_SigmaP lvl in₂)
    (out₂ : Word → Word) (hout₂ : InBM_FP_SigmaP lvl out₂)
    (hG₁ : kptGoal Y t₁ Z t₂ ψ ∈ Δ₁ → kptGoal Y t₁ Z t₂ ψ ∈ Δ)
    (hG₂ : kptGoal Y t₁ Z t₂ ψ ∈ Δ₂ → kptGoal Y t₁ Z t₂ ψ ∈ Δ)
    (hL : ∀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      useLeft (pairWord u rawIn) = true →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₁ Δ₁)
        (in₁ (pairWord u rawIn)) = true ∧
      ∀ rawOut, ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ Δ)
          (out₁ (pairWord (pairWord u rawIn) rawOut)) = true)
    (hR : ∀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      useLeft (pairWord u rawIn) = false →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂)
        (in₂ (pairWord u rawIn)) = true ∧
      ∀ rawOut, ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂) rawOut = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ Δ)
          (out₂ (pairWord (pairWord u rawIn) rawOut)) = true) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ := by
  let k1 := (ext₁.machine.precompSt (fun st =>
      pairWord (kptU0 st) (pairWord (kptU st) (in₁ (sndWord st))))
    (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
        (inBM_FP_SigmaP_comp hin₁ (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))).mapOutWithSt
    (fun q => out₁ (pairWord (sndWord (fstWord q)) (sndWord q)))
    (inBM_FP_SigmaP_comp hout₁
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))
  let k2 := (ext₂.machine.precompSt (fun st =>
      pairWord (kptU0 st) (pairWord (kptU st) (in₂ (sndWord st))))
    (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
        (inBM_FP_SigmaP_comp hin₂ (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))).mapOutWithSt
    (fun q => out₂ (pairWord (sndWord (fstWord q)) (sndWord q)))
    (inBM_FP_SigmaP_comp hout₂
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))
  refine ⟨ext₂.rounds + ext₁.rounds,
    LinearKPT.altChoose (fun st => useLeft (sndWord st))
      (inBM_FP_SigmaP_comp huse (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))
      (kptDummy t₁) (kptDummy_inBM lvl t₁) k1 k2, ?_⟩
  intro u₀ u rawIn hLen hG hIn
  refine LinearKPT.altChoose_runs _ _ _ _ k1 k2 (pairWord u₀ (pairWord u rawIn)) []
    (kptDummy_len t₁ u₀ (pairWord u rawIn)) ?_ ?_
  · intro huseT
    simp only [sndWord_pairWord] at huseT
    have hl := hL u rawIn hLen hIn huseT
    refine LinearKPT.mapOutWithSt_runs
      (Q₁ := fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) rawOut = true)
      _ _ _ (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
    · intro rawOut hOut
      simpa [fstWord_pairWord, sndWord_pairWord] using hl.2 rawOut hOut
    · refine LinearKPT.precompSt_runs _ _ ext₁.machine _ _ ?_
      simpa [kptU0, kptU] using
        ext₁.sound u₀ u (in₁ (pairWord u rawIn)) hLen (fun hm => hG (hG₁ hm)) hl.1
  · intro huseF
    simp only [sndWord_pairWord] at huseF
    have hr := hR u rawIn hLen hIn huseF
    refine LinearKPT.mapOutWithSt_runs
      (Q₁ := fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂) rawOut = true)
      _ _ _ (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
    · intro rawOut hOut
      simpa [fstWord_pairWord, sndWord_pairWord] using hr.2 rawOut hOut
    · refine LinearKPT.precompSt_runs _ _ ext₂.machine _ _ ?_
      simpa [kptU0, kptU] using
        ext₂.sound u₀ u (in₂ (pairWord u rawIn)) hLen (fun hm => hG (hG₂ hm)) hr.1

/-- Generic 2-premise sequential composition combinator over `LinearKPT.seqCompose`: run `ext₁`
producing `o₁`, test `slotPred ((u, rawIn), o₁)`, and either short-circuit with `failOut` or run
`ext₂` producing `o₂` and return `succOut`. -/
def kpt_seqSlotCombine {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ₁ Δ₁ Γ₂ Δ₂ Γ Δ : List SOFormula}
    (ext₁ : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₁ Δ₁)
    (ext₂ : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ₂ Δ₂)
    (in₁ : Word → Word) (hin₁ : InBM_FP_SigmaP lvl in₁)
    (slotPred : Word → Bool) (hpred : InBM_FP_SigmaP lvl (fun q => [slotPred q]))
    (failOut : Word → Word) (hfail : InBM_FP_SigmaP lvl failOut)
    (in₂ : Word → Word) (hin₂ : InBM_FP_SigmaP lvl in₂)
    (succOut : Word → Word) (hsucc : InBM_FP_SigmaP lvl succOut)
    (hG₁ : kptGoal Y t₁ Z t₂ ψ ∈ Δ₁ → kptGoal Y t₁ Z t₂ ψ ∈ Δ)
    (hG₂ : kptGoal Y t₁ Z t₂ ψ ∈ Δ₂ → kptGoal Y t₁ Z t₂ ψ ∈ Δ)
    (hIn₁ : ∀ u rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₁ Δ₁)
        (in₁ (pairWord u rawIn)) = true)
    (hFail : ∀ u rawIn o₁, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) o₁ = true →
      slotPred (pairWord (pairWord u rawIn) o₁) = false →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ Δ)
        (failOut (pairWord (pairWord u rawIn) o₁)) = true)
    (hStep : ∀ u rawIn o₁, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) o₁ = true →
      slotPred (pairWord (pairWord u rawIn) o₁) = true →
      AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ₂ Δ₂)
        (in₂ (pairWord (pairWord u rawIn) o₁)) = true ∧
      ∀ o₂, ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
        (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂) o₂ = true →
        ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ Δ)
          (succOut (pairWord (pairWord (pairWord u rawIn) o₁) o₂)) = true) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ Δ := by
  let k1 := ext₁.machine.precompSt (fun st =>
      pairWord (kptU0 st) (pairWord (kptU st) (in₁ (sndWord st))))
    (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
        (inBM_FP_SigmaP_comp hin₁ (corePolyTimeFn_to_inBM_FP_SigmaP core_snd))))
  let k2pre := ext₂.machine.precompSt (fun st2 =>
      let st := fstWord st2
      let o1 := sndWord st2
      pairWord (kptU0 st) (pairWord (kptU st) (in₂ (pairWord (sndWord st) o1))))
    (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU0)
        (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
      (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP core_kptU)
          (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
        (inBM_FP_SigmaP_comp hin₂
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))))
  let k2out := k2pre.mapOutWithSt (fun q =>
      let st2 := fstWord q
      let st := fstWord st2
      let o1 := sndWord st2
      let o2 := sndWord q
      succOut (pairWord (pairWord (sndWord st) o1) o2))
    (inBM_FP_SigmaP_comp hsucc
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_pair (core_snd_of (core_fst_of core_fst)) (core_snd_of core_fst))
          core_snd)))
  let k2guard := k2out.guard
    (fun st2 => !slotPred (pairWord (sndWord (fstWord st2)) (sndWord st2)))
    (inBM_FP_SigmaP_notBool
      (inBM_FP_SigmaP_comp hpred
        (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd))))
    (fun st2 => failOut (pairWord (sndWord (fstWord st2)) (sndWord st2)))
    (inBM_FP_SigmaP_comp hfail
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of core_fst) core_snd)))
    (fun st2 => kptDummy t₁ (fstWord st2))
    (inBM_FP_SigmaP_comp (kptDummy_inBM lvl t₁) (corePolyTimeFn_to_inBM_FP_SigmaP core_fst))
  refine ⟨ext₂.rounds + ext₁.rounds, k1.seqCompose (fun q => q) inBM_FP_SigmaP_id k2guard, ?_⟩
  intro u₀ u rawIn hLen hG hIn
  refine LinearKPT.seqCompose_runs (Q₁ := fun o₁ => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
      (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₁ Δ₁) o₁ = true)
    k1 (fun q => q) inBM_FP_SigmaP_id k2guard (pairWord u₀ (pairWord u rawIn)) [] ?_ ?_
  · intro o₁ ho₁
    refine LinearKPT.guard_runs _ _ _ _ _ _ k2out
      (pairWord (pairWord u₀ (pairWord u rawIn)) o₁) [] ?_ ?_
    · intro hnot
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true'] at hnot ⊢
      exact ⟨kptDummy_len t₁ u₀ (pairWord u rawIn), hFail u rawIn o₁ hLen hIn ho₁ hnot⟩
    · intro hnotf
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.not_eq_false'] at hnotf
      have hs := hStep u rawIn o₁ hLen hIn ho₁ hnotf
      refine LinearKPT.mapOutWithSt_runs
        (Q₁ := fun o₂ => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
          (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψ) Γ₂ Δ₂) o₂ = true)
        _ _ k2pre (pairWord (pairWord u₀ (pairWord u rawIn)) o₁) [] ?_ ?_
      · intro o₂ ho₂
        simpa [fstWord_pairWord, sndWord_pairWord] using hs.2 o₂ ho₂
      · refine LinearKPT.precompSt_runs _ _ ext₂.machine _ _ ?_
        simpa [kptU0, kptU, fstWord_pairWord, sndWord_pairWord] using
          ext₂.sound u₀ u (in₂ (pairWord (pairWord u rawIn) o₁))
            hLen (fun hm => hG (hG₂ hm)) hs.1
  · refine LinearKPT.precompSt_runs _ _ ext₁.machine _ _ ?_
    simpa [kptU0, kptU] using
      ext₁.sound u₀ u (in₁ (pairWord u rawIn)) hLen (fun hm => hG (hG₁ hm)) (hIn₁ u rawIn hLen hIn)

/-- Local semantic invariance of `checkWitD` across negation. -/
theorem kpt_checkWitD_neg (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word)
    (φ : SOFormula) (w : Word) :
    checkWitD lvl pol ρ σ (.neg φ) w = checkWitD lvl (!pol) ρ σ φ w := by
  by_cases hD : IsDeltaB (lvl + 1) (.neg φ) = true
  · have hD' : IsDeltaB (lvl + 1) φ = true := by simpa using hD
    rw [checkWitD.eq_def, checkWitD.eq_def]
    simp only [hD, hD', ↓reduceIte, evalSOBool]
    cases pol <;> simp
  · have hDf : IsDeltaB (lvl + 1) (.neg φ) = false := Bool.eq_false_iff.mpr hD
    rw [checkWitD.eq_def]
    simp only [hDf, Bool.false_eq_true, ↓reduceIte]

/-- Witness-equivalence across `S0Lift`. -/
theorem kpt_s0Lift_checkWitD {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ)
    (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWitD lvl pol ρ σ (.s0 φ) w = checkWitD lvl pol ρ σ ψ w := by
  have hD0 : IsDeltaB (lvl + 1) (.s0 φ) = true := by simp [IsDeltaB]
  have hD1 : IsDeltaB (lvl + 1) ψ = true :=
    isSigmaOrPiB_to_isDeltaB_succ (hl.isSigmaOrPiB lvl)
  rw [checkWitD.eq_def, checkWitD.eq_def]
  simp only [hD0, hD1, ↓reduceIte]
  have hev : evalSOBool ρ σ (.s0 φ) = evalSOBool ρ σ ψ := by
    by_cases hs : satSO ρ σ (.s0 φ)
    · have hs' := (hl.sat_iff ρ σ).mp hs
      rw [(evalSOBool_iff_satSO _ ρ σ).mpr hs, (evalSOBool_iff_satSO _ ρ σ).mpr hs']
    · have hs' : ¬ satSO ρ σ ψ := fun h => hs ((hl.sat_iff ρ σ).mpr h)
      have h0 : evalSOBool ρ σ (.s0 φ) = false :=
        Bool.eq_false_iff.mpr fun h => hs ((evalSOBool_iff_satSO _ ρ σ).mp h)
      have h1 : evalSOBool ρ σ ψ = false :=
        Bool.eq_false_iff.mpr fun h => hs' ((evalSOBool_iff_satSO _ ρ σ).mp h)
      rw [h0, h1]
  rw [hev]

/-- Slot classification equality for `S0Lift` target formulas. -/
theorem kpt_s0Lift_slots {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ)
    (lvl : Nat) :
    isStrictSigmaD lvl ψ = false ∧ isStrictPiD lvl ψ = false := by
  have hD := isSigmaOrPiB_to_isDeltaB_succ (lvl := lvl) (hl.isSigmaOrPiB lvl)
  simp only [IsDeltaB, Bool.and_eq_true] at hD
  exact ⟨by simp [isStrictSigmaD, hD.2], by simp [isStrictPiD, hD.1]⟩

/-- Strict `Σ^B_{lvl+1}` negation propagation for non-strict conjunctions. -/
theorem kpt_strictSigma_and_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.and a b) = true) (hS : isStrictSigmaD lvl (.and a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_and, isPiB_succ_and, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsPiB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictSigmaD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

/-- Strict `Π^B_{lvl+1}` negation propagation for non-strict conjunctions. -/
theorem kpt_strictPi_and_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.and a b) = true) (hP : isStrictPiD lvl (.and a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_and, isPiB_succ_and, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsSigmaB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictPiD, hS.1], by simp [isStrictPiD, hS.2]⟩

/-- Strict `Π^B_{lvl+1}` propagation for non-strict disjunctions. -/
theorem kpt_strictPi_or_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.or a b) = true) (hP : isStrictPiD lvl (.or a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_or, isPiB_succ_or, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsSigmaB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictPiD, hS.1], by simp [isStrictPiD, hS.2]⟩

/-- Strict `Σ^B_{lvl+1}` propagation for non-strict disjunctions. -/
theorem kpt_strictSigma_or_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.or a b) = true) (hS : isStrictSigmaD lvl (.or a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_or, isPiB_succ_or, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsPiB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictSigmaD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

/-- Strict `Π^B_{lvl+1}` propagation for non-strict implications. -/
theorem kpt_strictPi_imp_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.imp a b) = true) (hP : isStrictPiD lvl (.imp a b) = false) :
    isStrictSigmaD lvl a = false ∧ isStrictPiD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictPiD, isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hP
  have hS : IsPiB (lvl + 1) a = true ∧ IsSigmaB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb⟩
    · rcases hP with hf | hsi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hsi
  exact ⟨by simp [isStrictSigmaD, hS.1], by simp [isStrictPiD, hS.2]⟩

/-- Strict `Σ^B_{lvl+1}` propagation for non-strict implications. -/
theorem kpt_strictSigma_imp_false {lvl : Nat} {a b : SOFormula}
    (h : IsSigmaOrPiB (lvl + 1) (.imp a b) = true) (hS : isStrictSigmaD lvl (.imp a b) = false) :
    isStrictPiD lvl a = false ∧ isStrictSigmaD lvl b = false := by
  simp only [IsSigmaOrPiB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [isStrictSigmaD, isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_false_iff,
    Bool.not_eq_false'] at hS
  have hP : IsSigmaB (lvl + 1) a = true ∧ IsPiB (lvl + 1) b = true := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hS with hf | hpi
      · simp [ha, hb] at hf
      · simpa [Bool.and_eq_true] using hpi
    · exact ⟨ha, hb⟩
  exact ⟨by simp [isStrictPiD, hP.1], by simp [isStrictSigmaD, hP.2]⟩

/-- Disjunctive elimination for negative `checkWitD` witnesses on `.and a b`. -/
theorem kpt_checkWitD_and_false_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.and a b) = false)
    (hw : checkWitD lvl false ρ σ (.and a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl false ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl false ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

/-- Disjunctive elimination for positive `checkWitD` witnesses on `.or a b`. -/
theorem kpt_checkWitD_or_true_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.or a b) = false)
    (hw : checkWitD lvl true ρ σ (.or a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl true ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl true ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

/-- Disjunctive elimination for positive `checkWitD` witnesses on `.imp a b`. -/
theorem kpt_checkWitD_imp_true_elim {lvl : Nat} {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : SOFormula} {w : Word} (hDf : IsDeltaB (lvl + 1) (.imp a b) = false)
    (hw : checkWitD lvl true ρ σ (.imp a b) w = true) :
    (fstWord w = [false] ∧ checkWitD lvl false ρ σ a (sndWord w) = true) ∨
    (fstWord w = [true] ∧ checkWitD lvl true ρ σ b (sndWord w) = true) := by
  rw [checkWitD.eq_def] at hw
  simp only [hDf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨heq, ha⟩ | ⟨heq, hb⟩
  · left; exact ⟨by rw [heq, fstWord_pairWord], ha⟩
  · right; exact ⟨by rw [heq, fstWord_pairWord], hb⟩

/-- Left contraction (`φ :: Γ ⊢ Δ` from `φ :: φ :: Γ ⊢ Δ`). -/
def kpt_contrL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L (φ :: φ :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L (φ :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψ
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl φ = true
  · exact kpt_transform ext
      (fun p => pairWord (getSlot 0 (sndWord p)) (sndWord p))
      (corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_getSlot 0 core_snd) core_snd))
      (fun q => sndWord q)
      (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      id
      (fun u rawIn _ hIn => by
        simp only [sndWord_pairWord]
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
        have h0 := hIn
        dsimp only [AllWitCheck] at h0 ⊢
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
        exact ⟨h0.1, hIn⟩)
      (fun u _ rawOut _ _ hOut => by
        dsimp only [outSlotsKPT] at hOut ⊢
        simpa [List.filterMap_cons, outLeftSlotD, hS] using hOut)
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    exact kpt_transform ext
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun q =>
        let wp := sndWord q
        if checkWitD lvl false (numEnvOf (fstWord (fstWord q))) (strEnvOf (fstWord (fstWord q))) φ
            (getSlot dlenK wp)
        then removeAtSlot (dlenK + 1) wp else removeAtSlot dlenK wp)
      (by
        have hchk : InBM_FP_SigmaP lvl (fun q =>
            [checkWitD lvl false (numEnvOf (fstWord (fstWord q)))
              (strEnvOf (fstWord (fstWord q))) φ (getSlot dlenK (sndWord q))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ false)
            (corePolyTimeFn_to_inBM_FP_SigmaP
              (core_pair (core_fst_of core_fst) (core_getSlot dlenK core_snd)))).of_eq
            fun _ => by simp
        exact inBM_FP_SigmaP_ite hchk
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot (dlenK + 1) core_snd))
          (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)))
      id
      (fun u rawIn _ hIn => by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, hSf] using hIn)
      (fun u _ rawOut _ _ hOut => by
        dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
        simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord] at hOut ⊢
        rw [existsWitCheck_contractAt]
        exact hOut)

/-- Right contraction (`Γ ⊢ φ :: Δ` from `Γ ⊢ φ :: φ :: Δ`), handling both `φ = G` and `φ ≠ G`. -/
def kpt_contrR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψ : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (hGPi : isStrictPiD lvl (kptGoal Y t₁ Z t₂ ψ) = false)
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψ L Γ (φ :: φ :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψ L Γ (φ :: Δ) := by
  by_cases hφG : φ = kptGoal Y t₁ Z t₂ ψ
  · subst hφG
    refine ⟨ext.rounds, ext.machine, fun u₀ u rawIn hLen hG hIn => ?_⟩
    have hIn' : AllWitCheck lvl (numEnvOf u) (strEnvOf u)
        (inSlotsD lvl Γ (kptGoal Y t₁ Z t₂ ψ :: kptGoal Y t₁ Z t₂ ψ :: Δ)) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inRightSlotD, hGPi] using hIn
    have hG' : kptGoal Y t₁ Z t₂ ψ ∈ kptGoal Y t₁ Z t₂ ψ :: kptGoal Y t₁ Z t₂ ψ :: Δ →
        SameGEnv (kptGoal Y t₁ Z t₂ ψ) u₀ u := fun _ => hG List.mem_cons_self
    simpa [outSlotsKPT_cons_goal] using ext.sound u₀ u rawIn hLen hG' hIn'
  · let G := kptGoal Y t₁ Z t₂ ψ
    let glen := (Γ.filterMap (inLeftSlotD lvl)).length
    by_cases hP : isStrictPiD lvl φ = true
    · exact kpt_transform ext
        (fun p => insertAtSlot glen (getSlot glen (sndWord p)) (sndWord p))
        (corePolyTimeFn_to_inBM_FP_SigmaP
          (core_insertAtSlot glen (core_getSlot glen core_snd) core_snd))
        (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_self
          · exact hm')
        (fun u rawIn _ hIn => by
          simp only [sndWord_pairWord]
          dsimp only [inSlotsD] at hIn ⊢
          simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn ⊢
          rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
          rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
          refine ⟨hIn.1, ?_⟩
          rw [allWitCheck_splitAt, Bool.and_eq_true]
          exact hIn)
        (fun u _ rawOut _ _ hOut => by
          rw [outSlotsKPT_cons_ne hφG] at hOut ⊢
          rw [outSlotsKPT_cons_ne hφG] at hOut
          simpa [outRightSlotD, hP] using hOut)
    · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
      exact kpt_transform ext
        (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
        (fun q =>
          let wp := sndWord q
          if checkWitD lvl true (numEnvOf (fstWord (fstWord q))) (strEnvOf (fstWord (fstWord q))) φ
              (getSlot 0 wp)
          then removeAtSlot 1 wp else removeAtSlot 0 wp)
        (by
          have hchk : InBM_FP_SigmaP lvl (fun q =>
              [checkWitD lvl true (numEnvOf (fstWord (fstWord q)))
                (strEnvOf (fstWord (fstWord q))) φ (getSlot 0 (sndWord q))]) :=
            (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl φ true)
              (corePolyTimeFn_to_inBM_FP_SigmaP
                (core_pair (core_fst_of core_fst) (core_getSlot 0 core_snd)))).of_eq
              fun _ => by simp
          exact inBM_FP_SigmaP_ite hchk
            (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 1 core_snd))
            (corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot 0 core_snd)))
        (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact List.mem_cons_self
          · exact hm')
        (fun u rawIn _ hIn => by
          dsimp only [inSlotsD] at hIn ⊢
          simpa [List.filterMap_cons, inRightSlotD, hPf] using hIn)
        (fun u _ rawOut _ _ hOut => by
          rw [outSlotsKPT_cons_ne hφG] at hOut ⊢
          rw [outSlotsKPT_cons_ne hφG] at hOut
          simp only [outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
            sndWord_pairWord] at hOut ⊢
          have hca := existsWitCheck_contractAt lvl (numEnvOf u) (strEnvOf u) []
            (outSlotsKPT lvl G Γ Δ) (true, φ) rawOut
          simp only [List.nil_append, List.length_nil] at hca
          rw [hca]
          exact hOut)

/-- Left exchange (`Γ₁ ++ ψ :: φ :: Γ₂ ⊢ Δ` from `Γ₁ ++ φ :: ψ :: Γ₂ ⊢ Δ`). -/
def kpt_exchL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ₁ Γ₂ Δ : List SOFormula}
    (φ ψ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (Γ₁ ++ ψ :: φ :: Γ₂) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let inIdx := (Γ₁.filterMap (inLeftSlotD lvl)).length
  let outIdx := kptOutPrefixLen lvl G Δ + (Γ₁.filterMap (outLeftSlotD lvl)).length
  let inFn : Word → Word :=
    if isStrictSigmaD lvl φ && isStrictSigmaD lvl ψ then fun p => swapAdjSlots inIdx (sndWord p)
    else fun p => sndWord p
  let outFn : Word → Word :=
    if !isStrictSigmaD lvl φ && !isStrictSigmaD lvl ψ then fun q => swapAdjSlots outIdx (sndWord q)
    else fun q => sndWord q
  have hinFn : InBM_FP_SigmaP lvl inFn := by
    dsimp only [inFn]; split_ifs
    · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_swapAdjSlots inIdx core_snd)
    · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
  have houtFn : InBM_FP_SigmaP lvl outFn := by
    dsimp only [outFn]; split_ifs
    · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_swapAdjSlots outIdx core_snd)
    · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
  refine kpt_transform ext inFn hinFn outFn houtFn id ?_ ?_
  · intro u rawIn _ hIn
    dsimp only [inFn, inSlotsD] at hIn ⊢
    simp only [List.filterMap_append, List.filterMap_cons] at hIn ⊢
    by_cases hφ : isStrictSigmaD lvl φ = true <;> by_cases hψ : isStrictSigmaD lvl ψ = true
    · simp only [hφ, hψ, Bool.and_self, ↓reduceIte, sndWord_pairWord]
      simp only [inLeftSlotD, hφ, hψ, ↓reduceIte, List.cons_append, List.append_assoc] at hIn ⊢
      rw [allWitCheck_swapAdjSlots]
      exact hIn
    · have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφ, hψf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inLeftSlotD, hφ, hψf] using hIn
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, hψ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inLeftSlotD, hφf, hψ] using hIn
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφf, hψf, Bool.and_self, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inLeftSlotD, hφf, hψf] using hIn
  · intro u _ rawOut _ _ hOut
    dsimp only [outFn, outSlotsKPT] at hOut ⊢
    simp only [List.filterMap_append, List.filterMap_cons] at hOut ⊢
    by_cases hφ : isStrictSigmaD lvl φ = true <;> by_cases hψ : isStrictSigmaD lvl ψ = true
    · simp only [hφ, hψ, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord]
      simpa [outLeftSlotD, hφ, hψ] using hOut
    · have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφ, hψf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord]
      simpa [outLeftSlotD, hφ, hψf] using hOut
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, hψ, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        sndWord_pairWord]
      simpa [outLeftSlotD, hφf, hψ] using hOut
    · have hφf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : isStrictSigmaD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφf, hψf, Bool.not_false, Bool.and_self, ↓reduceIte, sndWord_pairWord]
      simp only [outLeftSlotD, hφf, hψf, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
      dsimp only [outIdx, kptOutPrefixLen]
      rw [← List.append_assoc, ← List.length_append]
      rw [← List.append_assoc] at hOut
      rw [existsWitCheck_swapAdjSlots]
      exact hOut

/-- Right exchange (`Γ ⊢ Δ₁ ++ ψ :: φ :: Δ₂` from `Γ ⊢ Δ₁ ++ φ :: ψ :: Δ₂`), cleanly handling
occurrences of `G`. -/
def kpt_exchR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ₁ Δ₂ : List SOFormula}
    (φ ψ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (Δ₁ ++ ψ :: φ :: Δ₂) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let inIdx := (Γ.filterMap (inLeftSlotD lvl)).length + (Δ₁.filterMap (inRightSlotD lvl)).length
  let outIdx := kptOutPrefixLen lvl G Δ₁
  let inFn : Word → Word :=
    if isStrictPiD lvl φ && isStrictPiD lvl ψ then fun p => swapAdjSlots inIdx (sndWord p)
    else fun p => sndWord p
  let outFn : Word → Word :=
    if (!isStrictPiD lvl φ && !isStrictPiD lvl ψ) && decide (φ ≠ G) && decide (ψ ≠ G) then
      fun q => swapAdjSlots outIdx (sndWord q)
    else fun q => sndWord q
  have hinFn : InBM_FP_SigmaP lvl inFn := by
    dsimp only [inFn]; split_ifs
    · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_swapAdjSlots inIdx core_snd)
    · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
  have houtFn : InBM_FP_SigmaP lvl outFn := by
    dsimp only [outFn]; split_ifs
    · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_swapAdjSlots outIdx core_snd)
    · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
  refine kpt_transform ext inFn hinFn outFn houtFn
    (fun hm => by
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2)))
    ?_ ?_
  · intro u rawIn _ hIn
    dsimp only [inFn, inSlotsD] at hIn ⊢
    simp only [List.filterMap_append, List.filterMap_cons] at hIn ⊢
    by_cases hφ : isStrictPiD lvl φ = true <;> by_cases hψ : isStrictPiD lvl ψ = true
    · simp only [hφ, hψ, Bool.and_self, ↓reduceIte, sndWord_pairWord]
      simp only [inRightSlotD, hφ, hψ, ↓reduceIte, List.cons_append, List.append_assoc] at hIn ⊢
      dsimp only [inIdx]
      rw [← List.append_assoc, ← List.length_append] at ⊢
      rw [← List.append_assoc] at hIn
      rw [allWitCheck_swapAdjSlots]
      exact hIn
    · have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφ, hψf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inRightSlotD, hφ, hψf] using hIn
    · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, hψ, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inRightSlotD, hφf, hψ] using hIn
    · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
      have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
      simp only [hφf, hψf, Bool.and_self, Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
      simpa [inRightSlotD, hφf, hψf] using hIn
  · intro u _ rawOut _ _ hOut
    dsimp only [outFn, outSlotsKPT, G] at hOut ⊢
    rw [filter_ne_swap] at hOut ⊢
    by_cases hφG : φ = kptGoal Y t₁ Z t₂ ψg <;> by_cases hψG : ψ = kptGoal Y t₁ Z t₂ ψg
    · subst hφG; subst hψG
      have hff : decide (kptGoal Y t₁ Z t₂ ψg ≠ kptGoal Y t₁ Z t₂ ψg) = false :=
        decide_eq_false (not_not.mpr rfl)
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
        sndWord_pairWord, List.filterMap_nil, List.nil_append, List.append_nil,
        List.filterMap_append, List.append_assoc] at hOut ⊢
      exact hOut
    · subst hφG
      have hff : decide (kptGoal Y t₁ Z t₂ ψg ≠ kptGoal Y t₁ Z t₂ ψg) = false :=
        decide_eq_false (not_not.mpr rfl)
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
        decide_eq_true hψG, Bool.and_true, sndWord_pairWord, List.filterMap_nil, List.nil_append,
        List.append_nil, List.filterMap_append, List.append_assoc] at hOut ⊢
      exact hOut
    · subst hψG
      have hff : decide (kptGoal Y t₁ Z t₂ ψg ≠ kptGoal Y t₁ Z t₂ ψg) = false :=
        decide_eq_false (not_not.mpr rfl)
      simp only [hff, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and,
        decide_eq_true hφG, Bool.and_true, sndWord_pairWord, List.filterMap_nil, List.nil_append,
        List.append_nil, List.filterMap_append, List.append_assoc] at hOut ⊢
      exact hOut
    · have hφd : decide (φ ≠ kptGoal Y t₁ Z t₂ ψg) = true := decide_eq_true hφG
      have hψd : decide (ψ ≠ kptGoal Y t₁ Z t₂ ψg) = true := decide_eq_true hψG
      simp only [hφd, hψd, ↓reduceIte, List.append_assoc, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, List.append_nil, Bool.and_true] at hOut ⊢
      by_cases hφ : isStrictPiD lvl φ = true <;> by_cases hψ : isStrictPiD lvl ψ = true
      · simp only [hφ, hψ, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          sndWord_pairWord]
        simpa [outRightSlotD, hφ, hψ] using hOut
      · have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
        simp only [hφ, hψf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          sndWord_pairWord]
        simpa [outRightSlotD, hφ, hψf] using hOut
      · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
        simp only [hφf, hψ, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          sndWord_pairWord]
        simpa [outRightSlotD, hφf, hψ] using hOut
      · have hφf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hφ
        have hψf : isStrictPiD lvl ψ = false := Bool.eq_false_iff.mpr hψ
        simp only [hφf, hψf, Bool.not_false, Bool.and_self, ↓reduceIte, sndWord_pairWord]
        simp only [outRightSlotD, hφf, hψf, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.append_assoc] at hOut ⊢
        have hex := existsWitCheck_swapAdjSlots lvl (numEnvOf u) (strEnvOf u)
          ((Δ₁.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          ((Δ₂.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl))
          (true, φ) (true, ψ) rawOut
        dsimp only [outIdx, kptOutPrefixLen, G]
        rw [existsWitCheck_swapAdjSlots lvl (numEnvOf u) (strEnvOf u)
          ((Δ₁.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl))
          ((Δ₂.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl))
          (true, ψ) (true, φ) rawOut]
        exact hOut

/-- `S0Lift` / `S0Unlift` on left sequent side (`lift = true` for `s0LiftL`). -/
def kpt_s0L {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) (lift : Bool)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L ((if lift then ψ else .s0 φ) :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L ((if lift then .s0 φ else ψ) :: Γ) Δ :=
  kpt_transform ext
    (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    id
    (fun u rawIn _ hIn => by
      obtain ⟨hSψ, _⟩ := kpt_s0Lift_slots hl lvl
      have hSs0 : isStrictSigmaD lvl (.s0 φ) = false := by simp [isStrictSigmaD]
      dsimp only [inSlotsD] at hIn ⊢
      cases lift <;>
        simpa [List.filterMap_cons, inLeftSlotD, hSψ, hSs0] using hIn)
    (fun u _ rawOut _ _ hOut => by
      obtain ⟨hSψ, _⟩ := kpt_s0Lift_slots hl lvl
      have hSs0 : isStrictSigmaD lvl (.s0 φ) = false := by simp [isStrictSigmaD]
      let G := kptGoal Y t₁ Z t₂ ψg
      simp only [sndWord_pairWord]
      dsimp only [outSlotsKPT] at hOut ⊢
      cases lift <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, outLeftSlotD, hSψ, hSs0]
          at hOut ⊢
      · rw [existsWitCheck_splitAt] at hOut ⊢
        dsimp only at hOut ⊢
        rw [kpt_s0Lift_checkWitD hl] at hOut
        exact hOut
      · rw [existsWitCheck_splitAt] at hOut ⊢
        dsimp only at hOut ⊢
        rw [kpt_s0Lift_checkWitD hl]
        exact hOut)

/-- `S0Lift` / `S0Unlift` on right sequent side (`lift = true` for `s0LiftR`). -/
def kpt_s0R {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) (lift : Bool)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ ((if lift then ψ else .s0 φ) :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ ((if lift then .s0 φ else ψ) :: Δ) := by
  have hs0ne : SOFormula.s0 φ ≠ kptGoal Y t₁ Z t₂ ψg := fun h => by cases h
  have hψne : ψ ≠ kptGoal Y t₁ Z t₂ ψg := fun h => by
    have hlow := hl.isSigmaOrPiB (lvl + 1)
    subst h
    -- `cases hl` suffices because every `S0Lift` target head constructor differs from `.exStr`.
    cases hl
  exact kpt_transform ext
    (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
    (fun hm => by
      rcases List.mem_cons.mp hm with heq | hm'
      · cases lift <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
        · exact absurd heq.symm hs0ne
        · exact absurd heq.symm hψne
      · exact List.mem_cons_of_mem _ hm')
    (fun u rawIn _ hIn => by
      obtain ⟨_, hPψ⟩ := kpt_s0Lift_slots hl lvl
      have hPs0 : isStrictPiD lvl (.s0 φ) = false := by simp [isStrictPiD]
      dsimp only [inSlotsD] at hIn ⊢
      cases lift <;>
        simpa [List.filterMap_cons, inRightSlotD, hPψ, hPs0] using hIn)
    (fun u _ rawOut _ _ hOut => by
      obtain ⟨_, hPψ⟩ := kpt_s0Lift_slots hl lvl
      have hPs0 : isStrictPiD lvl (.s0 φ) = false := by simp [isStrictPiD]
      simp only [sndWord_pairWord]
      cases lift <;> simp only [Bool.false_eq_true, ↓reduceIte] at hOut ⊢
      · rw [outSlotsKPT_cons_ne hs0ne] at hOut
        rw [outSlotsKPT_cons_ne hψne]
        simp only [outRightSlotD, hPs0, hPψ, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        dsimp only [ExistsWitCheck, existsWitCheckFrom] at hOut ⊢
        rw [kpt_s0Lift_checkWitD hl] at hOut
        exact hOut
      · rw [outSlotsKPT_cons_ne hψne] at hOut
        rw [outSlotsKPT_cons_ne hs0ne]
        simp only [outRightSlotD, hPs0, hPψ, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
        dsimp only [ExistsWitCheck, existsWitCheckFrom] at hOut ⊢
        rw [← kpt_s0Lift_checkWitD hl] at hOut
        exact hOut)

/-- Left negation (`neg φ :: Γ ⊢ Δ` from `Γ ⊢ φ :: Δ`). -/
def kpt_negL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (hφne : φ ≠ kptGoal Y t₁ Z t₂ ψg)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (φ :: Δ)) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.neg φ :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hP : isStrictPiD lvl φ = true
  · refine kpt_transform ext
      (fun p => insertAtSlot glen (getSlot 0 (sndWord p)) (sndWord (sndWord p)))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot glen (core_getSlot 0 core_snd) (core_snd_of core_snd)))
      (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hφne
        · exact hm')
      (fun u rawIn _ hIn => by
        simp only [sndWord_pairWord]
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inLeftSlotD, kpt_isStrictSigmaD_neg, inRightSlotD, hP,
          ↓reduceIte, List.cons_append] at hIn ⊢
        have h0 := hIn
        dsimp only [AllWitCheck] at h0
        rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
        dsimp only at h0 ⊢
        rw [kpt_checkWitD_neg] at h0
        simp only [Bool.not_true] at h0
        rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
        exact h0)
      (fun u _ rawOut _ _ hOut => by
        simp only [sndWord_pairWord]
        rw [outSlotsKPT_cons_ne hφne] at hOut
        dsimp only [outSlotsKPT, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, kpt_isStrictSigmaD_neg, hP,
          ↓reduceIte] at hOut ⊢
        exact hOut)
  · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
    refine kpt_transform ext
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun q => insertAtSlot dlenK (getSlot 0 (sndWord q)) (removeAtSlot 0 (sndWord q)))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_insertAtSlot dlenK (core_getSlot 0 core_snd) (core_removeAtSlot 0 core_snd)))
      (fun hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hφne
        · exact hm')
      (fun u rawIn _ hIn => by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inLeftSlotD, kpt_isStrictSigmaD_neg, inRightSlotD, hPf] using hIn)
      (fun u _ rawOut _ _ hOut => by
        simp only [sndWord_pairWord]
        rw [outSlotsKPT_cons_ne hφne] at hOut
        dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, outLeftSlotD, kpt_isStrictSigmaD_neg, hPf,
          Bool.false_eq_true, ↓reduceIte, List.cons_append] at hOut ⊢
        rw [existsWitCheck_insertAtSlot]
        dsimp only at hOut ⊢
        rw [kpt_checkWitD_neg, Bool.not_false]
        have hsplit := existsWitCheck_splitAt lvl (numEnvOf u) (strEnvOf u) []
          ((Δ.filter (fun δ => decide (δ ≠ kptGoal Y t₁ Z t₂ ψg))).filterMap (outRightSlotD lvl) ++
            Γ.filterMap (outLeftSlotD lvl)) (true, φ) rawOut
        simp only [List.nil_append, List.length_nil] at hsplit
        rw [hsplit] at hOut
        exact hOut)

/-- Right negation (`Γ ⊢ neg φ :: Δ` from `φ :: Γ ⊢ Δ`). -/
def kpt_negR {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (φ :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (.neg φ :: Δ) := by
  let G := kptGoal Y t₁ Z t₂ ψg
  have hnegNe : SOFormula.neg φ ≠ G := fun h => by dsimp only [G, kptGoal] at h; cases h
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl φ = true
  · refine kpt_transform ext
      (fun p => pairWord (getSlot glen (sndWord p)) (removeAtSlot glen (sndWord p)))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_getSlot glen core_snd) (core_removeAtSlot glen core_snd)))
      (fun q => sndWord q) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun hm => List.mem_cons_of_mem _ hm)
      (fun u rawIn _ hIn => by
        simp only [sndWord_pairWord]
        dsimp only [inSlotsD] at hIn ⊢
        simp only [List.filterMap_cons, inRightSlotD, kpt_isStrictPiD_neg, inLeftSlotD, hS,
          ↓reduceIte, List.cons_append] at hIn ⊢
        rw [allWitCheck_splitAt, Bool.and_eq_true] at hIn
        dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        dsimp only at hIn ⊢
        have hk := kpt_checkWitD_neg lvl false (numEnvOf u) (strEnvOf u) φ (getSlot glen rawIn)
        simp only [Bool.not_false] at hk
        rw [← hk]
        exact hIn)
      (fun u _ rawOut _ _ hOut => by
        simp only [sndWord_pairWord]
        rw [outSlotsKPT_cons_ne hnegNe]
        dsimp only [outSlotsKPT, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, kpt_isStrictPiD_neg, outLeftSlotD, hS,
          ↓reduceIte] at hOut ⊢
        exact hOut)
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    refine kpt_transform ext
      (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      (fun q => pairWord (getSlot dlenK (sndWord q)) (removeAtSlot dlenK (sndWord q)))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair (core_getSlot dlenK core_snd) (core_removeAtSlot dlenK core_snd)))
      (fun hm => List.mem_cons_of_mem _ hm)
      (fun u rawIn _ hIn => by
        dsimp only [inSlotsD] at hIn ⊢
        simpa [List.filterMap_cons, inRightSlotD, kpt_isStrictPiD_neg, inLeftSlotD, hSf] using hIn)
      (fun u _ rawOut _ _ hOut => by
        simp only [sndWord_pairWord]
        rw [outSlotsKPT_cons_ne hnegNe]
        dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen, G] at hOut ⊢
        simp only [List.filterMap_cons, outRightSlotD, kpt_isStrictPiD_neg, outLeftSlotD, hSf,
          Bool.false_eq_true, ↓reduceIte, List.cons_append] at hOut ⊢
        rw [existsWitCheck_splitAt] at hOut
        dsimp only [ExistsWitCheck]
        rw [kpt_existsWitCheckFrom_cons, getSlot_zero_pairWord, existsWitCheckFrom_shift,
          sndWord_pairWord]
        dsimp only at hOut ⊢
        rw [kpt_checkWitD_neg, Bool.not_true]
        exact hOut)

/-- Feed a single negative right counterexample `(u₀, (u, (wit, rawIn)))` into
`Γ ⊢ φ :: Δ` (`φ ≠ G`), returning a `LinearKPT` machine producing `outSlotsKPT` for `Γ ⊢ Δ`. -/
def kpt_adaptRightNeg {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (hφne : φ ≠ kptGoal Y t₁ Z t₂ ψg)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L Γ (φ :: Δ)) :
    { k : LinearKPT lvl ext.rounds //
      ∀ u₀ u wit rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
        (kptGoal Y t₁ Z t₂ ψg ∈ Δ → SameGEnv (kptGoal Y t₁ Z t₂ ψg) u₀ u) →
        AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
        checkWitD lvl false (numEnvOf u) (strEnvOf u) φ wit = true →
        k.Runs Y t₁ Z t₂ ψg
          (fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
            (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψg) Γ Δ) rawOut = true)
          u₀ (pairWord (pairWord u₀ (pairWord u (pairWord wit rawIn))) []) } := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let glen := (Γ.filterMap (inLeftSlotD lvl)).length
  by_cases hP : isStrictPiD lvl φ = true
  · refine ⟨ext.machine.precompSt (fun st =>
        let u₀ := fstWord st
        let u := fstWord (sndWord st)
        let wr := sndWord (sndWord st)
        pairWord u₀ (pairWord u (insertAtSlot glen (fstWord wr) (sndWord wr))))
      (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP core_fst)
        (inBM_FP_SigmaP_pair (corePolyTimeFn_to_inBM_FP_SigmaP (core_fst_of core_snd))
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_insertAtSlot glen (core_fst_of (core_snd_of core_snd))
              (core_snd_of (core_snd_of core_snd)))))),
      ?_⟩
    intro u₀ u wit rawIn hLen hG hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ))
        (insertAtSlot glen wit rawIn) = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hP, ↓reduceIte] at hIn ⊢
      rw [allWitCheck_insertAtSlot, Bool.and_eq_true]
      exact ⟨hφ, hIn⟩
    have hrun := ext.sound u₀ u (insertAtSlot glen wit rawIn) hLen
      (fun hm => by
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd hEq.symm hφne
        · exact hG hm')
      hinPrem
    refine LinearKPT.runs_mono (fun rawOut hOut => ?_)
      (LinearKPT.precompSt_runs _ _ ext.machine (pairWord u₀ (pairWord u (pairWord wit rawIn)))
        [] (by simpa [fstWord_pairWord, sndWord_pairWord] using hrun))
    rw [outSlotsKPT_cons_ne hφne] at hOut
    simpa [outRightSlotD, hP] using hOut
  · have hPf : isStrictPiD lvl φ = false := Bool.eq_false_iff.mpr hP
    refine ⟨(ext.machine.precompSt (fun st =>
        pairWord (fstWord st) (pairWord (fstWord (sndWord st)) (sndWord (sndWord (sndWord st)))))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair core_fst (core_pair (core_fst_of core_snd) (core_snd_of (core_snd_of core_snd)))))).mapOut
      (fun rawOut => removeAtSlot 0 rawOut)
      (inBM_FP_SigmaP_removeAtSlot 0 inBM_FP_SigmaP_id),
      ?_⟩
    intro u₀ u wit rawIn hLen hG hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ (φ :: Δ)) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      exact hIn
    have hrun := ext.sound u₀ u rawIn hLen
      (fun hm => by
        rcases List.mem_cons.mp hm with hEq | hm'
        · exact absurd hEq.symm hφne
        · exact hG hm')
      hinPrem
    refine LinearKPT.mapOut_runs _ _ _ _ _ (fun rawOut hOut => ?_)
      (LinearKPT.precompSt_runs _ _ ext.machine (pairWord u₀ (pairWord u (pairWord wit rawIn)))
        [] (by simpa [fstWord_pairWord, sndWord_pairWord] using hrun))
    rw [outSlotsKPT_cons_ne hφne] at hOut
    dsimp only [outSlotsKPT] at hOut ⊢
    simp only [outRightSlotD, hPf, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hOut ⊢
    exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u) []
      ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl) ++
        Γ.filterMap (outLeftSlotD lvl)) (true, φ) rawOut
      (checkWitD_contra_true hφ) hOut

/-- Feed a single positive left witness `(u₀, (u, (wit, rawIn)))` into `φ :: Γ ⊢ Δ`,
returning a `LinearKPT` machine producing `outSlotsKPT` for `Γ ⊢ Δ`. -/
def kpt_adaptLeftPos {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (φ : SOFormula) (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (φ :: Γ) Δ) :
    { k : LinearKPT lvl ext.rounds //
      ∀ u₀ u wit rawIn, satSOLenCtx (numEnvOf u) (strEnvOf u) L →
        (kptGoal Y t₁ Z t₂ ψg ∈ Δ → SameGEnv (kptGoal Y t₁ Z t₂ ψg) u₀ u) →
        AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl Γ Δ) rawIn = true →
        checkWitD lvl true (numEnvOf u) (strEnvOf u) φ wit = true →
        k.Runs Y t₁ Z t₂ ψg
          (fun rawOut => ExistsWitCheck lvl (numEnvOf u) (strEnvOf u)
            (outSlotsKPT lvl (kptGoal Y t₁ Z t₂ ψg) Γ Δ) rawOut = true)
          u₀ (pairWord (pairWord u₀ (pairWord u (pairWord wit rawIn))) []) } := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl φ = true
  · refine ⟨ext.machine.precompSt (fun st =>
        pairWord (fstWord st) (pairWord (fstWord (sndWord st)) (sndWord (sndWord st))))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair core_fst (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))),
      ?_⟩
    intro u₀ u wit rawIn hLen hG hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ)
        (pairWord wit rawIn) = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
      dsimp only [AllWitCheck]
      rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
        sndWord_pairWord, Bool.and_eq_true]
      exact ⟨hφ, hIn⟩
    have hrun := ext.sound u₀ u (pairWord wit rawIn) hLen hG hinPrem
    refine LinearKPT.runs_mono (fun rawOut hOut => ?_)
      (LinearKPT.precompSt_runs _ _ ext.machine (pairWord u₀ (pairWord u (pairWord wit rawIn)))
        [] (by simpa [fstWord_pairWord, sndWord_pairWord] using hrun))
    dsimp only [outSlotsKPT] at hOut ⊢
    simpa [List.filterMap_cons, outLeftSlotD, hS] using hOut
  · have hSf : isStrictSigmaD lvl φ = false := Bool.eq_false_iff.mpr hS
    refine ⟨(ext.machine.precompSt (fun st =>
        pairWord (fstWord st) (pairWord (fstWord (sndWord st)) (sndWord (sndWord (sndWord st)))))
      (corePolyTimeFn_to_inBM_FP_SigmaP
        (core_pair core_fst (core_pair (core_fst_of core_snd) (core_snd_of (core_snd_of core_snd)))))).mapOut
      (fun rawOut => removeAtSlot dlenK rawOut)
      (inBM_FP_SigmaP_removeAtSlot dlenK inBM_FP_SigmaP_id),
      ?_⟩
    intro u₀ u wit rawIn hLen hG hIn hφ
    have hinPrem : AllWitCheck lvl (numEnvOf u) (strEnvOf u) (inSlotsD lvl (φ :: Γ) Δ) rawIn = true := by
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hIn ⊢
      exact hIn
    have hrun := ext.sound u₀ u rawIn hLen hG hinPrem
    refine LinearKPT.mapOut_runs _ _ _ _ _ (fun rawOut hOut => ?_)
      (LinearKPT.precompSt_runs _ _ ext.machine (pairWord u₀ (pairWord u (pairWord wit rawIn)))
        [] (by simpa [fstWord_pairWord, sndWord_pairWord] using hrun))
    dsimp only [outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
    simp only [List.filterMap_cons, outLeftSlotD, hSf, Bool.false_eq_true, ↓reduceIte] at hOut ⊢
    exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
      ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
      (Γ.filterMap (outLeftSlotD lvl)) (false, φ) rawOut
      (checkWitD_contra_false hφ) hOut

/-- Left conjunction (`and a b :: Γ ⊢ Δ` from `a :: b :: Γ ⊢ Δ`). -/
def kpt_andL {lvl Y : Nat} {t₁ : NumTerm} {Z : Nat} {t₂ : NumTerm} {ψg : SOFormula}
    {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    (a b : SOFormula) (hab : IsSigmaOrPiB (lvl + 1) (.and a b) = true)
    (ext : KPTExtractor lvl Y t₁ Z t₂ ψg L (a :: b :: Γ) Δ) :
    KPTExtractor lvl Y t₁ Z t₂ ψg L (.and a b :: Γ) Δ := by
  let G := kptGoal Y t₁ Z t₂ ψg
  let dlenK := kptOutPrefixLen lvl G Δ
  by_cases hS : isStrictSigmaD lvl (.and a b) = true
  · let inFn : Word → Word := fun p =>
      let w0 := getSlot 0 (sndWord p)
      let rem0 := sndWord (sndWord p)
      let rawB := if isStrictSigmaD lvl b then pairWord (sndWord w0) rem0 else rem0
      if isStrictSigmaD lvl a then pairWord (fstWord w0) rawB else rawB
    let outFn : Word → Word := fun q =>
      let wp := sndWord q
      let wp1 := if isStrictSigmaD lvl a then wp else removeAtSlot dlenK wp
      if isStrictSigmaD lvl b then wp1 else removeAtSlot dlenK wp1
    have hinFn : InBM_FP_SigmaP lvl inFn := by
      dsimp only [inFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_fst_of (core_getSlot 0 core_snd))
          (core_pair (core_snd_of (core_getSlot 0 core_snd)) (core_snd_of core_snd)))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_fst_of (core_getSlot 0 core_snd))
          (core_snd_of core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_pair (core_snd_of (core_getSlot 0 core_snd))
          (core_snd_of core_snd))
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_snd_of core_snd)
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]; split_ifs
      · exact corePolyTimeFn_to_inBM_FP_SigmaP core_snd
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK core_snd)
      · exact corePolyTimeFn_to_inBM_FP_SigmaP (core_removeAtSlot dlenK (core_removeAtSlot dlenK core_snd))
    refine kpt_transform ext inFn hinFn outFn houtFn id ?_ ?_
    · intro u rawIn _ hIn
      have hDab : IsDeltaB (lvl + 1) (.and a b) = false := by
        simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
        simp [IsDeltaB, hS.2]
      dsimp only [inFn]
      dsimp only [inSlotsD] at hIn ⊢
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn ⊢
      have h0 := hIn
      dsimp only [AllWitCheck] at h0
      rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at h0
      have hw0 := h0.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      simp only [fstWord_pairWord, sndWord_pairWord]
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictSigmaD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      · dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, kpt_allWitCheckFrom_cons, getSlot_zero_pairWord,
          allWitCheckFrom_shift, sndWord_pairWord, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨hw0.1.2, hw0.2, h0.2⟩
      · dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hw0.1.2, h0.2⟩
      · dsimp only [AllWitCheck]
        rw [kpt_allWitCheckFrom_cons, getSlot_zero_pairWord, allWitCheckFrom_shift,
          sndWord_pairWord, Bool.and_eq_true]
        exact ⟨hw0.2, h0.2⟩
      · exact h0.2
    · intro u rawIn rawOut _ hIn hOut
      have hDab : IsDeltaB (lvl + 1) (.and a b) = false := by
        simp only [isStrictSigmaD, Bool.and_eq_true, Bool.not_eq_true'] at hS
        simp [IsDeltaB, hS.2]
      dsimp only [inSlotsD] at hIn
      simp only [List.filterMap_cons, inLeftSlotD, hS, ↓reduceIte, List.cons_append] at hIn
      dsimp only [AllWitCheck] at hIn
      rw [kpt_allWitCheckFrom_cons, allWitCheckFrom_shift, Bool.and_eq_true] at hIn
      have hw0 := hIn.1
      rw [checkWitD.eq_def] at hw0
      simp only [hDab, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hw0
      dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hS, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord] at hOut ⊢
      by_cases hA : isStrictSigmaD lvl a = true <;> by_cases hB : isStrictSigmaD lvl b = true <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, List.cons_append] at hOut ⊢
      · exact hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, b) rawOut
          (checkWitD_contra_false hw0.2) hOut
      · exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, a) rawOut
          (checkWitD_contra_false hw0.1.2) hOut
      · have h1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          ((false, b) :: Γ.filterMap (outLeftSlotD lvl)) (false, a) rawOut
          (checkWitD_contra_false hw0.1.2) hOut
        exact kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, b) _
          (checkWitD_contra_false hw0.2) h1
  · have hSf : isStrictSigmaD lvl (.and a b) = false := Bool.eq_false_iff.mpr hS
    obtain ⟨hAf, hBf⟩ := kpt_strictSigma_and_false hab hSf
    let outFn : Word → Word := fun q =>
      let u := fstWord (fstWord q)
      let wp := sndWord q
      let wa := getSlot dlenK wp
      let wb := getSlot (dlenK + 1) wp
      let wAnd :=
        if IsDeltaB (lvl + 1) (.and a b) then []
        else if checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa then pairWord [false] wa
        else pairWord [true] wb
      insertAtSlot dlenK wAnd (removeAtSlot dlenK (removeAtSlot dlenK wp))
    have houtFn : InBM_FP_SigmaP lvl outFn := by
      dsimp only [outFn]
      by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
      · simp only [hD, ↓reduceIte]
        exact inBM_FP_SigmaP_insertAtSlot dlenK (inBM_FP_SigmaP_const [])
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_removeAtSlot dlenK (core_removeAtSlot dlenK core_snd)))
      · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
        simp only [hDf, Bool.false_eq_true, ↓reduceIte]
        have hchk : InBM_FP_SigmaP lvl (fun q =>
            [checkWitD lvl false (numEnvOf (fstWord (fstWord q)))
              (strEnvOf (fstWord (fstWord q))) a (getSlot dlenK (sndWord q))]) :=
          (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl a false)
            (corePolyTimeFn_to_inBM_FP_SigmaP
              (core_pair (core_fst_of core_fst) (core_getSlot dlenK core_snd)))).of_eq
            fun _ => by simp
        have hwAnd := inBM_FP_SigmaP_ite hchk
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [false]) (core_getSlot dlenK core_snd)))
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_pair (core_const [true]) (core_getSlot (dlenK + 1) core_snd)))
        exact inBM_FP_SigmaP_insertAtSlot dlenK hwAnd
          (corePolyTimeFn_to_inBM_FP_SigmaP
            (core_removeAtSlot dlenK (core_removeAtSlot dlenK core_snd)))
    refine kpt_transform ext (fun p => sndWord p) (corePolyTimeFn_to_inBM_FP_SigmaP core_snd)
      outFn houtFn id ?_ ?_
    · intro u rawIn _ hIn
      dsimp only [inSlotsD] at hIn ⊢
      simpa [List.filterMap_cons, inLeftSlotD, hSf, hAf, hBf] using hIn
    · intro u _ rawOut _ _ hOut
      dsimp only [outFn, outSlotsKPT, dlenK, kptOutPrefixLen] at hOut ⊢
      simp only [List.filterMap_cons, outLeftSlotD, hSf, hAf, hBf, Bool.false_eq_true,
        ↓reduceIte, fstWord_pairWord, sndWord_pairWord] at hOut ⊢
      set wa := getSlot ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap
        (outRightSlotD lvl)).length rawOut
      set wb := getSlot (((Δ.filter (fun δ => decide (δ ≠ G))).filterMap
        (outRightSlotD lvl)).length + 1) rawOut
      have hwb : getSlot ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap
          (outRightSlotD lvl)).length
          (removeAtSlot ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap
            (outRightSlotD lvl)).length rawOut) = wb := by
        rw [removeAtSlot, getSlot_packAppend_self]
        dsimp only [wb]
        rw [getSlot_dropSlots]
      by_cases ha : checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa = true
      · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
          ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
          (Γ.filterMap (outLeftSlotD lvl)) (false, .and a b) _ _ ?_
        by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
        · simp only [hD, ↓reduceIte]
          have hna : ¬ satSO (numEnvOf u) (strEnvOf u) a :=
            checkWitD_sound lvl a false _ _ wa ha
          rw [checkWitD.eq_def]
          simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true,
            Bool.not_eq_true']
          by_contra ht
          have hsat := (evalSOBool_iff_satSO (.and a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)
          exact hna hsat.1
        · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
          simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
          rw [checkWitD.eq_def]
          simp [hDf, ha]
      · by_cases hb : checkWitD lvl false (numEnvOf u) (strEnvOf u) b wb = true
        · refine kpt_existsWitCheck_here lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .and a b) _ _ ?_
          by_cases hD : IsDeltaB (lvl + 1) (.and a b) = true
          · simp only [hD, ↓reduceIte]
            have hnb : ¬ satSO (numEnvOf u) (strEnvOf u) b :=
              checkWitD_sound lvl b false _ _ wb hb
            rw [checkWitD.eq_def]
            simp only [hD, ↓reduceIte, decide_true, Bool.true_and, Bool.false_eq_true,
              Bool.not_eq_true']
            by_contra ht
            have hsat := (evalSOBool_iff_satSO (.and a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)
            exact hnb hsat.2
          · have hDf : IsDeltaB (lvl + 1) (.and a b) = false := Bool.eq_false_iff.mpr hD
            simp only [hDf, Bool.false_eq_true, ↓reduceIte, ha]
            rw [checkWitD.eq_def]
            simp [hDf, hb]
        · have haf : checkWitD lvl false (numEnvOf u) (strEnvOf u) a wa = false :=
            Bool.eq_false_iff.mpr ha
          have hbf : checkWitD lvl false (numEnvOf u) (strEnvOf u) b wb = false :=
            Bool.eq_false_iff.mpr hb
          have hOut1 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            ((false, b) :: Γ.filterMap (outLeftSlotD lvl)) (false, a) rawOut haf hOut
          have hOut2 := kpt_existsWitCheck_drop lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, b) _ (by rw [hwb]; exact hbf) hOut1
          exact kpt_existsWitCheck_there lvl (numEnvOf u) (strEnvOf u)
            ((Δ.filter (fun δ => decide (δ ≠ G))).filterMap (outRightSlotD lvl))
            (Γ.filterMap (outLeftSlotD lvl)) (false, .and a b) _ _ hOut2

end KPTSequentExtraction

end PNP.SecondOrderPHHierarchy
