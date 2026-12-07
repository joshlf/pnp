/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTReflection

/-!
# Cook–Nguyen Chapter X §2b: Adequacy of `PKT` Refutation Encoding

Completes the structural correctness (`pktCode_valid_structure`) and full two-sorted
adequacy theorem (`pktCode_adequate`) for the `VTC⁰` refutation encoding defined in
`PNP.VTC0PKTReflection`.
-/

namespace PNP.VTC0PKTReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

private theorem pktCode_valid_structure {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) :
    satSigmaB0 (pktEncodeRho π) (pktEncodeProofSigma π) (pktValidCode d) = true := by
  set ρ := pktEncodeRho π
  have hN : ρ vN = n := rfl
  have hC : ρ vC = cnf.length := rfl
  have hF : ρ vF = (pktRefNodes π).length := rfl
  have hSm1 : ρ vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := rfl
  have hM : ρ vM = π.steps.length := rfl
  dsimp only [pktValidCode]
  rw [satSigmaB0_andListForm, List.all_eq_true]; intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact decide_eq_true (pktRefNodes_pos π)
  rcases List.mem_cons.mp hf with rfl | hf
  · exact decide_eq_true (List.length_pos_of_ne_nil π.nonempty)
  rcases List.mem_cons.mp hf with rfl | hf
  · dsimp only [satSigmaB0]; rw [List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := by
      have hlt := List.mem_range.mp hu
      simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen] at hlt
      exact hlt
    rw [Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · rw [satSigmaB0_orListForm, List.any_eq_true]
      obtain ⟨hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh⟩ := pktLookup_sKind π hu'
      cases hnd : pktNodeAt π u hu' with
      | var _ =>
          refine ⟨.mem (.var 14) sKindVar, List.mem_cons_self, ?_⟩
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkVar, hnd]
      | const b =>
          cases b
          · refine ⟨.mem (.var 14) sKindC0, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkC0, hnd]
          · refine ⟨.mem (.var 14) sKindC1,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkC1, hnd]
      | neg _ =>
          refine ⟨.mem (.var 14) sKindNeg,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkNeg, hnd]
      | andList _ =>
          refine ⟨.mem (.var 14) sKindAnd, by simp, ?_⟩
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkAnd, hnd]
      | orList _ =>
          refine ⟨.mem (.var 14) sKindOr, by simp, ?_⟩
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkOr, hnd]
      | th _ _ =>
          refine ⟨.mem (.var 14) sKindTh, by simp, ?_⟩
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hkTh, hnd]
    · rw [satSigmaB0_andListForm, List.all_eq_true]; intro g hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh⟩ := pktLookup_sKind π hu'
      dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      have hcheck : ∀ (c : Nat),
          (∀ k ∈ [sKindVar, sKindC0, sKindC1, sKindNeg, sKindAnd, sKindOr, sKindTh],
            OracleCircuit.lookup (pktEncodeProofSigma π k) u = decide (k = c)) →
          (!(OracleCircuit.lookup (pktEncodeProofSigma π p.1) u &&
              OracleCircuit.lookup (pktEncodeProofSigma π p.2) u)) = true :=
        fun c hc => pktKindPairs_eval_eq_false c (fun k => OracleCircuit.lookup (pktEncodeProofSigma π k) u) hc p hp
      cases hnd : pktNodeAt π u hu'
      · exact hcheck sKindVar (fun k hk => by
          rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
            k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
      · rename_i b; cases b
        · exact hcheck sKindC0 (fun k hk => by
            rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
              k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
        · exact hcheck sKindC1 (fun k hk => by
            rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
              k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
      · exact hcheck sKindNeg (fun k hk => by
          rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
            k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
      · exact hcheck sKindAnd (fun k hk => by
          rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
            k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
      · exact hcheck sKindOr (fun k hk => by
          rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
            k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
      · exact hcheck sKindTh (fun k hk => by
          rcases (by simpa using hk : k = sKindVar ∨ k = sKindC0 ∨ k = sKindC1 ∨ k = sKindNeg ∨
            k = sKindAnd ∨ k = sKindOr ∨ k = sKindTh) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hkVar, hkC0, hkC1, hkNeg, hkAnd, hkOr, hkTh, hnd]; decide))
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hN1 : ρ1 vN = n := by refine pktEnv_ne (hN) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem]
    simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h15_1]
    rw [(pktLookup_sKind π hu').1]
    cases hnd : pktNodeAt π u hu' with
    | var x =>
        right; rw [satSigmaB0_bEx, List.any_eq_true]
        refine ⟨x.val, List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hN1]; exact x.isLt), ?_⟩
        have hN2 : updateEnv ρ1 19 x.val vN = n := by refine pktEnv_ne (hN1) ?_; decide
        have h15_2 : updateEnv ρ1 19 x.val 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
        rw [satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hN2, h15_2, updateEnv_same]
        rw [pktLookup_sVarLit π hu' x.isLt, hnd]; exact decide_eq_true rfl
    | _ => left; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hN1 : ρ1 vN = n := by refine pktEnv_ne (hN) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro v₁ hv₁
    have hv1' : v₁ < n := by rw [NumTerm.eval, NumTerm.evalLen, hN1] at hv₁; exact List.mem_range.mp hv₁
    set ρ2 := updateEnv ρ1 24 v₁
    have hN2 : ρ2 vN = n := by refine pktEnv_ne (hN1) ?_; decide
    have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
    have h24_2 : ρ2 24 = v₁ := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro v₂ hv₂
    have hv2' : v₂ < n := by rw [NumTerm.eval, NumTerm.evalLen, hN2] at hv₂; exact List.mem_range.mp hv₂
    set ρ3 := updateEnv ρ2 25 v₂
    have hN3 : ρ3 vN = n := by refine pktEnv_ne (hN2) ?_; decide
    have h15_3 : ρ3 15 = u := by refine pktEnv_ne (h15_2) ?_; decide
    have h24_3 : ρ3 24 = v₁ := by refine pktEnv_ne (h24_2) ?_; decide
    have h25_3 : ρ3 25 = v₂ := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_and,
      satSigmaB0_mem2D, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hN3, h15_3, h24_3, h25_3, satSigmaB0]
    rw [pktLookup_sVarLit π hu' hv1', pktLookup_sVarLit π hu' hv2']
    cases hnd : pktNodeAt π u hu' with
    | var x =>
        dsimp only
        by_cases he : decide (x.val = v₁) = true ∧ decide (x.val = v₂) = true
        · right; rw [← of_decide_eq_true he.1, ← of_decide_eq_true he.2]; exact decide_eq_true rfl
        · left
          cases hb1 : decide (x.val = v₁) <;> cases hb2 : decide (x.val = v₂) <;>
            simp [hb1, hb2] at he ⊢
    | _ => left; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem]
    simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h15_1]
    rw [(pktLookup_sKind π hu').2.2.2.1]
    cases hnd : pktNodeAt π u hu' with
    | neg φ =>
        have hφ : φ ∈ (pktRefNodes π) :=
          (pktRefNodes_closed_props π (List.getElem_mem hu')).1 φ hnd
        have hbφ := pktFindIdx_lt hφ
        right; rw [satSigmaB0_bEx, List.any_eq_true]
        refine ⟨pktFindIdx φ (pktRefNodes π),
          List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF1]; exact hbφ), ?_⟩
        have hF2 : updateEnv ρ1 18 (pktFindIdx φ (pktRefNodes π)) vF = (pktRefNodes π).length := by
          refine pktEnv_ne (hF1) ?_; decide
        have h15_2 : updateEnv ρ1 18 (pktFindIdx φ (pktRefNodes π)) 15 = u := by
          refine pktEnv_ne (h15_1) ?_; decide
        rw [satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hF2, h15_2, updateEnv_same]
        rw [pktLookup_sNegCh π hu' hbφ, hnd]; exact decide_eq_true rfl
    | _ => left; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 14 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h14_1 : ρ1 14 = u := updateEnv_same _ _ _
    let φ := pktNodeAt π u hu'
    let bNode := (pktStripNeg φ).1
    have hbMem : bNode ∈ (pktRefNodes π) := pktStripNeg_mem_of_ref π φ (List.getElem_mem hu')
    have hbb := pktFindIdx_lt hbMem
    have hnb : pktNodeAt π (pktFindIdx bNode (pktRefNodes π)) hbb = bNode := pktNodeAt_eq_of_findIdx π hbMem
    rw [satSigmaB0_bEx, List.any_eq_true]
    refine ⟨pktFindIdx bNode (pktRefNodes π),
      List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF1]; exact hbb), ?_⟩
    have hF2 : updateEnv ρ1 15 (pktFindIdx bNode (pktRefNodes π)) vF = (pktRefNodes π).length := by
      refine pktEnv_ne (hF1) ?_; decide
    have h14_2 : updateEnv ρ1 15 (pktFindIdx bNode (pktRefNodes π)) 14 = u := by
      refine pktEnv_ne (h14_1) ?_; decide
    rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · rw [satSigmaB0_mem2D]
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF2, h14_2, updateEnv_same]
      rw [pktLookup_sBase π hu' hbb]; exact decide_eq_true rfl
    · rw [satSigmaB0_neg, satSigmaB0_mem]
      simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      rw [(pktLookup_sKind π hbb).2.2.2.1, hnb]
      have hnn := pktStripNeg_nonNeg φ
      change pktIsNeg bNode = false at hnn
      cases hbC : bNode <;> simp [hbC, pktIsNeg] at hnn ⊢
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 14 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h14_1 : ρ1 14 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro b₁ hb₁
    have hb1' : b₁ < (pktRefNodes π).length := by
      rw [NumTerm.eval, NumTerm.evalLen, hF1] at hb₁; exact List.mem_range.mp hb₁
    set ρ2 := updateEnv ρ1 24 b₁
    have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
    have h14_2 : ρ2 14 = u := by refine pktEnv_ne (h14_1) ?_; decide
    have h24_2 : ρ2 24 = b₁ := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro b₂ hb₂
    have hb2' : b₂ < (pktRefNodes π).length := by
      rw [NumTerm.eval, NumTerm.evalLen, hF2] at hb₂; exact List.mem_range.mp hb₂
    set ρ3 := updateEnv ρ2 25 b₂
    have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
    have h14_3 : ρ3 14 = u := by refine pktEnv_ne (h14_2) ?_; decide
    have h24_3 : ρ3 24 = b₁ := by refine pktEnv_ne (h24_2) ?_; decide
    have h25_3 : ρ3 25 = b₂ := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_and,
      satSigmaB0_mem2D, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hF3, h14_3, h24_3, h25_3, satSigmaB0]
    rw [pktLookup_sBase π hu' hb1', pktLookup_sBase π hu' hb2']
    by_cases he : decide (pktFindIdx (pktStripNeg (pktNodeAt π u hu')).1 (pktRefNodes π) = b₁) = true ∧
        decide (pktFindIdx (pktStripNeg (pktNodeAt π u hu')).1 (pktRefNodes π) = b₂) = true
    · right; rw [← of_decide_eq_true he.1, ← of_decide_eq_true he.2]; exact decide_eq_true rfl
    · left
      cases h1 : decide (pktFindIdx (pktStripNeg (pktNodeAt π u hu')).1 (pktRefNodes π) = b₁) <;>
        cases h2 : decide (pktFindIdx (pktStripNeg (pktNodeAt π u hu')).1 (pktRefNodes π) = b₂) <;>
        simp [h1, h2] at he ⊢
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 14 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h14_1 : ρ1 14 = u := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem]
    simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h14_1]
    rw [(pktLookup_sKind π hu').2.2.2.1]
    cases hnd : pktNodeAt π u hu' with
    | neg φ =>
        have hφ : φ ∈ (pktRefNodes π) :=
          (pktRefNodes_closed_props π (List.getElem_mem hu')).1 φ hnd
        right; rw [satSigmaB0_bAll, List.all_eq_true]; intro w hw
        have hw' : w < (pktRefNodes π).length := by
          rw [NumTerm.eval, NumTerm.evalLen, hF1] at hw; exact List.mem_range.mp hw
        set ρ2 := updateEnv ρ1 18 w
        have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
        have h14_2 : ρ2 14 = u := by refine pktEnv_ne (h14_1) ?_; decide
        have h18_2 : ρ2 18 = w := updateEnv_same _ _ _
        rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hF2, h14_2, h18_2]
        rw [pktLookup_sNegCh π hu' hw', hnd]
        by_cases hwc : decide (pktFindIdx φ (pktRefNodes π) = w) = true
        · right
          have hnw : pktNodeAt π w hw' = φ :=
            (pktNodeAt_eq_iff π hφ hw').mp (of_decide_eq_true hwc)
          rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
          · rw [satSigmaB0_bAll, List.all_eq_true]; intro b hb
            have hb' : b < (pktRefNodes π).length := by
              rw [NumTerm.eval, NumTerm.evalLen, hF2] at hb; exact List.mem_range.mp hb
            set ρ3 := updateEnv ρ2 15 b
            have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
            have h14_3 : ρ3 14 = u := by refine pktEnv_ne (h14_2) ?_; decide
            have h18_3 : ρ3 18 = w := by refine pktEnv_ne (h18_2) ?_; decide
            have h15_3 : ρ3 15 = b := updateEnv_same _ _ _
            simp (config := { zeta := false, zetaDelta := false }) only [
              SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0_and, satSigmaB0_or, satSigmaB0_neg,
              satSigmaB0_mem2D, NumTerm.eval, NumTerm.evalLen, hF3, h14_3, h18_3, h15_3]
            rw [pktLookup_sBase π hu' hb', pktLookup_sBase π hw' hb', hnd, hnw]
            have hst : (pktStripNeg (.neg φ)).1 = (pktStripNeg φ).1 := rfl
            rw [hst]; cases decide (pktFindIdx (pktStripNeg φ).1 (pktRefNodes π) = b) <;> simp
          · simp (config := { zeta := false, zetaDelta := false }) only [
              SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0_and, satSigmaB0_or, satSigmaB0_neg,
              satSigmaB0_mem, NumTerm.eval, NumTerm.evalLen, h14_2, h18_2]
            rw [pktLookup_sPar π hu', pktLookup_sPar π hw', hnd, hnw]
            have hst2 : (pktStripNeg (.neg φ)).2 = !(pktStripNeg φ).2 := rfl
            rw [hst2]; cases (pktStripNeg φ).2 <;> simp
        · left; cases hd : decide (pktFindIdx φ (pktRefNodes π) = w) <;> simp [hd] at hwc ⊢
    | _ => left; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 14 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h14_1 : ρ1 14 = u := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_neg, satSigmaB0_mem]
    simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h14_1]
    have hNegEq : OracleCircuit.lookup (pktEncodeProofSigma π sKindNeg) u = pktIsNeg (pktNodeAt π u hu') := by
      rw [(pktLookup_sKind π hu').2.2.2.1]; cases pktNodeAt π u hu' <;> rfl
    rw [hNegEq]
    have hNonNeg : ∀ ψ : PKTFormula n, pktIsNeg ψ = false → pktStripNeg ψ = (ψ, false) := by
      intro ψ hψ; cases ψ with
      | neg _ => cases hψ
      | var _ | const _ | andList _ | orList _ | th _ _ => rfl
    cases hmatch : pktIsNeg (pktNodeAt π u hu') with
    | true => left; rfl
    | false =>
        right
        have hst := hNonNeg (pktNodeAt π u hu') hmatch
        rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
        · rw [satSigmaB0_mem2D]
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hF1, h14_1]
          rw [pktLookup_sBase π hu' hu', hst]
          have hfi : pktFindIdx (pktNodeAt π u hu') (pktRefNodes π) = u :=
            (pktNodeAt_eq_iff π (List.getElem_mem hu') hu').mpr rfl
          rw [hfi]; exact decide_eq_true rfl
        · rw [satSigmaB0_neg, satSigmaB0_mem]
          simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h14_1]
          rw [pktLookup_sPar π hu', hst]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 2 := by
      have hlt := List.mem_range.mp hj
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_1] at hlt; exact hlt
    set ρ2 := updateEnv ρ1 12 j
    have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
    have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
    have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
    have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_2, h15_2, h12_2]
    rw [pktLookup_sChAct π hu' hj']
    by_cases hjc : j < (pktNodeChildren (pktNodeAt π u hu')).length
    · right
      let c := GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc
      have hcMem : c ∈ (pktRefNodes π) :=
        (pktRefNodes_closed_props π (List.getElem_mem hu')).2.1 c (List.getElem_mem hjc)
      have hbc := pktFindIdx_lt hcMem
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨pktFindIdx c (pktRefNodes π),
        List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF2]; exact hbc), ?_⟩
      have hF3 : updateEnv ρ2 16 (pktFindIdx c (pktRefNodes π)) vF = (pktRefNodes π).length := by
        refine pktEnv_ne (hF2) ?_; decide
      have hSm1_3 : updateEnv ρ2 16 (pktFindIdx c (pktRefNodes π)) vSm1 =
          pktMaxFanIn (pktRefNodes π) + 1 := by
        refine pktEnv_ne (hSm1_2) ?_; decide
      have h15_3 : updateEnv ρ2 16 (pktFindIdx c (pktRefNodes π)) 15 = u := by
        refine pktEnv_ne (h15_2) ?_; decide
      have h12_3 : updateEnv ρ2 16 (pktFindIdx c (pktRefNodes π)) 12 = j := by
        refine pktEnv_ne (h12_2) ?_; decide
      rw [satSigmaB0_mem3D]
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_3, hF3, h15_3, h12_3, updateEnv_same]
      rw [pktLookup_sChId π hu' hj' hbc]
      change (match GetElem?.getElem? (pktNodeChildren (pktNodeAt π u hu')) j with
        | some ch => decide (pktFindIdx ch (pktRefNodes π) = pktFindIdx c (pktRefNodes π))
        | none => false) = true
      rw [List.getElem?_eq_getElem hjc]; exact decide_eq_true rfl
    · left; rw [decide_eq_false hjc]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 2 := by
      have hlt := List.mem_range.mp hj
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hSm1_1] at hlt; exact hlt
    set ρ2 := updateEnv ρ1 12 j
    have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
    have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
    have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
    have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro c₁ hc₁
    have hc1' : c₁ < (pktRefNodes π).length := by
      rw [NumTerm.eval, NumTerm.evalLen, hF2] at hc₁; exact List.mem_range.mp hc₁
    set ρ3 := updateEnv ρ2 24 c₁
    have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
    have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_2) ?_; decide
    have h15_3 : ρ3 15 = u := by refine pktEnv_ne (h15_2) ?_; decide
    have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
    have h24_3 : ρ3 24 = c₁ := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro c₂ hc₂
    have hc2' : c₂ < (pktRefNodes π).length := by
      rw [NumTerm.eval, NumTerm.evalLen, hF3] at hc₂; exact List.mem_range.mp hc₂
    set ρ4 := updateEnv ρ3 25 c₂
    have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
    have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_3) ?_; decide
    have h15_4 : ρ4 15 = u := by refine pktEnv_ne (h15_3) ?_; decide
    have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
    have h24_4 : ρ4 24 = c₁ := by refine pktEnv_ne (h24_3) ?_; decide
    have h25_4 : ρ4 25 = c₂ := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_and,
      satSigmaB0_mem3D, satSigmaB0_mem3D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h15_4, h12_4, h24_4, h25_4, satSigmaB0]
    rw [pktLookup_sChId π hu' hj' hc1', pktLookup_sChId π hu' hj' hc2']
    dsimp only
    cases hget : GetElem?.getElem? (pktNodeChildren (pktNodeAt π u hu')) j with
    | none => left; rfl
    | some ch =>
        dsimp only
        by_cases he : decide (pktFindIdx ch (pktRefNodes π) = c₁) = true ∧
            decide (pktFindIdx ch (pktRefNodes π) = c₂) = true
        · right; rw [← of_decide_eq_true he.1, ← of_decide_eq_true he.2]; exact decide_eq_true rfl
        · left
          cases b1 : decide (pktFindIdx ch (pktRefNodes π) = c₁) <;>
            cases b2 : decide (pktFindIdx ch (pktRefNodes π) = c₂) <;>
            simp [b1, b2] at he ⊢
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_neg, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_1, h15_1]
    rw [pktLookup_sChAct π hu' (by omega)]
    have hle : (pktNodeChildren (pktNodeAt π u hu')).length ≤ pktMaxFanIn (pktRefNodes π) :=
      pktMaxFanIn_le_nodes_maxFanIn π (List.getElem_mem hu')
    rw [decide_eq_false (by omega)]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_neg, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_1, h15_1]
    rw [pktLookup_sThK π hu' (by omega)]
    have hle : (pktNodeChildren (pktNodeAt π u hu')).length ≤ pktMaxFanIn (pktRefNodes π) :=
      pktMaxFanIn_le_nodes_maxFanIn π (List.getElem_mem hu')
    have hkLe : pktNodeEffK (pktNodeAt π u hu') ≤ pktMaxFanIn (pktRefNodes π) + 1 := by
      cases hnd : pktNodeAt π u hu' with
      | th k fs =>
          simp only [pktNodeEffK]
          simp only [hnd, pktNodeChildren] at hle
          omega
      | _ => simp [pktNodeEffK]
    rw [decide_eq_false (by omega)]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 1 := by
      rw [NumTerm.eval, NumTerm.evalLen, hSm1_1] at hj; exact List.mem_range.mp hj
    set ρ2 := updateEnv ρ1 12 j
    have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
    have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
    have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_2, h15_2, h12_2]
    rw [pktLookup_sChAct π hu' (by omega), pktLookup_sChAct π hu' (by omega)]
    by_cases hlen : j + 1 < (pktNodeChildren (pktNodeAt π u hu')).length
    · right; exact decide_eq_true (by omega)
    · left; rw [decide_eq_false hlen]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
    have hj' : j < pktMaxFanIn (pktRefNodes π) + 1 := by
      rw [NumTerm.eval, NumTerm.evalLen, hSm1_1] at hj; exact List.mem_range.mp hj
    set ρ2 := updateEnv ρ1 12 j
    have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1_1) ?_; decide
    have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
    have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, hSm1_2, h15_2, h12_2]
    rw [pktLookup_sThK π hu' (by omega), pktLookup_sThK π hu' (by omega)]
    by_cases hlen : j + 1 < pktNodeEffK (pktNodeAt π u hu')
    · right; exact decide_eq_true (by omega)
    · left; rw [decide_eq_false hlen]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    simp (config := { zeta := false, zetaDelta := false }) only [
      SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0_and, satSigmaB0_or, satSigmaB0_neg,
      satSigmaB0_mem2D, satSigmaB0_orListForm, NumTerm.eval, NumTerm.evalLen, numConst_evalLen, h15_1]
    rw [pktLookup_sDepthLe π hu' (Nat.zero_lt_succ d)]
    obtain ⟨hkVar, hkC0, hkC1, _, _, _, _⟩ := pktLookup_sKind π hu'
    simp (config := { zeta := false, zetaDelta := false }) only [
      List.any_cons, List.any_nil, Bool.or_false, satSigmaB0_mem, NumTerm.eval, NumTerm.evalLen, h15_1,
      hkVar, hkC0, hkC1]
    cases hnd : pktNodeAt π u hu' with
    | var _ => simp [pktIsNeg, PKTFormula.depth]
    | const b => cases b <;> simp [pktIsNeg, PKTFormula.depth]
    | neg _ => simp [pktIsNeg]
    | andList _ | orList _ | th _ _ => simp [pktIsNeg, PKTFormula.depth]
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_andListForm, List.all_eq_true]; intro g hg
    obtain ⟨ℓ, hℓmem, rfl⟩ := List.mem_map.mp hg
    have hℓ : ℓ < d := List.mem_range.mp hℓmem
    dsimp (config := { zeta := false, zetaDelta := false }) only [pktDepthStepForm]
    rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 15 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have hSm1_1 : ρ1 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by refine pktEnv_ne (hSm1) ?_; decide
    have h15_1 : ρ1 15 = u := updateEnv_same _ _ _
    rw [satSigmaB0_iff, satSigmaB0_or, satSigmaB0_mem2D, satSigmaB0_mem2D]
    simp (config := { zeta := false, zetaDelta := false }) only [
      NumTerm.eval, NumTerm.evalLen, numConst_evalLen, h15_1]
    rw [pktLookup_sDepthLe π hu' (by omega), pktLookup_sDepthLe π hu' (by omega)]
    have hRhsEq :
        (satSigmaB0 ρ1 (pktEncodeProofSigma π)
          (.and (.neg (.mem (.var 15) sKindNeg))
            (.bAll 12 pktStride (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
              (.bEx 16 (.var vF) (.bEx 17 (.var vF) (andListForm
                [ mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)
                , mem2D sBase (.var vF) (.var 16) (.var 17)
                , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))))) =
        decide (!pktIsNeg (pktNodeAt π u hu') ∧
          ∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ) := by
      rw [satSigmaB0_and, satSigmaB0_neg, satSigmaB0_mem]
      simp (config := { zeta := false, zetaDelta := false }) only [NumTerm.eval, NumTerm.evalLen, h15_1]
      have hIsNeg : OracleCircuit.lookup (pktEncodeProofSigma π sKindNeg) u =
          pktIsNeg (pktNodeAt π u hu') := by
        rw [(pktLookup_sKind π hu').2.2.2.1]; cases pktNodeAt π u hu' <;> rfl
      rw [hIsNeg]
      cases hnn : pktIsNeg (pktNodeAt π u hu') with
      | true => simp
      | false =>
          have hAll :
              satSigmaB0 ρ1 (pktEncodeProofSigma π)
                (.bAll 12 pktStride (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
                  (.bEx 16 (.var vF) (.bEx 17 (.var vF) (andListForm
                    [ mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)
                    , mem2D sBase (.var vF) (.var 16) (.var 17)
                    , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))) =
              decide (∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ) := by
            cases hdec : decide (∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ) with
            | true =>
              have hChDep : ∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ :=
                of_decide_eq_true hdec
              rw [satSigmaB0_bAll, List.all_eq_true]; intro j hj
              have hj' : j < pktMaxFanIn (pktRefNodes π) + 2 := by
                have hlt := List.mem_range.mp hj
                simp (config := { zeta := false, zetaDelta := false }) only [
                  NumTerm.eval, NumTerm.evalLen, hSm1_1] at hlt; exact hlt
              set ρ2 := updateEnv ρ1 12 j
              have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
              have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                refine pktEnv_ne (hSm1_1) ?_; decide
              have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
              have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
              rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D]
              simp (config := { zeta := false, zetaDelta := false }) only [
                NumTerm.eval, NumTerm.evalLen, hSm1_2, h15_2, h12_2]
              rw [pktLookup_sChAct π hu' hj']
              by_cases hjc : j < (pktNodeChildren (pktNodeAt π u hu')).length
              · right
                let c := GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc
                have hcMem : c ∈ (pktRefNodes π) :=
                  (pktRefNodes_closed_props π (List.getElem_mem hu')).2.1 c (List.getElem_mem hjc)
                have hbc := pktFindIdx_lt hcMem
                let cb := (pktStripNeg c).1
                have hcbMem : cb ∈ (pktRefNodes π) := pktStripNeg_mem_of_ref π c hcMem
                have hbcb := pktFindIdx_lt hcbMem
                have hncb := pktNodeAt_eq_of_findIdx π hcbMem
                rw [satSigmaB0_bEx, List.any_eq_true]
                refine ⟨pktFindIdx c (pktRefNodes π),
                  List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF2]; exact hbc), ?_⟩
                set ρ3 := updateEnv ρ2 16 (pktFindIdx c (pktRefNodes π))
                have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
                have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                  refine pktEnv_ne (hSm1_2) ?_; decide
                have h15_3 : ρ3 15 = u := by refine pktEnv_ne (h15_2) ?_; decide
                have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
                have h16_3 : ρ3 16 = pktFindIdx c (pktRefNodes π) := updateEnv_same _ _ _
                rw [satSigmaB0_bEx, List.any_eq_true]
                refine ⟨pktFindIdx cb (pktRefNodes π),
                  List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF3]; exact hbcb), ?_⟩
                set ρ4 := updateEnv ρ3 17 (pktFindIdx cb (pktRefNodes π))
                have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
                have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                  refine pktEnv_ne (hSm1_3) ?_; decide
                have h15_4 : ρ4 15 = u := by refine pktEnv_ne (h15_3) ?_; decide
                have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
                have h16_4 : ρ4 16 = pktFindIdx c (pktRefNodes π) := by refine pktEnv_ne (h16_3) ?_; decide
                have h17_4 : ρ4 17 = pktFindIdx cb (pktRefNodes π) := updateEnv_same _ _ _
                rw [satSigmaB0_andListForm, List.all_eq_true]; intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · rw [satSigmaB0_mem3D]
                  simp (config := { zeta := false, zetaDelta := false }) only [
                    NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h15_4, h12_4, h16_4]
                  rw [pktLookup_sChId π hu' hj' hbc]
                  change (match GetElem?.getElem? (pktNodeChildren (pktNodeAt π u hu')) j with
                    | some ch => decide (pktFindIdx ch (pktRefNodes π) = pktFindIdx c (pktRefNodes π))
                    | none => false) = true
                  rw [List.getElem?_eq_getElem hjc]; exact decide_eq_true rfl
                rcases List.mem_cons.mp hq with rfl | hq
                · rw [satSigmaB0_mem2D]
                  simp (config := { zeta := false, zetaDelta := false }) only [
                    NumTerm.eval, NumTerm.evalLen, hF4, h16_4, h17_4]
                  rw [pktLookup_sBase π hbc hbcb, pktNodeAt_eq_of_findIdx π hcMem]; exact decide_eq_true rfl
                rcases List.mem_cons.mp hq with rfl | hq
                · rw [satSigmaB0_mem2D]
                  simp (config := { zeta := false, zetaDelta := false }) only [
                    NumTerm.eval, NumTerm.evalLen, numConst_evalLen, h17_4]
                  rw [pktLookup_sDepthLe π hbcb (by omega), hncb]
                  have hcDep := hChDep c (List.getElem_mem hjc)
                  have hnnCb : pktIsNeg cb = false := pktStripNeg_nonNeg c
                  have hdepCb : cb.depth = c.depth := pktStripNeg_depth c
                  simp [hnnCb, hdepCb, hcDep]
                cases hq
              · left; rw [decide_eq_false hjc]; rfl
            | false =>
              have hChDep : ¬ ∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ :=
                fun h => by rw [decide_eq_true h] at hdec; cases hdec
              cases hval : satSigmaB0 ρ1 (pktEncodeProofSigma π)
                  (.bAll 12 pktStride (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
                    (.bEx 16 (.var vF) (.bEx 17 (.var vF) (andListForm
                      [ mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)
                      , mem2D sBase (.var vF) (.var 16) (.var 17)
                      , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))) with
              | false => rfl
              | true =>
                  exfalso; apply hChDep; intro c hcMem
                  obtain ⟨j, hjc, rfl⟩ := pktMem_exists_idx hcMem
                  have hj_str : j < pktMaxFanIn (pktRefNodes π) + 2 :=
                    Nat.lt_of_lt_of_le hjc (Nat.le_trans (pktMaxFanIn_le_nodes_maxFanIn π (List.getElem_mem hu'))
                      (by omega))
                  rw [satSigmaB0_bAll, List.all_eq_true] at hval
                  have hjv := hval j (List.mem_range.mpr (by
                    simp (config := { zeta := false, zetaDelta := false }) only [
                      NumTerm.eval, NumTerm.evalLen, hSm1_1]; exact hj_str))
                  set ρ2 := updateEnv ρ1 12 j
                  have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
                  have hSm1_2 : ρ2 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                    refine pktEnv_ne (hSm1_1) ?_; decide
                  have h15_2 : ρ2 15 = u := by refine pktEnv_ne (h15_1) ?_; decide
                  have h12_2 : ρ2 12 = j := updateEnv_same _ _ _
                  rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true, satSigmaB0_neg, satSigmaB0_mem2D] at hjv
                  simp (config := { zeta := false, zetaDelta := false }) only [
                    NumTerm.eval, NumTerm.evalLen, hSm1_2, h15_2, h12_2] at hjv
                  rw [pktLookup_sChAct π hu' hj_str, decide_eq_true hjc] at hjv
                  rcases hjv with hbad | hEx1
                  · cases hbad
                  · rw [satSigmaB0_bEx, List.any_eq_true] at hEx1
                    obtain ⟨cIdx, hcIdx_mem, hEx2⟩ := hEx1
                    have hcIdx : cIdx < (pktRefNodes π).length := by
                      rw [NumTerm.eval, NumTerm.evalLen, hF2] at hcIdx_mem; exact List.mem_range.mp hcIdx_mem
                    set ρ3 := updateEnv ρ2 16 cIdx
                    have hF3 : ρ3 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF2) ?_; decide
                    have hSm1_3 : ρ3 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                      refine pktEnv_ne (hSm1_2) ?_; decide
                    have h15_3 : ρ3 15 = u := by refine pktEnv_ne (h15_2) ?_; decide
                    have h12_3 : ρ3 12 = j := by refine pktEnv_ne (h12_2) ?_; decide
                    have h16_3 : ρ3 16 = cIdx := updateEnv_same _ _ _
                    rw [satSigmaB0_bEx, List.any_eq_true] at hEx2
                    obtain ⟨bIdx, hbIdx_mem, hConj⟩ := hEx2
                    have hbIdx : bIdx < (pktRefNodes π).length := by
                      rw [NumTerm.eval, NumTerm.evalLen, hF3] at hbIdx_mem; exact List.mem_range.mp hbIdx_mem
                    set ρ4 := updateEnv ρ3 17 bIdx
                    have hF4 : ρ4 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF3) ?_; decide
                    have hSm1_4 : ρ4 vSm1 = pktMaxFanIn (pktRefNodes π) + 1 := by
                      refine pktEnv_ne (hSm1_3) ?_; decide
                    have h15_4 : ρ4 15 = u := by refine pktEnv_ne (h15_3) ?_; decide
                    have h12_4 : ρ4 12 = j := by refine pktEnv_ne (h12_3) ?_; decide
                    have h16_4 : ρ4 16 = cIdx := by refine pktEnv_ne (h16_3) ?_; decide
                    have h17_4 : ρ4 17 = bIdx := updateEnv_same _ _ _
                    rw [satSigmaB0_andListForm, List.all_eq_true] at hConj
                    have hq1 := hConj _ List.mem_cons_self
                    have hq2 := hConj _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    have hq3 := hConj _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    rw [satSigmaB0_mem3D] at hq1
                    simp (config := { zeta := false, zetaDelta := false }) only [
                      NumTerm.eval, NumTerm.evalLen, hSm1_4, hF4, h15_4, h12_4, h16_4] at hq1
                    rw [pktLookup_sChId π hu' hj_str hcIdx] at hq1
                    change (match GetElem?.getElem? (pktNodeChildren (pktNodeAt π u hu')) j with
                      | some ch => decide (pktFindIdx ch (pktRefNodes π) = cIdx) | none => false) = true at hq1
                    rw [List.getElem?_eq_getElem hjc] at hq1
                    have hcNode_mem : GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc ∈ (pktRefNodes π) :=
                      (pktRefNodes_closed_props π (List.getElem_mem hu')).2.1 _ (List.getElem_mem hjc)
                    have hncIdx : pktNodeAt π cIdx hcIdx =
                        GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc :=
                      (pktNodeAt_eq_iff π hcNode_mem hcIdx).mp (of_decide_eq_true hq1)
                    rw [satSigmaB0_mem2D] at hq2
                    simp (config := { zeta := false, zetaDelta := false }) only [
                      NumTerm.eval, NumTerm.evalLen, hF4, h16_4, h17_4] at hq2
                    rw [pktLookup_sBase π hcIdx hbIdx, hncIdx] at hq2
                    have hbNode_mem : (pktStripNeg (GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc)).1 ∈
                        (pktRefNodes π) :=
                      pktStripNeg_mem_of_ref π _ hcNode_mem
                    have hnbIdx : pktNodeAt π bIdx hbIdx =
                        (pktStripNeg (GetElem.getElem (pktNodeChildren (pktNodeAt π u hu')) j hjc)).1 :=
                      (pktNodeAt_eq_iff π hbNode_mem hbIdx).mp (of_decide_eq_true hq2)
                    rw [satSigmaB0_mem2D] at hq3
                    simp (config := { zeta := false, zetaDelta := false }) only [
                      NumTerm.eval, NumTerm.evalLen, numConst_evalLen, h17_4] at hq3
                    rw [pktLookup_sDepthLe π hbIdx (by omega), hnbIdx, pktStripNeg_depth] at hq3
                    simp only [decide_eq_true_eq] at hq3
                    exact hq3.2
          rw [hAll]
          cases hdec : decide (∀ ch ∈ pktNodeChildren (pktNodeAt π u hu'), ch.depth ≤ ℓ) <;>
            simp [hdec]
    rw [hRhsEq]
    cases hnd : pktNodeAt π u hu' with
    | var _ => simp [pktIsNeg, PKTFormula.depth, pktNodeChildren]
    | const b => cases b <;> simp [pktIsNeg, PKTFormula.depth, pktNodeChildren]
    | neg _ => simp [pktIsNeg]
    | andList fs | orList fs | th _ fs =>
        simp only [pktIsNeg, Bool.not_false, true_and, PKTFormula.depth, pktNodeChildren]
        have hDepIff : PKTFormula.depth.maxDepth fs ≤ ℓ ↔ ∀ ch ∈ fs, ch.depth ≤ ℓ :=
          PKTFormula.maxDepth_le_iff fs ℓ
        by_cases h1 : 1 + PKTFormula.depth.maxDepth fs ≤ ℓ + 1
        · have hch : ∀ ch ∈ fs, ch.depth ≤ ℓ := hDepIff.mp (by omega)
          rw [decide_eq_true h1, decide_eq_true hch, Bool.or_true]; rfl
        · have hle : ¬ (1 + PKTFormula.depth.maxDepth fs ≤ ℓ) := fun h => h1 (by omega)
          have hch : ¬ (∀ ch ∈ fs, ch.depth ≤ ℓ) := fun h => h1 (by have := hDepIff.mpr h; omega)
          rw [decide_eq_false h1, decide_eq_false hle, decide_eq_false hch]; rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
    have hu' : u < (pktRefNodes π).length := List.mem_range.mp hu
    set ρ1 := updateEnv ρ 14 u
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have h14_1 : ρ1 14 = u := updateEnv_same _ _ _
    let bNode := (pktStripNeg (pktNodeAt π u hu')).1
    have hbMem : bNode ∈ (pktRefNodes π) := pktStripNeg_mem_of_ref π _ (List.getElem_mem hu')
    have hbb := pktFindIdx_lt hbMem
    have hnb := pktNodeAt_eq_of_findIdx π hbMem
    rw [satSigmaB0_bEx, List.any_eq_true]
    refine ⟨pktFindIdx bNode (pktRefNodes π),
      List.mem_range.mpr (by rw [NumTerm.eval, NumTerm.evalLen, hF1]; exact hbb), ?_⟩
    have hF2 : updateEnv ρ1 15 (pktFindIdx bNode (pktRefNodes π)) vF = (pktRefNodes π).length := by
      refine pktEnv_ne (hF1) ?_; decide
    have h14_2 : updateEnv ρ1 15 (pktFindIdx bNode (pktRefNodes π)) 14 = u := by
      refine pktEnv_ne (h14_1) ?_; decide
    rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
    · rw [satSigmaB0_mem2D]
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, hF2, h14_2, updateEnv_same]
      rw [pktLookup_sBase π hu' hbb]; exact decide_eq_true rfl
    · rw [satSigmaB0_mem2D]
      simp (config := { zeta := false, zetaDelta := false }) only [
        NumTerm.eval, NumTerm.evalLen, numConst_evalLen, updateEnv_same]
      rw [pktLookup_sDepthLe π hbb (Nat.lt_succ_self d), hnb, pktStripNeg_nonNeg, pktStripNeg_depth]
      have hd : (pktNodeAt π u hu').depth ≤ d := (pktRefNodes_closed_props π (List.getElem_mem hu')).2.2.1
      simp [hd]
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro t ht
    have ht' : t < π.steps.length := List.mem_range.mp ht
    exact pktStep_valid_of_isValid π ht'
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [satSigmaB0_bAll, List.all_eq_true]; intro t ht
    have ht' : t < π.steps.length := List.mem_range.mp ht
    set ρ1 := updateEnv ρ 10 t
    have hF1 : ρ1 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF) ?_; decide
    have hM1 : ρ1 vM = π.steps.length := by refine pktEnv_ne (hM) ?_; decide
    have h10_1 : ρ1 10 = t := updateEnv_same _ _ _
    rw [SigmaB0Form.imp, satSigmaB0_or, Bool.or_eq_true]
    by_cases hlast : t + 1 = π.steps.length
    · right
      have hseq : (π.steps[t]'ht').sequent = ⟨[], []⟩ := by
        have hleq := π.last_eq
        rw [pktRun_nil_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          show π.steps.length - 1 = t from by omega, List.getElem?_eq_getElem ht'] at hleq
        exact hleq
      rw [satSigmaB0_bAll, List.all_eq_true]; intro u hu
      have hu' : u < (pktRefNodes π).length := by
        rw [NumTerm.eval, NumTerm.evalLen, hF1] at hu; exact List.mem_range.mp hu
      set ρ2 := updateEnv ρ1 14 u
      have hF2 : ρ2 vF = (pktRefNodes π).length := by refine pktEnv_ne (hF1) ?_; decide
      have h10_2 : ρ2 10 = t := by refine pktEnv_ne (h10_1) ?_; decide
      have h14_2 : ρ2 14 = u := updateEnv_same _ _ _
      rw [satSigmaB0_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
      · rw [satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hF2, h10_2, h14_2]
        rw [pktLookup_sL π ht' hu', hseq]; rfl
      · rw [satSigmaB0_neg, satSigmaB0_mem2D]
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hF2, h10_2, h14_2]
        rw [pktLookup_sR π ht' hu', hseq]; rfl
    · left
      change (!decide (ρ1 10 + 1 = ρ1 vM)) = true
      rw [h10_1, hM1, decide_eq_false hlast]; rfl
  cases hf

private theorem pktNumTerm_eval_updateStr (σ : Nat → Word) (Y : Nat) (w : Word) (ρ : Nat → Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false →
      t.eval ρ (updateEnv σ Y w) = t.eval ρ σ
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· + ·) (pktNumTerm_eval_updateStr σ Y w ρ t₁ h.1)
        (pktNumTerm_eval_updateStr σ Y w ρ t₂ h.2)
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.eval, NumTerm.evalLen]
      exact congrArg₂ (· * ·) (pktNumTerm_eval_updateStr σ Y w ρ t₁ h.1)
        (pktNumTerm_eval_updateStr σ Y w ρ t₂ h.2)

private theorem pktSatSigmaB0_updateStr (σ : Nat → Word) (Y : Nat) (w : Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Y = false →
      satSigmaB0 ρ (updateEnv σ Y w) φ = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ t₁ h.1,
        pktNumTerm_eval_updateStr σ Y w ρ t₂ h.2]
  | .le t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ t₁ h.1,
        pktNumTerm_eval_updateStr σ Y w ρ t₂ h.2]
  | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ t₁ h.1,
        pktNumTerm_eval_updateStr σ Y w ρ t₂ h.2]
  | .mem t X, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ t h.1, updateEnv_ne _ _ h.2]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => by
      simp only [satSigmaB0, pktSatSigmaB0_updateStr σ Y w φ ρ h]
  | .and φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktSatSigmaB0_updateStr σ Y w φ ρ h.1,
        pktSatSigmaB0_updateStr σ Y w ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktSatSigmaB0_updateStr σ Y w φ ρ h.1,
        pktSatSigmaB0_updateStr σ Y w ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ b h.1]
      congr 1; funext i; exact pktSatSigmaB0_updateStr σ Y w φ (updateEnv ρ x i) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [satSigmaB0, pktNumTerm_eval_updateStr σ Y w ρ b h.1]
      congr 1; funext i; exact pktSatSigmaB0_updateStr σ Y w φ (updateEnv ρ x i) h.2

/-- **Adequacy of the Two-Sorted `PKT` Refutation Encoding:**
Every `PKTRefutation cnf d` and Boolean assignment `a : Assignment n` produce bounded environments
`(pktEncodeRho π, pktEncodeSigma π a)` satisfying all 20 string-length specs of `pktLenCtx d`,
all structural/syntactic checks `pktValidCode d`, and `cnf.eval a = true ↔ pktSatCNF`. -/
theorem pktCode_adequate {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) (a : Assignment n) :
    (∀ x, pktEncodeRho π x ≤ π.symbolSize + cnf.length + n + 2) ∧
    (∀ p ∈ pktLenCtx d,
      (pktEncodeSigma π a p.1).length = p.2.eval (pktEncodeRho π) (pktEncodeSigma π a)) ∧
    satSigmaB0 (pktEncodeRho π) (pktEncodeSigma π a) (pktValidCode d) = true ∧
    (cnf.eval a = true ↔ satSigmaB0 (pktEncodeRho π) (pktEncodeSigma π a) pktSatCNF = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hF := pktRefNodes_len_bound π
    have hS := pktMaxFanIn_le_sym π
    have hM : π.steps.length ≤ π.symbolSize := by
      have hlen : π.steps.length = (pktRun [] π.steps).length := by rw [pktRun_nil_eq_map, List.length_map]
      have hfold : ∀ (xs : List (PKTSequent n)) (acc : Nat),
          acc + xs.length ≤ xs.foldl (fun a S => a + S.size) acc := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons S ts ih =>
            intro acc; simp only [List.length_cons, List.foldl_cons]
            have hs : 1 ≤ S.size := by dsimp only [PKTSequent.size]; omega
            exact Nat.le_trans (by omega) (ih (acc + S.size))
      have := hfold (pktRun [] π.steps) 0
      dsimp only [PKTDerivation.symbolSize]; omega
    rcases x with _ | _ | _ | _ | _ | x <;> simp [pktEncodeRho] <;> omega
  · intro p hp
    have hno : p.2.hasStrVar sAlpha = false := by
      simp only [pktLenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [NumTerm.hasStrVar, numConst_hasStrVar]
    dsimp only [pktEncodeSigma]
    rw [pktNumTerm_eval_updateStr _ _ _ _ p.2 hno]
    by_cases hp0 : p.1 = sAlpha
    · simp only [pktLenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [updateEnv_same, pktEncodeRho, NumTerm.eval, NumTerm.evalLen, vN]
      all_goals exact absurd hp0 (by dsimp only; decide)
    · rw [updateEnv_ne _ _ hp0]; exact pktEncodeProofSigma_len π p hp
  · dsimp only [pktEncodeSigma]
    rw [pktSatSigmaB0_updateStr _ _ _ _ _ (pktValidCode_hasStrVar_alpha d)]
    exact pktCode_valid_structure π
  · dsimp only [pktSatCNF]
    rw [CNF.eval_eq_true_iff, satSigmaB0_bAll, List.all_eq_true]
    have hAlpha : ∀ {v : Nat} (hv : v < n),
        OracleCircuit.lookup (pktEncodeSigma π a sAlpha) v = a ⟨v, hv⟩ := by
      intro v hv
      dsimp only [pktEncodeSigma, OracleCircuit.lookup]
      rw [updateEnv_same, List.getElem?_map, List.getElem?_eq_getElem (by simp; exact hv),
        Option.map_some, Option.getD_some]; simp
    constructor
    · intro hsat i hi
      have hi' : i < cnf.length := by
        simpa [pktEncodeRho, NumTerm.eval, NumTerm.evalLen, vC] using List.mem_range.mp hi
      obtain ⟨l, hl, hla⟩ := (Clause.eval_eq_true_iff (cnf[i]'hi') a).mp (hsat (cnf[i]'hi') (List.getElem_mem hi'))
      rw [satSigmaB0_bEx, List.any_eq_true]
      refine ⟨l.var.val, List.mem_range.mpr (by
        simp only [pktEncodeRho, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by decide : vN ≠ 11)]
        exact l.var.isLt),
        ?_⟩
      rw [satSigmaB0_or, Bool.or_eq_true]
      have hN2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 l.var.val vN = n := rfl
      have h11_2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 l.var.val 11 = i := by
        rw [updateEnv_ne _ _ (by decide), updateEnv_same]
      have h19_2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 l.var.val 19 = l.var.val :=
        updateEnv_same _ _ _
      cases hsg : l.sign with
      | true =>
          left; rw [satSigmaB0_and, Bool.and_eq_true, satSigmaB0_mem2D, satSigmaB0_mem]
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hN2, h11_2, h19_2]
          refine ⟨?_, ?_⟩
          · dsimp only [pktEncodeSigma]; rw [updateEnv_ne _ _ (by decide)]
            rw [pktLookup_sCPos π hi' l.var.isLt]; exact decide_eq_true ⟨l, hl, rfl, hsg⟩
          · rw [hAlpha l.var.isLt]; dsimp only [Lit.eval] at hla; simp [hsg] at hla; exact hla
      | false =>
          right; rw [satSigmaB0_and, Bool.and_eq_true, satSigmaB0_mem2D, satSigmaB0_neg, satSigmaB0_mem]
          simp (config := { zeta := false, zetaDelta := false }) only [
            NumTerm.eval, NumTerm.evalLen, hN2, h11_2, h19_2]
          refine ⟨?_, ?_⟩
          · dsimp only [pktEncodeSigma]; rw [updateEnv_ne _ _ (by decide)]
            rw [pktLookup_sCNeg π hi' l.var.isLt]; exact decide_eq_true ⟨l, hl, rfl, hsg⟩
          · rw [hAlpha l.var.isLt]; dsimp only [Lit.eval] at hla; simp [hsg] at hla; simp [hla]
    · intro hsat c hc
      obtain ⟨i, hi, rfl⟩ := pktMem_exists_idx hc
      rw [Clause.eval_eq_true_iff]
      have hi' : i ∈ List.range ((NumTerm.var vC).eval (pktEncodeRho π) (pktEncodeSigma π a)) :=
        List.mem_range.mpr (by simpa [pktEncodeRho, NumTerm.eval, NumTerm.evalLen, vC] using hi)
      have hci := hsat i hi'
      rw [satSigmaB0_bEx, List.any_eq_true] at hci
      obtain ⟨v, hv_mem, hor⟩ := hci
      have hv : v < n := by
        simpa [pktEncodeRho, NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ (by decide : vN ≠ 11), vN] using
          List.mem_range.mp hv_mem
      have hN2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 v vN = n := rfl
      have h11_2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 v 11 = i := by
        rw [updateEnv_ne _ _ (by decide), updateEnv_same]
      have h19_2 : updateEnv (updateEnv (pktEncodeRho π) 11 i) 19 v 19 = v := updateEnv_same _ _ _
      rw [satSigmaB0_or, Bool.or_eq_true] at hor
      rcases hor with hpos | hneg
      · rw [satSigmaB0_and, Bool.and_eq_true, satSigmaB0_mem2D, satSigmaB0_mem] at hpos
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hN2, h11_2, h19_2] at hpos
        have hs1 := hpos.1
        dsimp only [pktEncodeSigma] at hs1; rw [updateEnv_ne _ _ (by decide)] at hs1
        rw [pktLookup_sCPos π hi hv, decide_eq_true_eq] at hs1
        obtain ⟨l, hl, hlv, hls⟩ := hs1
        have ha1 := hpos.2; rw [hAlpha hv] at ha1
        refine ⟨l, hl, ?_⟩
        dsimp only [Lit.eval]; simp [hls]
        have hfin : l.var = ⟨v, hv⟩ := Fin.ext hlv
        rw [hfin, ha1]
      · rw [satSigmaB0_and, Bool.and_eq_true, satSigmaB0_mem2D, satSigmaB0_neg, satSigmaB0_mem] at hneg
        simp (config := { zeta := false, zetaDelta := false }) only [
          NumTerm.eval, NumTerm.evalLen, hN2, h11_2, h19_2] at hneg
        have hs1 := hneg.1
        dsimp only [pktEncodeSigma] at hs1; rw [updateEnv_ne _ _ (by decide)] at hs1
        rw [pktLookup_sCNeg π hi hv, decide_eq_true_eq] at hs1
        obtain ⟨l, hl, hlv, hls⟩ := hs1
        have ha1 := hneg.2; rw [hAlpha hv] at ha1
        refine ⟨l, hl, ?_⟩
        dsimp only [Lit.eval]; simp [hls]
        have hfin : l.var = ⟨v, hv⟩ := Fin.ext hlv
        rw [hfin]; simpa using ha1

end PNP.VTC0PKTReflection
