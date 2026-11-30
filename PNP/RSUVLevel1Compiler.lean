import PNP.RSUVLevel1Biinterpret

/-!
# Polarity Excluded Middle, Binary Arithmetic & Open `lrn` Elimination in `V¹`

This module provides the core `V1SOProof` infrastructure extending `PNP.RSUVLevel1Biinterpret` for
the backward Level-1 RSUV compiler `PNP.RSUVLevel1S12Compiler`:
1. **Section 1 — Polarity Excluded Middle & Contradiction:**
   - `v1_quantB_lem_contra`, `v1_quantSharp_lem_contra`, `v1_rsuvBussAux_lem`, and
     `v1_rsuvBussAux_contra`: derive `⊢ rsuvBussAux true ... φ, rsuvBussAux false ... φ` and
     `rsuvBussAux true ... φ, rsuvBussAux false ... φ ⊢` in `V1SOProof` for every `BussForm`.
2. **Section 2 — Binary Arithmetic, `comp₁` Elimination, and Open `lrn` Unpacking:**
   - `sat_rowEqBinForm`, `sat_rowLeBinForm`, `v1_nat_of_binLe`, `v1_trunc_word_exists`,
     `sat_isShiftSuccBinForm`, `sat_isSuccBinForm`, `v1_comp1_elim`, `v1_lrn_elim_open`, and
     `v1_lrn_copy_row_exists`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Excluded Middle and Contradiction for `rsuvBussAux` in `V¹` -/

/-- Swap the first two formulas in the succedent `Δ` of a `V1SOProof` sequent. -/
theorem v1_wSwapR {Γ Δ : List SOForm} {A B : SOForm} (h : V1SOProof Γ (B :: A :: Δ)) :
    V1SOProof Γ (A :: B :: Δ) :=
  .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
    (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
    (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m =>
      List.Mem.tail _ (List.Mem.tail _ m)) h

/-- Uniqueness of `pv1FuncEval` outputs for the same pure term `t` and environment map `sMap`. -/
theorem v1_pv1Term_unique {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat) {Γ₀ : List SOForm}
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hIn₁ : ∀ i, sMap i < sB₁ ∨ sB₁ + pv1StrSpan t.toFunc ≤ sMap i)
    (ho₁ : out₁ < sB₁ ∨ sB₁ + pv1StrSpan t.toFunc ≤ out₁)
    (hIn₂ : ∀ i, sMap i < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ sMap i)
    (ho₂ : out₂ < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ out₂) :
    V1SOProof (pv1FuncEval t.toFunc sMap out₁ nB₁ sB₁ ::
      pv1FuncEval t.toFunc sMap out₂ nB₂ sB₂ :: Γ₀) [.s0 (binEqForm out₁ out₂ vj)] := by
  have h := v1_pv1Term_subst_unique (Γ₀ := Γ₀) t PV1Term.var sMap sMap out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj
    hp₁ hp₂ (by rw [pv1Term_subst_var]; exact hIn₁) (by rw [pv1Term_subst_var]; exact ho₁)
    hIn₂ ho₂ fun i W nBw _ _ _ _ =>
      have hs0 := v1_s0_1 (Γ := [binEqForm W (sMap i) nBw]) (d := binEqForm W (sMap i) vj)
        fun ρ σ hs => by
          have ha := hs _ List.mem_cons_self
          simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha
      .weaken (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | m0
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hs0
  rwa [pv1Term_subst_var] at h

private theorem renameStrTerm_polyBoundNumTerm (Y Z : Nat) (p : PolyBound) (t : NumTerm) :
    renameStrTerm Y Z (polyBoundNumTerm p t) = polyBoundNumTerm p (renameStrTerm Y Z t) := by
  have hpow : ∀ e : Nat, ∀ u : NumTerm,
      renameStrTerm Y Z (powNumTerm u e) = powNumTerm (renameStrTerm Y Z u) e := by
    intro e; induction e with
    | zero => intro _; rfl
    | succ e ih => intro u; dsimp only [powNumTerm, renameStrTerm]; rw [ih]
  have hconst : ∀ c : Nat, renameStrTerm Y Z (natConstNumTerm c) = natConstNumTerm c := by
    intro c; induction c with
    | zero => rfl
    | succ c ih => dsimp only [natConstNumTerm, renameStrTerm]; rw [ih]
  dsimp only [polyBoundNumTerm, renameStrTerm]; rw [hconst, hpow]; rfl

private theorem renameStrTerm_sumInputLens (Y Z : Nat) :
    ∀ {k : Nat} (iv : Fin k → Nat),
      renameStrTerm Y Z (sumInputLens iv) = sumInputLens (fun i => if iv i = Y then Z else iv i)
  | 0, _ => rfl
  | k + 1, iv => by
      dsimp only [sumInputLens, renameStrTerm]
      rw [renameStrTerm_sumInputLens Y Z (fun j : Fin k => iv j.succ)]

private theorem renameStr_bindPV1Term {ctx : Nat} (Y W : Nat) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (Zout nB sN : Nat) (body : SOForm)
    (hYZ : Y < sN ∨ sN + pv1StrSpan t.toFunc ≤ Y) (hZ : Zout ≠ Y) :
    renameFreeStrSO Y W (bindPV1Term t sMap Zout nB sN body) =
      bindPV1Term t (fun i => if sMap i = Y then W else sMap i) Zout nB sN (renameFreeStrSO Y W body) := by
  dsimp only [bindPV1Term, renameFreeStrSO]
  simp only [hZ, ↓reduceIte, renameStrTerm_polyBoundNumTerm, renameStrTerm_sumInputLens,
    renameFreeStrSO_pv1FuncEval Y W t.toFunc sMap Zout nB sN hYZ]

private theorem renameStr_atomBody (pol isLe : Bool) (sB nB W₁ W₂ : Nat) (hW : W₁ ≠ sB + 1) :
    renameFreeStrSO (sB + 1) W₂ (renameFreeStrSO sB W₁
      (.s0 (if pol then (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)
            else .neg (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)))) =
      .s0 (if pol then (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)
            else .neg (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)) := by
  have h1 : sB + 1 ≠ sB := by omega
  cases pol <;> cases isLe <;>
    simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrS0, binLeForm, binEqForm,
      SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm, h1, hW]

private theorem v1_rsuvAtom_lem_contra (isLe : Bool) {ctx : Nat}
    (t₁ t₂ : PV1Term false ctx) (sMap : Fin ctx → Nat) (nB sB : Nat) (Γ₀ : List SOForm)
    (hp : 0 < nB)
    (hs₁ : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₁.toFunc ≤ sMap i)
    (hs₂ : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t₂.toFunc ≤ sMap i)
    (hz₀ : ∀ i, sB ≠ sMap i) (hz₁ : ∀ i, sB + 1 ≠ sMap i) :
    V1SOProof Γ₀ [rsuvAtomAux true isLe t₁ t₂ sMap nB sB,
        rsuvAtomAux false isLe t₁ t₂ sMap nB sB] ∧
      V1SOProof (rsuvAtomAux true isLe t₁ t₂ sMap nB sB ::
        rsuvAtomAux false isLe t₁ t₂ sMap nB sB :: Γ₀) [] := by
  let fl := sB + 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  have hm1 : pv1StrSpan t₁.toFunc ≤ max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc) :=
    Nat.le_max_left _ _
  have hm2 : pv1StrSpan t₂.toFunc ≤ max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc) :=
    Nat.le_max_right _ _
  constructor
  · dsimp only [rsuvAtomAux]
    refine v1_bindPV1Term_exists_any t₁ sMap sB nB (sB + 2) _ fl hp hs₁ (by omega) hz₀ fun W₁ hW1 => ?_
    have hid0 : ∀ V, (fun i => if sMap i = sB then V else sMap i) = sMap := fun V =>
      funext fun i => by simp only [(hz₀ i).symm, ↓reduceIte]
    rw [renameStr_bindPV1Term sB W₁ t₂ sMap (sB + 1) nB (sB + 2) _
        (Or.inl (by omega)) (by omega), hid0 W₁]
    refine v1_bindPV1Term_exists_any t₂ sMap (sB + 1) nB (sB + 2) _ (max W₁ fl) hp hs₂
      (by omega) hz₁ fun W₂ hW2 => ?_
    rw [renameStr_atomBody true isLe sB nB W₁ W₂ (by omega)]
    refine v1_wSwapR (v1_bindPV1Term_exists_any t₁ sMap sB nB (sB + 2) _ (max W₂ fl) hp hs₁
      (by omega) hz₀ fun Z₁ hZ1 => ?_)
    rw [renameStr_bindPV1Term sB Z₁ t₂ sMap (sB + 1) nB (sB + 2) _
        (Or.inl (by omega)) (by omega), hid0 Z₁]
    refine v1_bindPV1Term_exists_any t₂ sMap (sB + 1) nB (sB + 2) _ (max Z₁ fl) hp hs₂
      (by omega) hz₁ fun Z₂ hZ2 => ?_
    rw [renameStr_atomBody false isLe sB nB Z₁ Z₂ (by omega)]
    refine v1_cut1L (.s0 (binEqForm W₁ Z₁ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · simp only [List.mem_cons, or_true, true_or]
          · simp only [List.mem_cons, or_true, true_or]
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t₁ sMap W₁ Z₁ nB (sB + 2) nB (sB + 2) 0 hp hp
          hs₁ (Or.inr (by omega)) hs₁ (Or.inr (by omega)))) ?_
    refine v1_cut1L (.s0 (binEqForm W₂ Z₂ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · simp only [List.mem_cons, or_true, true_or]
          · simp only [List.mem_cons, or_true, true_or]
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t₂ sMap W₂ Z₂ nB (sB + 2) nB (sB + 2) 0 hp hp
          hs₂ (Or.inr (by omega)) hs₂ (Or.inr (by omega)))) ?_
    refine .weaken (fun _ mg => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
        rcases mg with rfl | rfl | m0
        · simp only [List.mem_cons, true_or]
        · simp only [List.mem_cons, or_true, true_or]
        · exact False.elim (List.not_mem_nil m0))
      (fun _ md => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at md
        rcases md with rfl | rfl | m0
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact False.elim (List.not_mem_nil m0))
      (v1_s0_valid [binEqForm W₂ Z₂ 0, binEqForm W₁ Z₁ 0]
        [.neg (if isLe then binLeForm Z₁ Z₂ nB else binEqForm Z₁ Z₂ nB),
         if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB] fun ρ σ h => by
        have h2 := h _ List.mem_cons_self
        have h1 := h _ (List.Mem.tail _ List.mem_cons_self)
        simp only [sat_binEqForm, decide_eq_true_eq] at h1 h2
        by_cases hval : satSigmaB0 ρ σ (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB) = true
        · exact ⟨_, List.Mem.tail _ List.mem_cons_self, hval⟩
        · refine ⟨_, List.mem_cons_self, ?_⟩
          cases isLe <;> simp only [↓reduceIte, Bool.false_eq_true, satSigmaB0, sat_binEqForm,
            sat_binLeForm, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hval ⊢ <;>
            omega)
  · dsimp only [rsuvAtomAux]
    refine v1_bindPV1Term_elim_any t₁ sMap sB nB (sB + 2) fl _ (by omega) hz₀ fun W₁ hW1 _ => ?_
    have hid0 : ∀ V, (fun i => if sMap i = sB then V else sMap i) = sMap := fun V =>
      funext fun i => by simp only [(hz₀ i).symm, ↓reduceIte]
    rw [renameStr_bindPV1Term sB W₁ t₂ sMap (sB + 1) nB (sB + 2) _
        (Or.inl (by omega)) (by omega), hid0 W₁]
    refine v1_wSwapL (v1_bindPV1Term_elim_any t₂ sMap (sB + 1) nB (sB + 2) (max W₁ fl) _
      (by omega) hz₁ fun W₂ hW2 _ => ?_)
    have hat1 := renameStr_atomBody true isLe sB nB W₁ W₂ (by omega)
    rw [hat1]; simp only [↓reduceIte]
    refine v1_focusL (A := bindPV1Term t₁ sMap sB nB (sB + 2)
        (bindPV1Term t₂ sMap (sB + 1) nB (sB + 2)
          (.s0 (if false = true then
              (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)
            else .neg (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)))))
      ?_ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self)))))
    refine v1_bindPV1Term_elim_any t₁ sMap sB nB (sB + 2) (max W₂ fl) _ (by omega) hz₀ fun Z₁ hZ1 _ => ?_
    rw [renameStr_bindPV1Term sB Z₁ t₂ sMap (sB + 1) nB (sB + 2) _
        (Or.inl (by omega)) (by omega), hid0 Z₁]
    refine v1_wSwapL (v1_bindPV1Term_elim_any t₂ sMap (sB + 1) nB (sB + 2) (max Z₁ fl) _
      (by omega) hz₁ fun Z₂ hZ2 _ => ?_)
    have hat2 := renameStr_atomBody false isLe sB nB Z₁ Z₂ (by omega)
    rw [hat2]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine v1_cut1L (.s0 (binEqForm W₁ Z₁ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · simp only [List.mem_cons, or_true, true_or]
          · simp only [List.mem_cons, or_true, true_or]
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t₁ sMap W₁ Z₁ nB (sB + 2) nB (sB + 2) 0 hp hp
          hs₁ (Or.inr (by omega)) hs₁ (Or.inr (by omega)))) ?_
    refine v1_cut1L (.s0 (binEqForm W₂ Z₂ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · simp only [List.mem_cons, or_true, true_or]
          · simp only [List.mem_cons, or_true, true_or]
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t₂ sMap W₂ Z₂ nB (sB + 2) nB (sB + 2) 0 hp hp
          hs₂ (Or.inr (by omega)) hs₂ (Or.inr (by omega)))) ?_
    refine .weaken (fun _ mg => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
        rcases mg with rfl | rfl | rfl | rfl | m0
        · simp only [List.mem_cons, true_or]
        · simp only [List.mem_cons, or_true, true_or]
        · simp only [List.mem_cons, or_true, true_or]
        · simp only [List.mem_cons, or_true, true_or]
        · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_0 (Γ := [binEqForm W₂ Z₂ 0, binEqForm W₁ Z₁ 0,
          if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB,
          .neg (if isLe then binLeForm Z₁ Z₂ nB else binEqForm Z₁ Z₂ nB)]) fun ρ σ h => by
        have h2 := h _ List.mem_cons_self
        have h1 := h _ (List.Mem.tail _ List.mem_cons_self)
        have ha := h _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        have hb := h _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        simp only [sat_binEqForm, decide_eq_true_eq] at h1 h2
        cases isLe <;> simp only [↓reduceIte, Bool.false_eq_true, satSigmaB0, sat_binEqForm,
          sat_binLeForm, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb <;>
          omega)

private theorem renameFreeStrSO_rsuvQuantBAux_pos (useEx : Bool) (nB sB W : Nat) (P : SOForm)
    (hFree : hasFreeStrSO sB P = false) :
    renameFreeStrSO sB W (if useEx then
        .exStr (sB + 1) (.len sB) (.and (.s0 (binLeForm (sB + 1) sB nB)) P)
      else .allStr (sB + 1) (.len sB) (.or (.s0 (.neg (binLeForm (sB + 1) sB nB))) P)) =
    if useEx then
      .exStr (sB + 1) (.len W) (.and (.s0 (binLeForm (sB + 1) W nB)) P)
    else .allStr (sB + 1) (.len W) (.or (.s0 (.neg (binLeForm (sB + 1) W nB))) P) := by
  have hne : sB + 1 ≠ sB := by omega
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrTerm, hne,
    renameFreeStrSO_unused hFree, renameStrS0]
  · congr 3; simp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0,
      renameStrTerm, hne, ↓reduceIte]
  · congr 3; simp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0,
      renameStrTerm, hne, ↓reduceIte]

/-- Excluded middle and contradiction for bounded quantifier translation `rsuvQuantBAux` in `V¹`. -/
theorem v1_quantB_lem_contra {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (nB sB : Nat) (P_pos P_neg : SOForm) (Γ₀ : List SOForm) (floor : Nat := 0) (hp : 0 < nB)
    (hs : ∀ i, sMap i < sB + 2 ∨ sB + 2 + pv1StrSpan t.toFunc ≤ sMap i)
    (hz : ∀ i, sB ≠ sMap i)
    (hFree_pos : hasFreeStrSO sB P_pos = false) (hFree_neg : hasFreeStrSO sB P_neg = false)
    (hBnd_pos : ∀ X, sB + 2 + max (pv1StrSpan t.toFunc) (maxStrVarSO P_pos) < X →
      hasBoundStrSO X P_pos = false)
    (hBnd_neg : ∀ X, sB + 2 + max (pv1StrSpan t.toFunc) (maxStrVarSO P_neg) < X →
      hasBoundStrSO X P_neg = false)
    (hLEM : ∀ X, max floor (sB + 2 + max (pv1StrSpan t.toFunc)
        (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X →
      V1SOProof Γ₀ [renameFreeStrSO (sB + 1) X P_pos, renameFreeStrSO (sB + 1) X P_neg])
    (hContra : ∀ X, max floor (sB + 2 + max (pv1StrSpan t.toFunc)
        (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X →
      V1SOProof (renameFreeStrSO (sB + 1) X P_pos ::
        renameFreeStrSO (sB + 1) X P_neg :: Γ₀) []) :
    V1SOProof Γ₀ [rsuvQuantBAux true t sMap nB sB P_pos,
        rsuvQuantBAux false t sMap nB sB P_neg] ∧
      V1SOProof (rsuvQuantBAux true t sMap nB sB P_pos ::
        rsuvQuantBAux false t sMap nB sB P_neg :: Γ₀) [] := by
  let fl := max floor (sB + 2 + max (pv1StrSpan t.toFunc)
    (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)))
  let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  have hmt : pv1StrSpan t.toFunc ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) := Nat.le_max_left _ _
  have hm_pos : maxStrVarSO P_pos ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hm_neg : maxStrVarSO P_neg ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  constructor
  · dsimp only [rsuvQuantBAux]
    refine v1_bindPV1Term_exists_any t sMap sB nB (sB + 2) _ fl hp hs (by omega) hz fun W₁ hW1 => ?_
    have hr1 := renameFreeStrSO_rsuvQuantBAux_pos true nB sB W₁ P_pos hFree_pos
    simp only [↓reduceIte] at hr1; rw [hr1]
    refine v1_wSwapR (v1_bindPV1Term_exists_any t sMap sB nB (sB + 2) _ (max W₁ fl)
      hp hs (by omega) hz fun W₂ hW2 => ?_)
    have hr2 := renameFreeStrSO_rsuvQuantBAux_pos false nB sB W₂ P_neg hFree_neg
    simp only [Bool.false_eq_true, ↓reduceIte] at hr2 ⊢; rw [hr2]
    refine v1_allStrR_any (max W₁ (max W₂ fl)) fun X hX _ => ?_
    have hX_fl : fl < X := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX)
    have hX_p : sB + 2 + max (pv1StrSpan t.toFunc) (maxStrVarSO P_pos) < X := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX_fl; omega
    have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW1
    have hW2_fl : fl < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2)
    have hW1_span : sB + 2 + pv1StrSpan t.toFunc ≤ W₁ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1_fl; omega
    have hW2_span : sB + 2 + pv1StrSpan t.toFunc ≤ W₂ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl; omega
    rw [renameFreeStrSO_or, renameFreeStrSO_s0]
    have hle2 : renameStrS0 (sB + 1) X (.neg (binLeForm (sB + 1) W₂ nB)) =
        .neg (binLeForm X W₂ nB) := by
      dsimp only [renameStrS0, binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
      simp only [show W₂ ≠ sB + 1 by omega, ↓reduceIte]
    rw [hle2]; refine .orR ?_
    refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m2 =>
        (List.mem_cons.mp m2).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m3 =>
          False.elim (List.not_mem_nil m3)) ?_
    refine .exStrR X (by dsimp only [hasBoundStrSO]; simp only [hBnd_pos X hX_p]; rfl) ?_ ?_
    · have hs0 := v1_s0_1 (Γ := [.eq (.len X) (.len W₂), .eq (.len W₂) tL, .eq (.len W₁) tL])
        (d := .eq (.len X) (.len W₁)) fun ρ σ h => by
        have ha := h _ List.mem_cons_self
        have hb := h _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        have hc := h _ (List.Mem.tail _ List.mem_cons_self)
        dsimp only [satSigmaB0] at ha hb hc ⊢
        rw [decide_eq_true_eq] at ha hb hc ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb hc ⊢
        omega
      refine .weaken (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | rfl | m0
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          · exact False.elim (List.not_mem_nil m0)) (fun _ md => by
          simp only [List.mem_cons] at md
          rcases md with rfl | m0
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0)) hs0
    · rw [renameFreeStrSO_and, renameFreeStrSO_s0]
      have hle1 : renameStrS0 (sB + 1) X (binLeForm (sB + 1) W₁ nB) = binLeForm X W₁ nB := by
        dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
        simp only [show W₁ ≠ sB + 1 by omega, ↓reduceIte]
      rw [hle1]; refine .andR ?_ ?_
      · refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
          (.weaken (fun _ mg => by
              simp only [List.mem_cons] at mg
              rcases mg with rfl | rfl | m0
              · simp only [List.mem_cons, or_true, true_or]
              · simp only [List.mem_cons, or_true, true_or]
              · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
            (v1_pv1Term_unique t sMap W₁ W₂ nB (sB + 2) nB (sB + 2) 0 hp hp
              hs (Or.inr hW1_span) hs (Or.inr hW2_span))) ?_
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m0 =>
            False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
              False.elim (List.not_mem_nil m0))
          (v1_s0_valid [binEqForm W₁ W₂ 0] [binLeForm X W₁ nB, .neg (binLeForm X W₂ nB)]
            fun ρ σ h => by
              have heq := h _ List.mem_cons_self
              simp only [sat_binEqForm, decide_eq_true_eq] at heq
              by_cases hle : satSigmaB0 ρ σ (binLeForm X W₁ nB) = true
              · exact ⟨_, List.mem_cons_self, hle⟩
              · refine ⟨_, List.Mem.tail _ List.mem_cons_self, ?_⟩
                simp only [satSigmaB0, sat_binLeForm, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not] at hle ⊢; omega)
      · exact .weaken (fun _ m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ m)))))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
              fun m0 => False.elim (List.not_mem_nil m0)) (hLEM X hX_fl)
  · dsimp only [rsuvQuantBAux]
    refine v1_bindPV1Term_elim_any t sMap sB nB (sB + 2) fl _ (by omega) hz fun W₁ hW1 _ => ?_
    have hr1 := renameFreeStrSO_rsuvQuantBAux_pos true nB sB W₁ P_pos hFree_pos
    simp only [↓reduceIte] at hr1; rw [hr1]
    refine v1_focusL (A := bindPV1Term t sMap sB nB (sB + 2)
        (if false = true then .exStr (sB + 1) (.len sB) (.and (.s0 (binLeForm (sB + 1) sB nB)) P_neg)
         else .allStr (sB + 1) (.len sB) (.or (.s0 (.neg (binLeForm (sB + 1) sB nB))) P_neg)))
      ?_ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    refine v1_bindPV1Term_elim_any t sMap sB nB (sB + 2) (max W₁ fl) _ (by omega) hz fun W₂ hW2 _ => ?_
    have hr2 := renameFreeStrSO_rsuvQuantBAux_pos false nB sB W₂ P_neg hFree_neg
    simp only [Bool.false_eq_true, ↓reduceIte] at hr2 ⊢; rw [hr2]
    refine v1_focusL (A := .exStr (sB + 1) (.len W₁) (.and (.s0 (binLeForm (sB + 1) W₁ nB)) P_pos))
      ?_ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
    refine v1_exStrL_any (max W₁ (max W₂ fl)) fun X hX _ => ?_
    have hX_fl : fl < X := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX)
    have hX_n : sB + 2 + max (pv1StrSpan t.toFunc) (maxStrVarSO P_neg) < X := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX_fl; omega
    have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
    have hW2_fl : fl < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2)
    have hW1_span : sB + 2 + pv1StrSpan t.toFunc ≤ W₁ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1_fl; omega
    have hW2_span : sB + 2 + pv1StrSpan t.toFunc ≤ W₂ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl; omega
    rw [renameFreeStrSO_and, renameFreeStrSO_s0]
    have hle1 : renameStrS0 (sB + 1) X (binLeForm (sB + 1) W₁ nB) = binLeForm X W₁ nB := by
      dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
      simp only [show W₁ ≠ sB + 1 by omega, ↓reduceIte]
    rw [hle1]; refine v1_wSwapL (.andL ?_)
    refine v1_focusL (A := .allStr (sB + 1) (.len W₂) (.or (.s0 (.neg (binLeForm (sB + 1) W₂ nB))) P_neg))
      ?_ (by simp only [List.mem_cons, or_true, true_or])
    refine .allStrL X (by dsimp only [hasBoundStrSO]; simp only [hBnd_neg X hX_n]; rfl) ?_ ?_
    · have hs0 := v1_s0_1 (Γ := [.eq (.len X) (.len W₁), .eq (.len W₁) tL, .eq (.len W₂) tL])
        (d := .eq (.len X) (.len W₂)) fun ρ σ h => by
        have ha := h _ List.mem_cons_self
        have hb := h _ (List.Mem.tail _ List.mem_cons_self)
        have hc := h _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        dsimp only [satSigmaB0] at ha hb hc ⊢
        rw [decide_eq_true_eq] at ha hb hc ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb hc ⊢
        omega
      exact .weaken (Γ₁ := [.eq (.len X) (.len W₁), .eq (.len W₁) tL, .eq (.len W₂) tL].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ md => by
          simp only [List.mem_cons] at md
          rcases md with rfl | m0
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0)) hs0
    · rw [renameFreeStrSO_or, renameFreeStrSO_s0]
      have hle2 : renameStrS0 (sB + 1) X (.neg (binLeForm (sB + 1) W₂ nB)) =
          .neg (binLeForm X W₂ nB) := by
        dsimp only [renameStrS0, binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
        simp only [show W₂ ≠ sB + 1 by omega, ↓reduceIte]
      rw [hle2]; refine .orL ?_ ?_
      · refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
          (.weaken (fun _ mg => by
              simp only [List.mem_cons] at mg
              rcases mg with rfl | rfl | m0
              · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
              · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
              · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
            (v1_pv1Term_unique t sMap W₁ W₂ nB (sB + 2) nB (sB + 2) 0 hp hp
              hs (Or.inr hW1_span) hs (Or.inr hW2_span))) ?_
        have hs0 := v1_s0_0 (Γ := [binEqForm W₁ W₂ 0, binLeForm X W₁ nB, .neg (binLeForm X W₂ nB)])
          fun ρ σ h => by
          have heq := h _ List.mem_cons_self
          have h1 := h _ (List.Mem.tail _ List.mem_cons_self)
          have h2 := h _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          simp only [sat_binEqForm, decide_eq_true_eq] at heq
          simp only [satSigmaB0, sat_binLeForm, decide_eq_true_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at h1 h2; omega
        exact .weaken (Γ₁ := [binEqForm W₁ W₂ 0, binLeForm X W₁ nB, .neg (binLeForm X W₂ nB)].map SOForm.s0)
          (fun _ mg => by
            simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
            rcases mg with rfl | rfl | rfl | m0
            · exact List.mem_cons_self
            · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
            · exact List.Mem.tail _ List.mem_cons_self
            · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hs0
      · exact .weaken (fun _ mg => by
            simp only [List.mem_cons] at mg
            rcases mg with rfl | rfl | m0
            · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
            · exact List.mem_cons_self
            · repeat (first | exact m0 | apply List.Mem.tail))
          (fun _ m => m) (hContra X hX_fl)

private theorem renameFreeStrSO_rsuvQuantSharp_pos (useEx : Bool) (nB sB W : Nat) (B : SOForm)
    (hFB : hasFreeStrSO sB B = false) :
    renameFreeStrSO sB W (.bEx nB (.add (.len sB) .one)
      (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
        (if useEx then .bEx (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)
          else .bAll (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)))) =
    .bEx nB (.add (.len W) .one)
      (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
        (if useEx then .bEx (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B)
          else .bAll (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B))) := by
  have hbl : renameStrS0 sB W (isBinBitLenForm sB (.var nB) (nB + 2)) =
      isBinBitLenForm W (.var nB) (nB + 2) := by
    dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [↓reduceIte]
  have hbn := renameFreeStrSO_bindNumToBinForm_base (Zt := sB) (W := W) (C := sB + 1)
    (Xnew := sB + 2) (yVar := nB + 1) (nRec := nB + 2) B (by omega) (by omega) hFB
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    dsimp only [renameFreeStrSO, renameStrTerm] <;> simp only [↓reduceIte, hbl, hbn]

private theorem v1_s0_isBinBitLen_var_of_substNum (W k₁ nB : Nat) (hk : k₁ ≠ nB + 2) :
    V1SOProof [.s0 ((isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var k₁))]
      [.s0 (isBinBitLenForm W (.var k₁) (nB + 2))] :=
  v1_s0_1 (Γ := [(isBinBitLenForm W (.var nB) (nB + 2)).substNum nB (.var k₁)])
    (d := isBinBitLenForm W (.var k₁) (nB + 2)) fun ρ σ hall => by
    have ha := hall _ List.mem_cons_self
    rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
      decide_eq_true_eq, updateEnv_same] at ha
    rw [sat_isBinBitLenForm_var hk, decide_eq_true_eq]; exact ha

private theorem noCaptureSubstSO_var_substNum {x w : Nat} (s : NumTerm) :
    ∀ {y : Nat} {φ : SOForm}, maxNumVarSO φ < y →
      noCaptureSubstSO x (.var y) (substNumSO w s φ) = true
  | _, .s0 _, _ => rfl
  | y, .and φ ψ, h | y, .or φ ψ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [substNumSO, noCaptureSubstSO]
      rw [noCaptureSubstSO_var_substNum s (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h),
        noCaptureSubstSO_var_substNum s (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)]; rfl
  | y, .bAll z _ φ, h | y, .bEx z _ φ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [substNumSO, noCaptureSubstSO]
      have hne : decide (y = z) = false := decide_eq_false (by omega)
      rcases Decidable.em (z = x) with hzx | hzx
      · simp only [hzx, ↓reduceIte]
      · simp only [hzx, ↓reduceIte, hasNumVarTerm, hne, Bool.not_false, Bool.true_and]
        rcases Decidable.em (z = w) with hzw | hzw
        · simp only [hzw, ↓reduceIte]; exact noCaptureSubstSO_var_of_gt (by omega)
        · simp only [hzw, ↓reduceIte]; exact noCaptureSubstSO_var_substNum s (by omega)
  | y, .exStr _ _ φ, h | y, .allStr _ _ φ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [substNumSO, noCaptureSubstSO]
      exact noCaptureSubstSO_var_substNum s (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)

private theorem v1_s0_le_len_add1 (W j k₁ nB : Nat) (hk : k₁ ≠ nB + 2) :
    V1SOProof [.s0 (.lt (.var j) (.add (.var k₁) .one)), .s0 (isBinBitLenForm W (.var k₁) (nB + 2))]
      [.s0 (.le (.var j) (.add (.len W) .one))] :=
  v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one), isBinBitLenForm W (.var k₁) (nB + 2)])
    (d := .le (.var j) (.add (.len W) .one)) fun ρ σ hall => by
    have ha := hall _ List.mem_cons_self
    have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
    dsimp only [satSigmaB0] at ha; rw [decide_eq_true_eq] at ha
    dsimp only [NumTerm.eval, NumTerm.evalLen] at ha
    rw [sat_isBinBitLenForm_var hk, decide_eq_true_eq] at hb
    dsimp only [satSigmaB0]; rw [decide_eq_true_eq]; dsimp only [NumTerm.eval, NumTerm.evalLen]
    exact Nat.le_trans (Nat.le_of_lt_succ (hb ▸ ha))
      (Nat.le_trans (bitLen_binWordToNat_le (σ W)) (Nat.le_succ _))

/-- Excluded middle and contradiction for sharply bounded quantifier `rsuvQuantSharpAux` in `V¹`. -/
theorem v1_quantSharp_lem_contra {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (nB sB : Nat) (P_pos P_neg : SOForm) (Γ₀ : List SOForm) (floor : Nat := 0)
    (hs : ∀ i, sMap i < sB + 3 ∨ sB + 3 + pv1StrSpan t.toFunc ≤ sMap i)
    (hz : ∀ i, sB ≠ sMap i)
    (hFree_posZ : hasFreeStrSO sB P_pos = false) (hFree_posC : hasFreeStrSO (sB + 1) P_pos = false)
    (hFree_negZ : hasFreeStrSO sB P_neg = false) (hFree_negC : hasFreeStrSO (sB + 1) P_neg = false)
    (hNum_posK : hasFreeNumSO nB P_pos = false) (hNum_posJ : hasFreeNumSO (nB + 1) P_pos = false)
    (hNum_negK : hasFreeNumSO nB P_neg = false) (hNum_negJ : hasFreeNumSO (nB + 1) P_neg = false)
    (hLEM : ∀ X₁ X₂ : Nat,
      max floor (sB + 3 + max (pv1StrSpan t.toFunc) (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X₁ →
      max floor (sB + 3 + max (pv1StrSpan t.toFunc) (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X₂ →
      V1SOProof (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
        [renameFreeStrSO (sB + 2) X₁ P_pos, renameFreeStrSO (sB + 2) X₂ P_neg])
    (hContra : ∀ X₁ X₂ : Nat,
      max floor (sB + 3 + max (pv1StrSpan t.toFunc) (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X₁ →
      max floor (sB + 3 + max (pv1StrSpan t.toFunc) (max (maxStrVarSO P_pos) (maxStrVarSO P_neg))) < X₂ →
      V1SOProof (renameFreeStrSO (sB + 2) X₁ P_pos :: renameFreeStrSO (sB + 2) X₂ P_neg ::
        .s0 (binEqForm X₁ X₂ 0) :: Γ₀) []) :
    V1SOProof Γ₀ [rsuvQuantSharpAux true t sMap nB sB P_pos,
        rsuvQuantSharpAux false t sMap nB sB P_neg] ∧
      V1SOProof (rsuvQuantSharpAux true t sMap nB sB P_pos ::
        rsuvQuantSharpAux false t sMap nB sB P_neg :: Γ₀) [] := by
  let fl := max floor (sB + 3 + max (pv1StrSpan t.toFunc)
    (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)))
  let flN := max (nB + 6) (max (maxNumVarSO P_pos) (max (maxNumVarSO P_neg) (maxNumList Γ₀)))
  let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  have hmt : pv1StrSpan t.toFunc ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) := Nat.le_max_left _ _
  have hm_pos : maxStrVarSO P_pos ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hm_neg : maxStrVarSO P_neg ≤ max (pv1StrSpan t.toFunc)
      (max (maxStrVarSO P_pos) (maxStrVarSO P_neg)) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  constructor
  · dsimp only [rsuvQuantSharpAux]
    refine v1_bindPV1Term_exists_any t sMap sB (nB + 2) (sB + 3) _ fl (by omega) hs (by omega) hz
      fun W₁ hW1 => ?_
    rw [renameFreeStrSO_rsuvQuantSharp_pos true nB sB W₁ P_pos hFree_posZ]
    refine v1_wSwapR (v1_bindPV1Term_exists_any t sMap sB (nB + 2) (sB + 3) _ (max W₁ fl)
      (by omega) hs (by omega) hz fun W₂ hW2 => ?_)
    rw [renameFreeStrSO_rsuvQuantSharp_pos false nB sB W₂ P_neg hFree_negZ]
    have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW1
    have hW2_fl : fl < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2)
    have hW1_span : sB + 3 + pv1StrSpan t.toFunc ≤ W₁ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1_fl; omega
    have hW2_span : sB + 3 + pv1StrSpan t.toFunc ≤ W₂ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl; omega
    refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0 <;> simp only [List.mem_cons, or_true, true_or]
          exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t sMap W₁ W₂ (nB + 2) (sB + 3) (nB + 2) (sB + 3) 0 (by omega) (by omega)
          hs (Or.inr hW1_span) hs (Or.inr hW2_span))) ?_
    refine .cut (.bEx nB (.add (.len W₁) .one) (.s0 (isBinBitLenForm W₁ (.var nB) (nB + 2))))
      (v1_bitLen_exists W₁ nB (nB + 2) (by omega)) ?_
    refine v1_bExL_any flN fun k₁ hk₁ _ => ?_
    have hk1_nb : nB + 4 < k₁ := by omega
    have hm1 := maxNumVarSO_bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos
    have hm2 := maxNumVarSO_bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg
    have hcap1 : noCaptureSubstSO nB (.var k₁)
        (.bEx (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)) = true :=
      noCaptureSubstSO_var_of_gt (by simp only [maxNumVarSO, NumTerm.maxVar]; omega)
    have hcap2 : noCaptureSubstSO nB (.var k₁)
        (.bAll (nB + 1) (.add (.var nB) .one)
          (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)) = true :=
      noCaptureSubstSO_var_of_gt (by simp only [maxNumVarSO, NumTerm.maxVar]; omega)
    refine v1_cut1L (.s0 (isBinBitLenForm W₁ (.var k₁) (nB + 2)))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ m => m) (v1_s0_isBinBitLen_var_of_substNum W₁ k₁ nB (by omega))) ?_
    refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m2 =>
          List.Mem.tail _ (List.Mem.tail _ m2)) ?_
    refine .bExR (.var k₁) (by dsimp only [noCaptureSubstSO]; rw [Bool.true_and]; exact hcap1)
      (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self) ?_
    refine .andR (.ax (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) List.mem_cons_self) ?_
    refine v1_wSwapR ?_
    have hs_lt := v1_s0_1 (Γ := [isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0])
      (d := .lt (.var k₁) (.add (.len W₂) .one)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
      rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB + 2), decide_eq_true_eq] at ha
      rw [sat_binEqForm, decide_eq_true_eq] at hb
      dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
      dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [ha, hb]
      exact Nat.lt_succ_of_le (bitLen_binWordToNat_le (σ W₂))
    refine .bExR (.var k₁) (by dsimp only [noCaptureSubstSO]; rw [Bool.true_and]; exact hcap2)
      (.weaken (Γ₁ := [isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) hs_lt) ?_
    refine .andR ?_ ?_
    · have hs_bl := v1_s0_1 (Γ := [isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0])
        (d := (isBinBitLenForm W₂ (.var nB) (nB + 2)).substNum nB (.var k₁)) fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
        rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB + 2), decide_eq_true_eq] at ha
        rw [sat_binEqForm, decide_eq_true_eq] at hb
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB ≠ nB + 2),
          decide_eq_true_eq, updateEnv_same]
        dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [ha, hb]
      exact .weaken (Γ₁ := [isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) hs_bl
    have hsubst_bAll : substNumSO nB (.var k₁) (.bAll (nB + 1) (.add (.var nB) .one)
        (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)) =
        .bAll (nB + 1) (.add (.var k₁) .one) (substNumSO nB (.var k₁)
          (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)) := by
      simp only [substNumSO, show nB + 1 ≠ nB by omega, ↓reduceIte, NumTerm.substNum]
    have hsubst_bEx : substNumSO nB (.var k₁) (.bEx (nB + 1) (.add (.var nB) .one)
        (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)) =
        .bEx (nB + 1) (.add (.var k₁) .one) (substNumSO nB (.var k₁)
          (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)) := by
      simp only [substNumSO, show nB + 1 ≠ nB by omega, ↓reduceIte, NumTerm.substNum]
    simp only [↓reduceIte, Bool.false_eq_true]; rw [hsubst_bAll, hsubst_bEx]
    refine v1_bAllR_any (max flN k₁) fun j hj _ => ?_
    have hj_flN : flN < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj
    have hj_k1 : k₁ < j := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj
    refine v1_wSwapR ?_
    refine .bExR (.var j) (noCaptureSubstSO_var_substNum (.var k₁) (by omega))
      (.ax List.mem_cons_self List.mem_cons_self) ?_
    have he1 := V1Iff.trans
      (v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W₁)
        (C := sB + 1) (Xnew := sB + 2) (nRec := nB + 2) (k := k₁) (j := j) (body := P_pos)
        (by omega) hNum_posK (Nat.lt_of_le_of_lt hm1 (by omega)))
      (v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W₁) (C := sB + 1)
        (Xnew := sB + 2) (nRec := nB + 2) (vJ := j) (body := P_pos)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNum_posJ
        (noCaptureSubstSO_var_of_gt (by omega)))
    have he2 := V1Iff.trans
      (v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W₂)
        (C := sB + 1) (Xnew := sB + 2) (nRec := nB + 2) (k := k₁) (j := j) (body := P_neg)
        (by omega) hNum_negK (Nat.lt_of_le_of_lt hm2 (by omega)))
      (v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W₂) (C := sB + 1)
        (Xnew := sB + 2) (nRec := nB + 2) (vJ := j) (body := P_neg)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNum_negJ
        (noCaptureSubstSO_var_of_gt (by omega)))
    refine v1_cut1R (A := bindNumToBinForm j W₁ (sB + 1) (sB + 2) (nB + 2) P_pos) ?_
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) he1.2)
    refine v1_wSwapR (v1_cut1R (A := bindNumToBinForm j W₂ (sB + 1) (sB + 2) (nB + 2) P_neg) ?_
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) he2.2))
    refine v1_wSwapR ?_
    refine v1_bindNumToBin_exists j W₁ (sB + 1) (sB + 2) (nB + 2) P_pos
      (by omega) (by omega) (by omega) (by omega) fun Cw₁ X₁ hCw1 hX1 _ _ => ?_
    have hX1_fl : fl < X₁ := Nat.lt_trans hW1_fl (Nat.lt_trans hCw1 hX1)
    rw [renameFreeStrSO_unused hFree_posC]
    refine v1_wSwapR (v1_bindNumToBin_exists j W₂ (sB + 1) (sB + 2) (nB + 2) P_neg
      (by omega) (by omega) (by omega) (by omega) fun Cw₂ X₂ hCw2 hX2 _ _ => ?_)
    have hX2_fl : fl < X₂ := Nat.lt_trans hW2_fl (Nat.lt_trans hCw2 hX2)
    rw [renameFreeStrSO_unused hFree_negC]
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₁) .one)))
      (.weaken (Γ₁ := [.lt (.var j) (.add (.var k₁) .one), isBinBitLenForm W₁ (.var k₁) (nB + 2)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) (v1_s0_le_len_add1 W₁ j k₁ nB (by omega))) ?_
    have hs_le2 := v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one),
        isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0])
      (d := .le (.var j) (.add (.len W₂) .one)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hc := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      dsimp only [satSigmaB0] at ha; rw [decide_eq_true_eq] at ha
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha
      rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB + 2), decide_eq_true_eq] at hb
      rw [sat_binEqForm, decide_eq_true_eq] at hc
      dsimp only [satSigmaB0]; rw [decide_eq_true_eq]; dsimp only [NumTerm.eval, NumTerm.evalLen]
      exact Nat.le_trans (Nat.le_of_lt_succ (hc ▸ hb ▸ ha))
        (Nat.le_trans (bitLen_binWordToNat_le (σ W₂)) (Nat.le_succ _))
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₂) .one)))
      (.weaken (Γ₁ := [.lt (.var j) (.add (.var k₁) .one),
          isBinBitLenForm W₁ (.var k₁) (nB + 2), binEqForm W₁ W₂ 0].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_le2) ?_
    have hs_eqjj := v1_s0_1 (Γ := []) (d := .eq (.var j) (.var j)) fun _ _ _ => by
      simp only [satSigmaB0, decide_eq_true_eq]
    refine v1_cut1L (.s0 (.eq (.var j) (.var j)))
      (.weaken (Γ₁ := []) (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) hs_eqjj) ?_
    refine v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
      (v1_bindNumToBin_unique2 (Δ := []) W₁ W₂ Cw₁ X₁ Cw₂ X₂ j j (nB + 2) (nB + 2) 0
        (by omega) (by omega) (by omega) (by omega)
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))) ?_
    exact .weaken (fun _ mg => by
        simp only [List.mem_cons] at mg
        rcases mg with rfl | m0
        · exact List.mem_cons_self
        · repeat (first | exact m0 | apply List.Mem.tail))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) (hLEM X₁ X₂ hX1_fl hX2_fl)
  · dsimp only [rsuvQuantSharpAux]
    refine v1_bindPV1Term_elim_any t sMap sB (nB + 2) (sB + 3) fl _ (by omega) hz fun W₁ hW1 _ => ?_
    rw [renameFreeStrSO_rsuvQuantSharp_pos true nB sB W₁ P_pos hFree_posZ]
    refine v1_focusL (A := bindPV1Term t sMap sB (nB + 2) (sB + 3)
        (.bEx nB (.add (.len sB) .one) (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
          (if false = true then .bEx (nB + 1) (.add (.var nB) .one)
              (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) P_neg)
            else .bAll (nB + 1) (.add (.var nB) .one)
              (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) P_neg)))))
      ?_ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    refine v1_bindPV1Term_elim_any t sMap sB (nB + 2) (sB + 3) (max W₁ fl) _ (by omega) hz
      fun W₂ hW2 _ => ?_
    rw [renameFreeStrSO_rsuvQuantSharp_pos false nB sB W₂ P_neg hFree_negZ]
    have hW1_fl : fl < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
    have hW2_fl : fl < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2)
    have hW1_span : sB + 3 + pv1StrSpan t.toFunc ≤ W₁ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1_fl; omega
    have hW2_span : sB + 3 + pv1StrSpan t.toFunc ≤ W₂ := by
      have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl; omega
    refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
      (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_pv1Term_unique t sMap W₁ W₂ (nB + 2) (sB + 3) (nB + 2) (sB + 3) 0 (by omega) (by omega)
          hs (Or.inr hW1_span) hs (Or.inr hW2_span))) ?_
    simp only [↓reduceIte, Bool.false_eq_true]
    refine v1_focusL (A := .bEx nB (.add (.len W₁) .one)
        (.and (.s0 (isBinBitLenForm W₁ (.var nB) (nB + 2)))
          (.bEx (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)))) ?_
      (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
    refine v1_bExL_any flN fun k₁ hk₁ _ => ?_
    have hk1_ne : k₁ ≠ nB + 2 := Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_max_left _ _)) hk₁)
    refine v1_wSwapL (.andL ?_)
    refine v1_focusL (A := .bEx nB (.add (.len W₂) .one)
        (.and (.s0 (isBinBitLenForm W₂ (.var nB) (nB + 2)))
          (.bAll (nB + 1) (.add (.var nB) .one)
            (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)))) ?_
      (by repeat (first | with_reducible exact List.mem_cons_self |
        with_reducible exact List.Mem.head _ | apply List.Mem.tail))
    refine v1_bExL_any (max flN k₁) fun k₂ hk₂ _ => ?_
    have hk2_flN : flN < k₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk₂
    have hk2_k1 : k₁ < k₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk₂
    have hk2_ne : k₂ ≠ nB + 2 := Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_max_left _ _)) hk2_flN)
    refine v1_wSwapL (.andL ?_)
    refine v1_cut1L (.s0 (isBinBitLenForm W₁ (.var k₁) (nB + 2)))
      (.weaken (Γ₁ := [(isBinBitLenForm W₁ (.var nB) (nB + 2)).substNum nB (.var k₁)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_isBinBitLen_var_of_substNum W₁ k₁ nB (by omega))) ?_
    refine v1_cut1L (.s0 (isBinBitLenForm W₂ (.var k₂) (nB + 2)))
      (.weaken (Γ₁ := [(isBinBitLenForm W₂ (.var nB) (nB + 2)).substNum nB (.var k₂)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_isBinBitLen_var_of_substNum W₂ k₂ nB (by omega))) ?_
    have hs_eqk := v1_s0_1 (Γ := [isBinBitLenForm W₁ (.var k₁) (nB + 2),
        isBinBitLenForm W₂ (.var k₂) (nB + 2), binEqForm W₁ W₂ 0])
      (d := .eq (.var k₁) (.var k₂)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hc := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB + 2), decide_eq_true_eq] at ha
      rw [sat_isBinBitLenForm_var (by omega : k₂ ≠ nB + 2), decide_eq_true_eq] at hb
      rw [sat_binEqForm, decide_eq_true_eq] at hc
      dsimp only [satSigmaB0]; rw [decide_eq_true_eq]; dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [ha, hb, hc]
    refine v1_cut1L (.s0 (.eq (.var k₁) (.var k₂)))
      (.weaken (Γ₁ := [isBinBitLenForm W₁ (.var k₁) (nB + 2),
          isBinBitLenForm W₂ (.var k₂) (nB + 2), binEqForm W₁ W₂ 0].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_eqk) ?_
    have hsubst_bEx : substNumSO nB (.var k₁) (.bEx (nB + 1) (.add (.var nB) .one)
        (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)) =
        .bEx (nB + 1) (.add (.var k₁) .one) (substNumSO nB (.var k₁)
          (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)) := by
      simp only [substNumSO, show nB + 1 ≠ nB by omega, ↓reduceIte, NumTerm.substNum]
    have hsubst_bAll : substNumSO nB (.var k₂) (.bAll (nB + 1) (.add (.var nB) .one)
        (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)) =
        .bAll (nB + 1) (.add (.var k₂) .one) (substNumSO nB (.var k₂)
          (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)) := by
      simp only [substNumSO, show nB + 1 ≠ nB by omega, ↓reduceIte, NumTerm.substNum]
    rw [hsubst_bEx, hsubst_bAll]
    refine v1_focusL (A := .bEx (nB + 1) (.add (.var k₁) .one) (substNumSO nB (.var k₁)
        (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos))) ?_
      (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
    refine v1_bExL_any (max flN (max k₁ k₂)) fun j hj _ => ?_
    have hj_flN : flN < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj
    have hj_k1 : k₁ < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj)
    have hj_k2 : k₂ < j := Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj)
    refine v1_focusL (A := .bAll (nB + 1) (.add (.var k₂) .one) (substNumSO nB (.var k₂)
        (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg))) ?_
      (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
    have hm2_gt : maxNumVarSO (bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg) < j := by
      have hm2 := maxNumVarSO_bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg; omega
    have hs_ltj := v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one), .eq (.var k₁) (.var k₂)])
      (d := .lt (.var j) (.add (.var k₂) .one)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
      dsimp only [satSigmaB0] at ha hb ⊢; rw [decide_eq_true_eq] at ha hb ⊢
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢; omega
    refine .bAllL (.var j) (noCaptureSubstSO_var_substNum (.var k₂) hm2_gt)
      (.weaken (Γ₁ := [.lt (.var j) (.add (.var k₁) .one), .eq (.var k₁) (.var k₂)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) hs_ltj) ?_
    have hm1 := maxNumVarSO_bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos
    have hm2 := maxNumVarSO_bindNumToBinForm (nB + 1) W₂ (sB + 1) (sB + 2) (nB + 2) P_neg
    have he1 := V1Iff.trans
      (v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W₁)
        (C := sB + 1) (Xnew := sB + 2) (nRec := nB + 2) (k := k₁) (j := j) (body := P_pos)
        (by omega) hNum_posK (Nat.lt_of_le_of_lt hm1 (by omega)))
      (v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W₁) (C := sB + 1)
        (Xnew := sB + 2) (nRec := nB + 2) (vJ := j) (body := P_pos)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNum_posJ
        (noCaptureSubstSO_var_of_gt (by omega)))
    have he2 := V1Iff.trans
      (v1_subst2_bindNumToBinForm_drop (z := nB) (y := nB + 1) (Zt := W₂)
        (C := sB + 1) (Xnew := sB + 2) (nRec := nB + 2) (k := k₂) (j := j) (body := P_neg)
        (by omega) hNum_negK (Nat.lt_of_le_of_lt hm2 (by omega)))
      (v1_substNumSO_bindNumToBinForm (yVar := nB + 1) (Z := W₂) (C := sB + 1)
        (Xnew := sB + 2) (nRec := nB + 2) (vJ := j) (body := P_neg)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNum_negJ
        (noCaptureSubstSO_var_of_gt (by omega)))
    refine v1_cut1L (bindNumToBinForm j W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) he2.1) ?_
    refine v1_focusL (A := substNumSO (nB + 1) (.var j) (substNumSO nB (.var k₁)
        (bindNumToBinForm (nB + 1) W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)))
      ?_ (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
    refine v1_cut1L (bindNumToBinForm j W₁ (sB + 1) (sB + 2) (nB + 2) P_pos)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) he1.1) ?_
    refine v1_bindNumToBin_elim j W₁ (sB + 1) (sB + 2) (nB + 2) P_pos
      (max fl (max W₁ W₂)) (by omega) (by omega) (by omega) fun Cw₁ X₁ hCw1 hX1 => ?_
    have hX1_fl : fl < X₁ := Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw1))
      hX1
    rw [renameFreeStrSO_unused hFree_posC]
    refine v1_focusL (A := bindNumToBinForm j W₂ (sB + 1) (sB + 2) (nB + 2) P_neg)
      ?_ (by repeat (first | with_reducible exact List.mem_cons_self |
        with_reducible exact List.Mem.head _ | apply List.Mem.tail))
    refine v1_bindNumToBin_elim j W₂ (sB + 1) (sB + 2) (nB + 2) P_neg
      (max X₁ fl) (by omega) (by omega) (by omega) fun Cw₂ X₂ hCw2 hX2 => ?_
    have hX2_fl : fl < X₂ := Nat.lt_trans
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw2))
      hX2
    have hW1_lt_Cw1 : W₁ < Cw₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw1))
    have hW2_lt_Cw2 : W₂ < Cw₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hCw2)
    have h_ne1 : W₁ ≠ Cw₁ := Nat.ne_of_lt hW1_lt_Cw1
    have h_ne2 : W₂ ≠ Cw₂ := Nat.ne_of_lt hW2_lt_Cw2
    have h_ne3 : j ≠ nB + 2 := Nat.ne_of_gt
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_max_left _ _)) hj_flN)
    have h_ne4 : j ≠ nB + 2 := h_ne3
    rw [renameFreeStrSO_unused hFree_negC]
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₁) .one)))
      (.weaken (Γ₁ := [.lt (.var j) (.add (.var k₁) .one), isBinBitLenForm W₁ (.var k₁) (nB + 2)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · repeat (first | with_reducible exact List.mem_cons_self |
              with_reducible exact List.Mem.head _ | apply List.Mem.tail)
          · repeat (first | with_reducible exact List.mem_cons_self |
              with_reducible exact List.Mem.head _ | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) (v1_s0_le_len_add1 W₁ j k₁ nB hk1_ne)) ?_
    have hs_le2 := v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one), .eq (.var k₁) (.var k₂),
        isBinBitLenForm W₂ (.var k₂) (nB + 2)]) (d := .le (.var j) (.add (.len W₂) .one)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
      have hc := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      dsimp only [satSigmaB0] at ha hb ⊢; rw [decide_eq_true_eq] at ha hb ⊢
      dsimp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
      rw [sat_isBinBitLenForm_var hk2_ne, decide_eq_true_eq] at hc
      exact Nat.le_trans (Nat.le_of_lt_succ (hb ▸ ha))
        (Nat.le_trans (hc ▸ bitLen_binWordToNat_le (σ W₂)) (Nat.le_succ _))
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₂) .one)))
      (.weaken (Γ₁ := [.lt (.var j) (.add (.var k₁) .one), .eq (.var k₁) (.var k₂),
          isBinBitLenForm W₂ (.var k₂) (nB + 2)].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | rfl | m0
          · repeat (first | with_reducible exact List.mem_cons_self |
              with_reducible exact List.Mem.head _ | apply List.Mem.tail)
          · repeat (first | with_reducible exact List.mem_cons_self |
              with_reducible exact List.Mem.head _ | apply List.Mem.tail)
          · repeat (first | with_reducible exact List.mem_cons_self |
              with_reducible exact List.Mem.head _ | apply List.Mem.tail)
          · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hs_le2) ?_
    have hs_eqjj := v1_s0_1 (Γ := []) (d := .eq (.var j) (.var j)) fun _ _ _ => by
      simp only [satSigmaB0, decide_eq_true_eq]
    refine v1_cut1L (.s0 (.eq (.var j) (.var j)))
      (.weaken (Γ₁ := []) (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) hs_eqjj) ?_
    refine v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
      (v1_bindNumToBin_unique2 (Δ := []) W₁ W₂ Cw₁ X₁ Cw₂ X₂ j j (nB + 2) (nB + 2) 0
        h_ne1 h_ne2 h_ne3 h_ne4
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))
        (by repeat (first | with_reducible exact List.mem_cons_self |
          with_reducible exact List.Mem.head _ | apply List.Mem.tail))) ?_
    exact .weaken (fun _ mg => by
        simp only [List.mem_cons] at mg
        rcases mg with rfl | rfl | rfl | m0
        · repeat (first | with_reducible exact List.mem_cons_self |
            with_reducible exact List.Mem.head _ | apply List.Mem.tail)
        · repeat (first | with_reducible exact List.mem_cons_self |
            with_reducible exact List.Mem.head _ | apply List.Mem.tail)
        · repeat (first | with_reducible exact List.mem_cons_self |
            with_reducible exact List.Mem.head _ | apply List.Mem.tail)
        · change List.Mem _ Γ₀ at m0; repeat (first | with_reducible exact m0 | apply List.Mem.tail))
      (fun _ m => m) (hContra X₁ X₂ hX1_fl hX2_fl)

private theorem v1_and_or_lem_contra {A₁ A₂ B₁ B₂ : SOForm} {Γ₀ : List SOForm}
    (h1 : V1SOProof Γ₀ [A₁, B₁] ∧ V1SOProof (A₁ :: B₁ :: Γ₀) [])
    (h2 : V1SOProof Γ₀ [A₂, B₂] ∧ V1SOProof (A₂ :: B₂ :: Γ₀) []) :
    V1SOProof Γ₀ [.and A₁ A₂, .or B₁ B₂] ∧
      V1SOProof (.and A₁ A₂ :: .or B₁ B₂ :: Γ₀) [] := by
  constructor
  · refine v1_wSwapR (.orR (.weaken (Δ₁ := [.and A₁ A₂, B₁, B₂]) (fun _ m => m) (fun _ md => by
        simp only [List.mem_cons] at md
        rcases md with rfl | rfl | rfl | m0
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact False.elim (List.not_mem_nil m0))
      (.andR (.weaken (fun _ m => m) (fun _ md => by
          simp only [List.mem_cons] at md
          rcases md with rfl | rfl | m0
          · exact List.mem_cons_self
          · exact List.Mem.tail _ List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0)) h1.1)
        (.weaken (fun _ m => m) (fun _ md => by
          simp only [List.mem_cons] at md
          rcases md with rfl | rfl | m0
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact False.elim (List.not_mem_nil m0)) h2.1))))
  · refine .andL (.weaken (Γ₁ := .or B₁ B₂ :: A₁ :: A₂ :: Γ₀) (fun _ mg => by
        simp only [List.mem_cons] at mg
        rcases mg with rfl | rfl | rfl | m
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) (fun _ m => m)
      (.orL (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) (fun _ m => m) h1.2)
        (.weaken (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | rfl | m
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) (fun _ m => m) h2.2)))

private theorem v1_or_and_lem_contra {A₁ A₂ B₁ B₂ : SOForm} {Γ₀ : List SOForm}
    (h1 : V1SOProof Γ₀ [A₁, B₁] ∧ V1SOProof (A₁ :: B₁ :: Γ₀) [])
    (h2 : V1SOProof Γ₀ [A₂, B₂] ∧ V1SOProof (A₂ :: B₂ :: Γ₀) []) :
    V1SOProof Γ₀ [.or A₁ A₂, .and B₁ B₂] ∧
      V1SOProof (.or A₁ A₂ :: .and B₁ B₂ :: Γ₀) [] :=
  have h := v1_and_or_lem_contra
    ⟨v1_wSwapR h1.1, v1_wSwapL h1.2⟩ ⟨v1_wSwapR h2.1, v1_wSwapL h2.2⟩
  ⟨v1_wSwapR h.1, v1_wSwapL h.2⟩

private theorem v1_rsuvBussAux_lem_contra : ∀ {ctx : Nat} (φ : BussForm ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) (Γ₀ : List SOForm),
    0 < nB → (∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i) →
    V1SOProof Γ₀ [rsuvBussAux true sMap nB sB φ, rsuvBussAux false sMap nB sB φ] ∧
      V1SOProof (rsuvBussAux true sMap nB sB φ :: rsuvBussAux false sMap nB sB φ :: Γ₀) [] := by
  intro ctx φ
  induction φ with
  | bot =>
      intro _ _ _ Γ₀ _ _
      exact ⟨.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ md => md)
          (v1_s0_valid [] [.const false, .const true] fun _ _ _ =>
            ⟨.const true, List.Mem.tail _ List.mem_cons_self, rfl⟩),
        .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
              False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_0 (Γ := [.const false, .const true]) fun _ _ h =>
            Bool.noConfusion (h _ List.mem_cons_self))⟩
  | top =>
      intro _ _ _ Γ₀ _ _
      exact ⟨.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ md => md)
          (v1_s0_valid [] [.const true, .const false] fun _ _ _ =>
            ⟨.const true, List.mem_cons_self, rfl⟩),
        .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
              False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_0 (Γ := [.const true, .const false]) fun _ _ h =>
            Bool.noConfusion (h _ (List.Mem.tail _ List.mem_cons_self)))⟩
  | eq t₁ t₂ =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux]
      have hm1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      exact v1_rsuvAtom_lem_contra false t₁ t₂ sMap nB sB Γ₀ hp
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega)
        (fun i => by rcases hs i with h | h <;> omega)
  | le t₁ t₂ =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux]
      have hm1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      exact v1_rsuvAtom_lem_contra true t₁ t₂ sMap nB sB Γ₀ hp
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega)
        (fun i => by rcases hs i with h | h <;> omega)
  | neg φ ih =>
      intro sMap nB sB Γ₀ hp hs
      obtain ⟨h1, h2⟩ := ih sMap nB sB Γ₀ hp hs
      dsimp only [rsuvBussAux, Bool.not_true, Bool.not_false]
      exact ⟨v1_wSwapR h1, v1_wSwapL h2⟩
  | conj φ ψ ihφ ihψ =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs
      have hm1 := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hm2 := Nat.le_max_right (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      have hs2 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan ψ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      dsimp only [rsuvBussAux]; simp only [↓reduceIte, Bool.false_eq_true]
      exact v1_and_or_lem_contra (ihφ sMap nB sB Γ₀ hp hs1) (ihψ sMap nB sB Γ₀ hp hs2)
  | disj φ ψ ihφ ihψ =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs
      have hm1 := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hm2 := Nat.le_max_right (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      have hs2 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan ψ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      dsimp only [rsuvBussAux]; simp only [↓reduceIte, Bool.false_eq_true]
      exact v1_or_and_lem_contra (ihφ sMap nB sB Γ₀ hp hs1) (ihψ sMap nB sB Γ₀ hp hs2)
  | impl φ ψ ihφ ihψ =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs
      have hm1 := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hm2 := Nat.le_max_right (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hs1 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      have hs2 : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan ψ ≤ sMap i :=
        fun i => (hs i).elim Or.inl fun h => Or.inr (by omega)
      dsimp only [rsuvBussAux]; simp only [↓reduceIte, Bool.false_eq_true]
      have hφ := ihφ sMap nB sB Γ₀ hp hs1
      exact v1_or_and_lem_contra ⟨v1_wSwapR hφ.1, v1_wSwapL hφ.2⟩ (ihψ sMap nB sB Γ₀ hp hs2)
  | exB t φ ih =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux]
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hne1 : ∀ i, sMap i ≠ sB + 1 := fun i => by rcases hs i with h | h <;> omega
      have hf : ∀ p, hasFreeStrSO sB (rsuvBussAux p (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) = false :=
        fun p => hasFreeStrSO_rsuvBussAux φ p _ nB (sB + 2) sB fun j => by
          cases j using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i => dsimp only [Fin.cases_succ]; rcases hs i with h | h <;> omega
      refine v1_quantB_lem_contra t sMap nB sB _ _ Γ₀ (sB + 2 + rsuvStrSpan φ) hp
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega) (hf true) (hf false)
        (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2)
        (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2) ?_ ?_
      · intro X hX
        have hX_fl : sB + 2 + rsuvStrSpan φ < X := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX
        rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ true _ nB (sB + 2) (Or.inl (by omega)),
          renameFreeStrSO_rsuvBussAux (sB + 1) X φ false _ nB (sB + 2) (Or.inl (by omega))]
        have hfc : (fun j => if Fin.cases (sB + 1) sMap j = sB + 1 then X
            else Fin.cases (sB + 1) sMap j) = Fin.cases X sMap := by
          funext j; cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero, ↓reduceIte]
          | succ i => simp only [Fin.cases_succ, hne1 i, ↓reduceIte]
        rw [hfc]
        exact (ih (Fin.cases X sMap) nB (sB + 2) Γ₀ hp fun j => by
          cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))).1
      · intro X hX
        have hX_fl : sB + 2 + rsuvStrSpan φ < X := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX
        rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ true _ nB (sB + 2) (Or.inl (by omega)),
          renameFreeStrSO_rsuvBussAux (sB + 1) X φ false _ nB (sB + 2) (Or.inl (by omega))]
        have hfc : (fun j => if Fin.cases (sB + 1) sMap j = sB + 1 then X
            else Fin.cases (sB + 1) sMap j) = Fin.cases X sMap := by
          funext j; cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero, ↓reduceIte]
          | succ i => simp only [Fin.cases_succ, hne1 i, ↓reduceIte]
        rw [hfc]
        exact (ih (Fin.cases X sMap) nB (sB + 2) Γ₀ hp fun j => by
          cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))).2
  | allB t φ ih =>
      intro sMap nB sB Γ₀ hp hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux, Bool.not_true, Bool.not_false]
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hne1 : ∀ i, sMap i ≠ sB + 1 := fun i => by rcases hs i with h | h <;> omega
      have hf : ∀ p, hasFreeStrSO sB (rsuvBussAux p (Fin.cases (sB + 1) sMap) nB (sB + 2) φ) = false :=
        fun p => hasFreeStrSO_rsuvBussAux φ p _ nB (sB + 2) sB fun j => by
          cases j using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i => dsimp only [Fin.cases_succ]; rcases hs i with h | h <;> omega
      have hq := v1_quantB_lem_contra t sMap nB sB _ _ Γ₀ (sB + 2 + rsuvStrSpan φ) hp
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega) (hf false) (hf true)
        (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2)
        (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2)
        (fun X hX => by
          have hX_fl : sB + 2 + rsuvStrSpan φ < X := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX
          rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ false _ nB (sB + 2) (Or.inl (by omega)),
            renameFreeStrSO_rsuvBussAux (sB + 1) X φ true _ nB (sB + 2) (Or.inl (by omega))]
          have hfc : (fun j => if Fin.cases (sB + 1) sMap j = sB + 1 then X
              else Fin.cases (sB + 1) sMap j) = Fin.cases X sMap := by
            funext j; cases j using Fin.cases with
            | zero => simp only [Fin.cases_zero, ↓reduceIte]
            | succ i => simp only [Fin.cases_succ, hne1 i, ↓reduceIte]
          rw [hfc]
          exact v1_wSwapR (ih (Fin.cases X sMap) nB (sB + 2) Γ₀ hp fun j => by
            cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))).1)
        (fun X hX => by
          have hX_fl : sB + 2 + rsuvStrSpan φ < X := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX
          rw [renameFreeStrSO_rsuvBussAux (sB + 1) X φ false _ nB (sB + 2) (Or.inl (by omega)),
            renameFreeStrSO_rsuvBussAux (sB + 1) X φ true _ nB (sB + 2) (Or.inl (by omega))]
          have hfc : (fun j => if Fin.cases (sB + 1) sMap j = sB + 1 then X
              else Fin.cases (sB + 1) sMap j) = Fin.cases X sMap := by
            funext j; cases j using Fin.cases with
            | zero => simp only [Fin.cases_zero, ↓reduceIte]
            | succ i => simp only [Fin.cases_succ, hne1 i, ↓reduceIte]
          rw [hfc]
          exact v1_wSwapL (ih (Fin.cases X sMap) nB (sB + 2) Γ₀ hp fun j => by
            cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))).2)
      exact ⟨v1_wSwapR hq.1, v1_wSwapL hq.2⟩
  | exSharp t φ ih =>
      intro sMap nB sB Γ₀ _ hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux]
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hne2 : ∀ i, sMap i ≠ sB + 2 := fun i => by rcases hs i with h | h <;> omega
      have hf : ∀ p v (hv : v = sB ∨ v = sB + 1),
          hasFreeStrSO v (rsuvBussAux p (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
        fun p v hv => hasFreeStrSO_rsuvBussAux φ p _ (nB + 2) (sB + 3) v fun j => by
          cases j using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i => dsimp only [Fin.cases_succ]; rcases hs i with h | h <;> omega
      refine v1_quantSharp_lem_contra t sMap nB sB _ _ Γ₀ (sB + 3 + rsuvStrSpan φ)
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega)
        (hf true sB (Or.inl rfl)) (hf true (sB + 1) (Or.inr rfl))
        (hf false sB (Or.inl rfl)) (hf false (sB + 1) (Or.inr rfl))
        (hasFreeNumSO_rsuvBussAux _ true _ _ _ _) (hasFreeNumSO_rsuvBussAux _ true _ _ _ _)
        (hasFreeNumSO_rsuvBussAux _ false _ _ _ _) (hasFreeNumSO_rsuvBussAux _ false _ _ _ _) ?_ ?_
      · intro X₁ X₂ hX1 hX2
        have hX1_fl : sB + 3 + rsuvStrSpan φ < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
        have hX2_fl : sB + 3 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
        rw [renameFreeStrSO_rsuvBussAux (sB + 2) X₁ φ true _ (nB + 2) (sB + 3) (Or.inl (by omega)),
          renameFreeStrSO_rsuvBussAux (sB + 2) X₂ φ false _ (nB + 2) (sB + 3) (Or.inl (by omega))]
        have hfc : ∀ X, (fun j => if Fin.cases (sB + 2) sMap j = sB + 2 then X
            else Fin.cases (sB + 2) sMap j) = Fin.cases X sMap := fun X => by
          funext j; cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero, ↓reduceIte]
          | succ i => simp only [Fin.cases_succ, hne2 i, ↓reduceIte]
        rw [hfc X₁, hfc X₂]
        have hs1 : ∀ j, Fin.cases X₁ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₁ sMap j :=
          fun j => by cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
        have hs2 : ∀ j, Fin.cases X₂ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₂ sMap j :=
          fun j => by cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
        have hlem1 := (ih (Fin.cases X₁ sMap) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
          (by omega) hs1).1
        have hcong := (v1_rsuvBussAux_strCongr φ false (Fin.cases X₁ sMap) (Fin.cases X₂ sMap)
          (nB + 2) (sB + 3) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
          (by omega) (by omega) hs1 hs2 fun j => by
          cases j using Fin.cases with
          | zero => exact .ax List.mem_cons_self List.mem_cons_self
          | succ i =>
              exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
                (v1_s0_1 (Γ := []) (d := binEqForm (sMap i) (sMap i) 0) fun _ _ _ => by
                  simp only [sat_binEqForm, decide_eq_true_eq])).1
        exact v1_wSwapR (v1_cut1R (A := rsuvBussAux false (Fin.cases X₁ sMap) (nB + 2) (sB + 3) φ)
          (v1_wSwapR hlem1) hcong)
      · intro X₁ X₂ hX1 hX2
        have hX1_fl : sB + 3 + rsuvStrSpan φ < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
        have hX2_fl : sB + 3 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
        rw [renameFreeStrSO_rsuvBussAux (sB + 2) X₁ φ true _ (nB + 2) (sB + 3) (Or.inl (by omega)),
          renameFreeStrSO_rsuvBussAux (sB + 2) X₂ φ false _ (nB + 2) (sB + 3) (Or.inl (by omega))]
        have hfc : ∀ X, (fun j => if Fin.cases (sB + 2) sMap j = sB + 2 then X
            else Fin.cases (sB + 2) sMap j) = Fin.cases X sMap := fun X => by
          funext j; cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero, ↓reduceIte]
          | succ i => simp only [Fin.cases_succ, hne2 i, ↓reduceIte]
        rw [hfc X₁, hfc X₂]
        have hs1 : ∀ j, Fin.cases X₁ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₁ sMap j :=
          fun j => by cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
        have hs2 : ∀ j, Fin.cases X₂ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₂ sMap j :=
          fun j => by cases j using Fin.cases with
          | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
          | succ i => dsimp only [Fin.cases_succ]
                      exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
        have hct1 := (ih (Fin.cases X₁ sMap) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
          (by omega) hs1).2
        have hcong := (v1_rsuvBussAux_strCongr φ false (Fin.cases X₁ sMap) (Fin.cases X₂ sMap)
          (nB + 2) (sB + 3) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
          (by omega) (by omega) hs1 hs2 fun j => by
          cases j using Fin.cases with
          | zero => exact .ax List.mem_cons_self List.mem_cons_self
          | succ i =>
              exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
                (v1_s0_1 (Γ := []) (d := binEqForm (sMap i) (sMap i) 0) fun _ _ _ => by
                  simp only [sat_binEqForm, decide_eq_true_eq])).2
        refine v1_cut1L (rsuvBussAux false (Fin.cases X₁ sMap) (nB + 2) (sB + 3) φ)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
              (· ▸ List.Mem.tail _ List.mem_cons_self) fun m => List.Mem.tail _ (List.Mem.tail _ m))
            (fun _ m => m) hcong)
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
              (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
                (· ▸ List.mem_cons_self) fun m2 => (List.mem_cons.mp m2).elim
                  (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) fun m =>
                    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))))
            (fun _ m => m) hct1)
  | allSharp t φ ih =>
      intro sMap nB sB Γ₀ _ hs
      dsimp only [rsuvStrSpan] at hs; dsimp only [rsuvBussAux, Bool.not_true, Bool.not_false]
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hne2 : ∀ i, sMap i ≠ sB + 2 := fun i => by rcases hs i with h | h <;> omega
      have hf : ∀ p v (hv : v = sB ∨ v = sB + 1),
          hasFreeStrSO v (rsuvBussAux p (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) φ) = false :=
        fun p v hv => hasFreeStrSO_rsuvBussAux φ p _ (nB + 2) (sB + 3) v fun j => by
          cases j using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i => dsimp only [Fin.cases_succ]; rcases hs i with h | h <;> omega
      have hq := v1_quantSharp_lem_contra t sMap nB sB _ _ Γ₀ (sB + 3 + rsuvStrSpan φ)
        (fun i => (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        (fun i => by rcases hs i with h | h <;> omega)
        (hf false sB (Or.inl rfl)) (hf false (sB + 1) (Or.inr rfl))
        (hf true sB (Or.inl rfl)) (hf true (sB + 1) (Or.inr rfl))
        (hasFreeNumSO_rsuvBussAux _ false _ _ _ _) (hasFreeNumSO_rsuvBussAux _ false _ _ _ _)
        (hasFreeNumSO_rsuvBussAux _ true _ _ _ _) (hasFreeNumSO_rsuvBussAux _ true _ _ _ _)
        (fun X₁ X₂ hX1 hX2 => by
          have hX1_fl : sB + 3 + rsuvStrSpan φ < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
          have hX2_fl : sB + 3 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
          rw [renameFreeStrSO_rsuvBussAux (sB + 2) X₁ φ false _ (nB + 2) (sB + 3) (Or.inl (by omega)),
            renameFreeStrSO_rsuvBussAux (sB + 2) X₂ φ true _ (nB + 2) (sB + 3) (Or.inl (by omega))]
          have hfc : ∀ X, (fun j => if Fin.cases (sB + 2) sMap j = sB + 2 then X
              else Fin.cases (sB + 2) sMap j) = Fin.cases X sMap := fun X => by
            funext j; cases j using Fin.cases with
            | zero => simp only [Fin.cases_zero, ↓reduceIte]
            | succ i => simp only [Fin.cases_succ, hne2 i, ↓reduceIte]
          rw [hfc X₁, hfc X₂]
          have hs1 : ∀ j, Fin.cases X₁ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₁ sMap j :=
            fun j => by cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
          have hs2 : ∀ j, Fin.cases X₂ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₂ sMap j :=
            fun j => by cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
          have hlem1 := (ih (Fin.cases X₁ sMap) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
            (by omega) hs1).1
          have hcong := (v1_rsuvBussAux_strCongr φ true (Fin.cases X₁ sMap) (Fin.cases X₂ sMap)
            (nB + 2) (sB + 3) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
            (by omega) (by omega) hs1 hs2 fun j => by
            cases j using Fin.cases with
            | zero => exact .ax List.mem_cons_self List.mem_cons_self
            | succ i =>
                exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
                  (v1_s0_1 (Γ := []) (d := binEqForm (sMap i) (sMap i) 0) fun _ _ _ => by
                    simp only [sat_binEqForm, decide_eq_true_eq])).1
          exact v1_wSwapR (v1_cut1R (A := rsuvBussAux true (Fin.cases X₁ sMap) (nB + 2) (sB + 3) φ)
            hlem1 hcong))
        (fun X₁ X₂ hX1 hX2 => by
          have hX1_fl : sB + 3 + rsuvStrSpan φ < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
          have hX2_fl : sB + 3 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
          rw [renameFreeStrSO_rsuvBussAux (sB + 2) X₁ φ false _ (nB + 2) (sB + 3) (Or.inl (by omega)),
            renameFreeStrSO_rsuvBussAux (sB + 2) X₂ φ true _ (nB + 2) (sB + 3) (Or.inl (by omega))]
          have hfc : ∀ X, (fun j => if Fin.cases (sB + 2) sMap j = sB + 2 then X
              else Fin.cases (sB + 2) sMap j) = Fin.cases X sMap := fun X => by
            funext j; cases j using Fin.cases with
            | zero => simp only [Fin.cases_zero, ↓reduceIte]
            | succ i => simp only [Fin.cases_succ, hne2 i, ↓reduceIte]
          rw [hfc X₁, hfc X₂]
          have hs1 : ∀ j, Fin.cases X₁ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₁ sMap j :=
            fun j => by cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
          have hs2 : ∀ j, Fin.cases X₂ sMap j < sB + 3 ∨ sB + 3 + rsuvStrSpan φ ≤ Fin.cases X₂ sMap j :=
            fun j => by cases j using Fin.cases with
            | zero => exact Or.inr (by dsimp only [Fin.cases_zero]; omega)
            | succ i => dsimp only [Fin.cases_succ]
                        exact (hs i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
          have hct1 := (ih (Fin.cases X₁ sMap) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
            (by omega) hs1).2
          have hcong := (v1_rsuvBussAux_strCongr φ true (Fin.cases X₁ sMap) (Fin.cases X₂ sMap)
            (nB + 2) (sB + 3) (nB + 2) (sB + 3) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
            (by omega) (by omega) hs1 hs2 fun j => by
            cases j using Fin.cases with
            | zero => exact .ax List.mem_cons_self List.mem_cons_self
            | succ i =>
                exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
                  (v1_s0_1 (Γ := []) (d := binEqForm (sMap i) (sMap i) 0) fun _ _ _ => by
                    simp only [sat_binEqForm, decide_eq_true_eq])).2
          refine v1_cut1L (rsuvBussAux true (Fin.cases X₁ sMap) (nB + 2) (sB + 3) φ)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
                (· ▸ List.Mem.tail _ List.mem_cons_self) fun m => List.Mem.tail _ (List.Mem.tail _ m))
              (fun _ m => m) hcong)
            (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
                (· ▸ List.mem_cons_self) fun m1 => (List.mem_cons.mp m1).elim
                  (· ▸ List.Mem.tail _ List.mem_cons_self) fun m2 => (List.mem_cons.mp m2).elim
                    (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) fun m =>
                      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))))
              (fun _ m => m) hct1))
      exact ⟨v1_wSwapR hq.1, v1_wSwapL hq.2⟩

/-- Syntactic law of excluded middle `Γ₀ ⊢ [rsuvBussAux true ... φ, rsuvBussAux false ... φ]` in `V¹`. -/
theorem v1_rsuvBussAux_lem {ctx : Nat} (φ : BussForm ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) (Γ₀ : List SOForm)
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i) :
    V1SOProof Γ₀ [rsuvBussAux true sMap nB sB φ, rsuvBussAux false sMap nB sB φ] :=
  (v1_rsuvBussAux_lem_contra φ sMap nB sB Γ₀ hp hs).1

/-- Syntactic contradiction `rsuvBussAux true ... φ, rsuvBussAux false ... φ, Γ₀ ⊢ []` in `V¹`. -/
theorem v1_rsuvBussAux_contra {ctx : Nat} (φ : BussForm ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) (Γ₀ : List SOForm)
    (hp : 0 < nB) (hs : ∀ i, sMap i < sB ∨ sB + rsuvStrSpan φ ≤ sMap i) :
    V1SOProof (rsuvBussAux true sMap nB sB φ :: rsuvBussAux false sMap nB sB φ :: Γ₀) [] :=
  (v1_rsuvBussAux_lem_contra φ sMap nB sB Γ₀ hp hs).2

/-! ## Section 2: Counter Tables, Binary Successor/Bit-Length, Truncation, & `PIND` Infrastructure -/

private theorem updateEnv_self_str (σ : Nat → Word) (C : Nat) : updateEnv σ C (σ C) = σ :=
  funext fun x => by
    dsimp only [updateEnv]
    split_ifs with h
    · subst h; rfl
    · rfl

private theorem counterTable_lookup_of_sat {ρ : Nat → Nat} {σ : Nat → Word} {C Z nC : Nat}
    (hZC : Z ≠ C)
    (hlen : (σ C).length = ((σ Z).length + 1 + 1) * ((σ Z).length + 1))
    (hsat : satSigmaB0 ρ σ (isCounterTableForm C Z nC) = true) :
    ∀ r ≤ (σ Z).length + 1, ∀ j < (σ Z).length + 1,
      OracleCircuit.lookup (σ C) (r * ((σ Z).length + 1) + j) = r.testBit j :=
  (counterTableWord_spec ρ σ C Z nC hZC).2.2 (σ C) hlen (by rwa [updateEnv_self_str])

private theorem updateEnv_comm_s2 (ρ : Nat → Nat) (x y a b : Nat) (hxy : x ≠ y) :
    updateEnv (updateEnv ρ x a) y b = updateEnv (updateEnv ρ y b) x a :=
  funext fun z => by
    dsimp only [updateEnv]
    split_ifs with h1 h2 h3
    · subst h1; subst h2; exact absurd rfl hxy
    · rfl
    · rfl
    · rfl

private theorem evalLen_updateNum_unused_s2 (v : Nat) (ρ : Nat → Nat) (σl : Nat → Nat)
    {x : Nat} {t : NumTerm} (ht : t.maxVar < x) :
    NumTerm.evalLen (updateEnv ρ x v) σl t = NumTerm.evalLen ρ σl t := by
  induction t with
  | var y =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [NumTerm.evalLen]
      exact updateEnv_ne ρ v (Nat.ne_of_lt ht)
  | zero | one | len _ => rfl
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [NumTerm.evalLen]
      rw [ih1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht),
        ih2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht)]

private theorem eval_updateNum_unused_s2 (v : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {x : Nat} {t : NumTerm} (ht : t.maxVar < x) :
    NumTerm.eval (updateEnv ρ x v) σ t = NumTerm.eval ρ σ t :=
  evalLen_updateNum_unused_s2 v ρ (fun X => (σ X).length) ht

private theorem satSigmaB0_update_unused_num_s2 (v : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    {x : Nat} {θ : SigmaB0Form} (ht : θ.maxVar < x) :
    satSigmaB0 (updateEnv ρ x v) σ θ = satSigmaB0 ρ σ θ := by
  induction θ generalizing ρ with
  | eq t1 t2 | le t1 t2 | lt t1 t2 =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        eval_updateNum_unused_s2 v ρ σ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht),
        eval_updateNum_unused_s2 v ρ σ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht)]
  | mem t Y =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]
      rw [eval_updateNum_unused_s2 v ρ σ ht]
  | const _ => rfl
  | neg φ ih =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]; rw [ih ρ ht]
  | and φ1 φ2 ih1 ih2 | or φ1 φ2 ih1 ih2 =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]
      rw [ih1 ρ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht),
        ih2 ρ (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht)]
  | bAll z b φ ih =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]
      rw [eval_updateNum_unused_s2 v ρ σ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht))]
      congr 1; funext k
      have hzx : z ≠ x := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht)
      rw [updateEnv_comm_s2 ρ x z v k (Ne.symm hzx)]
      exact ih (updateEnv ρ z k) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht))
  | bEx z b φ ih =>
      dsimp only [SigmaB0Form.maxVar] at ht
      dsimp only [satSigmaB0]
      rw [eval_updateNum_unused_s2 v ρ σ (Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht))]
      congr 1; funext k
      have hzx : z ≠ x := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) ht)
      rw [updateEnv_comm_s2 ρ x z v k (Ne.symm hzx)]
      exact ih (updateEnv ρ z k) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) ht))

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem nat_lt_two_pow_sub_one (k : Nat) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · rw [Nat.add_sub_cancel]
    rcases m with _ | m'
    · decide
    · have h := lt_two_pow (m' + 1)
      rw [Nat.pow_succ]; omega

/-- `Σ^B_0` formula asserting `binWordToNat (σ U) = tJ.eval ρ σ` via row `tJ` of counter table `C`
of row width `tL`. -/
def rowEqBinForm (U C : Nat) (tL tJ : NumTerm) (nB : Nat) : SigmaB0Form :=
  .bAll nB (.add (.len U) tL)
    (.iff (.mem (.var nB) U)
      (.and (.lt (.var nB) tL) (.mem (.add (.mul tJ tL) (.var nB)) C)))

private theorem maxVar_rowEqBinForm_le (U C : Nat) (tL tJ : NumTerm) (nB : Nat) :
    (rowEqBinForm U C tL tJ nB).maxVar ≤ max nB (max tL.maxVar tJ.maxVar) := by
  dsimp [rowEqBinForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

/-- Exact semantic evaluation of `rowEqBinForm U C tL tJ nB` against a counter table `C`. -/
theorem sat_rowEqBinForm {ρ : Nat → Nat} {σ : Nat → Word} {U C nB : Nat} {tL tJ : NumTerm}
    (htL : tL.maxVar < nB)
    (htJ : ∀ a, NumTerm.evalLen (updateEnv ρ nB a) (fun X => (σ X).length) tJ = tJ.eval ρ σ)
    (hj_le : tJ.eval ρ σ ≤ tL.eval ρ σ)
    (hC : ∀ r ≤ tL.eval ρ σ, ∀ i < tL.eval ρ σ,
      OracleCircuit.lookup (σ C) (r * tL.eval ρ σ + i) = r.testBit i) :
    satSigmaB0 ρ σ (rowEqBinForm U C tL tJ nB) =
      decide (binWordToNat (σ U) = tJ.eval ρ σ) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  let L := tL.eval ρ σ
  let J := tJ.eval ρ σ
  let N := (σ U).length + L
  have hL_pow : L < 2 ^ L := lt_two_pow L
  have hb_lt_L : J < 2 ^ L := Nat.lt_of_le_of_lt hj_le hL_pow
  dsimp only [rowEqBinForm]
  simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq; intro i
    rcases Nat.lt_or_ge i N with hiN | hiN
    · have hi := hall i hiN
      rw [evalLen_updateNum_unused_s2 i _ _ htL, htJ i] at hi
      rw [testBit_binWordToNat]
      rcases Nat.lt_or_ge i L with hiL | hiL
      · rw [hi, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨_, h⟩ => (hC J hj_le i hiL).symm.trans h, fun h => ⟨hiL, (hC J hj_le i hiL).trans h⟩⟩
      · have hU_false : OracleCircuit.lookup (σ U) i = false := by
          cases hlu : OracleCircuit.lookup (σ U) i with
          | false => rfl
          | true =>
              rw [hlu] at hi
              have hbad := (Bool.and_eq_true _ _).mp hi.symm
              rw [decide_eq_true_eq] at hbad
              exact absurd hbad.1 (Nat.not_lt.mpr hiL)
        have hJ_false : (NumTerm.evalLen ρ (fun X => (σ X).length) tJ).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb_lt_L (Nat.pow_le_pow_right (by decide) hiL))
        rw [hU_false, hJ_false]
    · have hiL : L ≤ i := Nat.le_trans (Nat.le_add_left _ _) hiN
      have hJ_false : (NumTerm.evalLen ρ (fun X => (σ X).length) tJ).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb_lt_L (Nat.pow_le_pow_right (by decide) hiL))
      have hU_false : (binWordToNat (σ U)).testBit i = false := by
        rw [testBit_binWordToNat]
        unfold OracleCircuit.lookup
        rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_add_right _ _) hiN)]; rfl
      rw [hU_false, hJ_false]
  · intro heq i _
    rw [evalLen_updateNum_unused_s2 i _ _ htL, htJ i]
    have hbit := congrArg (fun n => n.testBit i) heq
    rw [testBit_binWordToNat] at hbit
    change OracleCircuit.lookup (σ U) i = J.testBit i at hbit
    rcases Nat.lt_or_ge i L with hiL | hiL
    · rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨hiL, (hC J hj_le i hiL).trans (hbit.symm.trans h)⟩,
        fun ⟨_, h⟩ => hbit.trans ((hC J hj_le i hiL).symm.trans h)⟩
    · have hJ_false : J.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb_lt_L (Nat.pow_le_pow_right (by decide) hiL))
      change J.testBit i = false at hJ_false
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => by rw [hbit, hJ_false] at h; exact Bool.noConfusion h,
        fun ⟨hlt, _⟩ => absurd hlt (Nat.not_lt.mpr hiL)⟩

/-- `Σ^B_0` formula asserting `binWordToNat (σ U) ≤ tJ.eval ρ σ` via row `tJ` of counter table `C`
of row width `tL`. -/
def rowLeBinForm (U C : Nat) (tL tJ : NumTerm) (nB : Nat) : SigmaB0Form :=
  .or (rowEqBinForm U C tL tJ nB)
    (.bEx nB (.add (.len U) tL)
      (.and
        (.and (.neg (.mem (.var nB) U))
          (.and (.lt (.var nB) tL) (.mem (.add (.mul tJ tL) (.var nB)) C)))
        (.bAll (nB + 1) (.add (.len U) tL)
          (.imp (.lt (.var nB) (.var (nB + 1)))
            (.iff (.mem (.var (nB + 1)) U)
              (.and (.lt (.var (nB + 1)) tL) (.mem (.add (.mul tJ tL) (.var (nB + 1))) C)))))))

/-- Exact semantic evaluation of `rowLeBinForm U C tL tJ nB` against a counter table `C`. -/
theorem sat_rowLeBinForm {ρ : Nat → Nat} {σ : Nat → Word} {U C nB : Nat} {tL tJ : NumTerm}
    (htL : tL.maxVar < nB)
    (htJ1 : ∀ a, NumTerm.evalLen (updateEnv ρ nB a) (fun X => (σ X).length) tJ = tJ.eval ρ σ)
    (htJ2 : ∀ a b, NumTerm.evalLen (updateEnv (updateEnv ρ nB a) (nB + 1) b) (fun X => (σ X).length) tJ =
      tJ.eval ρ σ)
    (hj_le : tJ.eval ρ σ ≤ tL.eval ρ σ)
    (hC : ∀ r ≤ tL.eval ρ σ, ∀ i < tL.eval ρ σ,
      OracleCircuit.lookup (σ C) (r * tL.eval ρ σ + i) = r.testBit i) :
    satSigmaB0 ρ σ (rowLeBinForm U C tL tJ nB) =
      decide (binWordToNat (σ U) ≤ tJ.eval ρ σ) := by
  apply Bool.eq_iff_iff.mpr
  let L := tL.eval ρ σ
  let J := tJ.eval ρ σ
  let N := (σ U).length + L
  have hL_pow : L < 2 ^ L := lt_two_pow L
  have ha : binWordToNat (σ U) < 2 ^ N :=
    Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hb : J < 2 ^ N :=
    Nat.lt_of_le_of_lt hj_le (Nat.lt_of_lt_of_le hL_pow (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  rw [decide_eq_true_eq, le_iff_eq_or_msb_diff N _ _ ha hb]
  dsimp only [rowLeBinForm]
  rw [satSigmaB0, Bool.or_eq_true, sat_rowEqBinForm htL htJ1 hj_le hC, decide_eq_true_eq]
  refine or_congr Iff.rfl ?_
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, satSigmaB0_imp, satSigmaB0_iff, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  apply exists_congr; intro k
  have hk_ne : nB ≠ nB + 1 := by omega
  have hfL1 : NumTerm.evalLen (updateEnv ρ nB k) (fun X => (σ X).length) tL = L :=
    evalLen_updateNum_unused_s2 k _ _ htL
  have hfJ1 : NumTerm.evalLen (updateEnv ρ nB k) (fun X => (σ X).length) tJ = J :=
    htJ1 k
  have hfL2 : ∀ j, NumTerm.evalLen (updateEnv (updateEnv ρ nB k) (nB + 1) j) (fun X => (σ X).length) tL = L :=
    fun j => (evalLen_updateNum_unused_s2 j _ _ (Nat.lt_succ_of_lt htL)).trans hfL1
  have hfJ2 : ∀ j, NumTerm.evalLen (updateEnv (updateEnv ρ nB k) (nB + 1) j) (fun X => (σ X).length) tJ = J :=
    fun j => htJ2 k j
  rw [hfL1, hfJ1]
  have hbit_J : ∀ i, (i < L ∧ OracleCircuit.lookup (σ C) (J * L + i) = true) ↔ J.testBit i = true := fun i =>
    ⟨fun ⟨hiL, hc⟩ => (hC J hj_le i hiL).symm.trans hc, fun hb' => by
      have hiL : i < L := Nat.lt_of_not_ge fun hge => by
        have := Nat.testBit_lt_two_pow
          (Nat.lt_of_le_of_lt hj_le (Nat.lt_of_lt_of_le hL_pow (Nat.pow_le_pow_right (by decide) hge)))
        rw [this] at hb'; exact Bool.noConfusion hb'
      exact ⟨hiL, (hC J hj_le i hiL).trans hb'⟩⟩
  constructor
  · rintro ⟨hk, ⟨h0, hL, hc⟩, hj⟩
    have hk_false : (binWordToNat (σ U)).testBit k = false := by rw [testBit_binWordToNat]; exact h0
    have hJk : J.testBit k = true := (hbit_J k).mp ⟨hL, hc⟩
    refine ⟨hk, hk_false, hJk, fun j hjN hkj => ?_⟩
    have h := hj j hjN
    rw [hfL2 j, hfJ2 j, updateEnv_ne _ _ hk_ne, updateEnv_same] at h
    rcases h with hnot | heq
    · rw [decide_eq_false_iff_not] at hnot; exact absurd hkj hnot
    · rw [testBit_binWordToNat, heq, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq]
      exact hbit_J j
  · rintro ⟨hk, h0, h1, hj⟩
    have ⟨hkL, hCk⟩ := (hbit_J k).mpr h1
    have hUk : OracleCircuit.lookup (σ U) k = false := by rwa [← testBit_binWordToNat]
    refine ⟨hk, ⟨hUk, hkL, hCk⟩, fun j hjN => ?_⟩
    rw [hfL2 j, hfJ2 j, updateEnv_ne _ _ hk_ne, updateEnv_same]
    rcases Nat.lt_or_ge k j with hkj | hge
    · right; rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, ← testBit_binWordToNat]
      have heq := hj j hjN hkj
      exact ⟨fun hu => (hbit_J j).mpr (heq ▸ hu), fun hC => heq.symm ▸ (hbit_J j).mp hC⟩
    · exact Or.inl (decide_eq_false (Nat.not_lt.mpr hge))

private theorem v1_nat_of_binLe_base {U C Z nJ nB nC xInd : Nat}
    (hZC : Z ≠ C) (hnB_lt : 0 < nB) (hnJB : nJ + 2 ≤ nB) (hx_gt : nB + 2 < xInd) :
    let tL := NumTerm.add (.len Z) .one
    V1SOProof
      [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC)]
      [substNumSO xInd .zero
        (.or (.s0 (.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))))
          (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C tL (.var nJ) nB))))] := by
  intro tL
  have hnB_x_ne : nB ≠ xInd := Nat.ne_of_lt (by omega)
  have hnB1_x_ne : nB + 1 ≠ xInd := Nat.ne_of_lt (by omega)
  have hnJ_x_ne : nJ ≠ xInd := Nat.ne_of_lt (by omega)
  have hnJ_nB_ne : nJ ≠ nB := Nat.ne_of_lt (by omega)
  have htL_lt_nB : tL.maxVar < nB := by dsimp only [tL, NumTerm.maxVar]; exact hnB_lt
  have hmaxEq : (rowEqBinForm U C tL (.var nJ) nB).maxVar < xInd :=
    Nat.lt_of_le_of_lt (maxVar_rowEqBinForm_le U C tL (.var nJ) nB)
      (by
        dsimp only [NumTerm.maxVar] at htL_lt_nB ⊢
        exact Nat.max_lt.mpr ⟨by omega, Nat.max_lt.mpr ⟨by omega, by omega⟩⟩)
  have hvalid := v1_s0_valid
    [.eq (.len C) (.mul (.add tL .one) tL), isCounterTableForm C Z nC]
    [(SigmaB0Form.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd .zero,
     ((rowEqBinForm U C tL (.var nJ) nB).substNum xInd .zero).substNum nJ .zero]
    fun ρ σ hall => by
    have hlC : (σ C).length = ((σ Z).length + 1 + 1) * ((σ Z).length + 1) :=
      of_decide_eq_true (hall _ List.mem_cons_self)
    have hct := hall _ (List.Mem.tail _ List.mem_cons_self)
    have htbl := counterTable_lookup_of_sat hZC hlC hct
    by_cases h0 : binWordToNat (σ U) = 0
    · refine ⟨_, List.Mem.tail _ List.mem_cons_self, ?_⟩
      rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_update_unused_num_s2 _ _ _ hmaxEq,
        sat_rowEqBinForm htL_lt_nB
          (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ hnJ_nB_ne])
          (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact Nat.zero_le _)
          (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)]
      apply decide_eq_true
      dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact h0
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0_substNum]; dsimp [satSigmaB0]; rw [Bool.not_eq_true']
      have hzero : NumTerm.eval ρ σ .zero = 0 := rfl
      rw [hzero]
      have hfalse : satSigmaB0 (updateEnv ρ xInd 0) σ (rowLeBinForm U C tL (.var xInd) nB) = false := by
        rw [sat_rowLeBinForm htL_lt_nB
          (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
          (fun _ _ => by
            dsimp [NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (Ne.symm hnB1_x_ne), updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
          (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact Nat.zero_le _)
          (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)]
        apply decide_eq_false
        dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]
        exact Nat.not_le_of_gt (Nat.pos_of_ne_zero h0)
      rw [hfalse, Bool.and_false]
  dsimp only [substNumSO]; simp only [hnJ_x_ne, ↓reduceIte, NumTerm.substNum, eq_self]
  refine .orR (v1_wSwapR ?_)
  have hlt0 : V1SOProof
      [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC)]
      [.s0 (.lt .zero (.add .zero .one)),
       .s0 ((SigmaB0Form.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd .zero)] :=
    .weaken (Γ₁ := []) (fun _ m => False.elim (List.not_mem_nil m))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (v1_s0_1 (Γ := []) (d := .lt .zero (.add .zero .one)) fun _ _ _ => rfl)
  refine .bExR .zero rfl hlt0 ?_
  exact .weaken (Γ₁ := [.eq (.len C) (.mul (.add tL .one) tL), isCounterTableForm C Z nC].map SOForm.s0)
    (fun _ mg => by
      simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
      rcases mg with rfl | rfl | m0
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact False.elim (List.not_mem_nil m0))
    (fun _ md => by
      simp only [List.map_cons, List.map_nil, List.mem_cons] at md
      rcases md with rfl | rfl | m0
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact False.elim (List.not_mem_nil m0)) hvalid

private theorem v1_nat_of_binLe_step {U C Z nJ nB nC xInd yInd : Nat}
    (hZC : Z ≠ C) (hnB_lt : 0 < nB) (hnJB : nJ + 2 ≤ nB) (hx_gt : nB + 2 < xInd) (_ : xInd < yInd) :
    let tL := NumTerm.add (.len Z) .one
    let Φ : SOForm :=
      .or (.s0 (.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))))
        (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C tL (.var nJ) nB)))
    V1SOProof
      (substNumSO xInd (.var yInd) Φ ::
        [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC)])
      [substNumSO xInd (.add (.var yInd) .one) Φ] := by
  intro tL Φ
  have hnB_x_ne : nB ≠ xInd := Nat.ne_of_lt (by omega)
  have hnB1_x_ne : nB + 1 ≠ xInd := Nat.ne_of_lt (by omega)
  have hnJ_x_ne : nJ ≠ xInd := Nat.ne_of_lt (by omega)
  have hnJ_nB_ne : nJ ≠ nB := Nat.ne_of_lt (by omega)
  have htL_lt_nB : tL.maxVar < nB := by dsimp only [tL, NumTerm.maxVar]; exact hnB_lt
  have htL_lt_x : tL.maxVar < xInd := Nat.lt_trans htL_lt_nB (by omega)
  have hnB_x : nB < xInd := by omega
  have hx_nJ : nJ < xInd := by omega
  have hmaxEq : (rowEqBinForm U C tL (.var nJ) nB).maxVar < xInd :=
    Nat.lt_of_le_of_lt (maxVar_rowEqBinForm_le U C tL (.var nJ) nB)
      (Nat.max_lt.mpr ⟨hnB_x, Nat.max_lt.mpr ⟨htL_lt_x, hx_nJ⟩⟩)
  have hsp := v1_s0_valid [.eq (.len C) (.mul (.add tL .one) tL), isCounterTableForm C Z nC]
    [(SigmaB0Form.neg (.and (.le (.var xInd) tL)
        (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd (.add (.var yInd) .one),
     SigmaB0Form.and ((SigmaB0Form.le (.var xInd) tL).substNum xInd (.var yInd))
       ((rowLeBinForm U C tL (.var xInd) nB).substNum xInd (.var yInd)),
     ((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.add (.var yInd) .one)).substNum nJ (.add (.var yInd) .one)]
    fun ρ σ hall => by
    have hlC : (σ C).length = ((σ Z).length + 1 + 1) * ((σ Z).length + 1) :=
      of_decide_eq_true (hall _ List.mem_cons_self)
    have hct := hall _ (List.Mem.tail _ List.mem_cons_self)
    have htbl := counterTable_lookup_of_sat hZC hlC hct
    by_cases hbound : ρ yInd + 1 ≤ (σ Z).length + 1
    · by_cases hle1 : binWordToNat (σ U) ≤ ρ yInd + 1
      · rcases Nat.eq_or_lt_of_le hle1 with heq1 | hlt1
        · refine ⟨_, List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self), ?_⟩
          rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_update_unused_num_s2 _ _ _ hmaxEq,
            sat_rowEqBinForm htL_lt_nB
              (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ hnJ_nB_ne])
              (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact hbound)
              (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)]
          apply decide_eq_true
          dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact heq1
        · refine ⟨_, List.Mem.tail _ List.mem_cons_self, ?_⟩
          rw [satSigmaB0, Bool.and_eq_true, satSigmaB0_substNum, satSigmaB0_substNum]
          have hle_y : ρ yInd ≤ (σ Z).length + 1 := Nat.le_trans (Nat.le_succ _) hbound
          have hbu_y : binWordToNat (σ U) ≤ ρ yInd := Nat.le_of_lt_succ hlt1
          constructor
          · dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, tL]
            apply decide_eq_true; rw [updateEnv_same]; exact hle_y
          · rw [sat_rowLeBinForm htL_lt_nB
              (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
              (fun _ _ => by
                dsimp [NumTerm.eval, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (Ne.symm hnB1_x_ne), updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
              (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact hle_y)
              (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)]
            apply decide_eq_true; dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact hbu_y
      · refine ⟨_, List.mem_cons_self, ?_⟩
        rw [satSigmaB0_substNum]; dsimp [satSigmaB0]; rw [Bool.not_eq_true']
        have hy1 : NumTerm.eval ρ σ (.add (.var yInd) .one) = ρ yInd + 1 := rfl
        rw [hy1]
        have hfalse : satSigmaB0 (updateEnv ρ xInd (ρ yInd + 1)) σ (rowLeBinForm U C tL (.var xInd) nB) = false := by
          rw [sat_rowLeBinForm htL_lt_nB
            (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
            (fun _ _ => by
              dsimp [NumTerm.eval, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (Ne.symm hnB1_x_ne), updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
            (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact hbound)
            (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)]
          apply decide_eq_false; dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; exact hle1
        rw [hfalse, Bool.and_false]
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [satSigmaB0_substNum]; dsimp [satSigmaB0]; rw [Bool.not_eq_true']
      have hy1 : NumTerm.eval ρ σ (.add (.var yInd) .one) = ρ yInd + 1 := rfl
      rw [hy1]
      have hfalse : decide (NumTerm.eval (updateEnv ρ xInd (ρ yInd + 1)) σ (.var xInd) ≤
          NumTerm.eval (updateEnv ρ xInd (ρ yInd + 1)) σ tL) = false := by
        dsimp [NumTerm.eval, NumTerm.evalLen, tL]
        apply decide_eq_false; rw [updateEnv_same]; exact hbound
      rw [hfalse, Bool.false_and]
  dsimp only [Φ, substNumSO]
  simp only [hnJ_x_ne, ↓reduceIte, NumTerm.substNum, eq_self]
  refine .orR (v1_wSwapR ?_)
  refine .orL ?_ ?_
  · refine .cut (.s0 (.and ((SigmaB0Form.le (.var xInd) tL).substNum xInd (.var yInd))
        ((rowLeBinForm U C tL (.var xInd) nB).substNum xInd (.var yInd)))) ?_ ?_
    · have hlt_y1 : V1SOProof [] [.s0 (.lt (.add (.var yInd) .one) (.add (.add (.var yInd) .one) .one))] :=
        v1_s0_1 (Γ := []) (d := .lt (.add (.var yInd) .one) (.add (.add (.var yInd) .one) .one))
          fun _ _ _ => by dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_self _)
      refine v1_wSwapR (.bExR (.add (.var yInd) .one) rfl
        (.weaken (Γ₁ := []) (Δ₁ := [.s0 (.lt (.add (.var yInd) .one) (.add (.add (.var yInd) .one) .one))])
          (fun _ m => False.elim (List.not_mem_nil m))
          (fun _ md => by
            simp only [List.mem_cons] at md
            rcases md with rfl | m0
            · exact List.mem_cons_self
            · exact False.elim (List.not_mem_nil m0))
          hlt_y1) ?_)
      exact .weaken (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at md
          rcases md with rfl | rfl | rfl | m0
          · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0)) hsp
    · have hs_bad := v1_s0_0 (Γ := [(SigmaB0Form.neg (SigmaB0Form.and (SigmaB0Form.le (.var xInd) tL)
            (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd (.var yInd),
          SigmaB0Form.and ((SigmaB0Form.le (.var xInd) tL).substNum xInd (.var yInd))
            ((rowLeBinForm U C tL (.var xInd) nB).substNum xInd (.var yInd))]) fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        have hb := hall _ (List.Mem.tail _ List.mem_cons_self)
        rw [satSigmaB0_substNum] at ha
        rw [satSigmaB0, Bool.and_eq_true, satSigmaB0_substNum, satSigmaB0_substNum] at hb
        dsimp [satSigmaB0] at ha; rw [Bool.not_eq_true'] at ha
        cases h1 : decide (NumTerm.eval (updateEnv ρ xInd (NumTerm.eval ρ σ (.var yInd))) σ (.var xInd) ≤
            NumTerm.eval (updateEnv ρ xInd (NumTerm.eval ρ σ (.var yInd))) σ tL) with
        | false => exact Bool.noConfusion (h1.symm.trans hb.1)
        | true => rw [h1, Bool.true_and] at ha; exact Bool.noConfusion (ha.symm.trans hb.2)
      exact .weaken (Γ₁ := [(SigmaB0Form.neg (SigmaB0Form.and (SigmaB0Form.le (.var xInd) tL)
            (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd (.var yInd),
          SigmaB0Form.and ((SigmaB0Form.le (.var xInd) tL).substNum xInd (.var yInd))
            ((rowLeBinForm U C tL (.var xInd) nB).substNum xInd (.var yInd))].map SOForm.s0)
        (fun _ mg => by
          simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
          rcases mg with rfl | rfl | m0
          · exact List.Mem.tail _ List.mem_cons_self
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0))
        (fun _ m => False.elim (List.not_mem_nil m)) hs_bad
  · refine v1_bExL_any yInd fun j _ _ => ?_
    have hlt_j : V1SOProof [.s0 (.lt (.var j) (.add (.var yInd) .one))]
        [.s0 (.lt (.var j) (.add (.add (.var yInd) .one) .one))] :=
      v1_s0_1 (Γ := [.lt (.var j) (.add (.var yInd) .one)])
        (d := .lt (.var j) (.add (.add (.var yInd) .one) .one)) fun ρ σ hall => by
        have ha : ρ j < ρ yInd + 1 := of_decide_eq_true (hall _ List.mem_cons_self)
        dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact decide_eq_true (Nat.lt_succ_of_lt ha)
    refine .bExR (.var j) rfl
      (.weaken (Γ₁ := [.s0 (.lt (.var j) (.add (.var yInd) .one))])
        (Δ₁ := [.s0 (.lt (.var j) (.add (.add (.var yInd) .one) .one))])
        (fun _ mg => by
          simp only [List.mem_cons] at mg
          rcases mg with rfl | m0
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => by
          simp only [List.mem_cons] at md
          rcases md with rfl | m0
          · exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0))
        hlt_j) ?_
    have heq_row := v1_s0_1 (Γ := [((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.var yInd)).substNum nJ (.var j)])
      (d := ((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.add (.var yInd) .one)).substNum nJ (.var j))
      fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      rw [satSigmaB0_substNum, satSigmaB0_substNum] at ha ⊢
      rw [satSigmaB0_update_unused_num_s2 _ _ _ hmaxEq] at ha
      rw [satSigmaB0_update_unused_num_s2 _ _ _ hmaxEq]
      exact ha
    exact .weaken
      (Γ₁ := [((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.var yInd)).substNum nJ (.var j)].map SOForm.s0)
      (fun _ mg => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
        rcases mg with rfl | m0
        · exact List.Mem.tail _ List.mem_cons_self
        · exact False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) heq_row

private theorem v1_nat_of_binLe_clean {U C Z k nJ nB nC xInd : Nat}
    (hZC : Z ≠ C) (_hknJ : k < nJ) (hnJB : nJ + 2 ≤ nB) (hknB : k < nB) (hx_gt : nB + 2 < xInd) :
    let tL := NumTerm.add (.len Z) .one
    let Γmin : List SOForm :=
      [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC),
       .s0 (.le (.var k) tL), .s0 (rowLeBinForm U C tL (.var k) nB)]
    let Φ : SOForm :=
      .or (.s0 (.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))))
        (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C tL (.var nJ) nB)))
    V1SOProof (substNumSO xInd (.var k) Φ :: Γmin)
      [.bEx nJ (.add (.var k) .one) (.s0 (rowEqBinForm U C tL (.var nJ) nB))] := by
  intro tL Γmin Φ
  have hnB_x : nB < xInd := by omega
  have hx_nJ : nJ < xInd := by omega
  have hnJ_x_ne : nJ ≠ xInd := Nat.ne_of_lt hx_nJ
  have hnB_lt : 0 < nB := by omega
  have hk_nB_ne : k ≠ nB := Nat.ne_of_lt hknB
  have hk_nB1_ne : k ≠ nB + 1 := by omega
  have hnB_x_ne : nB ≠ xInd := Nat.ne_of_lt hnB_x
  have hnB1_x_ne : nB + 1 ≠ xInd := Nat.ne_of_lt (by omega)
  have htL_lt_nB : tL.maxVar < nB := by dsimp only [tL, NumTerm.maxVar]; exact hnB_lt
  have htL_lt_x : tL.maxVar < xInd := Nat.lt_trans htL_lt_nB hnB_x
  have hmaxEq : (rowEqBinForm U C tL (.var nJ) nB).maxVar < xInd :=
    Nat.lt_of_le_of_lt (maxVar_rowEqBinForm_le U C tL (.var nJ) nB)
      (Nat.max_lt.mpr ⟨hnB_x, Nat.max_lt.mpr ⟨htL_lt_x, hx_nJ⟩⟩)
  dsimp only [Φ, substNumSO]
  simp only [hnJ_x_ne, ↓reduceIte, NumTerm.substNum, eq_self]
  refine .orL ?_ ?_
  · have hs0 := v1_s0_0
      (Γ := [(SigmaB0Form.neg (.and (.le (.var xInd) tL)
          (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd (.var k),
        .eq (.len C) (.mul (.add tL .one) tL), isCounterTableForm C Z nC,
        .le (.var k) tL, rowLeBinForm U C tL (.var k) nB]) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hlC : (σ C).length = ((σ Z).length + 1 + 1) * ((σ Z).length + 1) :=
        of_decide_eq_true (hall _ (List.Mem.tail _ List.mem_cons_self))
      have hct := hall _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have hkle : ρ k ≤ (σ Z).length + 1 :=
        of_decide_eq_true (hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      have hlek := hall _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
      have htbl := counterTable_lookup_of_sat hZC hlC hct
      rw [sat_rowLeBinForm htL_lt_nB
        (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ hk_nB_ne])
        (fun _ _ => by
          dsimp [NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hk_nB1_ne, updateEnv_ne _ _ hk_nB_ne])
        (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; exact hkle)
        (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)] at hlek
      have hlek' : binWordToNat (σ U) ≤ ρ k := of_decide_eq_true hlek
      rw [satSigmaB0_substNum] at ha
      dsimp [satSigmaB0] at ha
      rw [Bool.not_eq_true'] at ha
      have hk_ev : NumTerm.eval ρ σ (.var k) = ρ k := rfl
      rw [hk_ev] at ha
      cases h1 : decide (NumTerm.eval (updateEnv ρ xInd (ρ k)) σ (.var xInd) ≤
          NumTerm.eval (updateEnv ρ xInd (ρ k)) σ tL) with
      | false =>
          have h1' : ¬ (ρ k ≤ (σ Z).length + 1) := by
            have := of_decide_eq_false h1
            dsimp only [NumTerm.eval, NumTerm.evalLen, tL] at this
            rwa [updateEnv_same] at this
          exact absurd hkle h1'
      | true =>
          rw [h1, Bool.true_and] at ha
          rw [sat_rowLeBinForm htL_lt_nB
            (fun _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
            (fun _ _ => by
              dsimp [NumTerm.eval, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (Ne.symm hnB1_x_ne), updateEnv_ne _ _ (Ne.symm hnB_x_ne)])
            (by dsimp [NumTerm.eval, NumTerm.evalLen, tL]; rw [updateEnv_same]; exact hkle)
            (fun r hr i hi => by dsimp [NumTerm.eval, NumTerm.evalLen, tL] at hr hi ⊢; exact htbl r hr i hi)] at ha
          have h2' : ¬ (binWordToNat (σ U) ≤ ρ k) := by
            have := of_decide_eq_false ha
            dsimp only [NumTerm.eval, NumTerm.evalLen] at this
            rwa [updateEnv_same] at this
          exact absurd hlek' h2'
    exact .weaken
      (Γ₁ := [(SigmaB0Form.neg (.and (.le (.var xInd) tL)
          (rowLeBinForm U C tL (.var xInd) nB))).substNum xInd (.var k),
        .eq (.len C) (.mul (.add tL .one) tL), isCounterTableForm C Z nC,
        .le (.var k) tL, rowLeBinForm U C tL (.var k) nB].map SOForm.s0)
      (fun _ mg => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
        rcases mg with rfl | rfl | rfl | rfl | rfl | m0
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        · exact False.elim (List.not_mem_nil m0))
      (fun _ m => False.elim (List.not_mem_nil m)) hs0
  · refine v1_bEx_imp fun y _ _ _ _ => ?_
    have hs0 := v1_s0_1 (Γ := [((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.var k)).substNum nJ (.var y)])
      (d := (rowEqBinForm U C tL (.var nJ) nB).substNum nJ (.var y)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      rw [satSigmaB0_substNum, satSigmaB0_substNum] at ha
      rw [satSigmaB0_substNum]
      rw [satSigmaB0_update_unused_num_s2 _ _ _ hmaxEq] at ha
      exact ha
    exact .weaken
      (Γ₁ := [((rowEqBinForm U C tL (.var nJ) nB).substNum xInd (.var k)).substNum nJ (.var y)].map SOForm.s0)
      (fun _ mg => by
        simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
        rcases mg with rfl | m0
        · exact List.mem_cons_self
        · exact False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hs0

private theorem v1_nat_of_binLe_core {U C Z k nJ nB nC xInd yInd : Nat} {Γ Δ : List SOForm}
    (hZC : Z ≠ C) (hknJ : k < nJ) (hnJB : nJ + 2 ≤ nB) (hknB : k < nB)
    (hx_gt : nB + 2 < xInd) (hx_lt_y : xInd < yInd)
    (hΓ_len : .s0 (.eq (.len C) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ∈ Γ)
    (hΓ_ct : .s0 (isCounterTableForm C Z nC) ∈ Γ)
    (hΓ_kle : .s0 (.le (.var k) (.add (.len Z) .one)) ∈ Γ)
    (hΓ_le : .s0 (rowLeBinForm U C (.add (.len Z) .one) (.var k) nB) ∈ Γ)
    (hΦ_lt_y : maxNumVarSO
      (.or (.s0 (.neg (.and (.le (.var xInd) (.add (.len Z) .one))
          (rowLeBinForm U C (.add (.len Z) .one) (.var xInd) nB))))
        (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C (.add (.len Z) .one) (.var nJ) nB)))) < yInd)
    (hΓ_lt_y : ∀ γ ∈
      ([.s0 (.eq (.len C) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))),
        .s0 (isCounterTableForm C Z nC),
        .s0 (.le (.var k) (.add (.len Z) .one)),
        .s0 (rowLeBinForm U C (.add (.len Z) .one) (.var k) nB)] : List SOForm), maxNumVarSO γ < yInd) :
    V1SOProof Γ (.bEx nJ (.add (.var k) .one)
      (.s0 (rowEqBinForm U C (.add (.len Z) .one) (.var nJ) nB)) :: Δ) := by
  let tL := NumTerm.add (.len Z) .one
  let Γbase : List SOForm :=
    [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC)]
  let Γmin : List SOForm :=
    [.s0 (.eq (.len C) (.mul (.add tL .one) tL)), .s0 (isCounterTableForm C Z nC),
     .s0 (.le (.var k) tL), .s0 (rowLeBinForm U C tL (.var k) nB)]
  let Φ : SOForm :=
    .or (.s0 (.neg (.and (.le (.var xInd) tL) (rowLeBinForm U C tL (.var xInd) nB))))
      (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C tL (.var nJ) nB)))
  have hnB_lt : 0 < nB := by omega
  have hnJ_x_ne : nJ ≠ xInd := Nat.ne_of_lt (by omega)
  have hncap : noCaptureSubstSO xInd (.var k) Φ = true := by
    dsimp only [Φ, noCaptureSubstSO, hasNumVarTerm]
    simp only [hnJ_x_ne, ↓reduceIte, decide_eq_false (Nat.ne_of_lt hknJ)]; rfl
  have hbase : V1SOProof Γmin [substNumSO xInd .zero Φ] :=
    .weaken (Γ₁ := Γbase)
      (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_self
        · exact List.Mem.tail _ ((List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)))
      (fun _ md => md)
      (v1_nat_of_binLe_base hZC hnB_lt hnJB hx_gt)
  have hstep : V1SOProof (substNumSO xInd (.var yInd) Φ :: Γmin)
      [substNumSO xInd (.add (.var yInd) .one) Φ] :=
    .weaken (Γ₁ := substNumSO xInd (.var yInd) Φ :: Γbase)
      (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_self
        · refine List.Mem.tail _ ?_
          rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · exact List.Mem.tail _ ((List.mem_cons.mp m2).elim (· ▸ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)))
      (fun _ md => md)
      (v1_nat_of_binLe_step hZC hnB_lt hnJB hx_gt hx_lt_y)
  have hind : V1SOProof Γmin [substNumSO xInd (.var k) Φ] :=
    .indSigma11b xInd yInd (.var k) Φ rfl hncap
      ⟨hΦ_lt_y, hΓ_lt_y, fun _ m => False.elim (List.not_mem_nil m)⟩
      hbase hstep
  have hclean := v1_nat_of_binLe_clean (U := U) (C := C) (Z := Z) (k := k)
    (nJ := nJ) (nB := nB) (nC := nC) (xInd := xInd) hZC hknJ hnJB hknB hx_gt
  refine .weaken (fun _ mg => by
      dsimp only [Γmin] at mg
      simp only [List.mem_cons] at mg
      rcases mg with rfl | rfl | rfl | rfl | m0
      · exact hΓ_len
      · exact hΓ_ct
      · exact hΓ_kle
      · exact hΓ_le
      · exact False.elim (List.not_mem_nil m0))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 =>
      False.elim (List.not_mem_nil m0))
    (v1_cut1L (substNumSO xInd (.var k) Φ) hind hclean)

/-- Extract a natural-number witness `j < k + 1` equal to `binWordToNat U` from `rowLeBinForm U C tL k`. -/
theorem v1_nat_of_binLe {U C Z k nJ nB nC : Nat} {Γ Δ : List SOForm}
    (hZC : Z ≠ C) (hknJ : k < nJ) (hnJB : nJ + 2 ≤ nB) (hknB : k < nB)
    (hΓ_len : .s0 (.eq (.len C) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ∈ Γ)
    (hΓ_ct : .s0 (isCounterTableForm C Z nC) ∈ Γ)
    (hΓ_kle : .s0 (.le (.var k) (.add (.len Z) .one)) ∈ Γ)
    (hΓ_le : .s0 (rowLeBinForm U C (.add (.len Z) .one) (.var k) nB) ∈ Γ) :
    V1SOProof Γ (.bEx nJ (.add (.var k) .one)
      (.s0 (rowEqBinForm U C (.add (.len Z) .one) (.var nJ) nB)) :: Δ) := by
  let Γmin : List SOForm :=
    [.s0 (.eq (.len C) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))),
     .s0 (isCounterTableForm C Z nC),
     .s0 (.le (.var k) (.add (.len Z) .one)),
     .s0 (rowLeBinForm U C (.add (.len Z) .one) (.var k) nB)]
  let xInd := nB + 3
  let Φ : SOForm :=
    .or (.s0 (.neg (.and (.le (.var xInd) (.add (.len Z) .one))
        (rowLeBinForm U C (.add (.len Z) .one) (.var xInd) nB))))
      (.bEx nJ (.add (.var xInd) .one) (.s0 (rowEqBinForm U C (.add (.len Z) .one) (.var nJ) nB)))
  let yInd := max (xInd + 1) (max (maxNumVarSO Φ) (maxNumList Γmin) + 1)
  have hx_lt_y : xInd < yInd := Nat.lt_of_lt_of_le (Nat.lt_succ_self xInd) (Nat.le_max_left _ _)
  have hΦ_lt_y : maxNumVarSO Φ < yInd :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have hΓ_lt_y : ∀ γ ∈ Γmin, maxNumVarSO γ < yInd := fun γ hγ =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (maxNumVarSO_le_maxNumList hγ) (Nat.le_max_right _ _)))
      (Nat.le_max_right _ _)
  exact v1_nat_of_binLe_core hZC hknJ hnJB hknB (Nat.lt_succ_self (nB + 2)) hx_lt_y
    hΓ_len hΓ_ct hΓ_kle hΓ_le hΦ_lt_y hΓ_lt_y

/-- Copy a binary word `U` bounded by `W` into a fresh word `Y` of exact length `|W|`. -/
theorem v1_trunc_word_exists {Γ Δ : List SOForm} {U W nB : Nat} (Y : Nat)
    (hUY : U ≠ Y) (hWY : W < Y) (hΓ : maxStrList Γ < Y) (hΔ : maxStrList Δ < Y)
    (hΓ_le : .s0 (binLeForm U W nB) ∈ Γ)
    (huse : V1SOProof (.s0 (.eq (.len Y) (.len W)) :: .s0 (binEqForm Y U 1) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  have hbd : V1SOProof Γ (.s0 (hasBitLenLeForm U (.len W) 1) :: Δ) := by
    have h0 : V1SOProof [.s0 (binLeForm U W nB)] [.s0 (hasBitLenLeForm U (.len W) 1)] := by
      refine v1_s0_1 (Γ := [binLeForm U W nB]) (d := hasBitLenLeForm U (.len W) 1) ?_
      intro ρ σ hsat
      have hle0 := of_decide_eq_true (by
        simpa [sat_binLeForm] using hsat (binLeForm U W nB) (List.mem_cons_self))
      have hbl : bitLen (binWordToNat (σ U)) ≤ (σ W).length :=
        Nat.le_trans (bitLen_mono hle0) (bitLen_binWordToNat_le (σ W))
      rw [sat_hasBitLenLeForm (show (NumTerm.len W).maxVar < 1 by simp [NumTerm.maxVar])]
      exact decide_eq_true (by simpa [NumTerm.eval, NumTerm.evalLen] using hbl)
    exact V1SOProof.weaken (fun _ hx => by simp at hx; subst hx; exact hΓ_le)
      (fun _ hx => by simp at hx; subst hx; exact List.mem_cons_self) h0
  exact v1_compR_copy Y (by simp [NumTerm.maxVar]) hUY (by simpa [maxStrVarTerm] using hWY)
    hΓ hΔ hbd huse

/-- Evaluate `NumTerm` unchanged under updating an unused numerical variable (`hasNumVarTerm`). -/
private theorem eval_update_unused_bool : ∀ (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (v val : Nat), hasNumVarTerm v t = false →
    NumTerm.eval (updateEnv ρ v val) σ t = NumTerm.eval ρ σ t := fun t ρ σ v val h => by
  have helper : ∀ (u : NumTerm) (ρ' : Nat → Nat) (lenEnv : Nat → Nat),
      hasNumVarTerm v u = false →
      NumTerm.evalLen (updateEnv ρ' v val) lenEnv u = NumTerm.evalLen ρ' lenEnv u := by
    intro u
    induction u with
    | zero | one | len _ => intro _ _ _; rfl
    | var w =>
      intro ρ' _ hw
      have hne : w ≠ v := by intro heq; subst heq; simp [hasNumVarTerm] at hw
      simp [NumTerm.evalLen, updateEnv, hne]
    | add a b iha ihb =>
      intro ρ' lenEnv hab
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at hab
      simp [NumTerm.evalLen, iha _ _ hab.1, ihb _ _ hab.2]
    | mul a b iha ihb =>
      intro ρ' lenEnv hab
      simp only [hasNumVarTerm, Bool.or_eq_false_iff] at hab
      simp [NumTerm.evalLen, iha _ _ hab.1, ihb _ _ hab.2]
  exact helper t ρ (fun X => (σ X).length) h

/-- A `Σ^B_0` formula asserting `binWordToNat Y = binWordToNat X / 2 ^ tD + 1`. -/
def isShiftSuccBinForm (X : Nat) (tD : NumTerm) (Y jVar iVar : Nat) : SigmaB0Form :=
  SigmaB0Form.bAll jVar ((NumTerm.len X).add ((NumTerm.len Y).add .one))
    ((SigmaB0Form.mem (.var jVar) Y).iff
      (((SigmaB0Form.mem (tD.add (.var jVar)) X).and
          (SigmaB0Form.neg (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X)))).or
        ((SigmaB0Form.neg (SigmaB0Form.mem (tD.add (.var jVar)) X)).and
          (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X)))))

/-- Ripple-carry characterization of binary addition by `1` on arbitrary `Nat`. -/
private theorem nat_add_one_testBit : ∀ (j x : Nat),
    (x + 1).testBit j = xor (x.testBit j) ((List.range j).all fun i => x.testBit i)
  | 0, x => by
    have hmod : (x + 1).testBit 0 = !(x.testBit 0) := by
      cases hx : x.testBit 0 <;> simp [Nat.testBit_zero] at hx ⊢ <;> omega
    have hnil : ((List.range 0).all fun i => x.testBit i) = true := rfl
    rw [hmod, hnil]
    cases x.testBit 0 <;> rfl
  | j + 1, x => by
    have ih := nat_add_one_testBit j (x / 2)
    have hdiv : ∀ k, x.testBit (k + 1) = (x / 2).testBit k := fun k => by
      simp [Nat.testBit_succ]
    by_cases h0 : x.testBit 0 = true
    · have hxodd : x % 2 = 1 := by simpa [Nat.testBit_zero] using h0
      have hsucc_div : (x + 1) / 2 = x / 2 + 1 := by omega
      have hLHS : (x + 1).testBit (j + 1) = (x / 2 + 1).testBit j := by
        rw [← hsucc_div]; simp [Nat.testBit_succ]
      have hcarry :
          ((List.range (j + 1)).all fun i => x.testBit i) =
            ((List.range j).all fun i => (x / 2).testBit i) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range]
        constructor
        · intro h i hi; rw [← hdiv]; exact h (i + 1) (Nat.succ_lt_succ hi)
        · intro h i hi
          cases i with
          | zero => exact h0
          | succ i' => rw [hdiv]; exact h i' (Nat.lt_of_succ_lt_succ hi)
      rw [hLHS, ih, hdiv, hcarry]
    · have hxev : x % 2 = 0 := by
        have hfalse : x.testBit 0 = false := Bool.eq_false_iff.mpr h0
        simpa [Nat.testBit_zero] using hfalse
      have hsucc_div : (x + 1) / 2 = x / 2 := by omega
      have hLHS : (x + 1).testBit (j + 1) = x.testBit (j + 1) := by
        have hx1 : (x + 1).testBit (j + 1) = ((x + 1) / 2).testBit j := by simp [Nat.testBit_succ]
        rw [hx1, hsucc_div, ← hdiv]
      have hcarry : ((List.range (j + 1)).all fun i => x.testBit i) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have hmem := (List.all_eq_true.mp h) 0 (List.mem_range.mpr (Nat.zero_lt_succ j))
        exact h0 hmem
      rw [hLHS, hcarry]; cases x.testBit (j + 1) <;> rfl

/-- Exact semantic correctness of `isShiftSuccBinForm` whenever `jVar, iVar` are fresh for `tD`. -/
theorem sat_isShiftSuccBinForm (X : Nat) (tD : NumTerm) (Y jVar iVar : Nat)
    (htj : hasNumVarTerm jVar tD = false) (hti : hasNumVarTerm iVar tD = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (isShiftSuccBinForm X tD Y jVar iVar) =
      decide (binWordToNat (σ Y) = binWordToNat (σ X) / 2 ^ tD.eval ρ σ + 1) := by
  let x := binWordToNat (σ X)
  let d := tD.eval ρ σ
  let y := binWordToNat (σ Y)
  let L := (σ X).length + (σ Y).length + 1
  have htest_shift : ∀ k, (x / 2 ^ d).testBit k = x.testBit (d + k) := fun k => by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have hmem_sat : ∀ (ρ' : Nat → Nat) (u : NumTerm) (Z : Nat),
      satSigmaB0 ρ' σ (.mem u Z) = (binWordToNat (σ Z)).testBit (NumTerm.eval ρ' σ u) := fun ρ' u Z =>
    (testBit_binWordToNat (σ Z) (NumTerm.eval ρ' σ u)).symm
  have hev_inner : ∀ (j : Nat),
      satSigmaB0 (updateEnv ρ jVar j) σ
          (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)) =
        ((List.range j).all fun i => (x / 2 ^ d).testBit i) := fun j => by
    apply Bool.eq_iff_iff.mpr
    have hjv : NumTerm.eval (updateEnv ρ jVar j) σ (.var jVar) = j := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    have hsat_all :
        satSigmaB0 (updateEnv ρ jVar j) σ
            (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)) =
          ((List.range j).all fun i =>
            satSigmaB0 (updateEnv (updateEnv ρ jVar j) iVar i) σ (.mem (tD.add (.var iVar)) X)) := by
      simp only [satSigmaB0, hjv]
    rw [hsat_all, List.all_eq_true, List.all_eq_true]
    simp only [List.mem_range]
    constructor
    · intro h i hi
      have hi' := h i hi
      have htd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ tD = d := by
        rw [eval_update_unused_bool tD _ _ _ _ hti, eval_update_unused_bool tD _ _ _ _ htj]
      have hupd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ (.var iVar) = i := by
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
      have hadd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ (tD.add (.var iVar)) = d + i := by
        simpa [NumTerm.eval, NumTerm.evalLen] using congrArg₂ (· + ·) htd hupd
      rw [hmem_sat, hadd, ← htest_shift] at hi'
      exact hi'
    · intro h i hi
      have htd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ tD = d := by
        rw [eval_update_unused_bool tD _ _ _ _ hti, eval_update_unused_bool tD _ _ _ _ htj]
      have hupd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ (.var iVar) = i := by
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
      have hadd : NumTerm.eval (updateEnv (updateEnv ρ jVar j) iVar i) σ (tD.add (.var iVar)) = d + i := by
        simpa [NumTerm.eval, NumTerm.evalLen] using congrArg₂ (· + ·) htd hupd
      rw [hmem_sat, hadd, ← htest_shift]
      exact h i hi
  have hstep_sat : ∀ (j : Nat),
      satSigmaB0 (updateEnv ρ jVar j) σ
          ((SigmaB0Form.mem (.var jVar) Y).iff
            (((SigmaB0Form.mem (tD.add (.var jVar)) X).and
                (SigmaB0Form.neg (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X)))).or
              ((SigmaB0Form.neg (SigmaB0Form.mem (tD.add (.var jVar)) X)).and
                (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X))))) =
        (y.testBit j == (x / 2 ^ d + 1).testBit j) := fun j => by
    have htd : NumTerm.eval (updateEnv ρ jVar j) σ tD = d := eval_update_unused_bool tD _ _ _ _ htj
    have hupd : NumTerm.eval (updateEnv ρ jVar j) σ (.var jVar) = j := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    have hadd : NumTerm.eval (updateEnv ρ jVar j) σ (tD.add (.var jVar)) = d + j := by
      simpa [NumTerm.eval, NumTerm.evalLen] using congrArg₂ (· + ·) htd hupd
    have hmy : satSigmaB0 (updateEnv ρ jVar j) σ (.mem (.var jVar) Y) = y.testBit j := by
      rw [hmem_sat, hupd]
    have hmx : satSigmaB0 (updateEnv ρ jVar j) σ (.mem (tD.add (.var jVar)) X) = (x / 2 ^ d).testBit j := by
      rw [hmem_sat, hadd, ← htest_shift]
    have hmc : satSigmaB0 (updateEnv ρ jVar j) σ
        (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)) =
        ((List.range j).all fun i => (x / 2 ^ d).testBit i) := hev_inner j
    have hyx : satSigmaB0 (updateEnv ρ jVar j) σ
        ((SigmaB0Form.mem (.var jVar) Y).iff
          (((SigmaB0Form.mem (tD.add (.var jVar)) X).and
              (SigmaB0Form.neg (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X)))).or
            ((SigmaB0Form.neg (SigmaB0Form.mem (tD.add (.var jVar)) X)).and
              (SigmaB0Form.bAll iVar (.var jVar) (SigmaB0Form.mem (tD.add (.var iVar)) X))))) =
        (y.testBit j == xor ((x / 2 ^ d).testBit j) ((List.range j).all fun i => (x / 2 ^ d).testBit i)) := by
      change ((!(satSigmaB0 (updateEnv ρ jVar j) σ (.mem (.var jVar) Y)) ||
          ((satSigmaB0 (updateEnv ρ jVar j) σ (.mem (tD.add (.var jVar)) X) &&
            !(satSigmaB0 (updateEnv ρ jVar j) σ (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)))) ||
          (!(satSigmaB0 (updateEnv ρ jVar j) σ (.mem (tD.add (.var jVar)) X)) &&
            satSigmaB0 (updateEnv ρ jVar j) σ (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X))))) &&
        (!((satSigmaB0 (updateEnv ρ jVar j) σ (.mem (tD.add (.var jVar)) X) &&
            !(satSigmaB0 (updateEnv ρ jVar j) σ (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)))) ||
          (!(satSigmaB0 (updateEnv ρ jVar j) σ (.mem (tD.add (.var jVar)) X)) &&
            satSigmaB0 (updateEnv ρ jVar j) σ (SigmaB0Form.bAll iVar (.var jVar) (.mem (tD.add (.var iVar)) X)))) ||
          satSigmaB0 (updateEnv ρ jVar j) σ (.mem (.var jVar) Y))) =
        (y.testBit j == xor ((x / 2 ^ d).testBit j) ((List.range j).all fun i => (x / 2 ^ d).testBit i))
      rw [hmy, hmx, hmc]
      cases y.testBit j <;> cases (x / 2 ^ d).testBit j <;>
        cases ((List.range j).all fun i => (x / 2 ^ d).testBit i) <;> rfl
    rw [hyx, nat_add_one_testBit]
  have hLHS :
      satSigmaB0 ρ σ (isShiftSuccBinForm X tD Y jVar iVar) =
        ((List.range L).all fun j => (y.testBit j == (x / 2 ^ d + 1).testBit j)) := by
    apply Bool.eq_iff_iff.mpr
    have hL : NumTerm.eval ρ σ ((NumTerm.len X).add ((NumTerm.len Y).add .one)) = L := rfl
    change ((List.range (NumTerm.eval ρ σ ((NumTerm.len X).add ((NumTerm.len Y).add .one)))).all fun j =>
        satSigmaB0 (updateEnv ρ jVar j) σ _) = true ↔
      ((List.range L).all fun j => (y.testBit j == (x / 2 ^ d + 1).testBit j)) = true
    rw [hL]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h j hj; rw [← hstep_sat j]; exact h j hj
    · intro h j hj; rw [hstep_sat j]; exact h j hj
  rw [hLHS]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < L
    · exact h j hj
    · have hj_ge : L ≤ j := Nat.le_of_not_lt hj
      have hy_ge : (σ Y).length ≤ j := by omega
      have hy_lt : y < 2 ^ j :=
        Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow (σ Y)) (Nat.pow_le_pow_right (by omega) hy_ge)
      have hy0 : y.testBit j = false := Nat.testBit_lt_two_pow hy_lt
      have hx_lt : x < 2 ^ (σ X).length := binWordToNat_lt_two_pow (σ X)
      have hxd_lt : x / 2 ^ d < 2 ^ (σ X).length :=
        Nat.lt_of_le_of_lt (Nat.div_le_self x (2 ^ d)) hx_lt
      have hxd1_lt : x / 2 ^ d + 1 < 2 ^ ((σ X).length + 1) := by
        have hpow : 2 ^ (σ X).length + 1 ≤ 2 ^ ((σ X).length + 1) := by
          have : 1 ≤ 2 ^ (σ X).length := Nat.one_le_pow _ _ (by omega)
          rw [Nat.pow_succ]; omega
        omega
      have hxd1_lt_j : x / 2 ^ d + 1 < 2 ^ j :=
        Nat.lt_of_lt_of_le hxd1_lt (Nat.pow_le_pow_right (by omega) (by omega))
      have hxd1_0 : (x / 2 ^ d + 1).testBit j = false := Nat.testBit_lt_two_pow hxd1_lt_j
      rw [hy0, hxd1_0]
  · intro heq j _; simp only [y, x, d, heq]

/-- A `Σ^B_0` formula asserting `binWordToNat Y = binWordToNat X + 1`. -/
def isSuccBinForm (X Y jVar iVar : Nat) : SigmaB0Form :=
  isShiftSuccBinForm X .zero Y jVar iVar

/-- Exact semantic correctness of `isSuccBinForm`. -/
theorem sat_isSuccBinForm (X Y jVar iVar : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (isSuccBinForm X Y jVar iVar) =
      decide (binWordToNat (σ Y) = binWordToNat (σ X) + 1) := by
  simpa [isSuccBinForm, NumTerm.eval, NumTerm.evalLen] using
    sat_isShiftSuccBinForm X .zero Y jVar iVar (by simp [hasNumVarTerm]) (by simp [hasNumVarTerm]) ρ σ

/-- Eliminate a unary `PV1Func.comp` evaluation `pv1FuncEval (g.comp hs) iv ov nB sB`
in `Γ` into evaluations of `hs 0` and `g` on a fresh intermediate string variable `W`. -/
theorem v1_comp1_elim {k : Nat} (g : PV1Func false 1) (hs : Fin 1 → PV1Func false k)
    (iv : Fin k → Nat) (ov nB sB floor : Nat) {Γ Δ : List SOForm}
    (hso : sB ≠ ov) (hsiv : ∀ i, iv i ≠ sB)
    (hΓ : pv1FuncEval (g.comp hs) iv ov nB sB ∈ Γ)
    (huse : ∀ W, max floor (sB + max (pv1StrSpan (hs 0)) (pv1StrSpan g)) < W →
      maxStrList Γ < W → maxStrList Δ < W →
      V1SOProof (pv1FuncEval (hs 0) iv W nB (sB + 1) ::
        pv1FuncEval g (fun _ => W) ov nB (sB + 1) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  have hfn : (fun j : Fin 1 => sB + j.val) = (fun _ : Fin 1 => sB) := by
    funext j; simp
  have hcomp : pv1FuncEval (g.comp hs) iv ov nB sB =
      SOForm.exStr sB (polyBoundNumTerm (lenPoly (hs 0)) (sumInputLens iv))
        ((pv1FuncEval (hs 0) iv sB nB (sB + 1)).and (pv1FuncEval g (fun _ => sB) ov nB (sB + 1))) := by
    rw [pv1FuncEval.eq_10, bindCompArgs.eq_2]
    simp only [Nat.lt_one_iff, dite_true, Nat.add_zero, bindCompArgs.eq_1, hfn]
    rfl
  refine v1_focusL ?_ hΓ
  rw [hcomp]
  let fl := max (max floor (sB + max (pv1StrSpan (hs 0)) (pv1StrSpan g))) (max (maxStrList Γ) (maxStrList Δ))
  refine v1_exStrL_any (floor := fl) fun W hW _ => ?_
  have hW_fl : max floor (sB + max (pv1StrSpan (hs 0)) (pv1StrSpan g)) < W :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW
  have hW_Γ : maxStrList Γ < W :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hW
  have hW_Δ : maxStrList Δ < W :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hW
  have hr1 : renameFreeStrSO sB W (pv1FuncEval (hs 0) iv sB nB (sB + 1)) =
      pv1FuncEval (hs 0) iv W nB (sB + 1) := by
    rw [renameFreeStrSO_pv1FuncEval sB W (hs 0) iv sB nB (sB + 1) (Or.inl (Nat.lt_succ_self sB))]
    have hfun : (fun i => if iv i = sB then W else iv i) = iv := by
      funext i; exact ite_eq_right_iff.mpr fun h => absurd h (hsiv i)
    have hsB : (if sB = sB then W else sB) = W := ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [hfun, hsB]
  have hr2 : renameFreeStrSO sB W (pv1FuncEval g (fun _ => sB) ov nB (sB + 1)) =
      pv1FuncEval g (fun _ => W) ov nB (sB + 1) := by
    rw [renameFreeStrSO_pv1FuncEval sB W g (fun _ => sB) ov nB (sB + 1) (Or.inl (Nat.lt_succ_self sB))]
    have hfun : (fun _ : Fin 1 => if sB = sB then W else sB) = (fun _ => W) := by funext _; simp
    have hov : (if ov = sB then W else ov) = ov := ite_eq_right_iff.mpr fun h => absurd h (Ne.symm hso)
    rw [hfun, hov]
  have hstep : V1SOProof
      ((pv1FuncEval (hs 0) iv W nB (sB + 1)).and (pv1FuncEval g (fun _ => W) ov nB (sB + 1)) :: Γ) Δ :=
    V1SOProof.andL (huse W hW_fl hW_Γ hW_Δ)
  rw [← hr1, ← hr2, ← renameFreeStrSO_and] at hstep
  exact V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ ⊢
      rcases hγ with rfl | hγ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hγ))
    (fun _ hx => hx)
    hstep

/-- `NumTerm.hasStrVar Y t = false` whenever `maxStrVarTerm t < Y`. -/
theorem hasStrVar_of_max_lt : ∀ {t : NumTerm} {Y : Nat},
    maxStrVarTerm t < Y → NumTerm.hasStrVar Y t = false
  | .zero, _, _ => rfl
  | .one, _, _ => rfl
  | .var _, _, _ => rfl
  | .len Z, Y, h => by
    have hne : Z ≠ Y := by
      rw [maxStrVarTerm.eq_def] at h; dsimp only at h; omega
    rw [NumTerm.hasStrVar.eq_def]; dsimp only
    exact decide_eq_false hne
  | .add a b, Y, h => by
    rw [maxStrVarTerm.eq_def] at h; dsimp only at h
    rw [NumTerm.hasStrVar.eq_def]; dsimp only
    rw [Bool.or_eq_false_iff]
    exact ⟨hasStrVar_of_max_lt (lt_of_le_of_lt (Nat.le_max_left _ _) h),
      hasStrVar_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩
  | .mul a b, Y, h => by
    rw [maxStrVarTerm.eq_def] at h; dsimp only at h
    rw [NumTerm.hasStrVar.eq_def]; dsimp only
    rw [Bool.or_eq_false_iff]
    exact ⟨hasStrVar_of_max_lt (lt_of_le_of_lt (Nat.le_max_left _ _) h),
      hasStrVar_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩

/-- `hasBoundStrSO Z φ = false` whenever `maxStrVarSO φ < Z`. -/
theorem hasBoundStrSO_of_max_lt : ∀ {φ : SOForm} {Z : Nat},
    maxStrVarSO φ < Z → hasBoundStrSO Z φ = false
  | .s0 _, _, _ => by rw [hasBoundStrSO.eq_def]
  | .and a b, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    rw [Bool.or_eq_false_iff]
    exact ⟨hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_left _ _) h),
      hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩
  | .or a b, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    rw [Bool.or_eq_false_iff]
    exact ⟨hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_left _ _) h),
      hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩
  | .bAll _ _ a, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    exact hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)
  | .bEx _ _ a, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    exact hasBoundStrSO_of_max_lt (lt_of_le_of_lt (Nat.le_max_right _ _) h)
  | .exStr Y t a, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    have hne : Z ≠ Y := Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_max_left _ _) h)
    have ha : maxStrVarSO a < Z :=
      lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (Ne.symm hne), hasBoundStrSO_of_max_lt ha⟩
  | .allStr Y t a, Z, h => by
    rw [maxStrVarSO.eq_def] at h; dsimp only at h
    rw [hasBoundStrSO.eq_def]; dsimp only
    have hne : Z ≠ Y := Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_max_left _ _) h)
    have ha : maxStrVarSO a < Z :=
      lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (Ne.symm hne), hasBoundStrSO_of_max_lt ha⟩

/-- Unpack `pv1FuncEval (base.lrn step0 step1 bound) iv ov nB sB ∈ Γ` into fresh `yL` and `ZT`. -/
theorem v1_lrn_elim_open {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin k.succ → Nat) (ov nB sB floorY floorZ : Nat) {Γ Δ : List SOForm}
    (_hnB : 0 < nB)
    (hΓ : pv1FuncEval (base.lrn step0 step1 bound) iv ov nB sB ∈ Γ)
    (huse : ∀ (yL ZT : Nat),
      floorY < yL → nB + 4 < yL → maxNumList Γ < yL → maxNumList Δ < yL →
      floorZ < ZT → sB + pv1StrSpan (base.lrn step0 step1 bound) < ZT →
      maxStrList Γ < ZT → maxStrList Δ < ZT →
      let ops := [Sum.inr (sB, ZT), Sum.inl (nB, NumTerm.var yL)]
      let tM := sumInputLens iv
      let tW := (polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) tM).add .one
      V1SOProof
        (SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one)) ::
         SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) ::
         applyOps ops (SOForm.exStr (sB + 1) tW
           ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero)).and
             (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)))) ::
         applyOps ops (lrnStepBodyForm (iv 0) sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
           (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
           (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8))
           (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8))) ::
         applyOps ops (SOForm.exStr (sB + 2) tW
           ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB))).and
             (SOForm.s0 (binEqForm ov (sB + 2) (nB + 4))))) ::
         Γ) Δ) :
    V1SOProof Γ Δ := by
  refine v1_focusL ?_ hΓ
  rw [pv1FuncEval.eq_def]
  dsimp only []
  let flY := max floorY (max (nB + 4) (max (maxNumList Γ) (maxNumList Δ)))
  refine v1_bExL_any (floor := flY) fun yL hyL _ => ?_
  have hyL_fl : floorY < yL := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hyL
  have hyL_nB : nB + 4 < yL :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hyL
  have hyL_Γ : maxNumList Γ < yL :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_max_right _ _)) hyL
  have hyL_Δ : maxNumList Δ < yL :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_max_right _ _)) hyL
  rw [substNumSO_and, substNumSO_s0, substNumSO_exStr]
  have hcut : V1SOProof
      (SOForm.s0 (SigmaB0Form.substNum nB (.var yL) (isBinBitLenForm (iv 0) (.var nB) (nB + 4))) ::
        SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one)) :: Γ)
      (SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) :: Δ) := by
    have h0 : V1SOProof
        (List.map SOForm.s0 [SigmaB0Form.substNum nB (.var yL) (isBinBitLenForm (iv 0) (.var nB) (nB + 4))])
        [SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1))] := by
      refine v1_s0_1 ?_
      intro ρ σ hsat
      have h1 := hsat _ List.mem_cons_self
      rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega)] at h1
      rw [sat_isBinBitLenForm_var (by omega)]
      simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using h1
    exact V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_map, List.mem_singleton] at hγ
        rcases hγ with ⟨_, rfl, rfl⟩
        exact List.mem_cons_self)
      (fun δ hδ => by simp at hδ; subst hδ; exact List.mem_cons_self) h0
  let flZ := max floorZ (max (sB + pv1StrSpan (base.lrn step0 step1 bound))
    (max (maxStrList Γ) (maxStrList Δ)))
  have hsw : V1SOProof
      (SOForm.exStr sB
         ((((NumTerm.len (iv 0)).add NumTerm.one).mul
           ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add NumTerm.one)).substNum
             nB (.var yL))
         (substNumSO nB (.var yL) (lrnTableBodyForm (iv 0) ov (sumInputLens iv)
           ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
           (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
           (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))
           (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
           (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8))
           (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8)))) ::
       SOForm.s0 (SigmaB0Form.substNum nB (.var yL) (isBinBitLenForm (iv 0) (.var nB) (nB + 4))) ::
       SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one)) :: Γ) Δ := by
    refine v1_exStrL_any (floor := flZ) fun ZT hZT _ => ?_
    have hZT_fl : floorZ < ZT := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZT
    have hZT_sp : sB + pv1StrSpan (base.lrn step0 step1 bound) < ZT :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZT
    have hZT_Γ : maxStrList Γ < ZT :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_max_right _ _)) hZT
    have hZT_Δ : maxStrList Δ < ZT :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (Nat.le_max_right _ _)) hZT
    have hmain : V1SOProof
        (SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) ::
          renameFreeStrSO sB ZT (substNumSO nB (.var yL)
            (lrnTableBodyForm (iv 0) ov (sumInputLens iv)
              ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
              (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
              (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))
              (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
              (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                (sB + 7) (nB + 6) (sB + 8))
              (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                (sB + 7) (nB + 6) (sB + 8)))) ::
          SOForm.s0 (SigmaB0Form.substNum nB (.var yL) (isBinBitLenForm (iv 0) (.var nB) (nB + 4))) ::
          SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one)) :: Γ) Δ := by
      have hrw : renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnTableBodyForm (iv 0) ov (sumInputLens iv)
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
          (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
          (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))
          (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
          (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
            (sB + 7) (nB + 6) (sB + 8))
          (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
            (sB + 7) (nB + 6) (sB + 8)))) =
          (applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
            (SOForm.exStr (sB + 1)
              ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
              ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound))
                (sumInputLens iv)).add .one) .zero)).and
                (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))))).and
            ((applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
              (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
                ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
                (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
                (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
                (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                  (sB + 7) (nB + 6) (sB + 8))
                (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                  (sB + 7) (nB + 6) (sB + 8)))).and
              (applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
                (SOForm.exStr (sB + 2)
                  ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
                  ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB
                    ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound))
                      (sumInputLens iv)).add .one) (.var nB))).and
                    (SOForm.s0 (binEqForm ov (sB + 2) (nB + 4))))))) := by
        change applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)] (lrnTableBodyForm _ _ _ _ _ _ _ _ _ _ _ _ _) = _
        rw [lrnTableBodyForm, applyOps_and, applyOps_and]
      rw [hrw]
      let fA := applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
        (SOForm.exStr (sB + 1) ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
          ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound))
            (sumInputLens iv)).add .one) .zero)).and
            (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))))
      let fB := applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
        (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
          (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
          (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
          (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
            (sB + 7) (nB + 6) (sB + 8))
          (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
            (sB + 7) (nB + 6) (sB + 8)))
      let fC := applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
        (SOForm.exStr (sB + 2) ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
          ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound))
            (sumInputLens iv)).add .one) (.var nB))).and
            (SOForm.s0 (binEqForm ov (sB + 2) (nB + 4)))))
      let fBit := SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1))
      let fLt := SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one))
      have h0 : V1SOProof (fB :: fC :: fA :: fBit :: fLt :: Γ) Δ :=
        V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_cons] at hγ ⊢
            rcases hγ with rfl | rfl | rfl | rfl | rfl | hγ
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hγ)))))
          (fun _ hx => hx)
          (huse yL ZT hyL_fl hyL_nB hyL_Γ hyL_Δ hZT_fl hZT_sp hZT_Γ hZT_Δ)
      have h1 : V1SOProof (fA :: fB.and fC :: fBit :: fLt :: Γ) Δ :=
        V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_cons] at hγ ⊢
            rcases hγ with rfl | rfl | rfl | rfl | hγ
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hγ))))
          (fun _ hx => hx)
          (V1SOProof.andL h0)
      exact V1SOProof.weaken
        (fun γ hγ => by
          simp only [List.mem_cons] at hγ ⊢
          rcases hγ with rfl | rfl | rfl | hγ
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hγ))))
        (fun _ hx => hx)
        (V1SOProof.andL h1)
    exact V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_cons] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | hγ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hγ))))
      (fun _ hx => hx)
      (V1SOProof.cut (SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)))
        (V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_cons] at hγ ⊢
            rcases hγ with rfl | rfl | hγ
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr hγ)))
          (fun δ hδ => by
            simp only [List.mem_cons] at hδ ⊢
            rcases hδ with rfl | hδ
            · exact Or.inl rfl
            · exact Or.inr hδ)
          hcut)
        hmain)
  have hsw' : V1SOProof
      (SOForm.s0 (SigmaB0Form.substNum nB (.var yL) (isBinBitLenForm (iv 0) (.var nB) (nB + 4))) ::
       SOForm.exStr sB
         ((((NumTerm.len (iv 0)).add NumTerm.one).mul
           ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add NumTerm.one)).substNum
             nB (.var yL))
         (substNumSO nB (.var yL) (lrnTableBodyForm (iv 0) ov (sumInputLens iv)
           ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
           (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
           (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))
           (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
           (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8))
           (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
             (sB + 7) (nB + 6) (sB + 8)))) ::
       SOForm.s0 (SigmaB0Form.lt (.var yL) ((NumTerm.len (iv 0)).add .one)) :: Γ) Δ :=
    V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_cons] at hγ ⊢
        rcases hγ with rfl | rfl | rfl | hγ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr hγ)))
      (fun _ hx => hx) hsw
  exact V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ ⊢
      rcases hγ with rfl | rfl | hγ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hγ))
    (fun _ hx => hx) (V1SOProof.andL hsw')

private theorem eval_evalOps_str_unused (Y0 Y : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, NumTerm.hasStrVar Y0 t = false →
      t.eval (evalOps [Sum.inr (Y0, Y)] ρ σ).1 (evalOps [Sum.inr (Y0, Y)] ρ σ).2 = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len Z, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    have hne : Z ≠ Y0 := by
      intro heq; subst heq; simp only [decide_true, Bool.true_eq_false] at h
    have hρ : (evalOps [Sum.inr (Y0, Y)] ρ σ).1 = ρ := rfl
    rw [NumTerm.eval, NumTerm.eval, hρ]
    simp [NumTerm.evalLen, evalOps, updateEnv, hne]
  | .add a b, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    rw [Bool.or_eq_false_iff] at h
    have ha := eval_evalOps_str_unused Y0 Y ρ σ a h.1
    have hb := eval_evalOps_str_unused Y0 Y ρ σ b h.2
    simp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
    rw [ha, hb]
  | .mul a b, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    rw [Bool.or_eq_false_iff] at h
    have ha := eval_evalOps_str_unused Y0 Y ρ σ a h.1
    have hb := eval_evalOps_str_unused Y0 Y ρ σ b h.2
    simp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
    rw [ha, hb]

private theorem eval_updateEnv_str_unused (ZRow : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, NumTerm.hasStrVar ZRow t = false →
      t.eval ρ (updateEnv σ ZRow w) = t.eval ρ σ
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len Z, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    have hne : Z ≠ ZRow := by
      intro heq; subst heq; simp only [decide_true, Bool.true_eq_false] at h
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hne]
  | .add a b, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    rw [Bool.or_eq_false_iff] at h
    have ha := eval_updateEnv_str_unused ZRow w ρ σ a h.1
    have hb := eval_updateEnv_str_unused ZRow w ρ σ b h.2
    simp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
    rw [ha, hb]
  | .mul a b, h => by
    rw [NumTerm.hasStrVar.eq_def] at h; dsimp only at h
    rw [Bool.or_eq_false_iff] at h
    have ha := eval_updateEnv_str_unused ZRow w ρ σ a h.1
    have hb := eval_updateEnv_str_unused ZRow w ρ σ b h.2
    simp only [NumTerm.eval, NumTerm.evalLen] at ha hb ⊢
    rw [ha, hb]

/-- Construct a fresh binary string `Y` (`floor < Y`) holding row `tRow` of table `ZT`. -/
theorem v1_lrn_copy_row_exists {vj ZT floor : Nat} (tW tRow : NumTerm) {Γ Δ : List SOForm}
    (htW : tW.maxVar = 0) (hvj : 0 < vj)
    (huse : ∀ Y, floor < Y → ZT < Y → maxStrVarTerm tW < Y → maxStrVarTerm tRow < Y →
      maxStrList Γ < Y → maxStrList Δ < Y →
      V1SOProof (SOForm.s0 (SigmaB0Form.eq (NumTerm.len Y) tW) ::
        SOForm.s0 (lrnRowCopyForm vj Y ZT tW tRow) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let Y0 := max (maxStrVarTerm tW) (max (maxStrVarTerm tRow) ZT) + 1
  have hnotW : NumTerm.hasStrVar Y0 tW = false := hasStrVar_of_max_lt (by omega)
  let θ := SigmaB0Form.mem ((tRow.mul tW).add (.var vj)) ZT
  have hnotθ : SigmaB0Form.hasStrVar Y0 θ = false := by
    rw [SigmaB0Form.hasStrVar.eq_def]
    simp only [θ, NumTerm.hasStrVar, hasStrVar_of_max_lt (by omega : maxStrVarTerm tRow < Y0),
      hnotW, Bool.false_or, Bool.or_false, decide_eq_false_iff_not]
    omega
  have hmv : tW.maxVar < vj := by omega
  have hcomp : V1SOProof Γ (SOForm.exStr Y0 tW (SOForm.s0 (lrnRowCopyForm vj Y0 ZT tW tRow)) :: Δ) :=
    V1SOProof.compR Y0 vj tW θ hnotW hnotθ hmv
  refine V1SOProof.cut _ hcomp ?_
  let fl := max floor (max ZT (max (maxStrVarTerm tW) (max (maxStrVarTerm tRow)
    (max (maxStrList Γ) (maxStrList Δ)))))
  refine v1_exStrL_any (floor := fl) fun Y hY _ => ?_
  have h1 : floor < Y := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hY
  have h2 : ZT < Y := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hY
  have h3 : maxStrVarTerm tW < Y :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _))) hY
  have h4 : maxStrVarTerm tRow < Y :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hY
  have h5 : maxStrList Γ < Y :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))))) hY
  have h6 : maxStrList Δ < Y :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))))) hY
  have heq : V1SOProof [renameFreeStrSO Y0 Y (SOForm.s0 (lrnRowCopyForm vj Y0 ZT tW tRow))]
      [SOForm.s0 (lrnRowCopyForm vj Y ZT tW tRow)] := by
    change V1SOProof (List.map SOForm.s0 [applyOpsS0 [Sum.inr (Y0, Y)] (lrnRowCopyForm vj Y0 ZT tW tRow)])
      [SOForm.s0 (lrnRowCopyForm vj Y ZT tW tRow)]
    refine v1_s0_1 ?_
    intro ρ σ hsat
    have hsat0 := hsat _ List.mem_cons_self
    rw [sat_applyOpsS0] at hsat0
    have hZ : (evalOps [Sum.inr (Y0, Y)] ρ σ).2 ZT = σ ZT := by
      have hne : ZT ≠ Y0 := by omega
      simp [evalOps, updateEnv, hne]
    have hY0 : (evalOps [Sum.inr (Y0, Y)] ρ σ).2 Y0 = σ Y := by simp [evalOps, updateEnv]
    have hρ : (evalOps [Sum.inr (Y0, Y)] ρ σ).1 = ρ := rfl
    have htW' := eval_evalOps_str_unused Y0 Y ρ σ tW hnotW
    have htR' := eval_evalOps_str_unused Y0 Y ρ σ tRow (hasStrVar_of_max_lt (by omega))
    simp only [lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0,
      List.all_eq_true, List.mem_range] at hsat0 ⊢
    intro i hi
    have hi0 := hsat0 i (htW'.symm ▸ hi)
    have htW_i : tW.eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 = tW.eval (updateEnv ρ vj i) σ := by
      have heq1 : (evalOps [Sum.inr (Y0, Y)] (updateEnv ρ vj i) σ).1 = updateEnv ρ vj i := rfl
      have heq2 : (evalOps [Sum.inr (Y0, Y)] (updateEnv ρ vj i) σ).2 = (evalOps [Sum.inr (Y0, Y)] ρ σ).2 := rfl
      rw [← heq2, ← heq1]; exact eval_evalOps_str_unused Y0 Y (updateEnv ρ vj i) σ tW hnotW
    have htR_i : tRow.eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 =
        tRow.eval (updateEnv ρ vj i) σ := by
      have heq1 : (evalOps [Sum.inr (Y0, Y)] (updateEnv ρ vj i) σ).1 = updateEnv ρ vj i := rfl
      have heq2 : (evalOps [Sum.inr (Y0, Y)] (updateEnv ρ vj i) σ).2 = (evalOps [Sum.inr (Y0, Y)] ρ σ).2 := rfl
      rw [← heq2, ← heq1]
      exact eval_evalOps_str_unused Y0 Y (updateEnv ρ vj i) σ tRow (hasStrVar_of_max_lt (by omega))
    have hidx : ((tRow.mul tW).add (NumTerm.var vj)).eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 =
        ((tRow.mul tW).add (NumTerm.var vj)).eval (updateEnv ρ vj i) σ := by
      change tRow.eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 *
          tW.eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 + updateEnv ρ vj i vj =
        tRow.eval (updateEnv ρ vj i) σ * tW.eval (updateEnv ρ vj i) σ + updateEnv ρ vj i vj
      rw [htR_i, htW_i]
    have hv_idx : (NumTerm.var vj).eval (updateEnv ρ vj i) (evalOps [Sum.inr (Y0, Y)] ρ σ).2 =
        (NumTerm.var vj).eval (updateEnv ρ vj i) σ := rfl
    simpa only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0, hρ, hZ, hY0, hv_idx, hidx] using hi0
  refine V1SOProof.cut (SOForm.s0 (lrnRowCopyForm vj Y ZT tW tRow))
    (V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_singleton] at hγ; subst hγ
        exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun δ hδ => by
        simp only [List.mem_singleton] at hδ; subst hδ
        exact List.mem_cons_self) heq)
    (V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_cons] at hγ ⊢
        rcases hγ with rfl | rfl | hγ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hγ)))
      (fun _ hx => hx)
      (huse Y h1 h2 h3 h4 h5 h6))

/-- Semantic equivalence of `applyOpsS0 [Sum.inr (ZRow, Y), Sum.inl (ys, s)] (lrnRowCopyForm ...)`
and `lrnRowCopyForm vj Y ZT tW s`. -/
theorem sat_applyOps_lrnRowCopy {vj ys ZRow Y ZT : Nat} {tW s : NumTerm}
    (htW_mv : tW.maxVar = 0) (htW_Z : NumTerm.hasStrVar ZRow tW = false)
    (hs_Z : NumTerm.hasStrVar ZRow s = false)
    (hZ : ZRow ≠ ZT) (hvj : vj ≠ ys) (hvj0 : 0 < vj) (hys0 : 0 < ys) (hs_vj : hasNumVarTerm vj s = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (applyOpsS0 [Sum.inr (ZRow, Y), Sum.inl (ys, s)] (lrnRowCopyForm vj ZRow ZT tW (.var ys))) =
      satSigmaB0 ρ σ (lrnRowCopyForm vj Y ZT tW s) := by
  rw [sat_applyOpsS0]
  let ρ' := (evalOps [Sum.inr (ZRow, Y), Sum.inl (ys, s)] ρ σ).1
  let σ' := (evalOps [Sum.inr (ZRow, Y), Sum.inl (ys, s)] ρ σ).2
  have hρ_ys : ρ' ys = s.eval ρ σ := by
    have h1 : ρ' ys = s.eval ρ (updateEnv σ ZRow (σ Y)) := by simp [ρ', evalOps]
    exact h1.trans (eval_updateEnv_str_unused ZRow (σ Y) ρ σ s hs_Z)
  have hσ_ZT : σ' ZT = σ ZT := by simp [σ', evalOps, Ne.symm hZ]
  have hσ_ZR : σ' ZRow = σ Y := by simp [σ', evalOps]
  have htW' : tW.eval ρ' σ' = tW.eval ρ σ := by
    have htW_σ : tW.eval ρ' σ' = tW.eval ρ' (updateEnv σ ZRow (σ Y)) := rfl
    rw [htW_σ, eval_updateEnv_str_unused ZRow (σ Y) ρ' σ tW htW_Z]
    have hne_ys : hasNumVarTerm ys tW = false := hasNumVarTerm_of_maxVar_lt (by omega)
    have hρ'_eq : ρ' = updateEnv ρ ys (s.eval ρ (updateEnv σ ZRow (σ Y))) := rfl
    rw [hρ'_eq]
    exact eval_update_unused_bool tW ρ σ ys _ hne_ys
  have hL : ∀ j,
      satSigmaB0 (updateEnv ρ' vj j) σ' ((SigmaB0Form.mem (NumTerm.var vj) ZRow).iff
        (SigmaB0Form.mem (((NumTerm.var ys).mul tW).add (NumTerm.var vj)) ZT)) =
      satSigmaB0 (updateEnv ρ vj j) σ ((SigmaB0Form.mem (NumTerm.var vj) Y).iff
        (SigmaB0Form.mem ((s.mul tW).add (NumTerm.var vj)) ZT)) := fun j => by
    have htW_j1 : tW.eval (updateEnv ρ' vj j) σ' = tW.eval ρ σ := by
      have hneW : hasNumVarTerm vj tW = false := hasNumVarTerm_of_maxVar_lt (by omega)
      rw [← htW']; exact eval_update_unused_bool tW ρ' σ' vj j hneW
    have htW_j2 : tW.eval (updateEnv ρ vj j) σ = tW.eval ρ σ := by
      have hneW : hasNumVarTerm vj tW = false := hasNumVarTerm_of_maxVar_lt (by omega)
      exact eval_update_unused_bool tW ρ σ vj j hneW
    have hys_j : (updateEnv ρ' vj j) ys = s.eval ρ σ := by
      simp [updateEnv, Ne.symm hvj, hρ_ys]
    have hs_j : s.eval (updateEnv ρ vj j) σ = s.eval ρ σ :=
      eval_update_unused_bool s ρ σ vj j hs_vj
    have hv1 : (updateEnv ρ' vj j) vj = j := by simp [updateEnv]
    have hv2 : (updateEnv ρ vj j) vj = j := by simp [updateEnv]
    have hidx :
        (((NumTerm.var ys).mul tW).add (NumTerm.var vj)).eval (updateEnv ρ' vj j) σ' =
          ((s.mul tW).add (NumTerm.var vj)).eval (updateEnv ρ vj j) σ := by
      change (updateEnv ρ' vj j ys * tW.eval (updateEnv ρ' vj j) σ') + updateEnv ρ' vj j vj =
        (s.eval (updateEnv ρ vj j) σ * tW.eval (updateEnv ρ vj j) σ) + updateEnv ρ vj j vj
      rw [hys_j, htW_j1, hv1, hs_j, htW_j2, hv2]
    change ((!( (σ' ZRow).getD (updateEnv ρ' vj j vj) false) ||
        (σ' ZT).getD ((((NumTerm.var ys).mul tW).add (NumTerm.var vj)).eval (updateEnv ρ' vj j) σ') false) &&
      (!((σ' ZT).getD ((((NumTerm.var ys).mul tW).add (NumTerm.var vj)).eval (updateEnv ρ' vj j) σ') false) ||
        (σ' ZRow).getD (updateEnv ρ' vj j vj) false)) =
      ((!( (σ Y).getD (updateEnv ρ vj j vj) false) ||
        (σ ZT).getD (((s.mul tW).add (NumTerm.var vj)).eval (updateEnv ρ vj j) σ) false) &&
      (!((σ ZT).getD (((s.mul tW).add (NumTerm.var vj)).eval (updateEnv ρ vj j) σ) false) ||
        (σ Y).getD (updateEnv ρ vj j vj) false))
    rw [hσ_ZR, hσ_ZT, hv1, hv2, hidx]
  apply Bool.eq_iff_iff.mpr
  simp only [lrnRowCopyForm, satSigmaB0, List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj; rw [← hL j]; exact h j (htW'.symm ▸ hj)
  · intro h j hj; rw [hL j]; exact h j (htW' ▸ hj)

/-- Lift a semantic `Σ^B_0` implication from `rawS0` + two extra `Σ^B_0` assumptions in `Γrest`. -/
theorem v1_s0_list_head2 {rawS0 : List SigmaB0Form} {g₁ g₂ d : SigmaB0Form}
    {Γrest Δ : List SOForm} (hg₁ : SOForm.s0 g₁ ∈ Γrest) (hg₂ : SOForm.s0 g₂ ∈ Γrest)
    (hsem : ∀ ρ σ, (∀ g ∈ rawS0, satSigmaB0 ρ σ g = true) →
      satSigmaB0 ρ σ g₁ = true → satSigmaB0 ρ σ g₂ = true → satSigmaB0 ρ σ d = true) :
    V1SOProof (List.map SOForm.s0 rawS0 ++ Γrest) (SOForm.s0 d :: Δ) := by
  have h0 : V1SOProof (List.map SOForm.s0 (g₁ :: g₂ :: rawS0)) [SOForm.s0 d] := by
    refine v1_s0_1 ?_
    intro ρ σ hsat
    exact hsem ρ σ
      (fun g hg => hsat g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))
      (hsat g₁ List.mem_cons_self)
      (hsat g₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_map, List.mem_cons] at hγ
      rcases hγ with ⟨g, rfl | rfl | hg, rfl⟩
      · exact List.mem_append_right _ hg₁
      · exact List.mem_append_right _ hg₂
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
    (fun δ hδ => by simp at hδ; subst hδ; exact List.mem_cons_self)
    h0

end PNP.RSUVIsomorphism
