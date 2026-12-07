/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVLevel1Compiler
import PNP.S12FreeCutElimination

/-!
# Level-1 Backward RSUV Compiler (`S¹₂ → V¹`) & Bidirectional `V¹ ≃ S¹₂` Isomorphism

This module establishes the backward Level-1 RSUV proof compiler from single-sorted `S¹₂`
(`FullS12Proof`, `S12Proof`, `S12Proof` with arbitrary `PIND`, `BussBasicAx`, and `Σ₁ᵇ` cuts)
into two-sorted `V¹` (`V1SOProof` and `CookNguyenV1Proof`), together with open `lrn` invariant
induction (`v1_lrn_rowProp_open`), `V¹` proofs of the `PV₁` axioms (`succFunc`, `bitLenFunc`,
`PIND`-step simulation), syntactic two-sorted round-trip equivalence (`v1_roundTrip_iff`), and
the full bidirectional Takeuti / Razborov / Cook–Nguyen RSUV isomorphism
(`v1_rsuv_biinterpretable_s12` : `V¹ ≃_{RSUV} S¹₂`).
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-- Core induction step for proving a `Σ^B_1` invariant along all rows `0 .. yL` of an open `lrn` table. -/
theorem v1_lrn_rowProp_core {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin k.succ → Nat) (ov nB sB yL ZT ys yInd ZRow : Nat)
    (rowInv : SOForm) {Γ Δ : List SOForm}
    (hnB : 0 < nB)
    (hZT_sp : sB + pv1StrSpan (base.lrn step0 step1 bound) < ZT)
    (hZRow_ZT : ZRow ≠ ZT)
    (hZRow_tW : NumTerm.hasStrVar ZRow
      ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) = false)
    (hiv : ∀ i, iv i < sB ∨ sB + pv1StrSpan (base.lrn step0 step1 bound) ≤ iv i)
    (hov : ov < sB ∨ sB + pv1StrSpan (base.lrn step0 step1 bound) ≤ ov)
    (hyL_nB : nB + 3 < yL)
    (hyL_base : maxNumVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < yL)
    (hZT_base : maxStrVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < ZT)
    (hyL_step : maxNumVarSO (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
      ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
      (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
      (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
        (sB + 7) (nB + 6) (sB + 8))
      (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
        (sB + 7) (nB + 6) (sB + 8))) < yL)
    (hZT_step : maxStrVarSO (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
      ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
      (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
      (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
      (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
        (sB + 7) (nB + 6) (sB + 8))
      (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
        (sB + 7) (nB + 6) (sB + 8))) < ZT)
    (hys_gt : maxNumVarSO (applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
      (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
        ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
        (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
        (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8))
        (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8)))) < ys)
    (hyL_ys : yL < ys)
    (hyInd_step : maxNumVarSO (applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
      (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
        ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
        (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
        (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8))
        (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8)))) < yInd)
    (hyInd_Φ : maxNumVarSO (SOForm.or (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL))))
      (SOForm.exStr ZRow ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) (.var ys))).and
          rowInv))) < yInd)
    (hyInd_Γ : ∀ γ ∈ Γ, maxNumVarSO γ < yInd) (hyInd_Δ : ∀ δ ∈ Δ, maxNumVarSO δ < yInd)
    (hsig : IsSigma11b rowInv = true)
    (hnoCapL : noCaptureSubstSO ys (.var yL) rowInv = true)
    (hΓ_row0 : applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
      (SOForm.exStr (sB + 1) ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) .zero)).and
          (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)))) ∈ Γ)
    (hΓ_step : applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
      (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
        ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
        (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
        (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8))
        (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
          (sB + 7) (nB + 6) (sB + 8))) ∈ Γ)
    (hΓ_fin : applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
      (SOForm.exStr (sB + 2) ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)
        ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) (.var nB))).and
          (SOForm.s0 (binEqForm ov (sB + 2) (nB + 4))))) ∈ Γ)
    (hBase : ∀ Z0 Z0', sB + pv1StrSpan (base.lrn step0 step1 bound) < Z0 →
      maxStrVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < Z0 →
      ZT < Z0' → Z0 < Z0' → maxStrVarSO rowInv < Z0' →
      V1SOProof
        (SOForm.s0 (SigmaB0Form.eq (NumTerm.len Z0)
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)) ::
         SOForm.s0 (lrnRowCopyForm (nB + 3) Z0 ZT
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) .zero) ::
         SOForm.s0 (binEqForm Z0' Z0 0) ::
         pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) :: Γ)
        (renameFreeStrSO ZRow Z0' (substNumSO ys .zero rowInv) :: Δ))
    (hStep : ∀ (b : Bool) (yd ZC ZP ZP' ZN ZN' ZB ZS : Nat) (rawS0 : List SigmaB0Form),
      let span := pv1StrSpan (base.lrn step0 step1 bound)
      let tW := (polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one
      sB + span < ZC → sB + span < ZP → sB + span < ZN → sB + span < ZB → sB + span < ZS →
      ZT < ZP' → maxStrVarSO rowInv < ZP' → maxStrList Γ < ZP' →
      ZT < ZN' → ZP' < ZN' → ZN < ZN' → maxStrVarSO rowInv < ZN' →
      (∀ ρ σ, (∀ g ∈ rawS0, satSigmaB0 ρ σ g = true) →
        ρ yd + ρ yInd + 1 = ρ yL ∧
        binWordToNat (σ ZC) = binWordToNat (σ (iv 0)) / 2 ^ ρ yd ∧
        binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ yInd)) ∧
        binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ yInd + 1)) ∧
        (binWordToNat (σ (iv 0))).testBit (ρ yd) = b ∧
        binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB))) →
      V1SOProof
        (List.map SOForm.s0 rawS0 ++
         SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
         SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) ::
         SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) ::
         SOForm.s0 (binEqForm ZP' ZP 0) ::
         SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
         SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
         SOForm.s0 (binEqForm ZN' ZN 0) ::
         pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
         pv1FuncEval (if b = true then step1 else step0)
           (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
         renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) :: Γ)
        (renameFreeStrSO ZRow ZN' (substNumSO ys ((NumTerm.var yInd).add .one) rowInv) :: Δ))
    (hFin : ∀ ZR ZR', ZT < ZR' → maxStrVarSO rowInv < ZR' → maxStrList Γ < ZR' → maxStrList Δ < ZR' →
      V1SOProof
        (SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZR)
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one)) ::
         SOForm.s0 (lrnRowCopyForm (nB + 3) ZR ZT
          ((polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one) (.var yL)) ::
         SOForm.s0 (binEqForm ov ZR (nB + 4)) ::
         SOForm.s0 (binEqForm ZR' ZR 0) ::
         renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) rowInv) :: Γ)
        Δ) :
    V1SOProof Γ Δ := by
  let tW := (polyBoundNumTerm (lenPoly (base.lrn step0 step1 bound)) (sumInputLens iv)).add .one
  have htW_mv : tW.maxVar = 0 := by
    simp only [tW, NumTerm.maxVar]
    exact Nat.max_eq_zero_iff.mpr ⟨maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv), rfl⟩
  have hys_pos : 0 < ys := by omega
  have htW_sub : ∀ s, tW.substNum ys s = tW :=
    fun s => substNumTerm_unused (x := ys) (s := s) (t := tW) (by omega)
  let Φ : SOForm := SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)
  let Ψ : SOForm := SOForm.or (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) Φ
  have hsigΨ : IsSigma11b Ψ = true := by simpa [Ψ, Φ, IsSigma11b] using hsig
  have hncΨ : noCaptureSubstSO ys (.var yL) Ψ = true := by
    have hnc_s0 : noCaptureSubstSO ys (.var yL)
        (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) = true := by
      rw [noCaptureSubstSO.eq_def]
    have hnc_and : noCaptureSubstSO ys (.var yL)
        ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv) = true := by
      rw [noCaptureSubstSO.eq_def]; dsimp only
      exact Bool.and_eq_true_iff.mpr ⟨hnc_s0, hnoCapL⟩
    have hnc_ex : noCaptureSubstSO ys (.var yL) Φ = true := by
      dsimp only [Φ]
      rw [noCaptureSubstSO.eq_def]; dsimp only
      have hvar : NumTerm.hasStrVar ZRow (NumTerm.var yL) = false := by
        rw [NumTerm.hasStrVar.eq_def]
      exact Bool.and_eq_true_iff.mpr ⟨by simp [hvar], hnc_and⟩
    have hnc_neg : noCaptureSubstSO ys (.var yL)
        (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) = true := by
      rw [noCaptureSubstSO.eq_def]
    dsimp only [Ψ]
    rw [noCaptureSubstSO.eq_def]; dsimp only
    exact Bool.and_eq_true_iff.mpr ⟨hnc_neg, hnc_ex⟩
  have hyInd_gt_yL : yL < yInd := by
    have hm := hyInd_Φ
    have hle : maxNumVarSO (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ≤
        maxNumVarSO (SOForm.or (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL))))
          (SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv))) := by
      rw [maxNumVarSO.eq_def]; dsimp only; exact Nat.le_max_left _ _
    have hyL_le : yL ≤ maxNumVarSO (SOForm.s0 (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) := by
      rw [maxNumVarSO.eq_def]; dsimp only
      rw [SigmaB0Form.maxVar.eq_def]; dsimp only
      rw [SigmaB0Form.maxVar.eq_def]; dsimp only
      rw [NumTerm.maxVar.eq_def]; dsimp only
      exact Nat.le_max_right _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans hyL_le hle) hm
  have hΦ_base : V1SOProof Γ (substNumSO ys .zero Ψ :: Δ) := by
    have hΦ_base_sub : V1SOProof Γ (substNumSO ys .zero Φ :: Δ) := by
      refine v1_focusL ?_ hΓ_row0
      refine v1_lrn_row0_elim base step0 step1 bound iv nB sB yL ZT hnB hyL_base hZT_base hZT_sp hiv
        fun Z0 hZ0_sp hZ0_base => ?_
      refine v1_lrn_copy_row_exists (vj := nB + 3) (ZT := ZT) (floor := max Z0 (maxStrVarSO rowInv))
        tW .zero htW_mv (by omega) fun Z0' hZ0'_fl hZ0'_ZT _ _ _ _ => ?_
      have hZ0'_Z0 : Z0 < Z0' := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ0'_fl
      have hZ0'_row : maxStrVarSO rowInv < Z0' := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZ0'_fl
      have hbe0 : V1SOProof
          (SOForm.s0 (SigmaB0Form.eq (NumTerm.len Z0') tW) ::
           SOForm.s0 (lrnRowCopyForm (nB + 3) Z0' ZT tW .zero) ::
           SOForm.s0 (SigmaB0Form.eq (NumTerm.len Z0) tW) ::
           SOForm.s0 (lrnRowCopyForm (nB + 3) Z0 ZT tW .zero) ::
           pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) :: Γ)
          (SOForm.s0 (binEqForm Z0' Z0 0) :: Δ) := by
        refine V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with ⟨_, rfl | rfl | rfl | rfl, rfl⟩
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun δ hδ => by
            simp only [List.mem_singleton] at hδ; subst hδ; exact List.mem_cons_self)
          (v1_s0_1 (Γ := [SigmaB0Form.eq (NumTerm.len Z0') tW, lrnRowCopyForm (nB + 3) Z0' ZT tW .zero,
            SigmaB0Form.eq (NumTerm.len Z0) tW, lrnRowCopyForm (nB + 3) Z0 ZT tW .zero])
            (d := binEqForm Z0' Z0 0) ?_)
        intro ρ σ hsat
        have hL1 : (σ Z0').length = tW.eval ρ σ := by
          have h0 := hsat _ List.mem_cons_self
          simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h0
          exact of_decide_eq_true h0
        have hC1 := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hL2 : (σ Z0).length = tW.eval ρ σ := by
          have h0 := hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h0
          exact of_decide_eq_true h0
        have hC2 := hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
        have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hL1 (by omega) (by rfl) hC1
        have he2 := binWordToNat_eq_extractRow_of_rowCopy rfl hL2 (by omega) (by rfl) hC2
        rw [sat_binEqForm]; exact decide_eq_true (he1.trans he2.symm)
      refine V1SOProof.cut (SOForm.s0 (binEqForm Z0' Z0 0))
        (V1SOProof.weaken (fun _ hx => hx)
          (fun δ hδ => by
            simp only [List.mem_cons] at hδ ⊢
            rcases hδ with rfl | hδ
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hδ)) hbe0) ?_
      dsimp only [Φ]
      rw [substNumSO_exStr, htW_sub, substNumSO_and]
      have hno0 : hasBoundStrSO Z0' rowInv = false := hasBoundStrSO_of_max_lt hZ0'_row
      have hnot0 : hasBoundStrSO Z0'
          ((substNumSO ys .zero (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))).and
            (substNumSO ys .zero rowInv)) = false := by
        rw [hasBoundStrSO.eq_def]; dsimp only
        rw [Bool.or_eq_false_iff]
        exact ⟨hasBoundStrSO_substNumSO (by rw [hasBoundStrSO.eq_def]),
          hasBoundStrSO_substNumSO hno0⟩
      refine V1SOProof.exStrR Z0' hnot0
        (V1SOProof.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) ?_
      rw [renameFreeStrSO_and]
      refine V1SOProof.andR ?_ ?_
      · refine V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_map, List.mem_singleton] at hγ
            rcases hγ with ⟨_, rfl, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun δ hδ => by
            simp only [List.mem_singleton] at hδ; subst hδ; exact List.mem_cons_self)
          (v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) Z0' ZT tW .zero]) ?_)
        intro ρ σ hsat
        have hC := hsat _ List.mem_cons_self
        change satSigmaB0 ρ σ (applyOpsS0 [Sum.inr (ZRow, Z0'), Sum.inl (ys, .zero)]
          (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) = true
        rw [sat_applyOps_lrnRowCopy htW_mv hZRow_tW rfl hZRow_ZT (by omega) (by omega) hys_pos rfl]
        exact hC
      · exact V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_cons] at hγ ⊢
            rcases hγ with rfl | rfl | rfl | rfl | hγ
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hγ))))))
          (fun _ hx => hx)
          (hBase Z0 Z0' hZ0_sp hZ0_base hZ0'_ZT hZ0'_Z0 hZ0'_row)
    dsimp only [Ψ]
    rw [substNumSO_or, substNumSO_s0]
    exact V1SOProof.orR (V1SOProof.weaken (fun _ hx => hx)
      (fun δ hδ => by
        simp only [List.mem_cons] at hδ ⊢
        rcases hδ with rfl | hδ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hδ))
      hΦ_base_sub)
  have hΦ_step : V1SOProof (substNumSO ys (.var yInd) Ψ :: Γ)
      (substNumSO ys ((NumTerm.var yInd).add .one) Ψ :: Δ) := by
    have hΦ_step_right : V1SOProof (substNumSO ys (.var yInd) Φ :: Γ)
        (SOForm.s0 (SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
          (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ::
          substNumSO ys ((NumTerm.var yInd).add .one) Φ :: Δ) := by
      dsimp only [Φ]
      rw [substNumSO_exStr, htW_sub]
      let flP := max ZT (max (maxStrVarSO rowInv) (max (maxStrList Γ) (maxStrList Δ)))
      refine v1_exStrL_any (floor := flP) fun ZP' hZP' _ => ?_
      have hZP'_ZT : ZT < ZP' := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZP'
      have hZP'_row : maxStrVarSO rowInv < ZP' :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZP'
      have hZP'_Γ : maxStrList Γ < ZP' :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_max_right _ _))) hZP'
      have hsplit : V1SOProof
          (SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) ::
           renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
             ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)) :: Γ)
          (SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
           SOForm.s0 (SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
             (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ::
           substNumSO ys ((NumTerm.var yInd).add .one)
             (SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)) :: Δ) := by
        refine V1SOProof.weaken (fun _ hx => by simp at hx)
          (fun δ hδ => by
            simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hδ
            rcases hδ with ⟨_, rfl | rfl, rfl⟩
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (v1_s0_valid [] [SigmaB0Form.lt (.var yInd) (.var yL),
            SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
              (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))] ?_)
        intro ρ σ _
        by_cases hlt : ρ yInd < ρ yL
        · exact ⟨_, List.mem_cons_self, by simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, hlt]⟩
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [satSigmaB0_substNum]
          simp only [satSigmaB0, Bool.not_eq_true', NumTerm.eval, NumTerm.evalLen, updateEnv,
            ↓reduceIte, Nat.ne_of_lt hyL_ys, decide_eq_false_iff_not, Nat.not_le]
          omega
      refine V1SOProof.cut (SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL))) hsplit ?_
      rw [substNumSO_and, renameFreeStrSO_and]
      have hStepMain : V1SOProof
          (renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
            (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
           renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
           SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
           SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ)
          (SOForm.s0 (SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
            (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ::
           substNumSO ys ((NumTerm.var yInd).add .one)
             (SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)) :: Δ) := by
        refine v1_focusL ?_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ_step))))
        have hStepElim : V1SOProof
            (applyOps [Sum.inr (sB, ZT), Sum.inl (nB, .var yL)]
              (lrnStepBodyForm (iv 0) sB (sumInputLens iv) tW
                (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
                (pv1FuncEval bound (fun i => Fin.cases (sB + 3) (fun j => iv j.succ) i) (sB + 6) (nB + 6) (sB + 8))
                (pv1FuncEval step0 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                  (sB + 7) (nB + 6) (sB + 8))
                (pv1FuncEval step1 (fun i => Fin.cases (sB + 3) (fun i => Fin.cases (sB + 4) (fun j => iv j.succ) i) i)
                  (sB + 7) (nB + 6) (sB + 8))) ::
             SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
             SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
             renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
               (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
             renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
             SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ)
            (SOForm.s0 (SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
              (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ::
             substNumSO ys ((NumTerm.var yInd).add .one)
               (SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)) ::
             Δ) := by
          refine v1_lrn_step_elim base step0 step1 bound iv nB sB yL yInd ZT hnB hyL_step hyInd_step hZT_step hZT_sp hiv
            fun b yd ZC ZP ZN ZB ZS rawS0 hZC hZP hZN hZB hZS hraw => ?_
          refine v1_lrn_copy_row_exists (vj := nB + 3) (ZT := ZT) (floor := max ZP' (max ZN (maxStrVarSO rowInv)))
            tW ((NumTerm.var yInd).add .one) htW_mv (by omega) fun ZN' hZN'_fl hZN'_ZT _ _ _ _ => ?_
          have hZN'_ZP' : ZP' < ZN' := lt_of_le_of_lt (Nat.le_max_left _ _) hZN'_fl
          have hZN'_ZN : ZN < ZN' :=
            lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZN'_fl
          have hZN'_row : maxStrVarSO rowInv < ZN' :=
            lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hZN'_fl
          let ΔStep :=
            SOForm.s0 (SigmaB0Form.substNum ys ((NumTerm.var yInd).add .one)
              (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))) ::
            substNumSO ys ((NumTerm.var yInd).add .one)
              (SOForm.exStr ZRow tW ((SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))).and rowInv)) :: Δ
          have hP_eq_raw : V1SOProof
              (List.map SOForm.s0 rawS0 ++
                [SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW),
                 renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                   (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))))])
              (SOForm.s0 (binEqForm ZP' ZP 0) :: ΔStep) := by
            refine V1SOProof.weaken
              (fun γ hγ => by
                rcases List.mem_append.mp hγ with hraw_mem | hrest
                · exact List.mem_append_left _ hraw_mem
                · rcases List.mem_cons.mp hrest with rfl | hrest
                  · exact List.mem_append_right _ List.mem_cons_self
                  · rcases List.mem_cons.mp hrest with rfl | hnil
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact False.elim (List.not_mem_nil hnil))
              (fun _ hx => hx)
              (v1_s0_list_head2
                (g₁ := SigmaB0Form.eq (NumTerm.len ZP') tW)
                (g₂ := applyOpsS0 [Sum.inr (ZRow, ZP'), Sum.inl (ys, .var yInd)]
                  (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))
                List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
            intro ρ σ hsat hLen hC
            have hL' : (σ ZP').length = tW.eval ρ σ := by
              simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hLen
              exact of_decide_eq_true hLen
            have hC' : satSigmaB0 ρ σ (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) = true := by
              rw [sat_applyOps_lrnRowCopy htW_mv hZRow_tW rfl hZRow_ZT (by omega) (by omega) hys_pos
                (by simp [hasNumVarTerm]; omega)] at hC
              exact hC
            have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hL' (by omega)
              (by simp [hasNumVarTerm]; omega) hC'
            have he2 := (hraw ρ σ hsat).2.2.1
            rw [sat_binEqForm]; exact decide_eq_true (he1.trans he2.symm)
          have hP_eq : V1SOProof
              (SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
               SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
               (List.map SOForm.s0 rawS0 ++
                pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                pv1FuncEval (if b = true then step1 else step0)
                  (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                  (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ))
              (SOForm.s0 (binEqForm ZP' ZP 0) :: ΔStep) :=
            V1SOProof.weaken
              (fun γ hγ => by
                rcases List.mem_append.mp hγ with hraw_mem | hrest
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hraw_mem))
                · rcases List.mem_cons.mp hrest with rfl | hrest
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
                  · rcases List.mem_cons.mp hrest with rfl | hnil
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          List.mem_cons_self)))))
                    · exact False.elim (List.not_mem_nil hnil))
              (fun _ hx => hx) hP_eq_raw
          have hN_eq_raw : V1SOProof
              (List.map SOForm.s0 rawS0 ++
                [SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW),
                 SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one))])
              (SOForm.s0 (binEqForm ZN' ZN 0) :: ΔStep) := by
            refine V1SOProof.weaken
              (fun γ hγ => by
                rcases List.mem_append.mp hγ with hraw_mem | hrest
                · exact List.mem_append_left _ hraw_mem
                · rcases List.mem_cons.mp hrest with rfl | hrest
                  · exact List.mem_append_right _ List.mem_cons_self
                  · rcases List.mem_cons.mp hrest with rfl | hnil
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact False.elim (List.not_mem_nil hnil))
              (fun _ hx => hx)
              (v1_s0_list_head2
                (g₁ := SigmaB0Form.eq (NumTerm.len ZN') tW)
                (g₂ := lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one))
                List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) ?_)
            intro ρ σ hsat hLen hC
            have hL' : (σ ZN').length = tW.eval ρ σ := by
              simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hLen
              exact of_decide_eq_true hLen
            have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hL' (by omega)
              (by simp [hasNumVarTerm]; omega) hC
            have he2 := (hraw ρ σ hsat).2.2.2.1
            rw [sat_binEqForm]
            exact decide_eq_true (by simpa [NumTerm.eval, NumTerm.evalLen] using he1.trans he2.symm)
          have hN_eq : V1SOProof
              (SOForm.s0 (binEqForm ZP' ZP 0) ::
               SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
               SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
               (List.map SOForm.s0 rawS0 ++
                pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                pv1FuncEval (if b = true then step1 else step0)
                  (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                  (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ))
              (SOForm.s0 (binEqForm ZN' ZN 0) :: ΔStep) :=
            V1SOProof.weaken
              (fun γ hγ => by
                rcases List.mem_append.mp hγ with hraw_mem | hrest
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ hraw_mem)))
                · rcases List.mem_cons.mp hrest with rfl | hrest
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hrest with rfl | hnil
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact False.elim (List.not_mem_nil hnil))
              (fun _ hx => hx) hN_eq_raw
          have hP_clean_raw : V1SOProof
              [renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))))]
              [SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd))] := by
            change V1SOProof (List.map SOForm.s0 [applyOpsS0 [Sum.inr (ZRow, ZP'), Sum.inl (ys, .var yInd)]
                (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))])
              [SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd))]
            refine v1_s0_1 ?_
            intro ρ σ hsat
            have hC := hsat _ List.mem_cons_self
            rw [sat_applyOps_lrnRowCopy htW_mv hZRow_tW rfl hZRow_ZT (by omega) (by omega) hys_pos
              (by simp [hasNumVarTerm]; omega)] at hC
            exact hC
          have hP_clean : V1SOProof
              (SOForm.s0 (binEqForm ZN' ZN 0) ::
               SOForm.s0 (binEqForm ZP' ZP 0) ::
               SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
               SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
               (List.map SOForm.s0 rawS0 ++
                pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                pv1FuncEval (if b = true then step1 else step0)
                  (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                  (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ))
              (SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) :: ΔStep) :=
            V1SOProof.weaken
              (fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hnil
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
                · exact False.elim (List.not_mem_nil hnil))
              (fun δ hδ => by
                rcases List.mem_cons.mp hδ with rfl | hnil
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil hnil))
              hP_clean_raw
          refine V1SOProof.cut (SOForm.s0 (binEqForm ZP' ZP 0)) hP_eq ?_
          refine V1SOProof.cut (SOForm.s0 (binEqForm ZN' ZN 0)) hN_eq ?_
          refine V1SOProof.cut (SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd))) hP_clean ?_
          have hStep' := hStep b yd ZC ZP ZP' ZN ZN' ZB ZS rawS0 hZC hZP hZN hZB hZS
            hZP'_ZT hZP'_row hZP'_Γ hZN'_ZT hZN'_ZP' hZN'_ZN hZN'_row hraw
          have hStep'' : V1SOProof
              (SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) ::
               SOForm.s0 (binEqForm ZN' ZN 0) ::
               SOForm.s0 (binEqForm ZP' ZP 0) ::
               SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
               SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
               (List.map SOForm.s0 rawS0 ++
                pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                pv1FuncEval (if b = true then step1 else step0)
                  (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                  (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ))
              (renameFreeStrSO ZRow ZN' (substNumSO ys ((NumTerm.var yInd).add .one) rowInv) :: ΔStep) := by
            have inTail : ∀ {x : SOForm},
                x ∈ (pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                  pv1FuncEval (if b = true then step1 else step0)
                    (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                  SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                  renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                    (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                  renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                  SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ) →
                x ∈ (SOForm.s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) ::
                  SOForm.s0 (binEqForm ZN' ZN 0) ::
                  SOForm.s0 (binEqForm ZP' ZP 0) ::
                  SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZN') tW) ::
                  SOForm.s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)) ::
                  (List.map SOForm.s0 rawS0 ++
                    pv1FuncEval bound (fun i => Fin.cases ZC (fun j => iv j.succ) i) ZB (nB + 6) (sB + 8) ::
                    pv1FuncEval (if b = true then step1 else step0)
                      (fun i => Fin.cases ZC (fun i => Fin.cases ZP (fun j => iv j.succ) i) i) ZS (nB + 6) (sB + 8) ::
                    SOForm.s0 (SigmaB0Form.lt (.var yInd) (.var yL)) ::
                    renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd)
                      (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
                    renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) rowInv) ::
                    SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZP') tW) :: Γ)) :=
              fun hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))))
            refine V1SOProof.weaken ?_ ?_ hStep'
            · intro γ hγ
              rcases List.mem_append.mp hγ with hraw_mem | hrest
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hraw_mem)))))
              · rcases List.mem_cons.mp hrest with rfl | hrest
                · exact inTail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                · rcases List.mem_cons.mp hrest with rfl | hrest
                  · exact inTail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
                  · rcases List.mem_cons.mp hrest with rfl | hrest
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hrest with rfl | hrest
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · rcases List.mem_cons.mp hrest with rfl | hrest
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            List.mem_cons_self))
                        · rcases List.mem_cons.mp hrest with rfl | hrest
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ List.mem_cons_self)))
                          · rcases List.mem_cons.mp hrest with rfl | hrest
                            · exact List.mem_cons_of_mem _ List.mem_cons_self
                            · rcases List.mem_cons.mp hrest with rfl | hrest
                              · exact inTail List.mem_cons_self
                              · rcases List.mem_cons.mp hrest with rfl | hrest
                                · exact inTail (List.mem_cons_of_mem _ List.mem_cons_self)
                                · rcases List.mem_cons.mp hrest with rfl | hΓm
                                  · exact inTail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                                  · exact inTail (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                        (List.mem_cons_of_mem _ hΓm))))))
            · intro δ hδ
              rcases List.mem_cons.mp hδ with rfl | hδ
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hδ))
          refine V1SOProof.cut (renameFreeStrSO ZRow ZN' (substNumSO ys ((NumTerm.var yInd).add .one) rowInv))
            hStep'' ?_
          rw [substNumSO_exStr, htW_sub, substNumSO_and]
          have hnoN : hasBoundStrSO ZN' rowInv = false := hasBoundStrSO_of_max_lt hZN'_row
          have hnotN : hasBoundStrSO ZN'
              ((substNumSO ys ((NumTerm.var yInd).add .one)
                  (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))).and
                (substNumSO ys ((NumTerm.var yInd).add .one) rowInv)) = false := by
            rw [hasBoundStrSO.eq_def]; dsimp only
            rw [Bool.or_eq_false_iff]
            exact ⟨hasBoundStrSO_substNumSO (by rw [hasBoundStrSO.eq_def]),
              hasBoundStrSO_substNumSO hnoN⟩
          refine V1SOProof.weaken (fun _ hx => hx) (fun _ hδ => List.mem_cons_of_mem _ hδ) ?_
          refine V1SOProof.exStrR ZN' hnotN
            (V1SOProof.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))) List.mem_cons_self) ?_
          rw [renameFreeStrSO_and]
          refine V1SOProof.andR ?_ (V1SOProof.ax List.mem_cons_self List.mem_cons_self)
          refine V1SOProof.weaken
            (fun γ hγ => by
              simp only [List.mem_map, List.mem_singleton] at hγ
              rcases hγ with ⟨_, rfl, rfl⟩
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            (fun δ hδ => by
              simp only [List.mem_singleton] at hδ; subst hδ; exact List.mem_cons_self)
            (v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) ZN' ZT tW ((NumTerm.var yInd).add .one)]) ?_)
          intro ρ σ hsat
          have hC := hsat _ List.mem_cons_self
          change satSigmaB0 ρ σ (applyOpsS0 [Sum.inr (ZRow, ZN'), Sum.inl (ys, (NumTerm.var yInd).add .one)]
            (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) = true
          rw [sat_applyOps_lrnRowCopy htW_mv hZRow_tW rfl hZRow_ZT (by omega) (by omega) hys_pos
            (by simp [hasNumVarTerm]; omega)]
          exact hC
        exact V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_cons] at hγ ⊢
            rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl | hγ
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hγ)))))
          (fun _ hx => hx) hStepElim
      exact V1SOProof.weaken
        (fun γ hγ => by
          simp only [List.mem_cons] at hγ ⊢
          rcases hγ with rfl | rfl | rfl | hγ
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hγ)))
        (fun _ hx => hx)
        (V1SOProof.andL hStepMain)
    dsimp only [Ψ]
    rw [substNumSO_or, substNumSO_s0, substNumSO_or, substNumSO_s0]
    refine V1SOProof.orR (V1SOProof.orL ?_ hΦ_step_right)
    refine V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_map, List.mem_singleton] at hγ
        rcases hγ with ⟨_, rfl, rfl⟩
        exact List.mem_cons_self)
      (fun δ hδ => by
        simp only [List.mem_singleton] at hδ; subst hδ; exact List.mem_cons_self)
      (v1_s0_1 (Γ := [SigmaB0Form.substNum ys (.var yInd) (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))]) ?_)
    intro ρ σ hsat
    have h1 := hsat _ List.mem_cons_self
    rw [satSigmaB0_substNum] at h1 ⊢
    simp only [satSigmaB0, Bool.not_eq_true', NumTerm.eval, NumTerm.evalLen, updateEnv,
      ↓reduceIte, Nat.ne_of_lt hyL_ys, decide_eq_false_iff_not, Nat.not_le] at h1 ⊢
    omega
  have hind : V1SOProof Γ (substNumSO ys (.var yL) Ψ :: Δ) :=
    V1SOProof.indSigma11b ys yInd (.var yL) Ψ hsigΨ hncΨ ⟨hyInd_Φ, hyInd_Γ, hyInd_Δ⟩ hΦ_base hΦ_step
  refine V1SOProof.cut (substNumSO ys (.var yL) Ψ) hind ?_
  dsimp only [Ψ, Φ]
  rw [substNumSO_or, substNumSO_s0, substNumSO_exStr, htW_sub, substNumSO_and]
  refine V1SOProof.orL ?_ ?_
  · refine V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_map, List.mem_singleton] at hγ
        rcases hγ with ⟨_, rfl, rfl⟩
        exact List.mem_cons_self)
      (fun _ hx => by simp at hx)
      (v1_s0_0 (Γ := [SigmaB0Form.substNum ys (.var yL) (SigmaB0Form.neg (SigmaB0Form.le (.var ys) (.var yL)))]) ?_)
    intro ρ σ hsat
    have h1 := hsat _ List.mem_cons_self
    rw [satSigmaB0_substNum] at h1
    simp only [satSigmaB0, Bool.not_eq_true', NumTerm.eval, NumTerm.evalLen, updateEnv,
      ↓reduceIte, Nat.ne_of_lt hyL_ys, decide_eq_false_iff_not, Nat.not_le] at h1
    omega
  · let flR := max ZT (max (maxStrVarSO rowInv) (max (maxStrList Γ) (maxStrList Δ)))
    refine v1_exStrL_any (floor := flR) fun ZR' hZR' _ => ?_
    have hZR'_ZT : ZT < ZR' := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZR'
    have hZR'_row : maxStrVarSO rowInv < ZR' :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hZR'
    have hZR'_Γ : maxStrList Γ < ZR' :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))) hZR'
    have hZR'_Δ : maxStrList Δ < ZR' :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_max_right _ _))) hZR'
    rw [renameFreeStrSO_and]
    have hFinMain : V1SOProof
        (renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL)
           (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
         renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) rowInv) ::
         SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZR') tW) :: Γ) Δ := by
      refine v1_focusL ?_ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hΓ_fin)))
      refine v1_lrn_rowFin_elim base step0 step1 bound iv ov nB sB yL ZT hnB hyL_nB hZT_sp hiv hov
        fun ZR => ?_
      have heqR : V1SOProof
          (SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZR) tW) ::
           SOForm.s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)) ::
           SOForm.s0 (binEqForm ov ZR (nB + 4)) ::
           renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL)
             (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)))) ::
           renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) rowInv) ::
           SOForm.s0 (SigmaB0Form.eq (NumTerm.len ZR') tW) :: Γ)
          (SOForm.s0 (binEqForm ZR' ZR 0) :: Δ) := by
        refine V1SOProof.weaken
          (fun γ hγ => by
            simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hγ
            rcases hγ with ⟨_, rfl | rfl | rfl | rfl, rfl⟩
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun δ hδ => by
            simp only [List.mem_singleton] at hδ; subst hδ; exact List.mem_cons_self)
          (v1_s0_1 (Γ := [SigmaB0Form.eq (NumTerm.len ZR') tW,
            applyOpsS0 [Sum.inr (ZRow, ZR'), Sum.inl (ys, .var yL)] (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys)),
            SigmaB0Form.eq (NumTerm.len ZR) tW, lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)])
            (d := binEqForm ZR' ZR 0) ?_)
        intro ρ σ hsat
        have hL1 : (σ ZR').length = tW.eval ρ σ := by
          have h0 := hsat _ List.mem_cons_self
          simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h0
          exact of_decide_eq_true h0
        have hC1 := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [sat_applyOps_lrnRowCopy htW_mv hZRow_tW rfl hZRow_ZT (by omega) (by omega) hys_pos
          (by simp [hasNumVarTerm]; omega)] at hC1
        have hL2 : (σ ZR).length = tW.eval ρ σ := by
          have h0 := hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h0
          exact of_decide_eq_true h0
        have hC2 := hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
        have he1 := binWordToNat_eq_extractRow_of_rowCopy rfl hL1 (by omega)
          (by simp [hasNumVarTerm]; omega) hC1
        have he2 := binWordToNat_eq_extractRow_of_rowCopy rfl hL2 (by omega)
          (by simp [hasNumVarTerm]; omega) hC2
        rw [sat_binEqForm]; exact decide_eq_true (he1.trans he2.symm)
      refine V1SOProof.cut (SOForm.s0 (binEqForm ZR' ZR 0)) heqR ?_
      exact V1SOProof.weaken
        (fun γ hγ => by
          simp only [List.mem_cons] at hγ ⊢
          rcases hγ with rfl | rfl | rfl | rfl | rfl | hγ
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hγ)))))))
        (fun _ hx => hx)
        (hFin ZR ZR' hZR'_ZT hZR'_row hZR'_Γ hZR'_Δ)
    exact V1SOProof.weaken
      (fun γ hγ => by
        simp only [List.mem_cons] at hγ ⊢
        rcases hγ with rfl | rfl | hγ
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hγ))
      (fun _ hx => hx)
      (V1SOProof.andL hFinMain)

/-! ## Section 2c: Open `lrn` Row Invariant Wrapper, `succFunc`, and `bitLenFunc` in `V¹` -/

/-- Semantic evaluation of `codeEqOutForm` when `0 < nBase`. -/
theorem sat_codeEqOutForm_pub {m : Nat} (strMap : Fin m → Nat) (c : S11Code m)
    (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word) (outVar nBase : Nat)
    (hpos : 0 < nBase) :
    satSigmaB0 ρ σ (codeEqOutForm strMap c outVar nBase) =
      decide (binWordToNat (σ outVar) = c.eval (fun i => binWordToNat (σ (strMap i)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [codeEqOutForm, satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff,
    beq_iff_eq, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen]
  let N := (σ outVar).length + (s11CodeLenBound strMap c).eval ρ σ
  have ha : binWordToNat (σ outVar) < 2 ^ N :=
    Nat.lt_of_lt_of_le (binWordToNat_lt_two_pow _) (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _))
  have hb : c.eval (fun i => binWordToNat (σ (strMap i))) < 2 ^ N :=
    Nat.lt_of_lt_of_le (bitLen_le_iff_lt_two_pow.mp (bitLen_le_s11CodeLenBound strMap ρ σ c))
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_left _ _))
  constructor
  · intro hall
    rw [← sumPow2Bits_testBit_eq_of_lt N (binWordToNat (σ outVar)) ha,
      ← sumPow2Bits_testBit_eq_of_lt N (c.eval (fun i => binWordToNat (σ (strMap i)))) hb]
    refine sumPow2Bits_congr fun j hj => ?_
    have h := hall j hj
    rw [sat_s11CodeBitForm strMap σ c _ (.var nBase) (nBase + 1) (by omega)
      (by dsimp [NumTerm.maxVar]; omega)] at h
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h; rwa [testBit_binWordToNat]
  · intro heq j _
    rw [sat_s11CodeBitForm strMap σ c _ (.var nBase) (nBase + 1) (by omega)
      (by dsimp [NumTerm.maxVar]; omega)]
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, ← testBit_binWordToNat, heq]

/-- Semantic unpacking of `isCounterTableForm C Z nBase` to row-wise binary lookup. -/
theorem sat_isCounterTableForm {ρ : Nat → Nat} {σ : Nat → ParisWilkieAC0FregeIndependence.Word}
    {C Z nBase : Nat} (hZC : Z ≠ C)
    (hlen : (σ C).length = ((σ Z).length + 1 + 1) * ((σ Z).length + 1))
    (hsat : satSigmaB0 ρ σ (isCounterTableForm C Z nBase) = true) :
    ∀ r ≤ (σ Z).length + 1, ∀ j < (σ Z).length + 1,
      OracleCircuit.lookup (σ C) (r * ((σ Z).length + 1) + j) = r.testBit j := by
  have hspec := (counterTableWord_spec ρ σ C Z nBase hZC).2.2 (σ C) hlen
  refine hspec ?_
  have hupd : updateEnv σ C (σ C) = σ := funext fun Y => by
    dsimp only [updateEnv]; split_ifs with h <;> simp [h]
  rwa [hupd]

private theorem two_pow_le_of_testBit {n k : Nat} (hk : n.testBit k = true) : 2 ^ k ≤ n := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hk
  have hq : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
  have hmul : 1 * 2 ^ k ≤ (n / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hq
  rw [Nat.one_mul, Nat.mul_comm] at hmul
  exact Nat.le_trans hmul (Nat.mul_div_le n (2 ^ k))

private theorem bitLen_le_self : ∀ n : Nat, bitLen n ≤ n
  | 0 => by rw [bitLen_zero]
  | n + 1 => by
      have hpos : 2 ^ (bitLen (n + 1) - 1) ≤ n + 1 := two_pow_bitLen_pred_le (Nat.succ_ne_zero n)
      have hpow : bitLen (n + 1) - 1 + 1 ≤ 2 ^ (bitLen (n + 1) - 1) := Nat.lt_two_pow_self
      have hbl_pos : 0 < bitLen (n + 1) := by
        by_contra h0
        have heq : bitLen (n + 1) = 0 := by omega
        have hlt : n + 1 < 2 ^ 0 := bitLen_le_iff_lt_two_pow.mp (by omega)
        omega
      omega

private theorem v1_s0_from_ctx {Γ Δ : List SOForm} {pre : List SigmaB0Form} {d : SigmaB0Form}
    (hpre : ∀ g ∈ pre, SOForm.s0 g ∈ Γ)
    (hv : ∀ (ρ : Nat → Nat) (σ : Nat → ParisWilkieAC0FregeIndependence.Word),
      (∀ g ∈ pre, satSigmaB0 ρ σ g = true) → satSigmaB0 ρ σ d = true) :
    V1SOProof Γ (.s0 d :: Δ) :=
  V1SOProof.weaken
    (fun γ hm => by
      rcases List.mem_map.mp hm with ⟨g, hg, rfl⟩
      exact hpre g hg)
    (fun δ hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact List.mem_cons_self
      · exact False.elim (List.not_mem_nil hm))
    (v1_s0_1 (Γ := pre) (d := d) hv)

/-- Open `lrn` row-invariant induction wrapper combining `v1_lrn_elim_open` and
`v1_lrn_rowProp_core` without exposing `applyOps` or raw `lrnStepBodyForm` lists. -/
theorem v1_lrn_rowProp_open {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (ov nB sB : Nat)
    (inv : Nat → Nat → Nat → SOForm)
    {Γ Δ : List SOForm} (floorY floorZ : Nat := 0) (hnB : 0 < nB)
    (hiv : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hov : ov < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ ov)
    (hΓ : pv1FuncEval (.lrn base step0 step1 bound) iv ov nB sB ∈ Γ)
    (hinv_sig : ∀ yL ys ZRow, IsSigma11b (inv yL ys ZRow) = true)
    (hinv_noCap : ∀ yL ys ZRow, nB + 4 < yL → yL < ys →
      noCaptureSubstSO ys (.var yL) (inv yL ys ZRow) = true)
    (hBase : ∀ (yL ZT ys yInd ZRow : Nat) (Γ_mid : List SOForm) (Z0 Z0' : Nat),
      floorY < yL → nB + 4 < yL → maxNumList Γ < yL → maxNumList Δ < yL →
      floorZ < ZT → sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT →
      maxStrList Γ < ZT → maxStrList Δ < ZT →
      yL < ys → ys < yInd → maxNumVarSO (inv yL ys ZRow) < yInd → ZT < ZRow →
      (∀ γ ∈ Γ, γ ∈ Γ_mid) →
      .s0 (.lt (.var yL) ((NumTerm.len (iv 0)).add NumTerm.one)) ∈ Γ_mid →
      .s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) ∈ Γ_mid →
      sB + pv1StrSpan (.lrn base step0 step1 bound) < Z0 →
      maxStrVarSO (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)) < Z0 →
      ZT < Z0' → Z0 < Z0' → maxStrVarSO (inv yL ys ZRow) < Z0' →
      let tW := NumTerm.add
        (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      V1SOProof
        (.s0 (.eq (.len Z0) tW) ::
         .s0 (lrnRowCopyForm (nB + 3) Z0 ZT tW .zero) ::
         .s0 (binEqForm Z0' Z0 0) ::
         pv1FuncEval base (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) :: Γ_mid)
        (renameFreeStrSO ZRow Z0' (substNumSO ys .zero (inv yL ys ZRow)) :: Δ))
    (hStep : ∀ (yL ZT ys yInd ZRow : Nat) (Γ_mid : List SOForm)
      (b : Bool) (yd ZC ZP ZP' ZN ZN' ZB ZS : Nat) (rawS0 : List SigmaB0Form),
      let span := pv1StrSpan (.lrn base step0 step1 bound)
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      floorY < yL → nB + 4 < yL → maxNumList Γ < yL → maxNumList Δ < yL →
      floorZ < ZT → sB + span < ZT → maxStrList Γ < ZT → maxStrList Δ < ZT →
      yL < ys → ys < yInd → maxNumVarSO (inv yL ys ZRow) < yInd → ZT < ZRow →
      (∀ γ ∈ Γ, γ ∈ Γ_mid) →
      .s0 (.lt (.var yL) ((NumTerm.len (iv 0)).add NumTerm.one)) ∈ Γ_mid →
      .s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) ∈ Γ_mid →
      sB + span < ZC → sB + span < ZP → sB + span < ZN → sB + span < ZB → sB + span < ZS →
      ZT < ZP' → maxStrVarSO (inv yL ys ZRow) < ZP' → maxStrList Γ_mid < ZP' →
      ZT < ZN' → ZP' < ZN' → ZN < ZN' → maxStrVarSO (inv yL ys ZRow) < ZN' →
      (∀ ρ σ, (∀ g ∈ rawS0, satSigmaB0 ρ σ g = true) →
        ρ yd + ρ yInd + 1 = ρ yL ∧
        binWordToNat (σ ZC) = binWordToNat (σ (iv 0)) / 2 ^ ρ yd ∧
        binWordToNat (σ ZP) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ yInd)) ∧
        binWordToNat (σ ZN) = binWordToNat (extractRow (σ ZT) (tW.eval ρ σ) (ρ yInd + 1)) ∧
        (binWordToNat (σ (iv 0))).testBit (ρ yd) = b ∧
        binWordToNat (σ ZN) = min (binWordToNat (σ ZS)) (binWordToNat (σ ZB))) →
      V1SOProof
        (List.map SOForm.s0 rawS0 ++
         .s0 (.lt (.var yInd) (.var yL)) ::
         .s0 (.eq (.len ZP') tW) ::
         .s0 (lrnRowCopyForm (nB + 3) ZP' ZT tW (.var yInd)) ::
         .s0 (binEqForm ZP' ZP 0) ::
         .s0 (.eq (.len ZN') tW) ::
         .s0 (lrnRowCopyForm (nB + 3) ZN' ZT tW (.add (.var yInd) .one)) ::
         .s0 (binEqForm ZN' ZN 0) ::
         pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8) ::
         pv1FuncEval (if b then step1 else step0)
           (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8) ::
         renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) (inv yL ys ZRow)) :: Γ_mid)
        (renameFreeStrSO ZRow ZN' (substNumSO ys (.add (.var yInd) .one) (inv yL ys ZRow)) :: Δ))
    (hFin : ∀ (yL ZT ys yInd ZRow : Nat) (Γ_mid : List SOForm) (ZR ZR' : Nat),
      let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
      floorY < yL → nB + 4 < yL → maxNumList Γ < yL → maxNumList Δ < yL →
      floorZ < ZT → sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT →
      maxStrList Γ < ZT → maxStrList Δ < ZT →
      yL < ys → ys < yInd → maxNumVarSO (inv yL ys ZRow) < yInd → ZT < ZRow →
      (∀ γ ∈ Γ, γ ∈ Γ_mid) →
      .s0 (.lt (.var yL) ((NumTerm.len (iv 0)).add NumTerm.one)) ∈ Γ_mid →
      .s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1)) ∈ Γ_mid →
      ZT < ZR' → maxStrVarSO (inv yL ys ZRow) < ZR' → maxStrList Γ_mid < ZR' → maxStrList Δ < ZR' →
      V1SOProof
        (.s0 (.eq (.len ZR) tW) ::
         .s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)) ::
         .s0 (binEqForm ov ZR (nB + 4)) ::
         .s0 (binEqForm ZR' ZR 0) ::
         renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) (inv yL ys ZRow)) :: Γ_mid)
        Δ) :
    V1SOProof Γ Δ := by
  let tM0 := sumInputLens iv
  let tW0 := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM0) NumTerm.one
  let baseEval0 := pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8)
  let stepRaw0 := lrnStepBodyForm (iv 0) sB tM0 tW0
    (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
    (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
    (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
    (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
  obtain ⟨flY, hflY1, hflY2, hflY3, _⟩ :=
    exists_gt4 floorY (maxNumVarSO baseEval0) (maxNumVarSO stepRaw0) 0
  obtain ⟨flZ, hflZ1, hflZ2, hflZ3, _⟩ :=
    exists_gt4 floorZ (maxStrVarSO baseEval0) (maxStrVarSO stepRaw0) 0
  refine v1_lrn_elim_open base step0 step1 bound iv ov nB sB flY flZ hnB hΓ
    fun yL ZT hyL_f' hyL_nB hyL_Γ hyL_Δ hZT_f' hZT_sp hZT_Γ hZT_Δ => ?_
  have hyL_f : floorY < yL := Nat.lt_trans hflY1 hyL_f'
  have hyL_base : maxNumVarSO baseEval0 < yL := Nat.lt_trans hflY2 hyL_f'
  have hyL_step : maxNumVarSO stepRaw0 < yL := Nat.lt_trans hflY3 hyL_f'
  have hZT_f : floorZ < ZT := Nat.lt_trans hflZ1 hZT_f'
  have hZT_base : maxStrVarSO baseEval0 < ZT := Nat.lt_trans hflZ2 hZT_f'
  have hZT_step : maxStrVarSO stepRaw0 < ZT := Nat.lt_trans hflZ3 hZT_f'
  let ops := [Sum.inr (sB, ZT), Sum.inl (nB, NumTerm.var yL)]
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) NumTerm.one
  let fRow0 := applyOps ops (.exStr (sB + 1) tW
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 1) sB tW NumTerm.zero)).and
      (pv1FuncEval base (fun j => iv j.succ) (sB + 1) (nB + 6) (sB + 8))))
  let fStep := applyOps ops (lrnStepBodyForm (iv 0) sB tM tW
    (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
    (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
    (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
    (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)))
  let fFin := applyOps ops (.exStr (sB + 2) tW
    ((SOForm.s0 (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB))).and
      (SOForm.s0 (binEqForm ov (sB + 2) (nB + 4)))))
  let fLt := SOForm.s0 (.lt (.var yL) ((NumTerm.len (iv 0)).add NumTerm.one))
  let fBl := SOForm.s0 (isBinBitLenForm (iv 0) (.var yL) (yL + 1))
  let Γ_mid := fLt :: fBl :: fRow0 :: fStep :: fFin :: Γ
  obtain ⟨ys, hys_yL, hys_fStep, _, _⟩ :=
    exists_gt4 (yL + 1) (maxNumVarSO fStep) (maxNumList Γ_mid) (maxNumList Δ)
  obtain ⟨ZRow, hZT_ZRow, hZRow_tW_lt, _, _⟩ :=
    exists_gt4 ZT (maxStrVarTerm tW) (maxStrList Γ_mid) (maxStrList Δ)
  let rowInv := inv yL ys ZRow
  let invWrap : SOForm := .or (.s0 (SigmaB0Form.le (.var ys) (.var yL)).neg)
    (.exStr ZRow tW (.and (.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) rowInv))
  obtain ⟨yInd, hys_yInd, hyInd_Φ, hyInd_Γ_max, hyInd_Δ_max⟩ :=
    exists_gt4 ys (maxNumVarSO invWrap) (maxNumList Γ_mid) (maxNumList Δ)
  have hyL_ys : yL < ys := Nat.lt_trans (Nat.lt_succ_self yL) hys_yL
  have hZRow_ZT : ZRow ≠ ZT := Nat.ne_of_gt hZT_ZRow
  have htW_ZRow : tW.hasStrVar ZRow = false := hasStrVar_of_max_lt hZRow_tW_lt
  have hyL_nB3 : nB + 3 < yL := Nat.lt_trans (Nat.lt_succ_self (nB + 3)) hyL_nB
  have hmem_step : fStep ∈ Γ_mid :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
  have hys_gt : maxNumVarSO fStep < ys := hys_fStep
  have hyInd_step : maxNumVarSO fStep < yInd := Nat.lt_trans hys_gt hys_yInd
  have hyInd_Γ : ∀ γ ∈ Γ_mid, maxNumVarSO γ < yInd := fun _ hγ =>
    Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList hγ) hyInd_Γ_max
  have hyInd_Δ : ∀ δ ∈ Δ, maxNumVarSO δ < yInd := fun _ hδ =>
    Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList hδ) hyInd_Δ_max
  have hinv_yInd : maxNumVarSO rowInv < yInd := by
    have h1 : maxNumVarSO rowInv ≤
        maxNumVarSO (SOForm.and (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) rowInv) :=
      maxNumVarSO_and_right _ _
    have h2 : maxNumVarSO
        (SOForm.and (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) rowInv) ≤
        maxNumVarSO (SOForm.exStr ZRow tW
          (SOForm.and (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) rowInv)) :=
      maxNumVarSO_exStr_le _ _ _
    have h3 : maxNumVarSO (SOForm.exStr ZRow tW
          (SOForm.and (SOForm.s0 (lrnRowCopyForm (nB + 3) ZRow ZT tW (.var ys))) rowInv)) ≤
        maxNumVarSO invWrap := by
      dsimp only [invWrap]; rw [maxNumVarSO.eq_def]; exact Nat.le_max_right _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 h3)) hyInd_Φ
  have hΓ_sub : ∀ γ ∈ Γ, γ ∈ Γ_mid := fun _ hγ =>
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hγ))))
  have hΓ_lt : fLt ∈ Γ_mid := List.mem_cons_self
  have hΓ_bl : fBl ∈ Γ_mid := List.Mem.tail _ List.mem_cons_self
  have hΓ_row0 : fRow0 ∈ Γ_mid := List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
  have hΓ_fin : fFin ∈ Γ_mid :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
  refine v1_lrn_rowProp_core base step0 step1 bound iv ov nB sB yL ZT ys yInd ZRow rowInv
    hnB hZT_sp hZRow_ZT htW_ZRow hiv hov hyL_nB3 hyL_base hZT_base hyL_step hZT_step
    hys_gt hyL_ys hyInd_step hyInd_Φ hyInd_Γ hyInd_Δ (hinv_sig yL ys ZRow)
    (hinv_noCap yL ys ZRow hyL_nB hyL_ys) hΓ_row0 hmem_step hΓ_fin
    (fun Z0 Z0' h0 h1 h2 h3 h4 =>
      hBase yL ZT ys yInd ZRow Γ_mid Z0 Z0' hyL_f hyL_nB hyL_Γ hyL_Δ hZT_f hZT_sp hZT_Γ hZT_Δ
        hyL_ys hys_yInd hinv_yInd hZT_ZRow hΓ_sub hΓ_lt hΓ_bl h0 h1 h2 h3 h4)
    (fun b yd ZC ZP ZP' ZN ZN' ZB ZS rawS0 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      hStep yL ZT ys yInd ZRow Γ_mid b yd ZC ZP ZP' ZN ZN' ZB ZS rawS0
        hyL_f hyL_nB hyL_Γ hyL_Δ hZT_f hZT_sp hZT_Γ hZT_Δ
        hyL_ys hys_yInd hinv_yInd hZT_ZRow hΓ_sub hΓ_lt hΓ_bl
        h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
    (fun ZR ZR' h0 h1 h2 h3 =>
      hFin yL ZT ys yInd ZRow Γ_mid ZR ZR' hyL_f hyL_nB hyL_Γ hyL_Δ hZT_f hZT_sp hZT_Γ hZT_Δ
        hyL_ys hys_yInd hinv_yInd hZT_ZRow hΓ_sub hΓ_lt hΓ_bl h0 h1 h2 h3)

/-- Prove inside `V¹` that `pv1FuncEval succFunc iv ov nB sB` enforces `isSuccBinForm (iv 0) ov jVar iVar`. -/
theorem v1_pv1Eval_succFunc (iv : Fin 1 → Nat) (ov nB sB jVar iVar : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB)
    (hiv : iv 0 < sB ∨ sB + pv1StrSpan succFunc ≤ iv 0)
    (hov : ov < sB ∨ sB + pv1StrSpan succFunc ≤ ov)
    (hΓ : pv1FuncEval succFunc iv ov nB sB ∈ Γ) :
    V1SOProof Γ (.s0 (isSuccBinForm (iv 0) ov jVar iVar) :: Δ) := by
  dsimp only [succFunc] at hiv hov hΓ ⊢
  let baseF : PV1Func false 0 := onePV1 0
  let step0F : PV1Func false 2 :=
    PV1Func.s1.comp fun _ => PV1Func.half.comp fun _ => PV1Func.proj (k := 2) 0
  let step1F : PV1Func false 2 := PV1Func.s0.comp fun _ => PV1Func.proj (k := 2) 1
  let boundF : PV1Func false 1 := PV1Func.s1
  let span := pv1StrSpan (baseF.lrn step0F step1F boundF)
  have hspan_eq : span = 10 := by
    dsimp only [span, baseF, step0F, step1F, boundF, onePV1, pv1StrSpan]; decide
  have hiv_lrn : ∀ i : Fin 1, iv i < sB ∨ sB + span ≤ iv i := fun i => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; exact hiv
  have hov_lrn : ov < sB ∨ sB + span ≤ ov := hov
  let inv (yL ys ZRow : Nat) : SOForm :=
    .bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
      (.s0 (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
        (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3))))
  have hinv_sig : ∀ yL ys ZRow, IsSigma11b (inv yL ys ZRow) = true := fun _ _ _ => rfl
  have hinv_noCap : ∀ yL ys ZRow, nB + 4 < yL → yL < ys →
      noCaptureSubstSO ys (.var yL) (inv yL ys ZRow) = true := by
    intro yL ys ZRow _ hy
    dsimp only [inv]
    rw [noCaptureSubstSO.eq_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), noCaptureSubstSO.eq_def]
    dsimp only [hasNumVarTerm]
    rw [decide_eq_false (by omega)]; rfl
  have hs_ne : ∀ r, r < span → iv 0 ≠ sB + r := fun r hr => by
    rw [hspan_eq] at hr
    have h0 := hiv_lrn 0
    change iv 0 < sB ∨ sB + span ≤ iv 0 at h0
    rw [hspan_eq] at h0
    rcases h0 with hlt | hge <;> omega
  refine v1_lrn_rowProp_open baseF step0F step1F boundF iv ov nB sB inv 0 (iv 0) hnB hiv_lrn hov_lrn hΓ
    hinv_sig hinv_noCap ?_ ?_ ?_
  · intro yL ZT ys yInd ZRow Γ_mid Z0 Z0' _ hyL_nB _ _ hZT_f hZT_sp _ _ hyL_ys hys_yInd _ hZT_ZRow _ hΓ_lt hΓ_bl
      hZ0_sp _ hZT_Z0' hZ0_Z0' _
    have hZ0_ne8 : sB + 8 ≠ Z0 := by
      have hsp10 : pv1StrSpan (baseF.lrn step0F step1F boundF) = 10 := hspan_eq
      omega
    have hiv_ne : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
    refine v1_comp1_elim PV1Func.s1 (fun _ => PV1Func.zero 0) (fun j => iv j.succ) Z0 (nB + 6) (sB + 8) 0
      hZ0_ne8 (fun i => Fin.elim0 i) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      fun W hW _ _ => ?_
    have hgoal_rew : renameFreeStrSO ZRow Z0' (substNumSO ys .zero (inv yL ys ZRow)) =
        .bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
          (.s0 (renameStrS0 ZRow Z0' (SigmaB0Form.substNum ys .zero
            (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
              (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) := by
      dsimp only [inv]
      rw [substNumSO.eq_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), renameFreeStrSO.eq_def]
      simp only [NumTerm.substNum, renameStrTerm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hiv_ne), substNumSO_s0, renameFreeStrSO_s0]
    rw [hgoal_rew]
    refine V1SOProof.bExR (x := ys + 1) (.var yL) (by rw [noCaptureSubstSO.eq_def])
      (V1SOProof.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ hΓ_lt)))))) List.mem_cons_self) ?_
    rw [substNumSO_s0]
    let f0 : SigmaB0Form := binZeroForm W (nB + 6)
    let f1 : SigmaB0Form := codeEqOutForm (fun _ : Fin 1 => W) (.s1 (.cvar 0)) Z0 (nB + 6)
    let f2 : SigmaB0Form := binEqForm Z0' Z0 0
    let f3 : SigmaB0Form := isBinBitLenForm (iv 0) (.var yL) (yL + 1)
    refine v1_s0_from_ctx (pre := [f0, f1, f2, f3]) (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact List.Mem.tail _ List.mem_cons_self
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ hΓ_bl)))))
            · exact False.elim (List.not_mem_nil hg)) fun ρ σ hall => ?_
    simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
    obtain ⟨h0, h1, h2, h3, _⟩ := hall
    rw [sat_binZeroForm, decide_eq_true_eq] at h0
    rw [sat_codeEqOutForm_pub _ _ _ _ _ _ (by omega), decide_eq_true_eq] at h1
    rw [sat_binEqForm, decide_eq_true_eq] at h2
    rw [sat_isBinBitLenForm_var (by omega : yL ≠ yL + 1), decide_eq_true_eq] at h3
    have hZ0'_val : binWordToNat (σ Z0') = 1 := by
      rw [h2, h1]; dsimp only [S11Code.eval]; rw [h0]
    have hlt_pow : binWordToNat (σ (iv 0)) < 2 ^ ρ yL :=
      bitLen_le_iff_lt_two_pow.mp (le_of_eq h3.symm)
    rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum]
    dsimp only [satSigmaB0]
    rw [Bool.and_eq_true, sat_isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)
      (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))
      (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))]
    rw [decide_eq_true_eq, decide_eq_true_eq]
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by omega : ys + 1 ≠ ys), updateEnv_same,
      updateEnv_ne _ _ (by omega : yL ≠ ys), updateEnv_ne _ _ (by omega : yL ≠ ys + 1),
      updateEnv_same, updateEnv_same, updateEnv_ne _ _ hiv_ne]
    refine ⟨Nat.add_zero _, ?_⟩
    rw [hZ0'_val, Nat.div_eq_of_lt hlt_pow]
  · intro yL ZT ys yInd ZRow Γ_mid b yd ZC ZP ZP' ZN ZN' ZB ZS rawS0 _ _ _ hyL_nB _ _
      hZT_f hZT_sp _ _ hyL_ys hys_yInd hyInd_inv hZT_ZRow _ hΓ_lt hΓ_bl hZC_sp hZP_sp hZN_sp hZB_sp hZS_sp
      hZT_ZP' _ _ hZT_ZN' hZP'_ZN' hZN_ZN' _ hSem
    have hys3_yInd : ys + 3 < yInd := Nat.lt_of_le_of_lt (by
      dsimp only [inv, maxNumVarSO, isShiftSuccBinForm, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.bAll, SigmaB0Form.maxVar, NumTerm.maxVar]; omega) hyInd_inv
    have hiv_ne : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
    have hinv_prev_rew : renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) (inv yL ys ZRow)) =
        .bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
          (.s0 (renameStrS0 ZRow ZP' (SigmaB0Form.substNum ys (.var yInd)
            (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
              (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) := by
      dsimp only [inv]
      rw [substNumSO.eq_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), renameFreeStrSO.eq_def]
      simp only [NumTerm.substNum, renameStrTerm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hiv_ne), substNumSO_s0, renameFreeStrSO_s0]
    have hinv_next_rew : renameFreeStrSO ZRow ZN' (substNumSO ys (.add (.var yInd) .one) (inv yL ys ZRow)) =
        .bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
          (.s0 (renameStrS0 ZRow ZN' (SigmaB0Form.substNum ys (.add (.var yInd) .one)
            (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
              (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) := by
      dsimp only [inv]
      rw [substNumSO.eq_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), renameFreeStrSO.eq_def]
      simp only [NumTerm.substNum, renameStrTerm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hiv_ne), substNumSO_s0, renameFreeStrSO_s0]
    rw [hinv_next_rew]
    refine v1_cut1L (renameFreeStrSO ZRow ZP' (substNumSO ys (.var yInd) (inv yL ys ZRow))) ?_ ?_
    · exact V1SOProof.ax (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self)))))))))) List.mem_cons_self
    rw [hinv_prev_rew]
    refine v1_bExL_any (max (ys + 3) yInd) fun ySprev hyS_gt _ => ?_
    have h_step_finish : ∀ (stepsS0 : List SigmaB0Form) (Γs : List SOForm),
        (∀ g ∈ stepsS0, SOForm.s0 g ∈ Γs) →
        (∀ γ ∈ Γ_mid, γ ∈ Γs) →
        (∀ g ∈ rawS0, SOForm.s0 g ∈ Γs) →
        SOForm.s0 (.lt (.var yInd) (.var yL)) ∈ Γs →
        SOForm.s0 (binEqForm ZP' ZP 0) ∈ Γs →
        SOForm.s0 (binEqForm ZN' ZN 0) ∈ Γs →
        SOForm.s0 (SigmaB0Form.substNum (ys + 1) (.var ySprev)
          (renameStrS0 ZRow ZP' (SigmaB0Form.substNum ys (.var yInd)
            (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
              (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) ∈ Γs →
        SOForm.s0 (codeEqOutForm (Fin.cases ZC fun j => iv j.succ) (.s1 (.cvar 0)) ZB (nB + 6)) ∈ Γs →
        (∀ ρ σ, (∀ g ∈ stepsS0, satSigmaB0 ρ σ g = true) →
          (if b then binWordToNat (σ ZS) = 2 * binWordToNat (σ ZP)
           else binWordToNat (σ ZS) = 2 * (binWordToNat (σ ZC) / 2) + 1)) →
        V1SOProof Γs
          (.bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
            (.s0 (renameStrS0 ZRow ZN' (SigmaB0Form.substNum ys (.add (.var yInd) .one)
              (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
                (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) ::
            .s0 (isSuccBinForm (iv 0) ov jVar iVar) :: Δ) := by
      intro stepsS0 Γs hSteps hMid hRaw hLtY hEqP hEqN hPrev hBnd hSemSt
      let vTmp := max ySprev (max yInd yd) + 1
      refine v1_cut1L (.bEx vTmp ((NumTerm.len (iv 0)).add NumTerm.one) (.s0 (.eq (.var vTmp) (.var yd)))) ?_ ?_
      · refine V1SOProof.bExR (x := vTmp) (.var yd) (by rw [noCaptureSubstSO.eq_def]) ?_ ?_
        · refine v1_s0_from_ctx (pre := rawS0 ++ [.lt (.var yL) ((NumTerm.len (iv 0)).add .one)])
            (fun g hg => by
              rcases List.mem_append.mp hg with hr | hl
              · exact hRaw g hr
              · rcases List.mem_cons.mp hl with rfl | hl
                · exact hMid _ hΓ_lt
                · exact False.elim (List.not_mem_nil hl)) fun ρ σ hall => by
            have hr : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g hg =>
              hall g (List.mem_append_left _ hg)
            have hlt := hall (.lt (.var yL) ((NumTerm.len (iv 0)).add .one))
              (List.mem_append_right _ List.mem_cons_self)
            dsimp only [satSigmaB0] at hlt ⊢
            rw [decide_eq_true_eq] at hlt ⊢
            dsimp only [NumTerm.eval, NumTerm.evalLen] at hlt ⊢
            have hyd := (hSem ρ σ hr).1
            omega
        · rw [substNumSO_s0]
          exact V1SOProof.weaken (fun _ hm => False.elim (List.not_mem_nil hm))
            (fun δ hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact List.mem_cons_self
              · exact False.elim (List.not_mem_nil hm))
            (v1_s0_1 (Γ := []) (d := SigmaB0Form.substNum vTmp (.var yd) (.eq (.var vTmp) (.var yd)))
              fun ρ σ _ => by
                rw [satSigmaB0_substNum]
                dsimp only [satSigmaB0]
                rw [decide_eq_true_eq]
                dsimp only [NumTerm.eval, NumTerm.evalLen]
                rw [updateEnv_same, updateEnv_ne _ _ (by omega : yd ≠ vTmp)])
      refine v1_bExL_any (max (ys + 3) (max yInd (max ySprev yd))) fun yFresh hyFr _ => ?_
      refine V1SOProof.bExR (x := ys + 1) (.var yFresh) (by rw [noCaptureSubstSO.eq_def])
        (V1SOProof.ax List.mem_cons_self List.mem_cons_self) ?_
      rw [substNumSO_s0]
      let fEqFr : SigmaB0Form := SigmaB0Form.substNum vTmp (.var yFresh) (.eq (.var vTmp) (.var yd))
      let fLtY : SigmaB0Form := .lt (.var yInd) (.var yL)
      let fEqP : SigmaB0Form := binEqForm ZP' ZP 0
      let fEqN : SigmaB0Form := binEqForm ZN' ZN 0
      let fPrev : SigmaB0Form := SigmaB0Form.substNum (ys + 1) (.var ySprev)
        (renameStrS0 ZRow ZP' (SigmaB0Form.substNum ys (.var yInd)
          (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
            (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))
      let fBnd : SigmaB0Form := codeEqOutForm (Fin.cases ZC fun j => iv j.succ) (.s1 (.cvar 0)) ZB (nB + 6)
      let pre := rawS0 ++ stepsS0 ++ [fEqFr, fLtY, fEqP, fEqN, fPrev, fBnd]
      refine v1_s0_from_ctx (pre := pre) (fun g hg => by
        rcases List.mem_append.mp hg with hrs | htl
        · rcases List.mem_append.mp hrs with hr | hs
          · exact List.Mem.tail _ (List.Mem.tail _ (hRaw g hr))
          · exact List.Mem.tail _ (List.Mem.tail _ (hSteps g hs))
        · rcases List.mem_cons.mp htl with rfl | htl
          · rw [← substNumSO_s0]
            exact List.Mem.tail (SOForm.s0 (.lt (.var yFresh) ((NumTerm.len (iv 0)).add NumTerm.one)))
              List.mem_cons_self
          · rcases List.mem_cons.mp htl with rfl | htl
            · exact List.Mem.tail _ (List.Mem.tail _ hLtY)
            · rcases List.mem_cons.mp htl with rfl | htl
              · exact List.Mem.tail _ (List.Mem.tail _ hEqP)
              · rcases List.mem_cons.mp htl with rfl | htl
                · exact List.Mem.tail _ (List.Mem.tail _ hEqN)
                · rcases List.mem_cons.mp htl with rfl | htl
                  · exact List.Mem.tail _ (List.Mem.tail _ hPrev)
                  · rcases List.mem_cons.mp htl with rfl | htl
                    · exact List.Mem.tail _ (List.Mem.tail _ hBnd)
                    · exact False.elim (List.not_mem_nil htl)) fun ρ σ hall => ?_
      have hr : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g hg =>
        hall g (List.mem_append_left _ (List.mem_append_left _ hg))
      have hs : ∀ g ∈ stepsS0, satSigmaB0 ρ σ g = true := fun g hg =>
        hall g (List.mem_append_left _ (List.mem_append_right _ hg))
      have hfr := hall fEqFr (List.mem_append_right _ List.mem_cons_self)
      have heqP := hall fEqP (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      have heqN := hall fEqN (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))
      have hprev := hall fPrev (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
      have hbnd := hall fBnd (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
      obtain ⟨hyd_sum, hZC_v, _, _, hbit_b, hZN_min⟩ := hSem ρ σ hr
      have hSt_v := hSemSt ρ σ hs
      dsimp only [fEqFr] at hfr
      rw [satSigmaB0_substNum] at hfr
      dsimp only [satSigmaB0, beq_iff_eq] at hfr
      rw [decide_eq_true_eq] at hfr
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hfr
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : yd ≠ vTmp)] at hfr
      rw [sat_binEqForm, decide_eq_true_eq] at heqP heqN
      rw [sat_codeEqOutForm_pub _ _ _ _ _ _ (by omega), decide_eq_true_eq] at hbnd
      have hZB_v : binWordToNat (σ ZB) = 2 * binWordToNat (σ ZC) + 1 := by
        simpa [S11Code.eval] using hbnd
      dsimp only [fPrev] at hprev
      rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum] at hprev
      dsimp only [satSigmaB0] at hprev
      rw [Bool.and_eq_true, sat_isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)
        (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))
        (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))] at hprev
      obtain ⟨hySp_sum, hZP'_v⟩ := hprev
      rw [decide_eq_true_eq] at hySp_sum hZP'_v
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hySp_sum hZP'_v
      simp only [updateEnv_same,
        updateEnv_ne _ _ (by omega : ys + 1 ≠ ys),
        updateEnv_ne _ _ (by omega : yInd ≠ ys + 1),
        updateEnv_ne _ _ (by omega : yL ≠ ys),
        updateEnv_ne _ _ (by omega : yL ≠ ys + 1)] at hySp_sum
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : iv 0 ≠ ZRow),
        updateEnv_ne _ _ (by omega : ys + 1 ≠ ys), updateEnv_same] at hZP'_v
      have hySp_eq : ρ ySprev = ρ yd + 1 := by omega
      rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum]
      dsimp only [satSigmaB0]
      rw [Bool.and_eq_true, sat_isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)
        (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))
        (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))]
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_eq]
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        simp only [updateEnv_same,
          updateEnv_ne _ _ (by omega : ys + 1 ≠ ys),
          updateEnv_ne _ _ (by omega : yInd ≠ ys + 1),
          updateEnv_ne _ _ (by omega : yL ≠ ys),
          updateEnv_ne _ _ (by omega : yL ≠ ys + 1)]
        omega
      rw [decide_eq_true_eq]
      dsimp only [NumTerm.eval, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_ne _ _ (by omega : iv 0 ≠ ZRow),
        updateEnv_ne _ _ (by omega : ys + 1 ≠ ys), updateEnv_same,
        heqN, hZN_min, hfr]
      have hhalf_eq : binWordToNat (σ ZC) / 2 = binWordToNat (σ (iv 0)) / 2 ^ (ρ yd + 1) := by
        rw [hZC_v, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hmod_eq : binWordToNat (σ ZC) % 2 = if b then 1 else 0 := by
        have htb := Nat.testBit_eq_decide_div_mod_eq (x := binWordToNat (σ (iv 0))) (i := ρ yd)
        rw [hbit_b] at htb
        rw [hZC_v, htb]
        rcases Nat.mod_two_eq_zero_or_one (binWordToNat (σ (iv 0)) / 2 ^ ρ yd) with hm0 | hm1
        · rw [hm0]; rfl
        · rw [hm1]; rfl
      have hZS_v : binWordToNat (σ ZS) = binWordToNat (σ ZC) + 1 := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hSt_v hmod_eq
          omega
        · simp only [↓reduceIte] at hSt_v hmod_eq
          rw [hSt_v, ← heqP, hZP'_v, hySp_eq]
          omega
      rw [hZS_v, hZB_v]
      omega
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine v1_comp1_elim PV1Func.s1 (fun _ => PV1Func.half.comp fun _ => PV1Func.proj 0)
        (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8) 0
        (by omega) (fun i => by
          cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i' => cases i' using Fin.cases with
            | zero => dsimp only [Fin.cases_zero, Fin.cases_succ]; omega
            | succ j => exact Fin.elim0 j)
        ?_ fun W₁ hW₁ _ _ => ?_
      · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))))))))
      have hW1_gt : sB + 9 < W₁ := by
        have hm : pv1StrSpan (PV1Func.half.comp fun _ => PV1Func.proj (0 : Fin 2)) = 1 := by
          dsimp [pv1StrSpan]; decide
        have hm2 := Nat.le_max_left (pv1StrSpan (PV1Func.half.comp fun _ => PV1Func.proj (0 : Fin 2)))
          (pv1StrSpan PV1Func.s1)
        have hm3 := Nat.le_max_right 0
          (sB + 8 + max (pv1StrSpan (PV1Func.half.comp fun _ => PV1Func.proj (0 : Fin 2)))
            (pv1StrSpan PV1Func.s1))
        omega
      refine v1_comp1_elim PV1Func.half (fun _ => PV1Func.proj 0)
        (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) W₁ (nB + 6) (sB + 9) 0
        (by omega) (fun i => by
          cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i' => cases i' using Fin.cases with
            | zero => dsimp only [Fin.cases_zero, Fin.cases_succ]; omega
            | succ j => exact Fin.elim0 j)
        List.mem_cons_self fun W₂ hW₂ _ _ => ?_
      let fA : SigmaB0Form := binEqForm W₂ ZC (nB + 6)
      let fB : SigmaB0Form := codeEqOutForm (fun _ : Fin 1 => W₂) (.half (.cvar 0)) W₁ (nB + 6)
      let fC : SigmaB0Form := codeEqOutForm (fun _ : Fin 1 => W₁) (.s1 (.cvar 0)) ZS (nB + 6)
      refine h_step_finish [fA, fB, fC] _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact List.Mem.tail _ List.mem_cons_self
            · rcases List.mem_cons.mp hg with rfl | hg
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
              · exact False.elim (List.not_mem_nil hg)
      · exact fun γ hγ => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hγ))))))))))))))))
      · exact fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ (List.mem_map_of_mem hg)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self)))))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))))))
      · rw [← substNumSO_s0]
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              List.mem_cons_self)))))))))))))
      · intro ρ σ hall
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨ha, hb1, hc, _⟩ := hall
        rw [sat_binEqForm, decide_eq_true_eq] at ha
        rw [sat_codeEqOutForm_pub _ _ _ _ _ _ (by omega), decide_eq_true_eq] at hb1 hc
        dsimp only [S11Code.eval] at hb1 hc
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hc, hb1, ha]
    · simp only [↓reduceIte]
      refine v1_comp1_elim PV1Func.s0 (fun _ => PV1Func.proj 1)
        (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8) 0
        (by omega) (fun i => by
          cases i using Fin.cases with
          | zero => dsimp only [Fin.cases_zero]; omega
          | succ i' => cases i' using Fin.cases with
            | zero => dsimp only [Fin.cases_zero, Fin.cases_succ]; omega
            | succ j => exact Fin.elim0 j)
        ?_ fun W₁ hW₁ _ _ => ?_
      · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ List.mem_cons_self))))))))))
      let fA : SigmaB0Form := binEqForm W₁ ZP (nB + 6)
      let fB : SigmaB0Form := codeEqOutForm (fun _ : Fin 1 => W₁) (.s0 (.cvar 0)) ZS (nB + 6)
      refine h_step_finish [fA, fB] _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hg
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg with rfl | hg
            · exact List.Mem.tail _ List.mem_cons_self
            · exact False.elim (List.not_mem_nil hg)
      · exact fun γ hγ => List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hγ))))))))))))))
      · exact fun g hg => List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ (List.mem_map_of_mem hg)))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.mem_append_right _ List.mem_cons_self))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))))
      · rw [← substNumSO_s0]
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))))))
      · intro ρ σ hall
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨ha, hb1, _⟩ := hall
        rw [sat_binEqForm, decide_eq_true_eq] at ha
        rw [sat_codeEqOutForm_pub _ _ _ _ _ _ (by omega), decide_eq_true_eq] at hb1
        dsimp only [S11Code.eval] at hb1
        simp only [↓reduceIte]
        rw [hb1, ha]
  · intro yL ZT ys yInd ZRow Γ_mid ZR ZR' _ _ _ _ _ hZT_f _ _ _ hyL_ys _ _ hZT_ZRow _ _ _ _ _ _ _
    have hiv_ne : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
    have hinv_fin_rew : renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) (inv yL ys ZRow)) =
        .bEx (ys + 1) ((NumTerm.len (iv 0)).add NumTerm.one)
          (.s0 (renameStrS0 ZRow ZR' (SigmaB0Form.substNum ys (.var yL)
            (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
              (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))) := by
      dsimp only [inv]
      rw [substNumSO.eq_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), renameFreeStrSO.eq_def]
      simp only [NumTerm.substNum, renameStrTerm]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hiv_ne), substNumSO_s0, renameFreeStrSO_s0]
    refine v1_cut1L (renameFreeStrSO ZRow ZR' (substNumSO ys (.var yL) (inv yL ys ZRow)))
      (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
        List.mem_cons_self) ?_
    rw [hinv_fin_rew]
    refine v1_bExL_any (ys + 3) fun ySfin hyS_gt _ => ?_
    let fFin : SigmaB0Form := SigmaB0Form.substNum (ys + 1) (.var ySfin)
      (renameStrS0 ZRow ZR' (SigmaB0Form.substNum ys (.var yL)
        (.and (.eq (.add (.var (ys + 1)) (.var ys)) (.var yL))
          (isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)))))
    let fOv : SigmaB0Form := binEqForm ov ZR (nB + 4)
    let fZR : SigmaB0Form := binEqForm ZR' ZR 0
    refine v1_s0_from_ctx (pre := [fFin, fOv, fZR]) (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [← substNumSO_s0]
        exact List.Mem.tail _ List.mem_cons_self
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ List.mem_cons_self))))
          · exact False.elim (List.not_mem_nil hg)) fun ρ σ hall => ?_
    simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
    obtain ⟨hfin, hovEq, hzrEq, _⟩ := hall
    rw [sat_binEqForm, decide_eq_true_eq] at hovEq hzrEq
    dsimp only [fFin] at hfin
    rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum] at hfin
    dsimp only [satSigmaB0] at hfin
    rw [Bool.and_eq_true, sat_isShiftSuccBinForm (iv 0) (.var (ys + 1)) ZRow (ys + 2) (ys + 3)
      (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))
      (by dsimp [hasNumVarTerm]; exact decide_eq_false (by omega))] at hfin
    obtain ⟨hy0, hsh⟩ := hfin
    rw [decide_eq_true_eq] at hy0 hsh
    dsimp only [NumTerm.eval, NumTerm.evalLen] at hy0 hsh
    simp only [updateEnv_same,
      updateEnv_ne _ _ (by omega : ys + 1 ≠ ys),
      updateEnv_ne _ _ (by omega : yL ≠ ys),
      updateEnv_ne _ _ (by omega : yL ≠ ys + 1)] at hy0
    simp only [updateEnv_same, updateEnv_ne _ _ hiv_ne] at hsh
    rw [updateEnv_ne _ _ (by omega : ys + 1 ≠ ys), updateEnv_same] at hsh
    have h0 : ρ ySfin = 0 := by omega
    rw [sat_isSuccBinForm, decide_eq_true_eq, hovEq, ← hzrEq, hsh, h0, Nat.pow_zero, Nat.div_one]

/-- Prove inside `V¹` (with an existing counter table `C` for `iv 0`) that
`pv1FuncEval bitLenFunc iv ov nB sB` witnesses `∃ yL < |iv 0| + 1, isBinBitLenForm ∧ rowEqBinForm`. -/
theorem v1_pv1Eval_bitLenFunc_withTable (iv : Fin 1 → Nat) (ov nB sB C nC yOut nY nR : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB) (hnR : 0 < nR) (hC_ne : iv 0 ≠ C)
    (hyOut_nY : yOut ≠ nY) (_hyOut_nY1 : yOut ≠ nY + 1) (hyOut_nR : yOut ≠ nR)
    (hiv : iv 0 < sB ∨ sB + pv1StrSpan bitLenFunc ≤ iv 0)
    (hov : ov < sB ∨ sB + pv1StrSpan bitLenFunc ≤ ov)
    (hΓ_ctLen : .s0 (.eq (.len C)
      ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
        ((NumTerm.len (iv 0)).add NumTerm.one))) ∈ Γ)
    (hΓ_ct : .s0 (isCounterTableForm C (iv 0) nC) ∈ Γ)
    (hΓ : pv1FuncEval bitLenFunc iv ov nB sB ∈ Γ) :
    V1SOProof Γ
      (.bEx yOut ((NumTerm.len (iv 0)).add NumTerm.one)
        (.and (.s0 (isBinBitLenForm (iv 0) (.var yOut) nY))
          (.s0 (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var yOut) nR))) :: Δ) := by
  have hspan_ge12 : 12 ≤ pv1StrSpan bitLenFunc := by
    have hsp : pv1StrSpan bitLenFunc = 19 := by
      dsimp only [bitLenFunc, succFunc, onePV1, pv1StrSpan]; decide
    omega
  have hsp19 : pv1StrSpan
      ((PV1Func.zero 0).lrn (succFunc.comp fun _ => PV1Func.proj (k := 2) 1)
        (succFunc.comp fun _ => PV1Func.proj (k := 2) 1) (PV1Func.proj (k := 1) 0)) = 19 := by
    dsimp only [succFunc, onePV1, pv1StrSpan]; decide
  dsimp only [bitLenFunc] at hiv hov hΓ
  have hiv_lrn : ∀ i : Fin 1, iv i < sB ∨
      sB + pv1StrSpan ((PV1Func.zero 0).lrn (succFunc.comp fun _ => PV1Func.proj (k := 2) 1)
        (succFunc.comp fun _ => PV1Func.proj (k := 2) 1) (PV1Func.proj (k := 1) 0)) ≤ iv i :=
    fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hiv
  let tL := NumTerm.add (.len (iv 0)) .one
  let inv (yL ys ZRow : Nat) : SOForm := .s0 (rowEqBinForm ZRow C tL (.var ys) (ys + 1))
  have hinv_sig : ∀ yL ys ZRow, IsSigma11b (inv yL ys ZRow) = true := fun _ _ _ => rfl
  have hinv_noCap : ∀ yL ys ZRow, nB + 4 < yL → yL < ys →
      noCaptureSubstSO ys (.var yL) (inv yL ys ZRow) = true := fun _ _ _ _ _ => rfl
  have hs_ne : ∀ r, r < pv1StrSpan bitLenFunc → iv 0 ≠ sB + r := fun r hr => by
    have hsp : pv1StrSpan bitLenFunc = 19 := by dsimp only [bitLenFunc, succFunc, onePV1, pv1StrSpan]; decide
    have h0 := hiv_lrn 0; rw [hsp19] at h0; rw [hsp] at hr
    rcases h0 with hlt | hge <;> omega
  have hC_lt : C ≤ maxStrList Γ :=
    Nat.le_trans (by dsimp [maxStrVarSO, isCounterTableForm, maxStrVarS0, maxStrVarTerm]; omega)
      (maxStrVarSO_le_maxStrList hΓ_ct)
  refine v1_lrn_rowProp_open (PV1Func.zero 0)
    (succFunc.comp fun _ => PV1Func.proj (k := 2) 1)
    (succFunc.comp fun _ => PV1Func.proj (k := 2) 1)
    (PV1Func.proj (k := 1) 0) iv ov nB sB inv
    (max yOut (max nY nR) + 2) (iv 0) hnB hiv_lrn hov hΓ hinv_sig hinv_noCap ?_ ?_ ?_
  · intro yL ZT ys yInd ZRow Γ_mid Z0 Z0' _ _ _ _ hZT_f hZT_sp hZT_Γ _ _ _ _ hZT_ZRow hΓ_sub _ _
      _ _ _ hZ0_Z0' _
    let fZ0 : SigmaB0Form := binZeroForm Z0 (nB + 6)
    let fEq0 : SigmaB0Form := binEqForm Z0' Z0 0
    let fCtLen : SigmaB0Form :=
      .eq (.len C) ((((NumTerm.len (iv 0)).add .one).add .one).mul ((NumTerm.len (iv 0)).add .one))
    let fCt : SigmaB0Form := isCounterTableForm C (iv 0) nC
    refine v1_s0_from_ctx (pre := [fZ0, fEq0, fCtLen, fCt]) (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (hΓ_sub _ hΓ_ctLen))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (hΓ_sub _ hΓ_ct)))))
      fun ρ σ hall => ?_
    simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
    obtain ⟨hz, heq, hctLen, hct, _⟩ := hall
    rw [sat_binZeroForm, decide_eq_true_eq] at hz
    rw [sat_binEqForm, decide_eq_true_eq] at heq
    dsimp only [fCtLen, satSigmaB0] at hctLen
    rw [decide_eq_true_eq] at hctLen
    dsimp only [NumTerm.eval, NumTerm.evalLen] at hctLen
    have hCT0 := sat_isCounterTableForm hC_ne hctLen hct
    have hC_ZRow : C ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hC_lt hZT_Γ) hZT_ZRow)
    have hiv_ZRow : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
    rw [satSigmaB0_renameStrS0', satSigmaB0_substNum,
      sat_rowEqBinForm (by dsimp [tL, NumTerm.maxVar]; omega)
        (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega : ys ≠ ys + 1)])
        (by
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_ne _ _ hiv_ZRow]
          exact Nat.zero_le _)
        (by
          intro r hr j hj
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hr hj ⊢
          rw [updateEnv_ne _ _ hiv_ZRow] at hr hj
          rw [updateEnv_ne _ _ hiv_ZRow, updateEnv_ne _ _ hC_ZRow]
          exact hCT0 r hr j hj),
      decide_eq_true_eq]
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [updateEnv_same, updateEnv_same]
    rw [heq, hz]
  · intro yL ZT ys yInd ZRow Γ_mid b yd ZC ZP ZP' ZN ZN' ZB ZS rawS0 _ _ _ _ _ _
      hZT_f hZT_sp hZT_Γ _ hyL_ys hys_yInd _ hZT_ZRow hΓ_sub _ hΓ_bl hZC_sp hZP_sp _ _ hZS_sp
      _ _ _ _ _ _ _ hSem
    refine v1_comp1_elim succFunc (fun _ => PV1Func.proj (k := 2) 1)
      (Fin.cases ZC (Fin.cases ZP fun j => iv j.succ)) ZS (nB + 6) (sB + 8) 0
      (by omega) (fun i => by
        cases i using Fin.cases with
        | zero => dsimp only [Fin.cases_zero]; omega
        | succ i' => cases i' using Fin.cases with
          | zero => dsimp only [Fin.cases_zero, Fin.cases_succ]; omega
          | succ j => exact Fin.elim0 j)
      ?_ fun W hW _ _ => ?_
    · cases b <;> exact List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          List.mem_cons_self))))))))
    have hW_gt : sB + 9 + pv1StrSpan succFunc ≤ W := by
      have hsp : pv1StrSpan (PV1Func.proj (k := 2) 1 : PV1Func false 2) = 0 := rfl
      have h1 := Nat.le_max_right (pv1StrSpan (PV1Func.proj (k := 2) 1 : PV1Func false 2))
        (pv1StrSpan succFunc)
      have h2 := Nat.le_max_right 0
        (sB + 8 + max (pv1StrSpan (PV1Func.proj (k := 2) 1 : PV1Func false 2)) (pv1StrSpan succFunc))
      omega
    refine v1_cut1L (.s0 (isSuccBinForm W ZS 0 1))
      (v1_pv1Eval_succFunc (fun _ => W) ZS (nB + 6) (sB + 9) 0 1 (by omega)
        (Or.inr hW_gt) (Or.inr (by
          have hsp10 : pv1StrSpan succFunc = 10 := by dsimp [succFunc, onePV1, pv1StrSpan]; decide
          omega))
        (List.Mem.tail _ List.mem_cons_self)) ?_
    let fSucc : SigmaB0Form := isSuccBinForm W ZS 0 1
    let fEqW : SigmaB0Form := binEqForm W ZP (nB + 6)
    let fBnd : SigmaB0Form := binEqForm ZB ZC (nB + 6)
    let fLt : SigmaB0Form := .lt (.var yInd) (.var yL)
    let fEqP : SigmaB0Form := binEqForm ZP' ZP 0
    let fEqN : SigmaB0Form := binEqForm ZN' ZN 0
    let fPrev : SigmaB0Form := renameStrS0 ZRow ZP'
      (SigmaB0Form.substNum ys (.var yInd) (rowEqBinForm ZRow C tL (.var ys) (ys + 1)))
    let fBl : SigmaB0Form := isBinBitLenForm (iv 0) (.var yL) (yL + 1)
    let fCtLen : SigmaB0Form :=
      .eq (.len C) ((((NumTerm.len (iv 0)).add .one).add .one).mul ((NumTerm.len (iv 0)).add .one))
    let fCt : SigmaB0Form := isCounterTableForm C (iv 0) nC
    let sh3 {α : Type _} {a b c : α} {xs : List α} (h : a ∈ xs) : a ∈ b :: c :: xs :=
      List.Mem.tail _ (List.Mem.tail _ h)
    let pre := rawS0 ++ [fSucc, fEqW, fBnd, fLt, fEqP, fEqN, fPrev, fBl, fCtLen, fCt]
    refine v1_s0_from_ctx (pre := pre) (fun g hg => by
      rcases List.mem_append.mp hg with hr | htl
      · exact List.Mem.tail _ (sh3 (List.mem_append_left _ (List.mem_map_of_mem hr)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htl
        rcases htl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.Mem.tail _ List.mem_cons_self
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact List.mem_cons_self | apply List.Mem.tail))))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ List.mem_cons_self))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact List.mem_cons_self | apply List.Mem.tail))))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact List.mem_cons_self | apply List.Mem.tail))))
        · rw [← renameFreeStrSO_s0, ← substNumSO_s0]
          exact List.Mem.tail _ (sh3 (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))))))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact hΓ_bl | apply List.Mem.tail))))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact hΓ_sub _ hΓ_ctLen | apply List.Mem.tail))))
        · exact List.Mem.tail _ (sh3 (List.mem_append_right _ (by
            repeat (first | exact hΓ_sub _ hΓ_ct | apply List.Mem.tail))))) fun ρ σ hall => ?_
    have hr : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g hg =>
      hall g (List.mem_append_left _ hg)
    have hsucc := hall fSucc (List.mem_append_right _ List.mem_cons_self)
    have heqw := hall fEqW (List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
    have hbnd := hall fBnd (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    have hlt := hall fLt (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      List.mem_cons_self))))
    have heqP := hall fEqP (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ List.mem_cons_self)))))
    have heqN := hall fEqN (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
    have hprev := hall fPrev (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))))
    have hbl := hall fBl (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))))
    have hctLen := hall fCtLen (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        List.mem_cons_self)))))))))
    have hct := hall fCt (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))))))
    obtain ⟨hyd_sum, hZC_v, _, _, _, hZN_min⟩ := hSem ρ σ hr
    rw [sat_isSuccBinForm, decide_eq_true_eq] at hsucc
    rw [sat_binEqForm, decide_eq_true_eq] at heqw hbnd heqP heqN
    dsimp only [fLt, satSigmaB0] at hlt
    rw [decide_eq_true_eq] at hlt
    dsimp only [NumTerm.eval, NumTerm.evalLen] at hlt
    rw [sat_isBinBitLenForm_var (by omega : yL ≠ yL + 1), decide_eq_true_eq] at hbl
    dsimp only [fCtLen, satSigmaB0] at hctLen
    rw [decide_eq_true_eq] at hctLen
    dsimp only [NumTerm.eval, NumTerm.evalLen] at hctLen
    have hCT_rows := sat_isCounterTableForm hC_ne hctLen hct
    have hC_ZRow : C ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hC_lt hZT_Γ) hZT_ZRow)
    have hiv_ZRow : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
    have hL_le : ρ yL ≤ (σ (iv 0)).length := by rw [hbl]; exact bitLen_binWordToNat_le _
    dsimp only [fPrev] at hprev
    rw [satSigmaB0_renameStrS0', satSigmaB0_substNum,
      sat_rowEqBinForm (by dsimp [tL, NumTerm.maxVar]; omega)
        (fun a => by
          dsimp only [NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega : ys ≠ ys + 1)])
        (by
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_ne _ _ hiv_ZRow]; omega)
        (by
          intro r hr j hj
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hr hj ⊢
          rw [updateEnv_ne _ _ hiv_ZRow] at hr hj
          rw [updateEnv_ne _ _ hiv_ZRow, updateEnv_ne _ _ hC_ZRow]
          exact hCT_rows r hr j hj),
      decide_eq_true_eq] at hprev
    have hZS_v : binWordToNat (σ ZS) = ρ yInd + 1 := by
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hprev
      rw [updateEnv_same, updateEnv_same] at hprev
      rw [hsucc, heqw, ← heqP, hprev]
    have hx_pos : binWordToNat (σ (iv 0)) ≠ 0 := fun hz => by
      rw [hz, bitLen_zero] at hbl; omega
    have hbl_pos : 0 < ρ yL := by
      rw [hbl]
      exact Nat.pos_of_ne_zero fun h0 => hx_pos (by
        have := bitLen_le_iff_lt_two_pow.mp (le_of_eq h0); omega)
    have h_msb : (binWordToNat (σ (iv 0))).testBit (ρ yL - 1) = true := by
      have hpow := two_pow_bitLen_pred_le hx_pos
      have hlt_p : binWordToNat (σ (iv 0)) < 2 ^ (bitLen (binWordToNat (σ (iv 0)))) :=
        bitLen_le_iff_lt_two_pow.mp (le_refl _)
      rw [← hbl] at hpow hlt_p
      have hq1 : binWordToNat (σ (iv 0)) / 2 ^ (ρ yL - 1) = 1 := by
        have h2 : 2 ^ ρ yL = 2 ^ (ρ yL - 1) * 2 := by
          conv_lhs => rw [show ρ yL = (ρ yL - 1) + 1 by omega, Nat.pow_succ]
        rw [h2] at hlt_p
        exact Nat.div_eq_of_lt_le (by simpa only [Nat.one_mul] using hpow) (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, hq1]; decide
    have hZC_bit : (binWordToNat (σ ZC)).testBit (ρ yInd) = true := by
      rw [hZC_v, testBit_div_two_pow, show ρ yd + ρ yInd = ρ yL - 1 by omega]; exact h_msb
    have hZC_ge : ρ yInd + 1 ≤ binWordToNat (σ ZC) :=
      Nat.le_trans Nat.lt_two_pow_self (two_pow_le_of_testBit hZC_bit)
    rw [satSigmaB0_renameStrS0', satSigmaB0_substNum,
      sat_rowEqBinForm (by dsimp [tL, NumTerm.maxVar]; omega)
        (fun a => by
          dsimp only [NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega : ys ≠ ys + 1)])
        (by
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, updateEnv_ne _ _ hiv_ZRow]
          omega)
        (by
          intro r hr j hj
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hr hj ⊢
          rw [updateEnv_ne _ _ hiv_ZRow] at hr hj
          rw [updateEnv_ne _ _ hiv_ZRow, updateEnv_ne _ _ hC_ZRow]
          exact hCT_rows r hr j hj),
      decide_eq_true_eq]
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [updateEnv_same, updateEnv_same]
    rw [heqN, hZN_min, hZS_v, hbnd]
    exact Nat.min_eq_left hZC_ge
  · intro yL ZT ys yInd ZRow Γ_mid ZR ZR' _ hyL_f _ _ _ hZT_f _ hZT_Γ _
      hyL_ys _ _ hZT_ZRow hΓ_sub hΓ_lt hΓ_bl _ _ _ _
    have hyn_lt : nY + 1 < yL := by omega
    have hr_lt : nR < yL := by omega
    have hyo_lt : yOut < yL := by omega
    refine V1SOProof.bExR (x := yOut) (.var yL) (by dsimp only [noCaptureSubstSO]; rfl)
      (V1SOProof.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ hΓ_lt))))) List.mem_cons_self) ?_
    rw [substNumSO_and, substNumSO_s0, substNumSO_s0]
    refine V1SOProof.andR ?_ ?_
    · refine v1_s0_from_ctx (pre := [isBinBitLenForm (iv 0) (.var yL) (yL + 1)]) (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ hΓ_bl))))) fun ρ σ hall => by
          have h := hall _ List.mem_cons_self
          rw [sat_isBinBitLenForm_var (by omega : yL ≠ yL + 1), decide_eq_true_eq] at h
          rw [satSigmaB0_substNum, sat_isBinBitLenForm_var hyOut_nY, decide_eq_true_eq]
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; rw [updateEnv_same]; exact h
    · let fOv : SigmaB0Form := binEqForm ov ZR (nB + 4)
      let fZr : SigmaB0Form := binEqForm ZR' ZR 0
      let fRow : SigmaB0Form := renameStrS0 ZRow ZR'
        (SigmaB0Form.substNum ys (.var yL) (rowEqBinForm ZRow C tL (.var ys) (ys + 1)))
      let fBl : SigmaB0Form := isBinBitLenForm (iv 0) (.var yL) (yL + 1)
      let fCtLen : SigmaB0Form :=
        .eq (.len C) ((((NumTerm.len (iv 0)).add .one).add .one).mul ((NumTerm.len (iv 0)).add .one))
      let fCt : SigmaB0Form := isCounterTableForm C (iv 0) nC
      refine v1_s0_from_ctx (pre := [fOv, fZr, fRow, fBl, fCtLen, fCt]) (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · rw [← renameFreeStrSO_s0, ← substNumSO_s0]
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            List.mem_cons_self)))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ hΓ_bl))))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (hΓ_sub _ hΓ_ctLen)))))
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (hΓ_sub _ hΓ_ct)))))) fun ρ σ hall => ?_
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨hov, hzr, hrow, hbl, hctLen, hct, _⟩ := hall
      rw [sat_binEqForm, decide_eq_true_eq] at hov hzr
      rw [sat_isBinBitLenForm_var (by omega : yL ≠ yL + 1), decide_eq_true_eq] at hbl
      dsimp only [fCtLen, satSigmaB0] at hctLen
      rw [decide_eq_true_eq] at hctLen
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hctLen
      have hCT_rows := sat_isCounterTableForm hC_ne hctLen hct
      have hC_ZRow : C ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hC_lt hZT_Γ) hZT_ZRow)
      have hiv_ZRow : iv 0 ≠ ZRow := Nat.ne_of_lt (Nat.lt_trans hZT_f hZT_ZRow)
      have hL_le : ρ yL ≤ (σ (iv 0)).length := by rw [hbl]; exact bitLen_binWordToNat_le _
      dsimp only [fRow] at hrow
      rw [satSigmaB0_renameStrS0', satSigmaB0_substNum,
        sat_rowEqBinForm (by dsimp [tL, NumTerm.maxVar]; omega)
          (fun a => by
            dsimp only [NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega : ys ≠ ys + 1)])
          (by
            dsimp only [tL, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, updateEnv_ne _ _ hiv_ZRow]
            omega)
          (by
            intro r hr j hj
            dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hr hj ⊢
            rw [updateEnv_ne _ _ hiv_ZRow] at hr hj
            rw [updateEnv_ne _ _ hiv_ZRow, updateEnv_ne _ _ hC_ZRow]
            exact hCT_rows r hr j hj),
        decide_eq_true_eq] at hrow
      rw [satSigmaB0_substNum,
        sat_rowEqBinForm (by dsimp [tL, NumTerm.maxVar]; omega)
          (fun a => by
            dsimp only [NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_ne _ _ hyOut_nR])
          (by dsimp only [tL, NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
          (fun r hr j hj => by
            dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hr hj
            exact hCT_rows r hr j hj),
        decide_eq_true_eq]
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hrow ⊢
      rw [updateEnv_same, updateEnv_same] at hrow
      rw [updateEnv_same]
      rw [hov, ← hzr, hrow]

private theorem v1_rename_counterTable_ctx (flC C Z : Nat) {Γ Δ : List SOForm}
    (hZC : Z ≠ flC) (_hC_ne : C ≠ flC)
    (hΓ : renameFreeStrSO flC C (.s0 (isCounterTableForm flC Z 0)) ∈ Γ) :
    V1SOProof Γ (.s0 (isCounterTableForm C Z 0) :: Δ) := by
  refine v1_s0_from_ctx (pre := [renameStrS0 flC C (isCounterTableForm flC Z 0)])
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      rwa [← renameFreeStrSO_s0])
    fun ρ σ hall => ?_
  have h := hall _ List.mem_cons_self
  rw [satSigmaB0_renameStrS0'] at h
  dsimp only [isCounterTableForm] at h ⊢
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    satSigmaB0_iff, satSigmaB0_xorForm, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
    updateEnv_same, updateEnv_ne _ _ hZC] at h ⊢
  exact h

private theorem v1_with_bitLen_eval (iv : Fin 1 → Nat) (ov nB sB : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB)
    (hiv : iv 0 < sB ∨ sB + pv1StrSpan bitLenFunc ≤ iv 0)
    (hov : ov < sB ∨ sB + pv1StrSpan bitLenFunc ≤ ov)
    (hΓ : pv1FuncEval bitLenFunc iv ov nB sB ∈ Γ)
    (huse : ∀ (C yL : Nat), iv 0 ≠ C → 3 < yL →
      let fCtLen : SigmaB0Form := .eq (.len C)
        ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
          ((NumTerm.len (iv 0)).add NumTerm.one))
      let fBl := SigmaB0Form.substNum 0 (.var yL) (isBinBitLenForm (iv 0) (.var 0) 1)
      let fRow := SigmaB0Form.substNum 0 (.var yL)
        (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var 0) 3)
      V1SOProof (.s0 fBl :: .s0 fRow :: .s0 fCtLen :: .s0 (isCounterTableForm C (iv 0) 0) :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let flC := max (iv 0) (max ov (maxStrList Γ)) + 1
  refine V1SOProof.cut (.exStr flC
      ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
        ((NumTerm.len (iv 0)).add NumTerm.one))
      (.s0 (isCounterTableForm flC (iv 0) 0)))
    (v1_counterTable_exists (iv 0) flC 0 (by omega)) ?_
  refine v1_exStrL_any (iv 0) fun C hltC hmaxC => ?_
  have hflC_lt : flC < C := by
    have hle : flC ≤ maxStrVarSO (SOForm.s0 (isCounterTableForm flC (iv 0) 0)) := by
      dsimp only [maxStrVarSO, isCounterTableForm, maxStrVarS0, maxStrVarTerm]; omega
    omega
  have hiv_neC : iv 0 ≠ C := Nat.ne_of_lt hltC
  let fCtLen : SigmaB0Form := .eq (.len C)
    ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
      ((NumTerm.len (iv 0)).add NumTerm.one))
  refine v1_cut1L (.s0 (isCounterTableForm C (iv 0) 0)) ?_ ?_
  · exact v1_rename_counterTable_ctx flC C (iv 0) (by omega) (by omega)
      (List.Mem.tail _ List.mem_cons_self)
  refine v1_cut1L
    (.bEx 0 ((NumTerm.len (iv 0)).add NumTerm.one)
      (.and (.s0 (isBinBitLenForm (iv 0) (.var 0) 1))
        (.s0 (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var 0) 3)))) ?_ ?_
  · exact v1_pv1Eval_bitLenFunc_withTable iv ov nB sB C 0 0 1 3 hnB (by omega) hiv_neC
      (by omega) (by omega) (by omega) hiv hov (List.Mem.tail _ List.mem_cons_self)
      List.mem_cons_self (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hΓ)))
  refine v1_bExL_any 3 fun yL hyL _ => ?_
  let fBl := SigmaB0Form.substNum 0 (.var yL) (isBinBitLenForm (iv 0) (.var 0) 1)
  let fRow := SigmaB0Form.substNum 0 (.var yL)
    (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var 0) 3)
  refine v1_cut1L (SOForm.and (.s0 fBl) (.s0 fRow)) ?_ ?_
  · refine V1SOProof.ax ?_ List.mem_cons_self
    rw [← substNumSO_s0, ← substNumSO_s0, ← substNumSO_and]
    exact List.Mem.tail _ List.mem_cons_self
  refine V1SOProof.andL ?_
  exact V1SOProof.weaken
    (fun γ hγ => by
      simp only [List.mem_cons] at hγ
      rcases hγ with rfl | rfl | rfl | rfl | hrest
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
      · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hrest)))))))
    (fun _ hx => hx)
    (huse C yL hiv_neC hyL)

/-- Prove `binZeroForm ov nOut` in `V¹` when `bitLenFunc` evaluates a provably zero input. -/
theorem v1_pv1Eval_bitLenFunc_zero (iv : Fin 1 → Nat) (ov nB sB nOut : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB)
    (hiv : iv 0 < sB ∨ sB + pv1StrSpan bitLenFunc ≤ iv 0)
    (hov : ov < sB ∨ sB + pv1StrSpan bitLenFunc ≤ ov)
    (hZ : .s0 (binZeroForm (iv 0) nOut) ∈ Γ)
    (hΓ : pv1FuncEval bitLenFunc iv ov nB sB ∈ Γ) :
    V1SOProof Γ (.s0 (binZeroForm ov nOut) :: Δ) := by
  refine v1_with_bitLen_eval iv ov nB sB hnB hiv hov hΓ fun C yL hiv_neC hyL => ?_
  let fCtLen : SigmaB0Form := .eq (.len C)
    ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
      ((NumTerm.len (iv 0)).add NumTerm.one))
  let fBl := SigmaB0Form.substNum 0 (.var yL) (isBinBitLenForm (iv 0) (.var 0) 1)
  let fRow := SigmaB0Form.substNum 0 (.var yL)
    (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var 0) 3)
  refine v1_s0_from_ctx (pre := [fBl, fRow, binZeroForm (iv 0) nOut, fCtLen, isCounterTableForm C (iv 0) 0])
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZ)))
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    fun ρ σ hall => ?_
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
  obtain ⟨hbl, hrow, hz, hctLen, hct, _⟩ := hall
  dsimp only [fBl, fRow, fCtLen] at hbl hrow hctLen
  rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : 0 ≠ 1), decide_eq_true_eq] at hbl
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hbl; rw [updateEnv_same] at hbl
  rw [sat_binZeroForm, decide_eq_true_eq] at hz ⊢
  dsimp only [satSigmaB0] at hctLen
  rw [decide_eq_true_eq] at hctLen
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hctLen
  have hCT := sat_isCounterTableForm hiv_neC hctLen hct
  have hy0 : ρ yL = 0 := by rw [hbl, hz, bitLen_zero]
  rw [satSigmaB0_substNum,
    sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
      (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega : 0 ≠ 3)])
      (by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
      (fun r hr j hj => by
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT r hr j hj),
    decide_eq_true_eq] at hrow
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hrow; rw [updateEnv_same] at hrow
  rw [hrow, hy0]

/-- Prove `binLeForm ov (iv 0) nOut` in `V¹` (`bitLen x ≤ x`) from `pv1FuncEval bitLenFunc`. -/
theorem v1_pv1Eval_bitLenFunc_leSelf (iv : Fin 1 → Nat) (ov nB sB nOut : Nat)
    {Γ Δ : List SOForm} (hnB : 0 < nB)
    (hiv : iv 0 < sB ∨ sB + pv1StrSpan bitLenFunc ≤ iv 0)
    (hov : ov < sB ∨ sB + pv1StrSpan bitLenFunc ≤ ov)
    (hΓ : pv1FuncEval bitLenFunc iv ov nB sB ∈ Γ) :
    V1SOProof Γ (.s0 (binLeForm ov (iv 0) nOut) :: Δ) := by
  refine v1_with_bitLen_eval iv ov nB sB hnB hiv hov hΓ fun C yL hiv_neC hyL => ?_
  let fCtLen : SigmaB0Form := .eq (.len C)
    ((((NumTerm.len (iv 0)).add NumTerm.one).add NumTerm.one).mul
      ((NumTerm.len (iv 0)).add NumTerm.one))
  let fBl := SigmaB0Form.substNum 0 (.var yL) (isBinBitLenForm (iv 0) (.var 0) 1)
  let fRow := SigmaB0Form.substNum 0 (.var yL)
    (rowEqBinForm ov C ((NumTerm.len (iv 0)).add NumTerm.one) (.var 0) 3)
  refine v1_s0_from_ctx (pre := [fBl, fRow, fCtLen, isCounterTableForm C (iv 0) 0])
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    fun ρ σ hall => ?_
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
  obtain ⟨hbl, hrow, hctLen, hct, _⟩ := hall
  dsimp only [fBl, fRow, fCtLen] at hbl hrow hctLen
  rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : 0 ≠ 1), decide_eq_true_eq] at hbl
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hbl; rw [updateEnv_same] at hbl
  dsimp only [satSigmaB0] at hctLen
  rw [decide_eq_true_eq] at hctLen
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hctLen
  have hCT := sat_isCounterTableForm hiv_neC hctLen hct
  have hL_le : ρ yL ≤ (σ (iv 0)).length := by rw [hbl]; exact bitLen_binWordToNat_le _
  rw [satSigmaB0_substNum,
    sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
      (fun a => by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega : 0 ≠ 3)])
      (by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
      (fun r hr j hj => by
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT r hr j hj),
    decide_eq_true_eq] at hrow
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hrow; rw [updateEnv_same] at hrow
  rw [sat_binLeForm, decide_eq_true_eq, hrow, hbl]
  exact bitLen_le_self _

/-- Prove `binLeForm ov₁ ov₂ nOut` in `V¹` (`x₁ ≤ x₂ → bitLen x₁ ≤ bitLen x₂`). -/
theorem v1_pv1Eval_bitLenFunc_mono (iv₁ iv₂ : Fin 1 → Nat) (ov₁ ov₂ nB₁ sB₁ nB₂ sB₂ nOut : Nat)
    {Γ Δ : List SOForm} (hnB₁ : 0 < nB₁) (hnB₂ : 0 < nB₂)
    (hiv₁ : iv₁ 0 < sB₁ ∨ sB₁ + pv1StrSpan bitLenFunc ≤ iv₁ 0)
    (hov₁ : ov₁ < sB₁ ∨ sB₁ + pv1StrSpan bitLenFunc ≤ ov₁)
    (hiv₂ : iv₂ 0 < sB₂ ∨ sB₂ + pv1StrSpan bitLenFunc ≤ iv₂ 0)
    (hov₂ : ov₂ < sB₂ ∨ sB₂ + pv1StrSpan bitLenFunc ≤ ov₂)
    (hLe : .s0 (binLeForm (iv₁ 0) (iv₂ 0) nOut) ∈ Γ)
    (hΓ₁ : pv1FuncEval bitLenFunc iv₁ ov₁ nB₁ sB₁ ∈ Γ)
    (hΓ₂ : pv1FuncEval bitLenFunc iv₂ ov₂ nB₂ sB₂ ∈ Γ) :
    V1SOProof Γ (.s0 (binLeForm ov₁ ov₂ nOut) :: Δ) := by
  refine v1_with_bitLen_eval iv₁ ov₁ nB₁ sB₁ hnB₁ hiv₁ hov₁ hΓ₁ fun C₁ y₁ hiv1_neC hy₁ => ?_
  refine v1_with_bitLen_eval iv₂ ov₂ nB₂ sB₂ hnB₂ hiv₂ hov₂
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hΓ₂))))
    fun C₂ y₂ hiv2_neC hy₂ => ?_
  let fCt1Len : SigmaB0Form := .eq (.len C₁)
    ((((NumTerm.len (iv₁ 0)).add NumTerm.one).add NumTerm.one).mul
      ((NumTerm.len (iv₁ 0)).add NumTerm.one))
  let fCt2Len : SigmaB0Form := .eq (.len C₂)
    ((((NumTerm.len (iv₂ 0)).add NumTerm.one).add NumTerm.one).mul
      ((NumTerm.len (iv₂ 0)).add NumTerm.one))
  let fBl1 := SigmaB0Form.substNum 0 (.var y₁) (isBinBitLenForm (iv₁ 0) (.var 0) 1)
  let fRow1 := SigmaB0Form.substNum 0 (.var y₁)
    (rowEqBinForm ov₁ C₁ ((NumTerm.len (iv₁ 0)).add NumTerm.one) (.var 0) 3)
  let fBl2 := SigmaB0Form.substNum 0 (.var y₂) (isBinBitLenForm (iv₂ 0) (.var 0) 1)
  let fRow2 := SigmaB0Form.substNum 0 (.var y₂)
    (rowEqBinForm ov₂ C₂ ((NumTerm.len (iv₂ 0)).add NumTerm.one) (.var 0) 3)
  refine v1_s0_from_ctx
    (pre := [fBl2, fRow2, fBl1, fRow1, binLeForm (iv₁ 0) (iv₂ 0) nOut,
      fCt1Len, fCt2Len, isCounterTableForm C₁ (iv₁ 0) 0, isCounterTableForm C₂ (iv₂ 0) 0])
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hLe)))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))))
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
    fun ρ σ hall => ?_
  simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
  obtain ⟨hbl2, hrow2, hbl1, hrow1, hle, hct1L, hct2L, hct1, hct2, _⟩ := hall
  dsimp only [fBl2, fRow2, fBl1, fRow1, fCt1Len, fCt2Len] at hbl2 hrow2 hbl1 hrow1 hct1L hct2L
  rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : 0 ≠ 1), decide_eq_true_eq] at hbl2 hbl1
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hbl2 hbl1; rw [updateEnv_same] at hbl2 hbl1
  rw [sat_binLeForm, decide_eq_true_eq] at hle ⊢
  dsimp only [satSigmaB0] at hct1L hct2L
  rw [decide_eq_true_eq] at hct1L hct2L
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hct1L hct2L
  have hCT1 := sat_isCounterTableForm hiv1_neC hct1L hct1
  have hCT2 := sat_isCounterTableForm hiv2_neC hct2L hct2
  have hL1 : ρ y₁ ≤ (σ (iv₁ 0)).length := by rw [hbl1]; exact bitLen_binWordToNat_le _
  have hL2 : ρ y₂ ≤ (σ (iv₂ 0)).length := by rw [hbl2]; exact bitLen_binWordToNat_le _
  rw [satSigmaB0_substNum,
    sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
      (fun a => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by omega : 0 ≠ 3)])
      (by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
      (fun r hr j hj => by
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT1 r hr j hj),
    decide_eq_true_eq] at hrow1
  rw [satSigmaB0_substNum,
    sat_rowEqBinForm (by dsimp [NumTerm.maxVar]; omega)
      (fun a => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by omega : 0 ≠ 3)])
      (by dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_same]; omega)
      (fun r hr j hj => by
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hr hj; exact hCT2 r hr j hj),
    decide_eq_true_eq] at hrow2
  dsimp only [NumTerm.eval, NumTerm.evalLen] at hrow1 hrow2; rw [updateEnv_same] at hrow1 hrow2
  rw [hrow1, hrow2, hbl1, hbl2]
  exact bitLen_mono hle

end PNP.RSUVIsomorphism
