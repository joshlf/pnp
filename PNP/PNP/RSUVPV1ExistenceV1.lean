/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVPV1LrnExistenceCore

/-!
# Constructive `PV₁` Output Graph Existence & Counter-Table Witnesses in `V¹`

This module completes the constructive existence proof (`v1_pv1FuncEval_exists`) for all pure
`PV₁` function evaluation formulas `pv1FuncEval f inVars outVar`, together with counter-table
existence (`v1_counterTable_exists`) and `bindNumToBinForm` witnessing inside `V¹`, strictly
choice-free (`[propext, Quot.sound]`).

## Main Theorems

- `v1_pv1FuncEval_exists`: proves `∃ Z ≤ polyBoundNumTerm ..., pv1FuncEval f inVars Z` in `V¹`
  for every `PV1Func false k`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1 (cont.): Constructive `PV₁.lrn` Graph Existence & Counter Tables -/

private theorem v1_lrn_step_build_cur {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL xStep vd vj ZT' ZC ZP Rnext ZB' ZS' : Nat)
    (b : Bool) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hNum_yL : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hNum_x : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < xStep)
    (hNum_vd : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < vd)
    (hyL_nb : nB + 5 < yL) (hx_nb : nB + 5 < xStep) (hvd_nb : nB + 5 < vd)
    (hvj_pos : 0 < vj) (hne_dvj : vd ≠ vj) (hne_xvj : xStep ≠ vj)
    (hStr_ZT' : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT')
    (hStr_ZC : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZC)
    (hStr_ZP : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZP)
    (hStr_RN : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < Rnext)
    (hStr_ZB : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZB')
    (hStr_ZS : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZS')
    (hStr_ZT'_raw : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZT')
    (hSp_ZC : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZC)
    (hSp_ZP : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZP)
    (hSp_RN : sB + pv1StrSpan (.lrn base step0 step1 bound) < Rnext)
    (hSp_ZB : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZB')
    (hSp_ZS : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZS')
    (hDistinct : ZT' ≠ ZC ∧ ZT' ≠ ZP ∧ ZT' ≠ Rnext ∧ ZT' ≠ ZB' ∧ ZT' ≠ ZS' ∧
      ZC ≠ ZP ∧ ZC ≠ Rnext ∧ ZC ≠ ZB' ∧ ZC ≠ ZS' ∧
      ZP ≠ Rnext ∧ ZP ≠ ZB' ∧ ZP ≠ ZS' ∧
      Rnext ≠ ZB' ∧ Rnext ≠ ZS' ∧ ZB' ≠ ZS')
    (hvd_lt : .s0 (.lt (.var vd) (.len (iv 0))) ∈ Γ)
    (hvd_eq : .s0 (.eq (.add (.add (.var vd) (.var xStep)) .one) (.var yL)) ∈ Γ)
    (hZC_len : .s0 (.eq (.len ZC) (.len (iv 0))) ∈ Γ)
    (hZC_sh : .s0 (.bAll vj (.len (iv 0)) (.iff (.mem (.var vj) ZC) (.mem (.add (.var vd) (.var vj)) (iv 0)))) ∈ Γ)
    (hZP_len : .s0 (.eq (.len ZP) (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ)
    (hZP_rc : .s0 (lrnRowCopyForm vj ZP ZT' (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one) (.var xStep)) ∈ Γ)
    (hRN_len : .s0 (.eq (.len Rnext) (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ)
    (hRN_rc : .s0 (lrnRowCopyForm vj Rnext ZT' (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one) (.add (.var xStep) .one)) ∈ Γ)
    (hZB_len : .s0 (.eq (.len ZB') (polyBoundNumTerm (lenPoly bound) (.add (sumInputLens iv) .one))) ∈ Γ)
    (hZB_ev : pv1FuncEval bound (Fin.cases ZC fun j : Fin k => iv j.succ) ZB' (nB + 6) (sB + 8) ∈ Γ)
    (hBit : .s0 (if b then .mem (.var vd) (iv 0) else .neg (.mem (.var vd) (iv 0))) ∈ Γ)
    (hZS_len : .s0 (.eq (.len ZS') (polyBoundNumTerm (lenPoly (if b then step1 else step0))
      (.add (.add (sumInputLens iv) (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
        (sumInputLens iv)) .one)) .one))) ∈ Γ)
    (hZS_ev : pv1FuncEval (if b then step1 else step0) (Fin.cases ZC (Fin.cases ZP fun j : Fin k => iv j.succ))
      ZS' (nB + 6) (sB + 8) ∈ Γ)
    (hMin : .s0 (binMinForm ZS' ZB' Rnext (nB + 4)) ∈ Γ) :
    V1SOProof Γ (substNumSO (nB + 1) (.var xStep) (renameFreeStrSO sB ZT'
      (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB))) :: Δ) := by
  let X0 := iv 0; let restVars : Fin k → Nat := fun j => iv j.succ
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
  let tSt0W := polyBoundNumTerm (lenPoly step0) (.add (.add tM tW) .one)
  let tSt1W := polyBoundNumTerm (lenPoly step1) (.add (.add tM tW) .one)
  let tailRaw := lrnTailNoT base step0 step1 bound iv nB sB
  let nRec := nB + 6; let sRec := sB + 8
  let evalBnd := pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) nRec sRec
  let evalSt0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let evalSt1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  have hsp8 : 8 ≤ pv1StrSpan (.lrn base step0 step1 bound) := by dsimp only [pv1StrSpan]; omega
  have hZT'_s : ∀ r, r < 8 → ZT' ≠ sB + r := fun r hr => by omega
  have hBnds := lrnInnerRaw_bounds_le base step0 step1 bound iv nB sB
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ htM_mv]; rfl
  have hX0_s : X0 ≠ sB := (hIn 0).elim (fun h => Nat.ne_of_lt h) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have hX0_s3 : X0 ≠ sB + 3 := (hIn 0).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  have htM_s : ∀ r, r < 8 → tM.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega)
  have htB_s : ∀ r, r < 8 → tBndW.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM_s r hr]; rfl)
  have ht0_s : ∀ r, r < 8 → tSt0W.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM_s r hr, htW_s r hr]; rfl)
  have ht1_s : ∀ r, r < 8 → tSt1W.hasStrVar (sB + r) = false := fun r hr =>
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM_s r hr, htW_s r hr]; rfl)
  have htB_mv : tBndW.maxVar = 0 :=
    maxVar_polyBoundNumTerm _ _ (by dsimp only [NumTerm.maxVar]; rw [htM_mv]; rfl)
  have ht0_mv : tSt0W.maxVar = 0 :=
    maxVar_polyBoundNumTerm _ _ (by dsimp only [NumTerm.maxVar]; rw [htM_mv, htW_mv]; rfl)
  have ht1_mv : tSt1W.maxVar = 0 :=
    maxVar_polyBoundNumTerm _ _ (by dsimp only [NumTerm.maxVar]; rw [htM_mv, htW_mv]; rfl)
  have htW_ren : ∀ r, r < 8 → ∀ Z, renameStrTerm (sB + r) Z tW = tW :=
    fun r hr Z => renameStrTerm_unused _ (htW_s r hr)
  rw [lrnInnerRaw_inst base step0 step1 bound iv nB sB yL xStep ZT' hX0_s (htW_s 0 (by omega)) htW_mv hp]
  refine .bExR (.var vd) ?_ (.ax hvd_lt List.mem_cons_self) ?_
  · refine noCaptureSubstSO_of_hasSOBinder (nB + 2) (.var vd) (fun _ => rfl) fun z hz => ?_
    rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
    dsimp only [hasSOBinder]; simp only [Bool.false_or]
    rw [hasSOBinder_substNumSO, hasSOBinder_renameFreeStrSO, hasSOBinder_substNumSO]
    exact hasSOBinder_of_gt (Nat.lt_of_le_of_lt hBnds.1.1 hNum_vd)
  rw [substNumSO_and, substNumSO_s0, substNumSO_exStr,
    show (NumTerm.len X0).substNum (nB + 2) (.var vd) = .len X0 from rfl]
  refine .andR ?_ ?_
  · have heq := v1_s0_1 (Γ := [.eq (.add (.add (.var vd) (.var xStep)) .one) (.var yL)])
      (d := SigmaB0Form.substNum (nB + 2) (.var vd) (SigmaB0Form.substNum (nB + 1) (.var xStep)
        (renameStrS0 sB ZT' (SigmaB0Form.substNum nB (.var yL)
          (.eq (.add (.add (.var (nB + 2)) (.var (nB + 1))) .one) (.var nB)))))) fun ρ σ hall => by
        have h := of_decide_eq_true (hall _ List.mem_cons_self)
        rw [satSigmaB0_substNum, satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum]
        dsimp only [satSigmaB0]; refine decide_eq_true ?_
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
        rw [updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1),
          updateEnv_same, updateEnv_ne _ _ (by omega : nB + 1 ≠ nB), updateEnv_same,
          updateEnv_ne _ _ (by omega : xStep ≠ nB + 2), updateEnv_same,
          updateEnv_ne _ _ (by omega : yL ≠ nB + 1), updateEnv_ne _ _ (by omega : yL ≠ nB + 2)]
        exact h
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hvd_eq) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) heq
  refine .exStrR ZC ?_ (.ax hZC_len List.mem_cons_self) ?_
  · rw [substNumSO_and, substNumSO_s0, substNumSO_exStr, substNumSO_and, substNumSO_s0, substNumSO_exStr,
      substNumSO_and, substNumSO_s0]
    dsimp only [hasBoundStrSO]
    rw [decide_eq_false (by omega), decide_eq_false (by omega),
      hasBoundStrSO_lrnTailInst1 base step0 step1 bound iv nB sB yL xStep vd ZT' ZC
        (Nat.le_of_lt hSp_ZC) hDistinct.1.symm]; rfl
  rw [substNumSO_and, renameFreeStrSO_and, substNumSO_s0, renameFreeStrSO_s0,
    substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega),
    substNumTerm_unused (by rw [htW_mv]; omega), htW_ren 3 (by omega) ZC]
  refine .andR ?_ ?_
  · have hsh := v1_s0_1
      (Γ := [.bAll vj (.len X0) (.iff (.mem (.var vj) ZC) (.mem (.add (.var vd) (.var vj)) X0))])
      (d := applyOpsS0 [.inr (sB + 3, ZC), .inl (nB + 2, .var vd), .inl (nB + 1, .var xStep),
          .inr (sB, ZT'), .inl (nB, .var yL)]
        (.bAll (nB + 3) (.len X0)
          (.iff (.mem (.var (nB + 3)) (sB + 3)) (.mem (.add (.var (nB + 2)) (.var (nB + 3))) X0))))
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [sat_applyOpsS0]
        dsimp only [evalOps, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h ⊢
        rw [updateEnv_ne _ _ hX0_s, updateEnv_ne _ _ hX0_s3]
        intro q hq
        rw [updateEnv_ne _ _ (by omega : sB + 3 ≠ sB), updateEnv_same,
          updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 3), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB),
          updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1), updateEnv_same]
        have hq' := h q hq
        rw [updateEnv_ne _ _ hne_dvj] at hq'
        exact hq'
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hZC_sh) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hsh
  refine .exStrR ZP ?_ (.ax hZP_len List.mem_cons_self) ?_
  · rw [substNumSO_and, renameFreeStrSO_and, substNumSO_s0, renameFreeStrSO_s0,
      substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), substNumSO_and, renameFreeStrSO_and]
    dsimp only [hasBoundStrSO]
    rw [decide_eq_false (by omega),
      hasBoundStrSO_lrnTailInst2 base step0 step1 bound iv nB sB yL xStep vd ZT' ZC ZP
        (Nat.le_of_lt hSp_ZP) hDistinct.2.1.symm hDistinct.2.2.2.2.2.1.symm]; rfl
  rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
    substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0,
    substNumSO_exStr, renameFreeStrSO_exStr_ne (by omega), renameFreeStrSO_exStr_ne (by omega),
    substNumTerm_unused (by rw [htW_mv]; omega), htW_ren 3 (by omega) ZC, htW_ren 4 (by omega) ZP]
  refine .andR ?_ ?_
  · have hrc1 := v1_s0_1 (Γ := [lrnRowCopyForm vj ZP ZT' tW (.var xStep)])
      (d := applyOpsS0 [.inr (sB + 4, ZP), .inr (sB + 3, ZC), .inl (nB + 2, .var vd),
          .inl (nB + 1, .var xStep), .inr (sB, ZT'), .inl (nB, .var yL)]
        (lrnRowCopyForm (nB + 3) (sB + 4) sB tW (.var (nB + 1)))) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [sat_applyOpsS0]
        dsimp only [evalOps, lrnRowCopyForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h ⊢
        have hW1 : ∀ ρ0, (h0 : ρ0 0 = ρ 0) → NumTerm.evalLen ρ0
            (fun X => (updateEnv (updateEnv (updateEnv σ (sB + 4) (σ ZP))
            (sB + 3) (updateEnv σ (sB + 4) (σ ZP) ZC)) sB
              (updateEnv (updateEnv σ (sB + 4) (σ ZP)) (sB + 3) (updateEnv σ (sB + 4) (σ ZP) ZC) ZT') X).length)
            tW = NumTerm.evalLen ρ (fun X => (σ X).length) tW := fun ρ0 h0 => by
          rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
            evalLen_updateStr_unused' _ _ _ (htW_s 3 (by omega)),
            evalLen_updateStr_unused' _ _ _ (htW_s 4 (by omega)),
            evalLen_congr_zero htW_mv ρ0 ρ h0]
        have h0_ops : (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd)) (nB + 1)
            (updateEnv ρ (nB + 2) (ρ vd) xStep)) nB (updateEnv (updateEnv ρ (nB + 2) (ρ vd))
              (nB + 1) (updateEnv ρ (nB + 2) (ρ vd) xStep) yL)) 0 = ρ 0 := by
          rw [updateEnv_ne _ _ (by omega : 0 ≠ nB), updateEnv_ne _ _ (by omega : 0 ≠ nB + 1),
            updateEnv_ne _ _ (by omega : 0 ≠ nB + 2)]
        rw [hW1 _ h0_ops]; intro q hq
        rw [hW1 _ (by rw [updateEnv_ne _ _ (by omega : 0 ≠ nB + 3)]; exact h0_ops),
          updateEnv_ne _ _ (by omega : sB + 4 ≠ sB), updateEnv_ne _ _ (by omega : sB + 4 ≠ sB + 3),
          updateEnv_same,
          updateEnv_ne _ _ (hZT'_s 3 (by omega)),
          updateEnv_ne _ _ (hZT'_s 4 (by omega)),
          updateEnv_ne _ _ (by omega : nB + 1 ≠ nB + 3), updateEnv_ne _ _ (by omega : nB + 1 ≠ nB),
          updateEnv_same, updateEnv_ne _ _ (by omega : xStep ≠ nB + 2)]
        have hq' := h q hq
        rw [evalLen_congr_zero htW_mv _ ρ (updateEnv_ne _ _ (by omega : 0 ≠ vj)),
          updateEnv_ne _ _ hne_xvj] at hq'
        exact hq'
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hZP_rc) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hrc1
  refine .exStrR Rnext ?_ (.ax hRN_len List.mem_cons_self) ?_
  · rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
      substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
    dsimp only [hasBoundStrSO]
    rw [hasBoundStrSO_lrnTailInst3 base step0 step1 bound iv nB sB yL xStep vd ZT' ZC ZP Rnext
      (Nat.le_of_lt hSp_RN) hDistinct.2.2.1.symm hDistinct.2.2.2.2.2.2.1.symm
      hDistinct.2.2.2.2.2.2.2.2.2.1.symm]; rfl
  rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and, renameFreeStrSO_and,
    substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
  refine .andR ?_ ?_
  · have hrc2 := v1_s0_1 (Γ := [lrnRowCopyForm vj Rnext ZT' tW (.add (.var xStep) .one)])
      (d := applyOpsS0 [.inr (sB + 5, Rnext), .inr (sB + 4, ZP), .inr (sB + 3, ZC), .inl (nB + 2, .var vd),
          .inl (nB + 1, .var xStep), .inr (sB, ZT'), .inl (nB, .var yL)]
        (lrnRowCopyForm (nB + 3) (sB + 5) sB tW (.add (.var (nB + 1)) .one))) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [sat_applyOpsS0]
        dsimp only [evalOps, lrnRowCopyForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h ⊢
        have hW2 : ∀ ρ0, (h0 : ρ0 0 = ρ 0) → NumTerm.evalLen ρ0
            (fun X => (updateEnv (updateEnv (updateEnv (updateEnv σ (sB + 5) (σ Rnext))
            (sB + 4) (updateEnv σ (sB + 5) (σ Rnext) ZP))
            (sB + 3) (updateEnv (updateEnv σ (sB + 5) (σ Rnext)) (sB + 4)
              (updateEnv σ (sB + 5) (σ Rnext) ZP) ZC))
            sB (updateEnv (updateEnv (updateEnv σ (sB + 5) (σ Rnext))
              (sB + 4) (updateEnv σ (sB + 5) (σ Rnext) ZP))
              (sB + 3) (updateEnv (updateEnv σ (sB + 5) (σ Rnext)) (sB + 4)
                (updateEnv σ (sB + 5) (σ Rnext) ZP) ZC) ZT') X).length) tW =
            NumTerm.evalLen ρ (fun X => (σ X).length) tW := fun ρ0 h0 => by
          rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
            evalLen_updateStr_unused' _ _ _ (htW_s 3 (by omega)),
            evalLen_updateStr_unused' _ _ _ (htW_s 4 (by omega)),
            evalLen_updateStr_unused' _ _ _ (htW_s 5 (by omega)),
            evalLen_congr_zero htW_mv ρ0 ρ h0]
        have h0_ops : (updateEnv (updateEnv (updateEnv ρ (nB + 2) (ρ vd)) (nB + 1)
            (updateEnv ρ (nB + 2) (ρ vd) xStep)) nB (updateEnv (updateEnv ρ (nB + 2) (ρ vd))
              (nB + 1) (updateEnv ρ (nB + 2) (ρ vd) xStep) yL)) 0 = ρ 0 := by
          rw [updateEnv_ne _ _ (by omega : 0 ≠ nB), updateEnv_ne _ _ (by omega : 0 ≠ nB + 1),
            updateEnv_ne _ _ (by omega : 0 ≠ nB + 2)]
        rw [hW2 _ h0_ops]; intro q hq
        rw [hW2 _ (by rw [updateEnv_ne _ _ (by omega : 0 ≠ nB + 3)]; exact h0_ops),
          updateEnv_ne _ _ (by omega : sB + 5 ≠ sB), updateEnv_ne _ _ (by omega : sB + 5 ≠ sB + 3),
          updateEnv_ne _ _ (by omega : sB + 5 ≠ sB + 4), updateEnv_same,
          updateEnv_ne _ _ (hZT'_s 3 (by omega)),
          updateEnv_ne _ _ (hZT'_s 4 (by omega)),
          updateEnv_ne _ _ (hZT'_s 5 (by omega)),
          updateEnv_ne _ _ (by omega : nB + 1 ≠ nB + 3), updateEnv_ne _ _ (by omega : nB + 1 ≠ nB),
          updateEnv_same, updateEnv_ne _ _ (by omega : xStep ≠ nB + 2)]
        have hq' := h q hq
        rw [evalLen_congr_zero htW_mv _ ρ (updateEnv_ne _ _ (by omega : 0 ≠ vj)),
          updateEnv_ne _ _ hne_xvj] at hq'
        exact hq'
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hRN_rc) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hrc2
  let ops1 : List SubOp := [.inr (sB + 5, Rnext), .inr (sB + 4, ZP), .inr (sB + 3, ZC),
    .inl (nB + 2, .var vd), .inl (nB + 1, .var xStep), .inr (sB, ZT'), .inl (nB, .var yL)]
  change V1SOProof Γ (applyOps ops1 tailRaw :: Δ)
  have hNum_ops1 : ∀ x s, .inl (x, s) ∈ ops1 →
      ∃ y, s = .var y ∧ maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < y := fun x s m => by
    simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
      Prod.mk.injEq, false_or] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨vd, rfl, hNum_vd⟩
    · exact ⟨xStep, rfl, hNum_x⟩
    · exact ⟨yL, rfl, hNum_yL⟩
  have hStr_ops1 : ∀ A B, .inr (A, B) ∈ ops1 →
      maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < B := fun A B m => by
    simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
      Prod.mk.injEq, false_or] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hStr_RN
    · exact hStr_ZP
    · exact hStr_ZC
    · exact hStr_ZT'_raw
  have htBnd_app : applyOpsTerm ops1 tBndW = tBndW := applyOpsTerm_unused ops1 tBndW
    (fun x _ m => hasNumVarTerm_of_maxVar_lt (by
      rw [htB_mv]; simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Sum.inl.injEq, Prod.mk.injEq, false_or] at m
      rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
    (fun Y _ m => by
      simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
        Prod.mk.injEq, false_or] at m
      rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hY, _⟩
      · exact htB_s 5 (by omega)
      · exact htB_s 4 (by omega)
      · exact htB_s 3 (by omega)
      · rw [hY]; exact Nat.add_zero sB ▸ htB_s 0 (by omega))
  have htSt_app : ∀ (fb : PV1Func false (k + 2)) (ht0 : (polyBoundNumTerm (lenPoly fb)
      (.add (.add tM tW) .one)).maxVar = 0)
      (hs0 : ∀ r, r < 8 → (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one)).hasStrVar (sB + r) = false),
      applyOpsTerm (.inr (sB + 6, ZB') :: ops1) (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one)) =
      polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one) := fun fb ht0 hs0 =>
    applyOpsTerm_unused _ _
      (fun x _ m => hasNumVarTerm_of_maxVar_lt (by
        rw [ht0]; rcases List.mem_cons.mp m with h | m1
        · cases h
        · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
            Prod.mk.injEq, false_or] at m1
          rcases m1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega))
      (fun Y _ m => by
        rcases List.mem_cons.mp m with h | m1
        · cases h; exact hs0 6 (by omega)
        · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
            Prod.mk.injEq, false_or] at m1
          rcases m1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hY, _⟩
          · exact hs0 5 (by omega)
          · exact hs0 4 (by omega)
          · exact hs0 3 (by omega)
          · rw [hY]; exact Nat.add_zero sB ▸ hs0 0 (by omega))
  have hfilt6 : filterStrOps (sB + 6) ops1 = ops1 := by
    dsimp only [ops1, filterStrOps]; simp only [show sB + 6 ≠ sB + 5 by omega,
      show sB + 6 ≠ sB + 4 by omega, show sB + 6 ≠ sB + 3 by omega, show sB + 6 ≠ sB by omega, ↓reduceIte]
  have hfilt7 : filterStrOps (sB + 7) (.inr (sB + 6, ZB') :: ops1) = .inr (sB + 6, ZB') :: ops1 := by
    dsimp only [ops1, filterStrOps]; simp only [show sB + 7 ≠ sB + 6 by omega,
      show sB + 7 ≠ sB + 5 by omega, show sB + 7 ≠ sB + 4 by omega,
      show sB + 7 ≠ sB + 3 by omega, show sB + 7 ≠ sB by omega, ↓reduceIte]
  dsimp only [tailRaw, lrnTailNoT]
  rw [applyOps_exStr, htBnd_app, hfilt6]
  refine .exStrR ZB' ?_ (.ax hZB_len List.mem_cons_self) ?_
  · refine hasBoundStrSO_applyOps ops1 (fun A B m => by
      simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
        Prod.mk.injEq, false_or] at m
      rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
      · exact hDistinct.2.2.2.2.2.2.2.2.2.2.1.symm
      · exact hDistinct.2.2.2.2.2.2.2.1.symm
      · exact hDistinct.2.2.2.1.symm) ?_
    exact (Bool.or_eq_false_iff.mp (hasBoundStrSO_lrnTailNoT base step0 step1 bound iv nB sB ZB'
      (Nat.le_of_lt hSp_ZB))).2
  let orTail : SOForm := .or
    (.and (.s0 (.neg (.mem (.var (nB + 2)) X0))) (.exStr (sB + 7) tSt0W
      (.and evalSt0 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))
    (.and (.s0 (.mem (.var (nB + 2)) X0)) (.exStr (sB + 7) tSt1W
      (.and evalSt1 (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))
  change V1SOProof Γ (applyOps (.inr (sB + 6, ZB') :: ops1) (.and evalBnd orTail) :: Δ)
  rw [applyOps_and]
  refine .andR ?_ ?_
  · have hpeel_bnd := v1_peel_ops_pv1 bound (Fin.cases (sB + 3) restVars) (sB + 6) nRec sRec
      (.inr (sB + 6, ZB') :: ops1) [.inr (sB + 6, ZB'), .inr (sB + 3, ZC)]
      (opsNoCapture_of_fresh evalBnd _
        (fun x s m => by
          rcases List.mem_cons.mp m with h | m1
          · cases h
          · obtain ⟨y, rfl, hy⟩ := hNum_ops1 x s m1
            exact ⟨y, rfl, Nat.lt_of_le_of_lt hBnds.1.2.1 hy⟩)
        (fun A B m => by
          rcases List.mem_cons.mp m with h | m1
          · cases h; exact Nat.lt_of_le_of_lt hBnds.2.2.1 hStr_ZB
          · exact Nat.lt_of_le_of_lt hBnds.2.2.1 (hStr_ops1 A B m1)))
      (opsNoCapture_of_fresh evalBnd _ (fun _ _ m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at m) fun A B m => by
        rcases List.mem_cons.mp m with h | m1
        · cases h; exact Nat.lt_of_le_of_lt hBnds.2.2.1 hStr_ZB
        · rcases List.mem_cons.mp m1 with h2 | m2
          · cases h2; exact Nat.lt_of_le_of_lt hBnds.2.2.1 hStr_ZC
          · exact False.elim (List.not_mem_nil m2))
      fun ρ σ => by
        have hZC_op : (evalOps (.inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 3) = σ ZC := by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 3 ≠ sB), updateEnv_same,
            updateEnv_ne _ _ (by omega : ZC ≠ sB + 4), updateEnv_ne _ _ (by omega : ZC ≠ sB + 5),
            updateEnv_ne _ _ (by omega : ZC ≠ sB + 6)]
        have hZB_op : (evalOps (.inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 6) = σ ZB' := by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 6 ≠ sB), updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 3),
            updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 4), updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 5),
            updateEnv_same]
        refine ⟨fun i => ?_, ?_⟩
        · cases i using Fin.cases with
          | zero =>
              dsimp only [Fin.cases_zero]
              rw [hZC_op]
              dsimp only [evalOps]; rw [updateEnv_same, updateEnv_ne _ _ (by omega : ZC ≠ sB + 6)]
          | succ r =>
              have hr := hIn r.succ; dsimp only [pv1StrSpan] at hr
              dsimp only [Fin.cases_succ, restVars]
              rw [evalOps_str_eq_of_ne _ _ _ (iv r.succ) (fun A B m => by
                  rcases List.mem_cons.mp m with h | m1
                  · cases h; omega
                  · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                      Prod.mk.injEq, false_or] at m1
                    rcases m1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hA, _⟩
                    · omega
                    · omega
                    · omega
                    · rw [hA]; omega),
                evalOps_str_eq_of_ne _ _ _ (iv r.succ) (fun A B m => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
                    Prod.mk.injEq] at m
                  rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
        · rw [hZB_op]; dsimp only [evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 3), updateEnv_same]
    have hpeel_eq : applyOps [.inr (sB + 6, ZB'), .inr (sB + 3, ZC)] evalBnd =
        pv1FuncEval bound (Fin.cases ZC restVars) ZB' nRec sRec := by
      dsimp only [applyOps]
      rw [renameFreeStrSO_pv1FuncEval (sB + 3) ZC bound _ (sB + 6) nRec sRec (Or.inl (by omega)),
        show (fun i => if Fin.cases (sB + 3) restVars i = sB + 3 then ZC else Fin.cases (sB + 3) restVars i) =
          Fin.cases ZC restVars from funext fun i => by
            cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, ↓reduceIte]
            | succ r => have hr := hIn r.succ; dsimp only [pv1StrSpan] at hr
                        dsimp only [Fin.cases_succ, restVars]
                        exact ite_eq_right fun e => by rcases hr with h | h <;> omega,
        ite_eq_right (by omega : sB + 6 ≠ sB + 3),
        renameFreeStrSO_pv1FuncEval (sB + 6) ZB' bound (Fin.cases ZC restVars) (sB + 6) nRec sRec
          (Or.inl (by omega)),
        show (fun i => if Fin.cases ZC restVars i = sB + 6 then ZB' else Fin.cases ZC restVars i) =
          Fin.cases ZC restVars from funext fun i => by
            cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero]; exact ite_eq_right (by omega)
            | succ r => have hr := hIn r.succ; dsimp only [pv1StrSpan] at hr
                        dsimp only [Fin.cases_succ, restVars]
                        exact ite_eq_right fun e => by rcases hr with h | h <;> omega,
        ite_eq_left rfl]
    rw [hpeel_eq] at hpeel_bnd
    exact .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (v1_wL1 hpeel_bnd.2 hZB_ev)
  rw [applyOps_or]
  refine .orR ?_
  have hbranch : ∀ (fb : PV1Func false (k + 2)) (litRaw litInst : SigmaB0Form),
      pv1StrSpan fb ≤ max (pv1StrSpan step0) (pv1StrSpan step1) →
      maxNumVarSO (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec) ≤
        maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) →
      maxStrVarSO (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec) ≤
        maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) →
      (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one)).maxVar = 0 →
      (∀ r, r < 8 → (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one)).hasStrVar (sB + r) = false) →
      (∀ ρ σ, satSigmaB0 ρ σ litInst = true → satSigmaB0 ρ σ (applyOpsS0 (.inr (sB + 6, ZB') :: ops1) litRaw) = true) →
      .s0 litInst ∈ Γ →
      .s0 (.eq (.len ZS') (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one))) ∈ Γ →
      pv1FuncEval fb (Fin.cases ZC (Fin.cases ZP restVars)) ZS' nRec sRec ∈ Γ →
      V1SOProof Γ [applyOps (.inr (sB + 6, ZB') :: ops1) (.and (.s0 litRaw) (.exStr (sB + 7)
        (polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one))
        (.and (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec)
          (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))))))] := by
    intro fb litRaw litInst hFb_sp hmaxFbN hmaxFbS hFb_mv hFb_s hLitSat hLitSO hLenFb hEvFb
    rw [applyOps_and, applyOps_exStr, htSt_app fb hFb_mv hFb_s, hfilt7]
    refine .andR ?_ ?_
    · have hbit_s0 := v1_s0_1 (Γ := [litInst])
        (d := applyOpsS0 (.inr (sB + 6, ZB') :: ops1) litRaw) fun ρ σ hall =>
          hLitSat ρ σ (hall _ List.mem_cons_self)
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hLitSO) fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
        hbit_s0
    · refine .exStrR ZS' ?_ (.ax hLenFb List.mem_cons_self) ?_
      · refine hasBoundStrSO_applyOps (.inr (sB + 6, ZB') :: ops1) (fun A B m => by
          rcases List.mem_cons.mp m with h | m1
          · cases h; exact hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
          · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
              Prod.mk.injEq, false_or] at m1
            rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hDistinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
            · exact hDistinct.2.2.2.2.2.2.2.2.2.2.2.1.symm
            · exact hDistinct.2.2.2.2.2.2.2.2.1.symm
            · exact hDistinct.2.2.2.2.1.symm) ?_
        rw [show hasBoundStrSO ZS' (.and (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars))
            (sB + 7) nRec sRec) (.s0 (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4)))) =
            hasBoundStrSO ZS' (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars))
              (sB + 7) nRec sRec) from Bool.or_false _]
        have hsp_lrn : 8 + max (pv1StrSpan step0) (pv1StrSpan step1) ≤
            pv1StrSpan (.lrn base step0 step1 bound) := by
          dsimp only [pv1StrSpan]
          exact Nat.add_le_add_left (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) 8
        have hZs_sp : sRec + pv1StrSpan fb ≤ ZS' := by
          have hle : sB + 8 + pv1StrSpan fb ≤ sB + pv1StrSpan (.lrn base step0 step1 bound) := by
            rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hFb_sp 8) hsp_lrn) sB
          exact Nat.le_trans hle (Nat.le_of_lt hSp_ZS)
        exact hasBoundStrSO_pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars))
          (sB + 7) nRec sRec ZS' (Or.inr hZs_sp)
      rw [applyOps_and]
      have hops7_s3 : ∀ ρ σ, (evalOps (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 3) = σ ZC :=
        fun ρ σ => by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 3 ≠ sB), updateEnv_same,
            updateEnv_ne _ _ (by omega : ZC ≠ sB + 4), updateEnv_ne _ _ (by omega : ZC ≠ sB + 5),
            updateEnv_ne _ _ (by omega : ZC ≠ sB + 6), updateEnv_ne _ _ (by omega : ZC ≠ sB + 7)]
      have hops7_s4 : ∀ ρ σ, (evalOps (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 4) = σ ZP :=
        fun ρ σ => by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 4 ≠ sB), updateEnv_ne _ _ (by omega : sB + 4 ≠ sB + 3),
            updateEnv_same, updateEnv_ne _ _ (by omega : ZP ≠ sB + 5),
            updateEnv_ne _ _ (by omega : ZP ≠ sB + 6), updateEnv_ne _ _ (by omega : ZP ≠ sB + 7)]
      have hops7_s5 : ∀ ρ σ, (evalOps (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 5) = σ Rnext :=
        fun ρ σ => by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 5 ≠ sB), updateEnv_ne _ _ (by omega : sB + 5 ≠ sB + 3),
            updateEnv_ne _ _ (by omega : sB + 5 ≠ sB + 4), updateEnv_same,
            updateEnv_ne _ _ (by omega : Rnext ≠ sB + 6), updateEnv_ne _ _ (by omega : Rnext ≠ sB + 7)]
      have hops7_s6 : ∀ ρ σ, (evalOps (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 6) = σ ZB' :=
        fun ρ σ => by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 6 ≠ sB), updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 3),
            updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 4), updateEnv_ne _ _ (by omega : sB + 6 ≠ sB + 5),
            updateEnv_same, updateEnv_ne _ _ (by omega : ZB' ≠ sB + 7)]
      have hops7_s7 : ∀ ρ σ, (evalOps (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1) ρ σ).2 (sB + 7) = σ ZS' :=
        fun ρ σ => by
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : sB + 7 ≠ sB), updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 3),
            updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 4), updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 5),
            updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 6), updateEnv_same]
      refine .andR ?_ ?_
      · have hpeel := v1_peel_ops_pv1 fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
          (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1)
          [.inr (sB + 7, ZS'), .inr (sB + 4, ZP), .inr (sB + 3, ZC)]
          (opsNoCapture_of_fresh _ _
            (fun x s m => by
              rcases List.mem_cons.mp m with h | m1
              · cases h
              · rcases List.mem_cons.mp m1 with h2 | m2
                · cases h2
                · obtain ⟨y, rfl, hy⟩ := hNum_ops1 x s m2
                  exact ⟨y, rfl, Nat.lt_of_le_of_lt hmaxFbN hy⟩)
            (fun A B m => by
              rcases List.mem_cons.mp m with h | m1
              · cases h; exact Nat.lt_of_le_of_lt hmaxFbS hStr_ZS
              · rcases List.mem_cons.mp m1 with h2 | m2
                · cases h2; exact Nat.lt_of_le_of_lt hmaxFbS hStr_ZB
                · exact Nat.lt_of_le_of_lt hmaxFbS (hStr_ops1 A B m2)))
          (opsNoCapture_of_fresh _ _ (fun _ _ m => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at m) fun A B m => by
            rcases List.mem_cons.mp m with h | m1
            · cases h; exact Nat.lt_of_le_of_lt hmaxFbS hStr_ZS
            · rcases List.mem_cons.mp m1 with h2 | m2
              · cases h2; exact Nat.lt_of_le_of_lt hmaxFbS hStr_ZP
              · rcases List.mem_cons.mp m2 with h3 | m3
                · cases h3; exact Nat.lt_of_le_of_lt hmaxFbS hStr_ZC
                · exact False.elim (List.not_mem_nil m3))
          fun ρ σ => by
            refine ⟨fun i => ?_, ?_⟩
            · cases i using Fin.cases with
              | zero =>
                  dsimp only [Fin.cases_zero]
                  rw [hops7_s3]
                  dsimp only [evalOps]; rw [updateEnv_same, updateEnv_ne _ _ (by omega : ZC ≠ sB + 4),
                    updateEnv_ne _ _ (by omega : ZC ≠ sB + 7)]
              | succ r => cases r using Fin.cases with
                | zero =>
                    dsimp only [Fin.cases_succ, Fin.cases_zero]
                    rw [hops7_s4]
                    dsimp only [evalOps]; rw [updateEnv_ne _ _ (by omega : sB + 4 ≠ sB + 3), updateEnv_same,
                      updateEnv_ne _ _ (by omega : ZP ≠ sB + 7)]
                | succ u =>
                    have hu := hIn u.succ; dsimp only [pv1StrSpan] at hu
                    dsimp only [Fin.cases_succ, restVars]
                    rw [evalOps_str_eq_of_ne _ _ _ (iv u.succ) (fun A B m => by
                        rcases List.mem_cons.mp m with h | m1
                        · cases h; omega
                        · rcases List.mem_cons.mp m1 with h2 | m2
                          · cases h2; omega
                          · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                              Prod.mk.injEq, false_or] at m2
                            rcases m2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hA, _⟩
                            · omega
                            · omega
                            · omega
                            · rw [hA]; omega),
                      evalOps_str_eq_of_ne _ _ _ (iv u.succ) (fun A B m => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq,
                          Prod.mk.injEq] at m
                        rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
            · rw [hops7_s7]; dsimp only [evalOps]; rw [updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 3),
                updateEnv_ne _ _ (by omega : sB + 7 ≠ sB + 4), updateEnv_same]
        have hpeel_eq : applyOps [.inr (sB + 7, ZS'), .inr (sB + 4, ZP), .inr (sB + 3, ZC)]
            (pv1FuncEval fb (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec) =
            pv1FuncEval fb (Fin.cases ZC (Fin.cases ZP restVars)) ZS' nRec sRec := by
          dsimp only [applyOps]
          rw [renameFreeStrSO_pv1FuncEval (sB + 3) ZC fb _ (sB + 7) nRec sRec (Or.inl (by omega)),
            show (fun i => if Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars) i = sB + 3 then ZC
                else Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars) i) =
              Fin.cases ZC (Fin.cases (sB + 4) restVars) from funext fun i => by
                cases i using Fin.cases with
                | zero => simp only [Fin.cases_zero, ↓reduceIte]
                | succ r => cases r using Fin.cases with
                  | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact ite_eq_right (by omega)
                  | succ u => have hu := hIn u.succ; dsimp only [pv1StrSpan] at hu
                              dsimp only [Fin.cases_succ, restVars]
                              exact ite_eq_right fun e => by rcases hu with h | h <;> omega,
            ite_eq_right (by omega : sB + 7 ≠ sB + 3),
            renameFreeStrSO_pv1FuncEval (sB + 4) ZP fb _ (sB + 7) nRec sRec (Or.inl (by omega)),
            show (fun i => if Fin.cases ZC (Fin.cases (sB + 4) restVars) i = sB + 4 then ZP
                else Fin.cases ZC (Fin.cases (sB + 4) restVars) i) =
              Fin.cases ZC (Fin.cases ZP restVars) from funext fun i => by
                cases i using Fin.cases with
                | zero => simp only [Fin.cases_zero]; exact ite_eq_right (by omega)
                | succ r => cases r using Fin.cases with
                  | zero => simp only [Fin.cases_succ, Fin.cases_zero, ↓reduceIte]
                  | succ u => have hu := hIn u.succ; dsimp only [pv1StrSpan] at hu
                              dsimp only [Fin.cases_succ, restVars]
                              exact ite_eq_right fun e => by rcases hu with h | h <;> omega,
            ite_eq_right (by omega : sB + 7 ≠ sB + 4),
            renameFreeStrSO_pv1FuncEval (sB + 7) ZS' fb _ (sB + 7) nRec sRec (Or.inl (by omega)),
            show (fun i => if Fin.cases ZC (Fin.cases ZP restVars) i = sB + 7 then ZS'
                else Fin.cases ZC (Fin.cases ZP restVars) i) =
              Fin.cases ZC (Fin.cases ZP restVars) from funext fun i => by
                cases i using Fin.cases with
                | zero => simp only [Fin.cases_zero]; exact ite_eq_right (by omega)
                | succ r => cases r using Fin.cases with
                  | zero => simp only [Fin.cases_succ, Fin.cases_zero]; exact ite_eq_right (by omega)
                  | succ u => have hu := hIn u.succ; dsimp only [pv1StrSpan] at hu
                              dsimp only [Fin.cases_succ, restVars]
                              exact ite_eq_right fun e => by rcases hu with h | h <;> omega,
            ite_eq_left rfl]
        rw [hpeel_eq] at hpeel
        exact .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (v1_wL1 hpeel.2 hEvFb)
      · have hm_b := v1_s0_1 (Γ := [binMinForm ZS' ZB' Rnext (nB + 4)])
          (d := applyOpsS0 (.inr (sB + 7, ZS') :: .inr (sB + 6, ZB') :: ops1)
            (binMinForm (sB + 7) (sB + 6) (sB + 5) (nB + 4))) fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [sat_applyOpsS0]
            rw [sat_binMinForm'] at h ⊢
            rw [hops7_s7, hops7_s6, hops7_s5]
            exact h
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hMin) fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hm_b
  have hX0_sr : ∀ r, r < 8 → sB + r ≠ X0 :=
    fun r hr => (hIn 0).elim (fun h => by omega) (fun h => by omega)
  cases b with
  | false =>
      refine v1_wR1 (hbranch step0 (.neg (.mem (.var (nB + 2)) X0)) (.neg (.mem (.var vd) X0))
        (Nat.le_max_left _ _) hBnds.1.2.2.1 hBnds.2.2.2.1 ht0_mv ht0_s (fun ρ σ h => by
          rw [sat_applyOpsS0]
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h ⊢
          rw [evalOps_str_eq_of_ne _ _ _ X0 (fun A B m => by
              rcases List.mem_cons.mp m with h1 | m1
              · cases h1; exact hX0_sr 6 (by omega)
              · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                  Prod.mk.injEq, false_or] at m1
                rcases m1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hA, _⟩
                · exact hX0_sr 5 (by omega)
                · exact hX0_sr 4 (by omega)
                · exact hX0_sr 3 (by omega)
                · rw [hA]; exact hX0_s.symm)]
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1),
            updateEnv_same]
          exact h) hBit hZS_len hZS_ev) List.mem_cons_self
  | true =>
      refine v1_wR1 (hbranch step1 (.mem (.var (nB + 2)) X0) (.mem (.var vd) X0)
        (Nat.le_max_right _ _) hBnds.1.2.2.2 hBnds.2.2.2.2 ht1_mv ht1_s (fun ρ σ h => by
          rw [sat_applyOpsS0]
          dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h ⊢
          rw [evalOps_str_eq_of_ne _ _ _ X0 (fun A B m => by
              rcases List.mem_cons.mp m with h1 | m1
              · cases h1; exact hX0_sr 6 (by omega)
              · simp only [ops1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
                  Prod.mk.injEq, false_or] at m1
                rcases m1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hA, _⟩
                · exact hX0_sr 5 (by omega)
                · exact hX0_sr 4 (by omega)
                · exact hX0_sr 3 (by omega)
                · rw [hA]; exact hX0_s.symm)]
          dsimp only [ops1, evalOps]
          rw [updateEnv_ne _ _ (by omega : nB + 2 ≠ nB), updateEnv_ne _ _ (by omega : nB + 2 ≠ nB + 1),
            updateEnv_same]
          exact h) hBit hZS_len hZS_ev) (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem v1_pv1FuncEval_sumLenBound {k : Nat} (f : PV1Func false k)
    (iv : Fin k → Nat) (Z nB sB vj : Nat) (hp : 0 < nB) (hvj : 0 < vj)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan f ≤ iv i)
    (hZ : Z < sB ∨ sB + pv1StrSpan f ≤ Z) :
    V1SOProof [pv1FuncEval f iv Z nB sB]
      [.s0 (hasBitLenLeForm Z (polyBoundNumTerm (lenPoly f) (sumInputLens iv)) vj)] := by
  let tM := sumInputLens iv
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have hb := v1_pv1FuncEval_bitLenBound f iv Z nB sB vj tM
    (Γ := (List.finRange k).map fun r => .s0 (hasBitLenLeForm (iv r) tM vj)) (Δ := [])
    hp (by rw [htM_mv]; exact hvj) hIn hZ
    (fun W _ _ => hasStrVarTerm_sumInputLens_eq_false iv fun r => by
      rcases hIn r with h1 | h2 <;> omega)
    (fun r => List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  have hin_ok : ∀ r : Fin k, V1SOProof [] [.s0 (hasBitLenLeForm (iv r) tM vj)] := fun r =>
    v1_s0_1 (Γ := []) (d := hasBitLenLeForm (iv r) tM vj) fun ρ σ _ => by
      rw [sat_hasBitLenLeForm (by rw [htM_mv]; exact hvj), decide_eq_true_eq]
      exact Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (σ (iv i))) r)
        (maxBitLen_le_sumInputLens iv ρ σ)
  have hcut : ∀ (L : List (Fin k)) {Γc Δc : List SOForm},
      (∀ r ∈ L, V1SOProof Γc [.s0 (hasBitLenLeForm (iv r) tM vj)]) →
      V1SOProof (L.map (fun r => SOForm.s0 (hasBitLenLeForm (iv r) tM vj)) ++ Γc) Δc →
      V1SOProof Γc Δc := by
    intro L; induction L with
    | nil => exact fun _ p => p
    | cons r rs ihr =>
        intro Γc Δc hok p
        refine ihr (fun u hu => hok u (List.mem_cons_of_mem _ hu)) ?_
        exact v1_cut1L (.s0 (hasBitLenLeForm (iv r) tM vj))
          (.weaken (fun _ m => List.mem_append_right _ m) (fun _ m => m) (hok r List.mem_cons_self))
          (.weaken (fun _ mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.Mem.head _
              · rcases List.mem_append.mp m1 with mL | mR
                · exact List.Mem.tail _ (List.mem_append_left _ mL)
                · exact List.Mem.tail _ (List.mem_append_right _ mR)) (fun _ m => m) p)
  exact hcut (List.finRange k) (fun r _ => .weaken (fun _ m => False.elim (List.not_mem_nil m))
      (fun _ m => m) (hin_ok r))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ m1) (fun _ m => m) hb)

private theorem hasFreeNumS0_of_max_lt {x : Nat} : ∀ (θ : SigmaB0Form),
    θ.maxVar < x → hasFreeNumS0 x θ = false
  | .eq t₁ t₂ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), hasNumVarTerm_of_maxVar_lt (by omega)]; rfl
  | .le t₁ t₂ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), hasNumVarTerm_of_maxVar_lt (by omega)]; rfl
  | .lt t₁ t₂ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), hasNumVarTerm_of_maxVar_lt (by omega)]; rfl
  | .mem t _ => fun h => by dsimp only [SigmaB0Form.maxVar] at h; exact hasNumVarTerm_of_maxVar_lt h
  | .const _ => fun _ => rfl
  | .neg θ => fun h => hasFreeNumS0_of_max_lt θ h
  | .and θ₁ θ₂ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasFreeNumS0_of_max_lt θ₁ (by omega), hasFreeNumS0_of_max_lt θ₂ (by omega)]; rfl
  | .or θ₁ θ₂ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasFreeNumS0_of_max_lt θ₁ (by omega), hasFreeNumS0_of_max_lt θ₂ (by omega)]; rfl
  | .bAll z b θ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), Bool.false_or]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [↓reduceIte]
      · simp only [hzx, ↓reduceIte]; exact hasFreeNumS0_of_max_lt θ (by omega)
  | .bEx z b θ => fun h => by
      dsimp only [SigmaB0Form.maxVar] at h; dsimp only [hasFreeNumS0]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), Bool.false_or]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [↓reduceIte]
      · simp only [hzx, ↓reduceIte]; exact hasFreeNumS0_of_max_lt θ (by omega)

private theorem hasFreeNumSO_of_max_lt {x : Nat} : ∀ {φ : SOForm},
    maxNumVarSO φ < x → hasFreeNumSO x φ = false
  | .s0 θ, h => by dsimp only [maxNumVarSO] at h; exact hasFreeNumS0_of_max_lt θ h
  | .and φ ψ, h | .or φ ψ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasFreeNumSO]
      rw [hasFreeNumSO_of_max_lt (by omega), hasFreeNumSO_of_max_lt (by omega)]; rfl
  | .bAll z b φ, h | .bEx z b φ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasFreeNumSO]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), Bool.false_or]
      rcases Decidable.em (z = x) with rfl | hzx
      · simp only [↓reduceIte]
      · simp only [hzx, ↓reduceIte]; exact hasFreeNumSO_of_max_lt (by omega)
  | .exStr _ t φ, h | .allStr _ t φ, h => by
      dsimp only [maxNumVarSO] at h; dsimp only [hasFreeNumSO]
      rw [hasNumVarTerm_of_maxVar_lt (by omega), hasFreeNumSO_of_max_lt (by omega)]; rfl

private theorem mem_of_mem_filterNumOps {w : Nat} : ∀ {op : SubOp} {ops : List SubOp},
    op ∈ filterNumOps w ops → op ∈ ops
  | _, [], h => h
  | op, .inl (x, s) :: ops, h => by
      dsimp only [filterNumOps] at h
      rcases Decidable.em (w = x) with rfl | hwx
      · rw [ite_eq_left rfl] at h; exact List.mem_cons_of_mem _ (mem_of_mem_filterNumOps h)
      · rw [ite_eq_right hwx] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (mem_of_mem_filterNumOps m))
  | op, .inr (A, B) :: ops, h => by
      dsimp only [filterNumOps] at h
      exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (mem_of_mem_filterNumOps m))

private theorem mem_of_mem_filterStrOps {Y : Nat} : ∀ {op : SubOp} {ops : List SubOp},
    op ∈ filterStrOps Y ops → op ∈ ops
  | _, [], h => h
  | op, .inl (x, s) :: ops, h => by
      dsimp only [filterStrOps] at h
      exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
        (fun m => List.mem_cons_of_mem _ (mem_of_mem_filterStrOps m))
  | op, .inr (A, B) :: ops, h => by
      dsimp only [filterStrOps] at h
      rcases Decidable.em (Y = A) with rfl | hYA
      · rw [ite_eq_left rfl] at h; exact List.mem_cons_of_mem _ (mem_of_mem_filterStrOps h)
      · rw [ite_eq_right hYA] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
          (fun m => List.mem_cons_of_mem _ (mem_of_mem_filterStrOps m))

private theorem opsNoCapture_of_hasSOBinder : ∀ (φ : SOForm) (ops : List SubOp),
    (∀ x s, .inl (x, s) ∈ ops → (∀ Y, s.hasStrVar Y = false) ∧
      (∀ z, hasNumVarTerm z s = true → hasSOBinder z φ = false)) →
    (∀ A B, .inr (A, B) ∈ ops → hasBoundStrSO B φ = false) →
    opsNoCapture ops φ
  | .s0 _, _, _, _ => trivial
  | .and φ ψ, ops, hN, hS | .or φ ψ, ops, hN, hS => by
      refine ⟨opsNoCapture_of_hasSOBinder φ ops (fun x s m => ⟨(hN x s m).1, fun z hz => by
          have hb := (hN x s m).2 z hz; dsimp only [hasSOBinder] at hb
          exact (Bool.or_eq_false_iff.mp hb).1⟩)
        (fun A B m => by
          have hb := hS A B m; dsimp only [hasBoundStrSO] at hb
          exact (Bool.or_eq_false_iff.mp hb).1),
        opsNoCapture_of_hasSOBinder ψ ops (fun x s m => ⟨(hN x s m).1, fun z hz => by
          have hb := (hN x s m).2 z hz; dsimp only [hasSOBinder] at hb
          exact (Bool.or_eq_false_iff.mp hb).2⟩)
        (fun A B m => by
          have hb := hS A B m; dsimp only [hasBoundStrSO] at hb
          exact (Bool.or_eq_false_iff.mp hb).2)⟩
  | .bAll w _ φ, ops, hN, hS | .bEx w _ φ, ops, hN, hS => by
      have hAv : opsAvoidNum w ops := by
        clear hS; induction ops with
        | nil => trivial
        | cons op rest ih =>
            rcases op with ⟨x, s⟩ | ⟨A, B⟩
            · refine ⟨?_, ih fun x' s' m => hN x' s' (List.mem_cons_of_mem _ m)⟩
              cases hzw : hasNumVarTerm w s with
              | false => exact fun _ => rfl
              | true =>
                  intro _
                  have hb := (hN x s List.mem_cons_self).2 w hzw
                  dsimp only [hasSOBinder] at hb
                  rw [decide_eq_true rfl, Bool.true_or] at hb
                  exact Bool.noConfusion hb
            · exact ih fun x' s' m => hN x' s' (List.mem_cons_of_mem _ m)
      refine ⟨hAv, opsNoCapture_of_hasSOBinder φ (filterNumOps w ops) (fun x s m => ?_) (fun A B m => ?_)⟩
      · have m' := mem_of_mem_filterNumOps m
        exact ⟨(hN x s m').1, fun z hz => by
          have hb := (hN x s m').2 z hz; dsimp only [hasSOBinder] at hb
          exact (Bool.or_eq_false_iff.mp hb).2⟩
      · exact hS A B (mem_of_mem_filterNumOps m)
  | .exStr Y _ φ, ops, hN, hS | .allStr Y _ φ, ops, hN, hS => by
      have hAv : opsAvoidStr Y ops := by
        induction ops with
        | nil => trivial
        | cons op rest ih =>
            rcases op with ⟨x, s⟩ | ⟨A, B⟩
            · exact ⟨(hN x s List.mem_cons_self).1 Y, ih (fun x' s' m => hN x' s' (List.mem_cons_of_mem _ m))
                (fun A B m => hS A B (List.mem_cons_of_mem _ m))⟩
            · refine ⟨fun _ e => ?_, ih (fun x' s' m => hN x' s' (List.mem_cons_of_mem _ m))
                (fun A' B' m => hS A' B' (List.mem_cons_of_mem _ m))⟩
              have hb := hS A B List.mem_cons_self; dsimp only [hasBoundStrSO] at hb
              rw [e, decide_eq_true rfl, Bool.true_or] at hb; exact Bool.noConfusion hb
      refine ⟨hAv, opsNoCapture_of_hasSOBinder φ (filterStrOps Y ops) (fun x s m => ?_) (fun A B m => ?_)⟩
      · have m' := mem_of_mem_filterStrOps m
        exact ⟨(hN x s m').1, fun z hz => (hN x s m').2 z hz⟩
      · have hb := hS A B (mem_of_mem_filterStrOps m); dsimp only [hasBoundStrSO] at hb
        exact (Bool.or_eq_false_iff.mp hb).2

private def lrnInvBody {k : Nat} (base : PV1Func false k) (step0 step1 : PV1Func false (k + 2))
    (bound : PV1Func false (k + 1)) (iv : Fin (k + 1) → Nat) (nB sB yL R0 : Nat)
    (bTerm : NumTerm) : SOForm :=
  let X0 := iv 0
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  .exStr sB tTbl
    (.and (.s0 (lrnRowCopyForm (nB + 3) R0 sB tW .zero))
      (.bAll (nB + 1) bTerm
        (.or (.s0 (.le (.var yL) (.var (nB + 1))))
          (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)))))

private theorem v1_lrn_inv_subst {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL R0 xInd : Nat) (s : NumTerm)
    (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hx_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < xInd)
    (hx_yL : yL < xInd) (hx_nb : nB + 5 < xInd)
    (hs_str : ∀ Z, s.hasStrVar Z = false)
    (hs_free : ∀ z, hasNumVarTerm z s = true →
      z ≠ nB + 1 ∧ z ≠ xInd ∧ hasSOBinder z (lrnInnerRaw base step0 step1 bound iv nB sB) = false) :
    V1Iff [] (substNumSO xInd s (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)))
      (lrnInvBody base step0 step1 bound iv nB sB yL R0 s) := by
  let X0 := iv 0
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  have htW_mv : tW.maxVar = 0 := by
    dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have htTbl_mv : tTbl.maxVar = 0 := by
    dsimp only [tTbl, NumTerm.maxVar]; rw [htW_mv]; rfl
  dsimp only [lrnInvBody]
  rw [substNumSO_exStr, substNumTerm_unused (by rw [htTbl_mv]; omega),
    substNumSO_and, substNumSO_s0, substNumSO_bAll_ne (by omega : nB + 1 ≠ xInd),
    show (NumTerm.var xInd).substNum xInd s = s by dsimp only [NumTerm.substNum]; rw [ite_eq_left rfl],
    substNumSO_or, substNumSO_s0]
  refine v1_exStr_congr (maxStrVarSO innerRaw)
    (v1_s0_1 (Γ := []) (d := .eq tTbl tTbl) fun _ _ _ => decide_eq_true rfl)
    fun Z hZ_in _ _ _ _ _ => ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_s0,
    renameFreeStrSO_bAll, renameFreeStrSO_bAll, renameFreeStrSO_or, renameFreeStrSO_or,
    renameFreeStrSO_s0, renameFreeStrSO_s0, renameStrTerm_unused _ (hs_str sB)]
  refine V1Iff.and ?_ ?_
  · have hf1 := v1_s0_1 (Γ := [renameStrS0 sB Z (SigmaB0Form.substNum xInd s (lrnRowCopyForm (nB + 3) R0 sB tW .zero))])
        (d := renameStrS0 sB Z (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0', satSigmaB0_substNum] at h
      rw [satSigmaB0_renameStrS0']
      dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul] at h ⊢
      rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))] at h
      exact h
    have hf2 := v1_s0_1 (Γ := [renameStrS0 sB Z (lrnRowCopyForm (nB + 3) R0 sB tW .zero)])
        (d := renameStrS0 sB Z (SigmaB0Form.substNum xInd s (lrnRowCopyForm (nB + 3) R0 sB tW .zero)))
        fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0'] at h
      rw [satSigmaB0_renameStrS0', satSigmaB0_substNum]
      dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul] at h ⊢
      rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))]
      exact h
    exact ⟨.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hf1,
      .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m) hf2⟩
  · refine v1_bAll_congr (max yL (maxNumVarSO innerRaw))
        (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
          (v1_s0_1 (Γ := []) (d := .eq s s) fun _ _ _ => decide_eq_true rfl))
        fun v hv_fl _ _ _ _ _ => ?_
    rw [substNumSO_or, substNumSO_or, substNumSO_s0, substNumSO_s0]
    refine V1Iff.or ?_ ?_
    · have hl1 := v1_s0_1 (Γ := [SigmaB0Form.substNum (nB + 1) (.var v)
          (renameStrS0 sB Z (SigmaB0Form.substNum xInd s (.le (.var yL) (.var (nB + 1)))))])
          (d := SigmaB0Form.substNum (nB + 1) (.var v) (renameStrS0 sB Z (.le (.var yL) (.var (nB + 1)))))
          fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum] at h
        rw [satSigmaB0_substNum, satSigmaB0_renameStrS0']
        dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
        rw [updateEnv_ne _ _ (by omega : yL ≠ xInd), updateEnv_ne _ _ (by omega : nB + 1 ≠ xInd)] at h
        exact h
      have hl2 := v1_s0_1 (Γ := [SigmaB0Form.substNum (nB + 1) (.var v)
          (renameStrS0 sB Z (.le (.var yL) (.var (nB + 1))))])
          (d := SigmaB0Form.substNum (nB + 1) (.var v)
            (renameStrS0 sB Z (SigmaB0Form.substNum xInd s (.le (.var yL) (.var (nB + 1))))))
          fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, satSigmaB0_renameStrS0'] at h
        rw [satSigmaB0_substNum, satSigmaB0_renameStrS0', satSigmaB0_substNum]
        dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
        rw [updateEnv_ne _ _ (by omega : yL ≠ xInd), updateEnv_ne _ _ (by omega : nB + 1 ≠ xInd)]
        exact h
      exact ⟨.weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) (fun _ m => m) hl1,
        .weaken (fun _ m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) (fun _ m => m) hl2⟩
    · refine V1Iff.weaken (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) ?_
      refine v1_applyOps_congr innerRaw
        [.inl (nB + 1, .var v), .inr (sB, Z), .inl (xInd, s), .inl (nB, .var yL)]
        [.inl (nB + 1, .var v), .inr (sB, Z), .inl (nB, .var yL)]
        (opsNoCapture_of_hasSOBinder _ _ (fun x' s' m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
            Prod.mk.injEq, false_or] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun _ => rfl, fun z hz => ?_⟩
            rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
            exact hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hv_fl)
          · exact ⟨hs_str, fun z hz => (hs_free z hz).2.2⟩
          · refine ⟨fun _ => rfl, fun z hz => ?_⟩
            rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
            exact hasSOBinder_of_gt hyL_raw)
          (fun A B m => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
              Prod.mk.injEq, false_or] at m
            obtain ⟨rfl, rfl⟩ := m
            exact (soForm_freshStr_of_gt hZ_in).2))
        (opsNoCapture_of_hasSOBinder _ _ (fun x' s' m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq,
            Prod.mk.injEq, false_or] at m
          rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨fun _ => rfl, fun z hz => ?_⟩
            rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
            exact hasSOBinder_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hv_fl)
          · refine ⟨fun _ => rfl, fun z hz => ?_⟩
            rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
            exact hasSOBinder_of_gt hyL_raw)
          (fun A B m => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq,
              Prod.mk.injEq, false_or] at m
            obtain ⟨rfl, rfl⟩ := m
            exact (soForm_freshStr_of_gt hZ_in).2))
        fun ρ σ => by
          refine ⟨fun z hz => ?_, fun _ _ => rfl⟩
          have hzx : z ≠ xInd := fun e => by
            rw [e, hasFreeNumSO_of_max_lt hx_raw] at hz; exact Bool.noConfusion hz
          dsimp only [evalOps, NumTerm.eval, NumTerm.evalLen]
          rcases Decidable.em (z = nB) with rfl | hzn
          · simp only [updateEnv_same, updateEnv_ne _ _ (by omega : yL ≠ xInd)]
          · simp only [updateEnv_ne _ _ hzn, updateEnv_ne _ _ hzx]

private theorem eval_sumInputLens_cases (a : Nat) {m : Nat} (f : Fin m → Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    (sumInputLens (Fin.cases a f)).eval ρ σ = (σ a).length + (sumInputLens f).eval ρ σ := by
  dsimp only [sumInputLens]; rw [NumTerm.eval, NumTerm.evalLen, NumTerm.evalLen]
  simp only [Fin.cases_zero]
  exact congrArg ((σ a).length + ·) (congrArg (fun g => (sumInputLens g).eval ρ σ) (funext fun j => Fin.cases_succ j))

private theorem v1_pv1FuncEval_padOut {k : Nat} (f : PV1Func false k) (iv : Fin k → Nat)
    (Z0 : Nat) (nRec sRec : Nat) (tPad : NumTerm) {Γ Δ : List SOForm}
    (hp : 0 < nRec) (htPad_mv : tPad.maxVar = 0)
    (hIn : ∀ i, iv i < sRec ∨ sRec + pv1StrSpan f ≤ iv i)
    (hZ0_sp : sRec + pv1StrSpan f ≤ Z0)
    (htPad_st : ∀ Z, maxStrList Γ < Z → maxStrList Δ < Z → Z0 < Z → maxStrVarTerm tPad < Z)
    (hZ0_ev : pv1FuncEval f iv Z0 nRec sRec ∈ Γ)
    (hPad_bl : V1SOProof Γ [.s0 (hasBitLenLeForm Z0 tPad nRec)])
    (huse : ∀ W : Nat, Z0 < W → maxStrList Γ < W → maxStrList Δ < W →
      V1SOProof (.s0 (.eq (.len W) tPad) :: .s0 (binEqForm W Z0 1) ::
        pv1FuncEval f iv W nRec sRec :: Γ) Δ) :
    V1SOProof Γ Δ := by
  let W0 := max Z0 (max (maxStrList Γ) (maxStrList Δ)) + 1
  have hW0_Z0 : Z0 < W0 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hW0_Γ : maxStrList Γ < W0 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hW0_Δ : maxStrList Δ < W0 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hW0_sp : sRec + pv1StrSpan f ≤ W0 := Nat.le_trans hZ0_sp (Nat.le_of_lt hW0_Z0)
  refine v1_compR_copy W0 (by rw [htPad_mv]; omega) (Nat.ne_of_lt hW0_Z0) (htPad_st W0 hW0_Γ hW0_Δ hW0_Z0)
    hW0_Γ hW0_Δ (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
      (fun e => by subst e; exact List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hPad_bl) ?_
  have hswap := v1_s0_1 (Γ := [binEqForm W0 Z0 1]) (d := binEqForm Z0 W0 1) fun ρ σ hall => by
    have h := hall _ List.mem_cons_self
    rw [sat_binEqForm, decide_eq_true_eq] at h ⊢; exact h.symm
  refine v1_cut1L (.s0 (binEqForm Z0 W0 1))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.head _))
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hswap) ?_
  have hcong := v1_pv1FuncEval_outCongr f iv Z0 W0 nRec sRec 1
    (Γ := .s0 (.eq (.len W0) tPad) :: .s0 (binEqForm W0 Z0 1) :: Γ) (Δ := []) hp hIn
    (Or.inr hZ0_sp) (Or.inr hW0_sp)
  refine v1_cut1L (pv1FuncEval f iv W0 nRec sRec)
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.Mem.head _
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZ0_ev))
          · exact List.Mem.tail _ m2)
      (fun _ m => m) hcong) ?_
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        · rcases List.mem_cons.mp m2 with rfl | m3
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m3))))
    (fun _ m => m) (huse W0 hW0_Z0 hW0_Γ hW0_Δ)

private theorem v1_lrn_ind_branch2 {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (b : Bool) (iv : Fin (k + 1) → Nat) (nB sB yL yInd vd1 vj R0 ZT ZC1 ZP1 ZB1 : Nat)
    {Γ Δ : List SOForm} (hp : 0 < nB)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hyL_nb : nB + 5 < yL) (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hvj_gt : yInd < vj) (hvj_nb : nB + 5 < vj) (hne_dvj : vd1 ≠ vj)
    (hvd1_nb : nB + 5 < vd1) (hvd1_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < vd1)
    (hSpan_ZT : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hRaw_ZT : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZT)
    (hOrd : sB < R0 ∧ finMaxNat iv < R0 ∧ R0 < ZT ∧ ZT < ZC1 ∧ ZC1 < ZP1 ∧ ZP1 < ZB1)
    (hYL_lt : .s0 (.lt (.var yL) (.add (.len (iv 0)) .one)) ∈ Γ)
    (hInd_yL : .s0 (.lt (.var yInd) (.var yL)) ∈ Γ)
    (hvd_lt : .s0 (.lt (.var vd1) (.len (iv 0))) ∈ Γ)
    (hvd_eq : .s0 (.eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL)) ∈ Γ)
    (hZC_len : .s0 (.eq (.len ZC1) (.len (iv 0))) ∈ Γ)
    (hZC_sh : .s0 (.bAll vj (.len (iv 0))
      (.iff (.mem (.var vj) ZC1) (.mem (.add (.var vd1) (.var vj)) (iv 0)))) ∈ Γ)
    (hZP_len : .s0 (.eq (.len ZP1)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)) ∈ Γ)
    (hZP_rc : .s0 (lrnRowCopyForm vj ZP1 ZT
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) (.var yInd)) ∈ Γ)
    (hZB_len : .s0 (.eq (.len ZB1)
      (polyBoundNumTerm (lenPoly bound) (.add (sumInputLens iv) .one))) ∈ Γ)
    (hZB_ev : pv1FuncEval bound (Fin.cases ZC1 fun j => iv j.succ) ZB1 (nB + 6) (sB + 8) ∈ Γ)
    (hZB_bl : .s0 (hasBitLenLeForm ZB1
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) (nB + 6)) ∈ Γ)
    (hBit : .s0 (if b then .mem (.var vd1) (iv 0) else .neg (.mem (.var vd1) (iv 0))) ∈ Γ)
    (hZT_len : .s0 (.eq (.len ZT) (.mul (.add (.len (iv 0)) .one)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one))) ∈ Γ)
    (hZT_r0 : .s0 (lrnRowCopyForm (nB + 3) R0 ZT
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) .zero) ∈ Γ)
    (hZT_all : .bAll (nB + 1) (.var yInd) (.or (.s0 (.le (.var yL) (.var (nB + 1))))
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)))) ∈ Γ)
    (ih_fb : ∀ (sVars : Fin (k + 2) → Nat) (Z : Nat) {Γs Δs : List SOForm},
      (∀ j, sVars j < sB + 8 ∨ sB + 8 + pv1StrSpan (if b then step1 else step0) ≤ sVars j) →
      sB + 8 + pv1StrSpan (if b then step1 else step0) ≤ Z → (∀ j, Z ≠ sVars j) →
      V1SOProof Γs (.exStr Z (polyBoundNumTerm (lenPoly (if b then step1 else step0)) (sumInputLens sVars))
        (pv1FuncEval (if b then step1 else step0) sVars Z (nB + 6) (sB + 8)) :: Δs)) :
    V1SOProof Γ (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.add (.var yInd) .one) :: Δ) := by
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let X0 := iv 0
  let restVars : Fin k → Nat := fun j => iv j.succ
  let tM := sumInputLens iv
  let tLrn := polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM
  let tW := NumTerm.add tLrn .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let nRec := nB + 6; let sRec := sB + 8
  let fb := if b then step1 else step0
  let tStW := polyBoundNumTerm (lenPoly fb) (.add (.add tM tW) .one)
  let sVars : Fin (k + 2) → Nat := Fin.cases ZC1 (Fin.cases ZP1 restVars)
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  let tailRaw := lrnTailNoT base step0 step1 bound iv nB sB
  let invNext := lrnInvBody base step0 step1 bound iv nB sB yL R0 (.add (.var yInd) .one)
  let Δg := invNext :: Δ
  have hsp8 : 8 ≤ span := by dsimp only [span, pv1StrSpan]; omega
  have hsp_fb : 8 + pv1StrSpan fb ≤ span := by
    cases b with
    | false => dsimp only [fb, span, pv1StrSpan]; rw [ite_eq_right Bool.false_ne_true]; omega
    | true => dsimp only [fb, span, pv1StrSpan]; rw [ite_eq_left rfl]; omega
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htLrn_mv : tLrn.maxVar = 0 := maxVar_polyBoundNumTerm _ _ htM_mv
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [htLrn_mv]; rfl
  have htStW_mv : tStW.maxVar = 0 := maxVar_polyBoundNumTerm _ _
    (by dsimp only [NumTerm.maxVar]; rw [htM_mv, htW_mv]; rfl)
  have htM_st : ∀ Z, finMaxNat iv < Z → tM.hasStrVar Z = false := fun Z hZ =>
    hasStrVarTerm_sumInputLens_eq_false iv fun i => Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_finMaxNat iv i) hZ)
  have htW_st : ∀ Z, finMaxNat iv < Z → tW.hasStrVar Z = false := fun Z hZ => by
    dsimp only [tW, NumTerm.hasStrVar]; rw [hasStrVarTerm_polyBound_eq_false _ (htM_st Z hZ)]; rfl
  have htStW_st : ∀ Z, finMaxNat iv < Z → tStW.hasStrVar Z = false := fun Z hZ =>
    hasStrVarTerm_polyBound_eq_false _ (by dsimp only [NumTerm.hasStrVar]; rw [htM_st Z hZ, htW_st Z hZ]; rfl)
  have hsVars_sp : ∀ j, sVars j < sRec ∨ sRec + pv1StrSpan fb ≤ sVars j := by
    intro j; refine Fin.cases ?_ (fun r => Fin.cases ?_ (fun u => ?_) r) j
    · dsimp only [sVars]; simp only [Fin.cases_zero]; exact Or.inr (by dsimp only [sRec]; omega)
    · dsimp only [sVars]; simp only [Fin.cases_succ, Fin.cases_zero]; exact Or.inr (by dsimp only [sRec]; omega)
    · refine (hIn u.succ).elim (fun h => Or.inl ?_) (fun h => Or.inr ?_)
      · dsimp only [sVars, restVars]; simp only [Fin.cases_succ]; omega
      · dsimp only [sVars, restVars, sRec]; simp only [Fin.cases_succ]; omega
  let flZS := max ZB1 (max (sRec + pv1StrSpan fb) (max (finMaxNat iv)
    (max (maxStrVarSO innerRaw) (max (maxStrList Γ) (maxStrList Δg)))))
  refine .cut (.exStr flZS (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars))
      (pv1FuncEval fb sVars flZS nRec sRec))
    (ih_fb sVars flZS (Γs := Γ) (Δs := Δg) hsVars_sp (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      fun j => by
        cases j using Fin.cases with
        | zero => simp only [sVars, Fin.cases_zero]; omega
        | succ r => cases r using Fin.cases with
          | zero => simp only [sVars, Fin.cases_succ, Fin.cases_zero]; omega
          | succ u => have := le_finMaxNat iv u.succ
                      simp only [sVars, Fin.cases_succ, restVars]; omega) ?_
  refine v1_exStrL_any flZS fun ZS0 hZS0 _ => ?_
  have hZS0_iv : finMaxNat iv < ZS0 := by dsimp only [flZS] at hZS0; omega
  have hZS0_sVars : ∀ j, sVars j ≠ ZS0 := fun j => by
    cases j using Fin.cases with
    | zero => simp only [sVars, Fin.cases_zero]; omega
    | succ r => cases r using Fin.cases with
      | zero => simp only [sVars, Fin.cases_succ, Fin.cases_zero]; omega
      | succ u => have := le_finMaxNat iv u.succ
                  simp only [sVars, Fin.cases_succ, restVars]; omega
  rw [renameFreeStrSO_pv1FuncEval flZS ZS0 fb sVars flZS nRec sRec
      (Or.inr (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))),
    show (fun j => if sVars j = flZS then ZS0 else sVars j) = sVars from funext fun j => by
      cases j using Fin.cases with
      | zero => simp only [sVars, Fin.cases_zero]; exact ite_eq_right (by omega)
      | succ r => cases r using Fin.cases with
        | zero => simp only [sVars, Fin.cases_succ, Fin.cases_zero]; exact ite_eq_right (by omega)
        | succ u => have := le_finMaxNat iv u.succ
                    simp only [sVars, Fin.cases_succ, restVars]; exact ite_eq_right (by omega),
    ite_eq_left rfl]
  have hZS0_pad_bl : V1SOProof (.s0 (.eq (.len ZS0) (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars))) ::
      pv1FuncEval fb sVars ZS0 nRec sRec :: Γ) [.s0 (hasBitLenLeForm ZS0 tStW nRec)] := by
    have hb0 := v1_pv1FuncEval_sumLenBound fb sVars ZS0 nRec sRec nRec (by omega) (by omega)
      hsVars_sp (Or.inr (by omega))
    have hlt_le := v1_s0_1 (Γ := [hasBitLenLeForm ZS0 (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars)) nRec,
        .eq (.len ZC1) (.len X0), .eq (.len ZP1) tW])
      (d := hasBitLenLeForm ZS0 tStW nRec) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h3 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [sat_hasBitLenLeForm (maxVar_polyBoundNumTerm_lt _ (by rw [maxVar_sumInputLens]; omega)),
          decide_eq_true_eq, eval_polyBoundNumTerm] at h1
        rw [sat_hasBitLenLeForm (by rw [htStW_mv]; omega), decide_eq_true_eq, eval_polyBoundNumTerm]
        dsimp only [satSigmaB0] at h2 h3; rw [decide_eq_true_eq] at h2 h3
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h2 h3 ⊢
        have hsum : (sumInputLens sVars).eval ρ σ ≤ ((tM.add tW).add .one).eval ρ σ := by
          dsimp only [sVars, tM]
          rw [eval_sumInputLens_cases ZC1 _ ρ σ, eval_sumInputLens_cases ZP1 restVars ρ σ]
          dsimp only [sumInputLens, restVars, NumTerm.eval, NumTerm.evalLen]
          rw [h2, h3]; dsimp only [X0]; omega
        exact Nat.le_trans h1 (PolyBound.eval_mono _ hsum)
    exact v1_cut1L (.s0 (hasBitLenLeForm ZS0 (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars)) nRec))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.head _))
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hb0)
      (.weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.Mem.head _
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZC_len))
            · rcases List.mem_cons.mp m2 with rfl | m3
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZP_len))
              · exact False.elim (List.not_mem_nil m3)) (fun _ m => m) hlt_le)
  have htStW_maxSt : maxStrVarTerm tStW ≤ finMaxNat iv := by
    refine Nat.le_trans (maxStrVarTerm_polyBound _ _) ?_
    dsimp only [maxStrVarTerm]
    have h1 : maxStrVarTerm tM ≤ finMaxNat iv := maxStrVarTerm_sumInputLens iv
    have h2 : maxStrVarTerm tW ≤ finMaxNat iv := by
      dsimp only [tW, maxStrVarTerm]
      exact Nat.max_le.mpr ⟨Nat.le_trans (maxStrVarTerm_polyBound _ _) h1, Nat.zero_le _⟩
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, Nat.zero_le _⟩
  refine v1_pv1FuncEval_padOut fb sVars ZS0 nRec sRec tStW (by omega) htStW_mv hsVars_sp (by omega)
    (fun Z _ _ hZ => Nat.lt_of_le_of_lt htStW_maxSt (by omega))
    (List.Mem.tail _ List.mem_cons_self)
    hZS0_pad_bl fun ZS1 hZS1_Z0 _ _ => ?_
  let flRN := max ZS1 (max ZB1 (max (maxStrList (.s0 (.eq (.len ZS1) tStW) :: .s0 (binEqForm ZS1 ZS0 1) ::
    pv1FuncEval fb sVars ZS1 nRec sRec :: .s0 (.eq (.len ZS0) (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars))) ::
    pv1FuncEval fb sVars ZS0 nRec sRec :: Γ)) (maxStrList Δg))) + 1
  refine v1_cut1L (.exStr flRN tW (.s0 (binMinForm ZS1 ZB1 flRN (nB + 4))))
    (v1_min_exists ZS1 ZB1 flRN (nB + 4) tW (htW_st flRN (by omega)) (by rw [htW_mv]; omega)
      (by omega) (by omega) (.ax (by (iterate 5 apply List.Mem.tail); exact hZB_bl) List.mem_cons_self)) ?_
  refine v1_exStrL_any flRN fun RN1 hRN1 _ => ?_
  dsimp only [renameFreeStrSO]
  have hRN1_min : V1SOProof [.s0 (renameStrS0 flRN RN1 (binMinForm ZS1 ZB1 flRN (nB + 4)))]
      [.s0 (binMinForm ZS1 ZB1 RN1 (nB + 4))] :=
    v1_s0_1 (Γ := [renameStrS0 flRN RN1 (binMinForm ZS1 ZB1 flRN (nB + 4))])
      (d := binMinForm ZS1 ZB1 RN1 (nB + 4)) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_renameStrS0'] at h
        rw [sat_binMinForm'] at h ⊢
        rwa [updateEnv_same, updateEnv_ne _ _ (by omega : ZS1 ≠ flRN),
          updateEnv_ne _ _ (by omega : ZB1 ≠ flRN)] at h
  refine v1_cut1L (.s0 (binMinForm ZS1 ZB1 RN1 (nB + 4)))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hRN1_min) ?_
  have hR0_vj : V1SOProof [.s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero)] [.s0 (lrnRowCopyForm vj R0 ZT tW .zero)] :=
    v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) R0 ZT tW .zero]) (d := lrnRowCopyForm vj R0 ZT tW .zero)
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
        exact h
  refine v1_cut1L (.s0 (lrnRowCopyForm vj R0 ZT tW .zero))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ (by (iterate 8 apply List.Mem.tail); exact hZT_r0)) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) hR0_vj) ?_
  let ZT'_seed := max RN1 (max ZT (max (finMaxNat iv) (max (maxStrVarSO innerRaw)
    (max (sB + span) (maxStrList (.s0 (lrnRowCopyForm vj R0 ZT tW .zero) ::
      .s0 (binMinForm ZS1 ZB1 RN1 (nB + 4)) :: .s0 (.eq (.len RN1) tW) ::
      .s0 (renameStrS0 flRN RN1 (binMinForm ZS1 ZB1 flRN (nB + 4))) ::
      .s0 (.eq (.len ZS1) tStW) :: .s0 (binEqForm ZS1 ZS0 1) :: pv1FuncEval fb sVars ZS1 nRec sRec ::
      .s0 (.eq (.len ZS0) (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars))) ::
      pv1FuncEval fb sVars ZS0 nRec sRec :: Γ)))))) + 1
  have hX0_ZT'_seed : X0 ≠ ZT'_seed := by
    have := le_finMaxNat iv 0; dsimp only [X0, ZT'_seed]; omega
  have hZT_ZT'_seed : ZT ≠ ZT'_seed := by dsimp only [ZT'_seed]; omega
  have hRN1_ZT'_seed : RN1 ≠ ZT'_seed := by dsimp only [ZT'_seed]; omega
  have hZT'_seed_iv : finMaxNat iv < ZT'_seed := by dsimp only [ZT'_seed]; omega
  refine v1_compR_tblStep X0 yL yInd R0 ZT RN1 vj tW ZT'_seed htW_mv (htW_st ZT'_seed hZT'_seed_iv)
    hX0_ZT'_seed hZT_ZT'_seed hRN1_ZT'_seed hvj_gt
    (by (iterate 9 apply List.Mem.tail); exact hInd_yL)
    (by (iterate 9 apply List.Mem.tail); exact hYL_lt)
    List.mem_cons_self
    (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun ZT' hZT' => ?_
  have hZT'_sp : sB + span < ZT' := by dsimp only [ZT'_seed] at hZT'; omega
  have hZT'_raw : maxStrVarSO innerRaw < ZT' := by dsimp only [ZT'_seed] at hZT'; omega
  have hZT'_RN1 : RN1 < ZT' := by dsimp only [ZT'_seed] at hZT'; omega
  have hZS1_ZB1 : ZB1 < ZS1 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZS0) hZS1_Z0
  have hRN1_ZS1 : ZS1 < RN1 := by dsimp only [flRN] at hRN1; omega
  have hStr_ZC : maxStrVarSO innerRaw < ZC1 := Nat.lt_trans hRaw_ZT hOrd.2.2.2.1
  have hStr_ZP : maxStrVarSO innerRaw < ZP1 := Nat.lt_trans hStr_ZC hOrd.2.2.2.2.1
  have hStr_ZB : maxStrVarSO innerRaw < ZB1 := Nat.lt_trans hStr_ZP hOrd.2.2.2.2.2
  have hStr_ZS : maxStrVarSO innerRaw < ZS1 := Nat.lt_trans hStr_ZB hZS1_ZB1
  have hStr_RN : maxStrVarSO innerRaw < RN1 := Nat.lt_trans hStr_ZS hRN1_ZS1
  have hZC_sp : sB + span < ZC1 := Nat.lt_trans hSpan_ZT hOrd.2.2.2.1
  have hZP_sp : sB + span < ZP1 := Nat.lt_trans hZC_sp hOrd.2.2.2.2.1
  have hZB_sp : sB + span < ZB1 := Nat.lt_trans hZP_sp hOrd.2.2.2.2.2
  have hZS_sp : sB + span < ZS1 := Nat.lt_trans hZB_sp hZS1_ZB1
  have hRN_sp : sB + span < RN1 := Nat.lt_trans hZS_sp hRN1_ZS1
  dsimp only [invNext, lrnInvBody]
  refine .exStrR ZT' ?_ (.ax List.mem_cons_self List.mem_cons_self) ?_
  · dsimp only [hasBoundStrSO]
    rw [Bool.false_or, Bool.false_or, hasBoundStrSO_substNumSO (soForm_freshStr_of_gt hZT'_raw).2]
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_bAll, renameFreeStrSO_or, renameFreeStrSO_s0,
    show renameStrTerm sB ZT' (.add (.var yInd) .one) = .add (.var yInd) .one from rfl]
  refine .andR ?_ ?_
  · have hR0_back := v1_s0_1 (Γ := [lrnRowCopyForm vj R0 ZT' tW .zero])
        (d := renameStrS0 sB ZT' (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0']
      dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
      have htW_s0 : tW.hasStrVar sB = false := by
        dsimp only [tW, NumTerm.hasStrVar]
        exact Bool.or_eq_false_iff.mpr
          ⟨hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
          (hIn i).elim (fun h => by omega) (fun h => by omega)), rfl⟩
      intro q hq
      rw [evalLen_updateStr_unused' _ _ _ htW_s0] at hq
      rw [updateEnv_ne _ _ (by omega : R0 ≠ sB)]
      exact h q hq
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hR0_back
  · let Γcur := .s0 (.eq (.len ZT') tTbl) ::
      .s0 (.bAll vj (.mul (.add (.var yInd) .one) tW) (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT))) ::
      .s0 (lrnRowCopyForm vj R0 ZT' tW .zero) ::
      .s0 (lrnRowCopyForm vj RN1 ZT' tW (.add (.var yInd) .one)) ::
      .s0 (lrnRowCopyForm vj R0 ZT tW .zero) ::
      .s0 (binMinForm ZS1 ZB1 RN1 (nB + 4)) :: .s0 (.eq (.len RN1) tW) ::
      .s0 (renameStrS0 flRN RN1 (binMinForm ZS1 ZB1 flRN (nB + 4))) ::
      .s0 (.eq (.len ZS1) tStW) :: .s0 (binEqForm ZS1 ZS0 1) :: pv1FuncEval fb sVars ZS1 nRec sRec ::
      .s0 (.eq (.len ZS0) (polyBoundNumTerm (lenPoly fb) (sumInputLens sVars))) ::
      pv1FuncEval fb sVars ZS0 nRec sRec :: Γ
    change V1SOProof Γcur (.bAll (nB + 1) (.add (.var yInd) .one) (.or
      (.s0 (renameStrS0 sB ZT' (.le (.var yL) (.var (nB + 1)))))
      (renameFreeStrSO sB ZT' (substNumSO nB (.var yL) innerRaw))) :: Δ)
    let flX := max vj (max yL (max yInd (max vd1 (max (nB + 6) (max (maxNumVarSO innerRaw)
      (max (maxNumList Γcur) (maxNumList Δ)))))))
    refine v1_bAllR_any flX fun xFin hxFin _ => ?_
    have hxFin_nb : nB + 5 < xFin := by omega
    have hxFin_raw : maxNumVarSO innerRaw < xFin := by omega
    have hxFin_vj : vj < xFin := by omega
    rw [substNumSO_or, substNumSO_s0]
    have hcut_eq_lt := v1_s0_valid [.lt (.var xFin) (.add (.var yInd) .one)]
      [.eq (.var xFin) (.var yInd), .lt (.var xFin) (.var yInd)] fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hlt⟩
        · exact ⟨_, List.mem_cons_self, decide_eq_true heq⟩
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil] at hcut_eq_lt
    refine v1_cut1L (.or (.s0 (.eq (.var xFin) (.var yInd))) (.s0 (.lt (.var xFin) (.var yInd))))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ m => m) (.orR hcut_eq_lt)) ?_
    refine .orL ?_ ?_
    · refine .orR (v1_wR1 ?_ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hvd_eq' := v1_s0_1
        (Γ := [.eq (.var xFin) (.var yInd), .eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL)])
          (d := .eq (.add (.add (.var vd1) (.var xFin)) .one) (.var yL)) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [satSigmaB0] at h1 h2 ⊢; rw [decide_eq_true_eq] at h1 h2 ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hZP_rc' := v1_s0_1 (Γ := [.eq (.var xFin) (.var yInd),
          .bAll vj (.mul (.add (.var yInd) .one) tW) (.iff (.mem (.var vj) ZT') (.mem (.var vj) ZT)),
          lrnRowCopyForm vj ZP1 ZT tW (.var yInd), .eq (.len ZP1) tW])
          (d := lrnRowCopyForm vj ZP1 ZT' tW (.var xFin)) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have h3 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have h4 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        dsimp only [satSigmaB0] at h1 h4; rw [decide_eq_true_eq] at h1 h4
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h4
        dsimp only [lrnRowCopyForm, satSigmaB0] at h2 h3 ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2 h3 ⊢
        intro q hq
        have hq3 := h3 q hq
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          updateEnv_ne _ _ (by omega : yInd ≠ vj)] at hq3
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))]
        have hidx : ρ yInd * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q <
            (ρ yInd + 1) * NumTerm.evalLen ρ (fun X => (σ X).length) tW := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hpe := h2 (ρ yInd * NumTerm.evalLen ρ (fun X => (σ X).length) tW + q) hidx
        rw [updateEnv_ne _ _ (by omega : xFin ≠ vj), h1]
        exact hq3.trans hpe.symm
      have hRN_rc' := v1_s0_1 (Γ := [.eq (.var xFin) (.var yInd), lrnRowCopyForm vj RN1 ZT' tW (.add (.var yInd) .one)])
          (d := lrnRowCopyForm vj RN1 ZT' tW (.add (.var xFin) .one)) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [satSigmaB0] at h1; rw [decide_eq_true_eq] at h1
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h1
        dsimp only [lrnRowCopyForm, satSigmaB0] at h2 ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2 ⊢
        intro q hq
        have hq2 := h2 q hq
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          updateEnv_ne _ _ (by omega : yInd ≠ vj)] at hq2
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          updateEnv_ne _ _ (by omega : xFin ≠ vj), h1]
        exact hq2
      refine v1_cut1L (.s0 (.eq (.add (.add (.var vd1) (.var xFin)) .one) (.var yL)))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.head _)
          fun m => (List.mem_cons.mp m).elim
            (fun e => e ▸ (by (iterate 15 apply List.Mem.tail); exact hvd_eq))
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hvd_eq') ?_
      refine v1_cut1L (.s0 (lrnRowCopyForm vj ZP1 ZT' tW (.var xFin)))
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.Mem.tail _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              · rcases List.mem_cons.mp m2 with rfl | m3
                · (iterate 16 apply List.Mem.tail); exact hZP_rc
                · rcases List.mem_cons.mp m3 with rfl | m4
                  · (iterate 16 apply List.Mem.tail); exact hZP_len
                  · exact False.elim (List.not_mem_nil m4)) (fun _ m => m) hZP_rc') ?_
      refine v1_cut1L (.s0 (lrnRowCopyForm vj RN1 ZT' tW (.add (.var xFin) .one)))
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
            · rcases List.mem_cons.mp m1 with rfl | m2
              · (iterate 7 apply List.Mem.tail); exact List.mem_cons_self
              · exact False.elim (List.not_mem_nil m2)) (fun _ m => m) hRN_rc') ?_
      exact v1_lrn_step_build_cur base step0 step1 bound iv nB sB yL xFin vd1 vj ZT' ZC1 ZP1 RN1 ZB1 ZS1 b
        hp hIn hyL_raw hxFin_raw hvd1_raw hyL_nb hxFin_nb hvd1_nb (by omega) hne_dvj (by omega)
        hZT'_sp hStr_ZC hStr_ZP hStr_RN hStr_ZB hStr_ZS hZT'_raw
        hZC_sp hZP_sp hRN_sp hZB_sp hZS_sp
        ⟨Nat.ne_of_gt (by omega : ZC1 < ZT'), Nat.ne_of_gt (by omega : ZP1 < ZT'),
         Nat.ne_of_gt hZT'_RN1, Nat.ne_of_gt (by omega : ZB1 < ZT'), Nat.ne_of_gt (by omega : ZS1 < ZT'),
         Nat.ne_of_lt hOrd.2.2.2.2.1, Nat.ne_of_lt (by omega : ZC1 < RN1),
         Nat.ne_of_lt (Nat.lt_trans hOrd.2.2.2.2.1 hOrd.2.2.2.2.2), Nat.ne_of_lt (by omega : ZC1 < ZS1),
         Nat.ne_of_lt (by omega : ZP1 < RN1), Nat.ne_of_lt hOrd.2.2.2.2.2, Nat.ne_of_lt (by omega : ZP1 < ZS1),
         Nat.ne_of_gt (by omega : ZB1 < RN1), Nat.ne_of_gt hRN1_ZS1, Nat.ne_of_lt hZS1_ZB1⟩
        (by (iterate 18 apply List.Mem.tail); exact hvd_lt)
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        (by (iterate 18 apply List.Mem.tail); exact hZC_len)
        (by (iterate 18 apply List.Mem.tail); exact hZC_sh)
        (by (iterate 18 apply List.Mem.tail); exact hZP_len)
        (List.Mem.tail _ List.mem_cons_self)
        (by (iterate 11 apply List.Mem.tail); exact List.mem_cons_self)
        List.mem_cons_self
        (by (iterate 18 apply List.Mem.tail); exact hZB_len)
        (by (iterate 18 apply List.Mem.tail); exact hZB_ev)
        (by (iterate 18 apply List.Mem.tail); exact hBit)
        (by (iterate 13 apply List.Mem.tail); exact List.mem_cons_self)
        (by (iterate 15 apply List.Mem.tail); exact List.mem_cons_self)
        (by (iterate 10 apply List.Mem.tail); exact List.mem_cons_self)
    · have hcap_xFin : noCaptureSubstSO (nB + 1) (.var xFin) (.or (.s0 (.le (.var yL) (.var (nB + 1))))
          (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw))) = true := by
        dsimp only [noCaptureSubstSO]; rw [Bool.and_eq_true]
        refine ⟨rfl, noCaptureSubstSO_of_hasSOBinder _ _ (fun _ => rfl) fun z hz => ?_⟩
        rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
        rw [hasSOBinder_renameFreeStrSO, hasSOBinder_substNumSO]
        exact hasSOBinder_of_gt hxFin_raw
      refine v1_focusL (.bAllL (.var xFin) hcap_xFin (.ax List.mem_cons_self List.mem_cons_self) ?_)
        (by (iterate 15 apply List.Mem.tail); exact hZT_all)
      rw [substNumSO_or, substNumSO_s0]
      refine .orL ?_ ?_
      · have hle_tr := v1_s0_1 (Γ := [SigmaB0Form.substNum (nB + 1) (.var xFin) (.le (.var yL) (.var (nB + 1)))])
            (d := SigmaB0Form.substNum (nB + 1) (.var xFin) (renameStrS0 sB ZT' (.le (.var yL) (.var (nB + 1)))))
            fun ρ σ hall => by
          have h := hall _ List.mem_cons_self
          rw [satSigmaB0_substNum] at h; rw [satSigmaB0_substNum, satSigmaB0_renameStrS0']
          dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
          dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢; exact h
        rw [List.map_cons, List.map_nil] at hle_tr
        exact .orR (v1_wR1 (v1_wL1 hle_tr List.mem_cons_self) List.mem_cons_self)
      · refine .orR (v1_wR1 ?_ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hTailBnd := (lrnInnerRaw_bounds_le base step0 step1 bound iv nB sB).2.1
        exact v1_lrn_innerStep_transport base step0 step1 bound iv nB sB yL yInd xFin ZT ZT' vj
          hp hIn hSpan_ZT hZT'_sp (Nat.lt_of_le_of_lt hTailBnd hRaw_ZT)
          (Nat.lt_of_le_of_lt hTailBnd hZT'_raw) hyL_raw (by omega) (by omega) (by omega)
          (List.Mem.tail _ List.mem_cons_self)
          (by (iterate 16 apply List.Mem.tail); exact hZT_len)
          (by (iterate 3 apply List.Mem.tail); exact List.mem_cons_self)
          (by (iterate 4 apply List.Mem.tail); exact List.mem_cons_self)
          List.mem_cons_self

private theorem isSigma11b_lrnInnerRaw {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB : Nat) :
    IsSigma11b (lrnInnerRaw base step0 step1 bound iv nB sB) = true := by
  dsimp only [lrnInnerRaw, IsSigma11b]
  simp only [isSigma11b_pv1FuncEval, Bool.and_self]

private theorem v1_lrn_step_of_orAll {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL ZT : Nat) {Γ Δ : List SOForm}
    (hyL_nb : nB + 5 < yL)
    (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hAll : .bAll (nB + 1) (.var yL) (.or (.s0 (.le (.var yL) (.var (nB + 1))))
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)))) ∈ Γ) :
    let X0 := iv 0; let restVars := fun j => iv j.succ; let tM := sumInputLens iv
    let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
    let stB := lrnStepBodyForm X0 sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
      (pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) (nB + 6) (sB + 8))
      (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) (nB + 6) (sB + 8))
      (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) (nB + 6) (sB + 8))
    V1SOProof Γ (applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB :: Δ) := by
  intro X0 restVars tM tW stB
  have hst_eq : applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB =
      .bAll (nB + 1) (.var yL)
        (renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB))) := by
    dsimp only [applyOps, stB, lrnStepBodyForm, lrnInnerRaw]
    rw [substNumSO_bAll_ne (by omega : nB + 1 ≠ nB),
      show (NumTerm.var nB).substNum nB (.var yL) = .var yL by dsimp only [NumTerm.substNum]; rw [ite_eq_left rfl],
      renameFreeStrSO_bAll, show renameStrTerm sB ZT (.var yL) = .var yL from rfl]
  rw [hst_eq]
  let flX := max yL (max (nB + 6) (max (maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB))
    (max (maxNumList Γ) (maxNumList Δ))))
  refine v1_bAllR_any flX fun xFin hxFin _ => ?_
  have hcap : noCaptureSubstSO (nB + 1) (.var xFin)
      (.or (.s0 (.le (.var yL) (.var (nB + 1))))
        (renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)))) = true := by
    dsimp only [noCaptureSubstSO]; rw [Bool.and_eq_true]
    refine ⟨rfl, noCaptureSubstSO_of_hasSOBinder _ _ (fun _ => rfl) fun z hz => ?_⟩
    rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
    rw [hasSOBinder_renameFreeStrSO, hasSOBinder_substNumSO]
    exact hasSOBinder_of_gt (by omega)
  refine v1_focusL (.bAllL (.var xFin) hcap (.ax List.mem_cons_self List.mem_cons_self) ?_)
    (List.Mem.tail _ hAll)
  rw [substNumSO_or, substNumSO_s0]
  refine .orL ?_ (.ax List.mem_cons_self List.mem_cons_self)
  have hcontra := v1_s0_0 (Γ := [SigmaB0Form.substNum (nB + 1) (.var xFin) (.le (.var yL) (.var (nB + 1))),
      .lt (.var xFin) (.var yL)]) fun ρ σ hall => by
    have h1 := hall _ List.mem_cons_self
    have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [satSigmaB0_substNum] at h1
    dsimp only [satSigmaB0] at h1 h2; rw [decide_eq_true_eq] at h1 h2
    dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2
    rw [updateEnv_same, updateEnv_ne _ _ (by omega : yL ≠ nB + 1)] at h1; omega
  rw [List.map_cons, List.map_cons, List.map_nil] at hcontra
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
    (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
      False.elim (List.not_mem_nil m0)) (fun _ m0 => False.elim (List.not_mem_nil m0)) hcontra

private theorem v1_lrn_row_bitLen {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL R0 ZT ZR : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hyL_nb : nB + 5 < yL)
    (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hZT_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < ZT)
    (hZT_raw : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZT)
    (hR0_bl : .s0 (hasBitLenLeForm R0 (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) (nB + 4)) ∈ Γ)
    (hR0_len : .s0 (.eq (.len R0) (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ)
    (hR0_rc : .s0 (lrnRowCopyForm (nB + 3) R0 ZT
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) .zero) ∈ Γ)
    (hZR_len : .s0 (.eq (.len ZR) (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ)
    (hZR_rc : .s0 (lrnRowCopyForm (nB + 3) ZR ZT
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) (.var yL)) ∈ Γ)
    (hst : applyOps [.inr (sB, ZT), .inl (nB, .var yL)]
      (lrnStepBodyForm (iv 0) sB (sumInputLens iv)
        (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one)
        (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB
        (pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8))
        (pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8))
        (pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ))
          (sB + 7) (nB + 6) (sB + 8))) ∈ Γ) :
    V1SOProof Γ (.s0 (hasBitLenLeForm ZR (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) (nB + 4)) :: Δ) := by
  let X0 := iv 0; let tM := sumInputLens iv
  let tLrn := polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM
  let tW := NumTerm.add tLrn .one
  let ebnd := pv1FuncEval bound (Fin.cases (sB + 3) fun j => iv j.succ) (sB + 6) (nB + 6) (sB + 8)
  let est0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)
  let est1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) fun j => iv j.succ)) (sB + 7) (nB + 6) (sB + 8)
  let stB := lrnStepBodyForm X0 sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB ebnd est0 est1
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htLrn_mv : tLrn.maxVar = 0 := maxVar_polyBoundNumTerm _ _ htM_mv
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [htLrn_mv]; rfl
  have htBnd_mv : (polyBoundNumTerm (lenPoly bound) tM).maxVar = 0 := maxVar_polyBoundNumTerm _ _ htM_mv
  have htM_st : ∀ Z, sB + 8 ≤ Z → Z < sB + 8 + pv1StrSpan bound → tM.hasStrVar Z = false := fun Z h1 h2 =>
    hasStrVarTerm_sumInputLens_eq_false iv fun i => (hIn i).elim (fun h => by omega)
      (fun h => by dsimp only [pv1StrSpan] at h; omega)
  let flYp := max yL (max (nB + 6) (max (maxNumVarSO (applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB))
    (max (maxNumList Γ) (maxNumList Δ)))) + 1
  refine v1_cut1L (.or (.s0 (.eq (.var yL) .zero)) (.bEx flYp (.var yL) (.s0 (.eq (.add (.var flYp) .one) (.var yL)))))
    (v1_pred_exists flYp (.var yL) (by dsimp only [NumTerm.maxVar]; omega)) ?_
  refine .orL ?_ ?_
  · have h0 := v1_s0_1 (Γ := [.eq (.var yL) .zero, hasBitLenLeForm R0 tLrn (nB + 4),
        .eq (.len R0) tW, lrnRowCopyForm (nB + 3) R0 ZT tW .zero,
        .eq (.len ZR) tW, lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)])
      (d := hasBitLenLeForm ZR tLrn (nB + 4)) fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨hy0, hbl, hlr0, hcr0, hlzr, hczr, _⟩ := hall
        rw [sat_hasBitLenLeForm (by rw [htLrn_mv]; omega), decide_eq_true_eq] at hbl ⊢
        dsimp only [satSigmaB0] at hy0 hlr0 hlzr; rw [decide_eq_true_eq] at hy0 hlr0 hlzr
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy0 hlr0 hlzr
        have hnz : hasNumVarTerm (nB + 3) (.var yL) = false := by
          dsimp only [hasNumVarTerm]; exact decide_eq_false (by omega)
        have he0 := binWordToNat_eq_extractRow_of_rowCopy rfl hlr0 (by rw [htW_mv]; omega) rfl hcr0
        have her := binWordToNat_eq_extractRow_of_rowCopy rfl hlzr (by rw [htW_mv]; omega) hnz hczr
        dsimp only [NumTerm.eval, NumTerm.evalLen] at he0 her; rw [hy0] at her
        rwa [her, ← he0]
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
        rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.tail _ hR0_bl
        rcases List.mem_cons.mp m2 with rfl | m3; · exact List.Mem.tail _ hR0_len
        rcases List.mem_cons.mp m3 with rfl | m4; · exact List.Mem.tail _ hR0_rc
        rcases List.mem_cons.mp m4 with rfl | m5; · exact List.Mem.tail _ hZR_len
        rcases List.mem_cons.mp m5 with rfl | m0; · exact List.Mem.tail _ hZR_rc
        exact False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) h0
  · refine v1_bExL_any flYp fun ys hys _ => ?_
    have hst_maxS : maxStrVarSO stB < ZT := by
      change maxStrVarSO
        (lrnStepBodyForm X0 sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB ebnd est0 est1) < ZT
      dsimp only [lrnStepBodyForm, maxStrVarSO, maxStrVarTerm]
      exact Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hZT_raw, hZT_raw⟩
    have hyL_st : maxNumVarSO stB < yL := by
      change maxNumVarSO
        (lrnStepBodyForm X0 sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB ebnd est0 est1) < yL
      dsimp only [lrnStepBodyForm, maxNumVarSO, NumTerm.maxVar]
      exact Nat.max_lt.mpr ⟨by omega, Nat.max_lt.mpr ⟨by omega, hyL_raw⟩⟩
    have hys_st : maxNumVarSO (applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB) < ys := by
      dsimp only [flYp] at hys; omega
    refine v1_focusL (v1_lrn_step_elim base step0 step1 bound iv nB sB yL ys ZT hp
        hyL_st hys_st hst_maxS hZT_sp hIn fun _ _ ZC _ ZN ZB _ rawS0 hZC _ _ hZB _ hsem => ?_)
      (List.Mem.tail _ (List.Mem.tail _ hst))
    have hZC_bnd : sB + 8 + pv1StrSpan bound ≤ ZC := by dsimp only [pv1StrSpan] at hZC; omega
    have hZB_bnd : sB + 8 + pv1StrSpan bound ≤ ZB := by dsimp only [pv1StrSpan] at hZB; omega
    have hX0_in : V1SOProof [] [.s0 (hasBitLenLeForm X0 tM (nB + 4))] :=
      v1_s0_1 (Γ := []) (d := hasBitLenLeForm X0 tM (nB + 4)) fun ρ σ _ => by
        rw [sat_hasBitLenLeForm (by rw [htM_mv]; omega), decide_eq_true_eq]
        exact Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (σ (iv i))) 0)
          (maxBitLen_le_sumInputLens iv ρ σ)
    have hZC_le : V1SOProof (rawS0.map SOForm.s0) [.s0 (hasBitLenLeForm ZC tM (nB + 4))] := by
      have h0 := v1_s0_1 (Γ := rawS0 ++ [hasBitLenLeForm X0 tM (nB + 4)]) (d := hasBitLenLeForm ZC tM (nB + 4))
        fun ρ σ hall => by
          have hraw : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g mg => hall g (List.mem_append_left _ mg)
          have hx0 := hall (hasBitLenLeForm X0 tM (nB + 4)) (List.mem_append_right _ List.mem_cons_self)
          rw [sat_hasBitLenLeForm (by rw [htM_mv]; omega), decide_eq_true_eq] at hx0 ⊢
          obtain ⟨_, hZC_eq, _⟩ := hsem ρ σ hraw
          rw [hZC_eq, bitLen_div_two_pow]; exact Nat.le_trans (Nat.sub_le _ _) hx0
      rw [List.map_append, List.map_cons, List.map_nil] at h0
      exact v1_cut1L (.s0 (hasBitLenLeForm X0 tM (nB + 4)))
        (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) hX0_in)
        (.weaken (fun _ mg => by
          rcases List.mem_append.mp mg with mRaw | mX0
          · exact List.Mem.tail _ mRaw
          · exact (List.mem_cons.mp mX0).elim (· ▸ List.mem_cons_self) fun m0 =>
              False.elim (List.not_mem_nil m0)) (fun _ m => m) h0)
    let eqStepS0 : SigmaB0Form := (SigmaB0Form.eq (.add (.var flYp) .one) (.var yL)).substNum flYp (.var ys)
    have hin_j : ∀ j : Fin k, V1SOProof [] [.s0 (hasBitLenLeForm (iv j.succ) tM (nB + 4))] := fun j =>
      v1_s0_1 (Γ := []) (d := hasBitLenLeForm (iv j.succ) tM (nB + 4)) fun ρ σ _ => by
        rw [sat_hasBitLenLeForm (by rw [htM_mv]; omega), decide_eq_true_eq]
        exact Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (σ (iv i))) j.succ)
          (maxBitLen_le_sumInputLens iv ρ σ)
    have hcut_k : ∀ (L : List (Fin k)) {Γc Δc : List SOForm},
        (∀ j ∈ L, V1SOProof Γc [.s0 (hasBitLenLeForm (iv j.succ) tM (nB + 4))]) →
        V1SOProof (L.map (fun j => SOForm.s0 (hasBitLenLeForm (iv j.succ) tM (nB + 4))) ++ Γc) Δc →
        V1SOProof Γc Δc := by
      intro L; induction L with
      | nil => exact fun _ p => p
      | cons j js ihk =>
          intro Γc Δc hok p
          refine ihk (fun u hu => hok u (List.mem_cons_of_mem _ hu)) ?_
          exact v1_cut1L (.s0 (hasBitLenLeForm (iv j.succ) tM (nB + 4)))
            (.weaken (fun _ m => List.mem_append_right _ m) (fun _ m => m) (hok j List.mem_cons_self))
            (.weaken (fun _ mg => by
                rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
                rcases List.mem_append.mp m1 with mL | mR
                · exact List.Mem.tail _ (List.mem_append_left _ mL)
                · exact List.Mem.tail _ (List.mem_append_right _ mR)) (fun _ m => m) p)
    have hbb0 := v1_pv1FuncEval_bitLenBound bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8) (nB + 4) tM
      (Γ := (List.finRange k).map (fun j => .s0 (hasBitLenLeForm (iv j.succ) tM (nB + 4))) ++
        [.s0 (hasBitLenLeForm ZC tM (nB + 4))]) (Δ := [])
      (by omega) (by rw [htM_mv]; omega)
      (fun j => by cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero]; exact Or.inr hZC_bnd
        | succ r => simp only [Fin.cases_succ]
                    exact (hIn r.succ).elim (fun h => Or.inl (by omega))
                      (fun h => Or.inr (by dsimp only [pv1StrSpan] at h; omega)))
      (Or.inr hZB_bnd) htM_st fun j => by
        cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero]; exact List.mem_append_right _ List.mem_cons_self
        | succ r =>
            simp only [Fin.cases_succ]; exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
    have hbb1 : V1SOProof
        [pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8),
         .s0 (hasBitLenLeForm ZC tM (nB + 4))]
        [.s0 (hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tM) (nB + 4))] :=
      hcut_k (List.finRange k)
        (fun j _ => .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) (hin_j j))
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp m1 with mL | mR
              · exact List.mem_append_left _ mL
              · exact (List.mem_cons.mp mR).elim (· ▸ List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
                  fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hbb0)
    have hbb2 : V1SOProof
        (rawS0.map SOForm.s0 ++ [pv1FuncEval bound (Fin.cases ZC fun j => iv j.succ) ZB (nB + 6) (sB + 8)])
        [.s0 (hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tM) (nB + 4))] :=
      v1_cut1L (.s0 (hasBitLenLeForm ZC tM (nB + 4)))
        (.weaken (fun _ m => List.mem_append_left _ m) (fun _ m => m) hZC_le)
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.Mem.tail _ (List.mem_append_right _ List.mem_cons_self)
            · rcases List.mem_cons.mp m1 with rfl | m0; · exact List.Mem.head _
              exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hbb1)
    have hfin := v1_s0_1 (Γ := [hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tM) (nB + 4)] ++ rawS0 ++
        [eqStepS0, .eq (.len ZR) tW, lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)])
      (d := hasBitLenLeForm ZR tLrn (nB + 4)) fun ρ σ hall => by
        have hzb : bitLen (binWordToNat (σ ZB)) ≤ (polyBoundNumTerm (lenPoly bound) tM).eval ρ σ := by
          have h1 := hall _ List.mem_cons_self
          rw [sat_hasBitLenLeForm (by rw [htBnd_mv]; omega), decide_eq_true_eq] at h1; exact h1
        have hraw : ∀ g ∈ rawS0, satSigmaB0 ρ σ g = true := fun g mg =>
          hall g (List.mem_cons_of_mem _ (List.mem_append_left _ mg))
        have htail : ∀ g ∈ [eqStepS0, SigmaB0Form.eq (.len ZR) tW, lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)],
            satSigmaB0 ρ σ g = true := fun g mg => hall g (List.mem_cons_of_mem _ (List.mem_append_right _ mg))
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at htail
        obtain ⟨hy_step, hlr, hcr, _⟩ := htail
        dsimp only [eqStepS0] at hy_step
        rw [satSigmaB0_substNum] at hy_step
        dsimp only [satSigmaB0] at hy_step hlr; rw [decide_eq_true_eq] at hy_step hlr
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hy_step hlr
        rw [updateEnv_same, updateEnv_ne _ _ (by omega : yL ≠ flYp)] at hy_step
        obtain ⟨_, _, _, hZN_eq, _, hZN_min⟩ := hsem ρ σ hraw
        have hnz : hasNumVarTerm (nB + 3) (.var yL) = false := by
          dsimp only [hasNumVarTerm]; exact decide_eq_false (by omega)
        have her := binWordToNat_eq_extractRow_of_rowCopy rfl hlr (by rw [htW_mv]; omega) hnz hcr
        dsimp only [tW, NumTerm.eval, NumTerm.evalLen] at her hZN_eq; rw [← hy_step] at her
        have hle_zb : binWordToNat (σ ZR) ≤ binWordToNat (σ ZB) := by
          rw [her, ← hZN_eq, hZN_min]; exact Nat.min_le_right _ _
        rw [sat_hasBitLenLeForm (by rw [htLrn_mv]; omega), decide_eq_true_eq, eval_polyBoundNumTerm]
        rw [eval_polyBoundNumTerm] at hzb
        exact Nat.le_trans (bitLen_mono hle_zb) (Nat.le_trans hzb (PolyBound.le_eval_max_right _ _ _))
    rw [List.map_append, List.map_append, List.map_cons, List.map_nil] at hfin
    refine v1_cut1L (.s0 (hasBitLenLeForm ZB (polyBoundNumTerm (lenPoly bound) tM) (nB + 4)))
      (.weaken (fun _ mg => by
          rcases List.mem_append.mp mg with m1 | m2
          · exact List.mem_append_left _ m1
          · rcases List.mem_cons.mp m2 with rfl | m0
            · exact List.mem_append_right _ (List.Mem.head _)
            · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hbb2) ?_
    exact .weaken (fun _ mg => by
        rcases List.mem_append.mp mg with mA | mTail
        · rcases List.mem_append.mp mA with mZB | mRaw
          · rcases List.mem_cons.mp mZB with rfl | m0; · exact List.Mem.head _
            exact False.elim (List.not_mem_nil m0)
          · exact List.Mem.tail _ (List.mem_append_left _ mRaw)
        · simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at mTail
          rcases mTail with ⟨_, (rfl | rfl | rfl), rfl⟩
          · exact List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
          · exact List.Mem.tail _ (List.mem_append_right _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZR_len))))
          · exact List.Mem.tail _ (List.mem_append_right _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hZR_rc)))))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) hfin

/-- Witness `x` strictly exceeding four natural bounds `a, b, c, d`. -/
theorem exists_gt4 (a b c d : Nat) :
    ∃ x : Nat, a < x ∧ b < x ∧ c < x ∧ d < x :=
  ⟨max a (max b (max c d)) + 1, by omega, by omega, by omega, by omega⟩

/-- Witness `x` strictly exceeding five natural bounds `a, b, c, d, e`. -/
theorem exists_gt5 (a b c d e : Nat) :
    ∃ x : Nat, a < x ∧ b < x ∧ c < x ∧ d < x ∧ e < x :=
  ⟨max a (max b (max c (max d e))) + 1, by omega, by omega, by omega, by omega, by omega⟩

/-- Witness `x` strictly exceeding six natural bounds `a, b, c, d, e, f`. -/
theorem exists_gt6 (a b c d e f : Nat) :
    ∃ x : Nat, a < x ∧ b < x ∧ c < x ∧ d < x ∧ e < x ∧ f < x :=
  ⟨max a (max b (max c (max d (max e f)))) + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Witness `x` strictly exceeding seven natural bounds `a, b, c, d, e, f, g`. -/
theorem exists_gt7 (a b c d e f g : Nat) :
    ∃ x : Nat, a < x ∧ b < x ∧ c < x ∧ d < x ∧ e < x ∧ f < x ∧ g < x :=
  ⟨max a (max b (max c (max d (max e (max f g))))) + 1,
   by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem maxVar_lrnRowCopyForm_zero (vj R T : Nat) {tW : NumTerm} (hw : tW.maxVar = 0) :
    (lrnRowCopyForm vj R T tW .zero).maxVar ≤ vj := by
  dsimp only [lrnRowCopyForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  rw [hw]; omega

private theorem maxNumVarSO_lrnInvBody {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL R0 xInd : Nat)
    (hx_nb : nB + 5 < xInd) (hx_yL : yL < xInd)
    (hx_sub : maxNumVarSO (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)) < xInd) :
    maxNumVarSO (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)) < xInd + 1 := by
  dsimp only [lrnInvBody, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]
  have htW_mv : (NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one).maxVar = 0 := by
    dsimp only [NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have hrc := maxVar_lrnRowCopyForm_zero (nB + 3) R0 sB htW_mv
  dsimp only [NumTerm.maxVar] at htW_mv
  rw [htW_mv]; omega

private theorem v1_lrn_inv_base {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL R0 xInd : Nat) {Γ Δ : List SOForm}
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hR0_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < R0)
    (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hx_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < xInd)
    (hx_yL : yL < xInd) (hx_nb : nB + 5 < xInd)
    (hR0_len : .s0 (.eq (.len R0) (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ) :
    V1SOProof Γ (substNumSO xInd .zero (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)) :: Δ) := by
  let X0 := iv 0
  let tM := sumInputLens iv
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM) .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  have htW_mv : tW.maxVar = 0 := by
    dsimp only [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)]; rfl
  have htW_s0 : tW.hasStrVar sB = false := by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  have htW_st : ∀ Z, finMaxNat iv < Z → tW.hasStrVar Z = false := fun Z hZ => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_finMaxNat iv i) hZ))]; rfl
  refine v1_cut1L (lrnInvBody base step0 step1 bound iv nB sB yL R0 .zero) ?_
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (v1_lrn_inv_subst base step0 step1 bound iv nB sB yL R0 xInd .zero
        hyL_raw hx_raw hx_yL hx_nb (fun _ => rfl) fun _ h => Bool.noConfusion h).2)
  obtain ⟨flZT0, h0_R0, _, h0_iv, h0_raw, _, _⟩ :=
    exists_gt6 R0 (sB + pv1StrSpan (.lrn base step0 step1 bound)) (finMaxNat iv) (maxStrVarSO innerRaw)
      (maxStrList Γ) (maxStrList Δ)
  refine v1_compR_tblInit X0 R0 (xInd + 1) tW flZT0 htW_mv (htW_st flZT0 h0_iv)
    (by have := le_finMaxNat iv 0; dsimp only [X0]; omega) (Nat.ne_of_lt h0_R0) hR0_len fun ZT hZT => ?_
  dsimp only [lrnInvBody]
  refine .exStrR ZT ?_ (.ax List.mem_cons_self List.mem_cons_self) ?_
  · dsimp only [hasBoundStrSO]
    rw [Bool.false_or, Bool.false_or,
      hasBoundStrSO_substNumSO (soForm_freshStr_of_gt (Nat.lt_trans h0_raw hZT)).2]
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_bAll,
    show renameStrTerm sB ZT .zero = .zero from rfl]
  refine .andR ?_ ?_
  · have hrc0 := v1_s0_1 (Γ := [lrnRowCopyForm (xInd + 1) R0 ZT tW .zero])
        (d := renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0']
      dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
      rw [evalLen_updateStr_unused' _ _ _ htW_s0,
        updateEnv_ne _ _ (by dsimp only [pv1StrSpan] at hR0_sp; omega : R0 ≠ sB)]
      exact h
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hrc0
  · obtain ⟨flZ, _, _, _, _, _, _⟩ :=
      exists_gt6 (xInd + 1) yL (nB + 6) (maxNumVarSO innerRaw)
        (maxNumList (.s0 (.eq (.len ZT) tTbl) :: .s0 (lrnRowCopyForm (xInd + 1) R0 ZT tW .zero) :: Γ))
        (maxNumList Δ)
    refine v1_bAllR_any flZ fun xz _ _ => ?_
    have hbot := v1_s0_1 (Γ := [.lt (.var xz) .zero])
        (d := ((renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))).substNum (nB + 1) (.var xz))) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h
      exact False.elim (Nat.not_lt_zero _ (of_decide_eq_true h))
    rw [renameFreeStrSO_or, renameFreeStrSO_s0, substNumSO_or, substNumSO_s0]
    exact .orR (v1_wR1 (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hbot) List.mem_cons_self)

private theorem v1_lrn_inv_step_le {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL yInd R0 ZT : Nat) {Γ Δ : List SOForm}
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hR0_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < R0)
    (hZT_raw : maxStrVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < ZT)
    (hyL_nb : nB + 5 < yL)
    (hZT_len : .s0 (.eq (.len ZT) (.mul (.add (.len (iv 0)) .one)
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one))) ∈ Γ)
    (hZT_r0 : .s0 (lrnRowCopyForm (nB + 3) R0 ZT
      (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one) .zero) ∈ Γ)
    (hZT_all : .bAll (nB + 1) (.var yInd) (.or (.s0 (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL) (lrnInnerRaw base step0 step1 bound iv nB sB)))) ∈ Γ)
    (hYL_le : .s0 (.le (.var yL) (.var yInd)) ∈ Γ) :
    V1SOProof Γ (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.add (.var yInd) .one) :: Δ) := by
  let tW := NumTerm.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv)) .one
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  have htW_s0 : tW.hasStrVar sB = false := by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  dsimp only [lrnInvBody]
  refine .exStrR ZT ?_ (.ax hZT_len List.mem_cons_self) ?_
  · dsimp only [hasBoundStrSO]
    rw [Bool.false_or, Bool.false_or, hasBoundStrSO_substNumSO (soForm_freshStr_of_gt hZT_raw).2]
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_bAll,
    show renameStrTerm sB ZT (.add (.var yInd) .one) = .add (.var yInd) .one from rfl]
  refine .andR ?_ ?_
  · have hrc := v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) R0 ZT tW .zero])
        (d := renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0']
      dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
      rw [evalLen_updateStr_unused' _ _ _ htW_s0,
        updateEnv_ne _ _ (by dsimp only [pv1StrSpan] at hR0_sp; omega : R0 ≠ sB)]
      exact h
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hZT_r0)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hrc
  · obtain ⟨flV, hV_nb, hV_yL, hV_yInd, hV_raw, _, _⟩ :=
      exists_gt6 (nB + 5) yL yInd (maxNumVarSO innerRaw) (maxNumList Γ) (maxNumList Δ)
    refine v1_bAllR_any flV fun v hv _ => ?_
    have hv_nb : nB + 5 < v := Nat.lt_trans hV_nb hv
    have hv_raw : maxNumVarSO innerRaw < v := Nat.lt_trans hV_raw hv
    rw [renameFreeStrSO_or, renameFreeStrSO_s0, substNumSO_or, substNumSO_s0]
    have hsp := v1_s0_valid [.lt (.var v) (.add (.var yInd) .one)]
        [.eq (.var v) (.var yInd), .lt (.var v) (.var yInd)] fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      dsimp only [satSigmaB0] at h; rw [decide_eq_true_eq] at h
      dsimp only [NumTerm.eval, NumTerm.evalLen] at h
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hlt⟩
      · exact ⟨_, List.mem_cons_self, decide_eq_true heq⟩
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_nil] at hsp
    refine v1_cut1L (.or (.s0 (.eq (.var v) (.var yInd))) (.s0 (.lt (.var v) (.var yInd))))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) (.orR hsp)) ?_
    refine .orL ?_ ?_
    · refine .orR (v1_wR1 ?_ List.mem_cons_self)
      have hle_eq := v1_s0_1 (Γ := [.eq (.var v) (.var yInd), .le (.var yL) (.var yInd)])
          (d := SigmaB0Form.substNum (nB + 1) (.var v) (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
          fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [satSigmaB0_substNum]
        dsimp only [renameStrS0, renameStrTerm, satSigmaB0] at h1 h2 ⊢
        rw [decide_eq_true_eq] at h1 h2 ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h1 h2 ⊢
        rw [updateEnv_same, updateEnv_ne _ _ (by omega : yL ≠ nB + 1), h1]
        exact h2
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m => (List.mem_cons.mp m).elim
            (· ▸ (List.Mem.tail _ (List.Mem.tail _ hYL_le)))
            fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) hle_eq
    · have hcap_v : noCaptureSubstSO (nB + 1) (.var v)
          (.or (.s0 (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
            (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw))) = true := by
        refine noCaptureSubstSO_of_hasSOBinder (nB + 1) (.var v) (fun _ => rfl) fun z hz => ?_
        rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
        dsimp only [hasSOBinder]
        rw [Bool.false_or, hasSOBinder_renameFreeStrSO, hasSOBinder_substNumSO]
        exact hasSOBinder_of_gt hv_raw
      refine v1_focusL (.bAllL (.var v) hcap_v (.ax List.mem_cons_self List.mem_cons_self) ?_)
        (List.Mem.tail _ (List.Mem.tail _ hZT_all))
      rw [substNumSO_or, substNumSO_s0]
      refine .orL ?_ ?_
      · refine .orR (v1_wR1 (.ax List.mem_cons_self List.mem_cons_self) List.mem_cons_self)
      · refine .orR (v1_wR1 (.ax List.mem_cons_self List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem v1_lrn_inv_step {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (nB sB yL yInd R0 xInd : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (hR0_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < R0)
    (hR0_iv : finMaxNat iv < R0)
    (hyL_nb : nB + 5 < yL) (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hx_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < xInd)
    (hx_yL : yL < xInd) (hx_nb : nB + 5 < xInd)
    (hy_gt : xInd < yInd)
    (hYL_lt : .s0 (.lt (.var yL) (.add (.len (iv 0)) .one)) ∈ Γ)
    (ih_bound : ∀ (bVars : Fin (k + 1) → Nat) (Z : Nat) {Γu Δu : List SOForm},
      (∀ j, bVars j < sB + 8 ∨ sB + 8 + pv1StrSpan bound ≤ bVars j) →
      sB + 8 + pv1StrSpan bound ≤ Z → (∀ j, Z ≠ bVars j) →
      V1SOProof Γu (.exStr Z (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars))
        (pv1FuncEval bound bVars Z (nB + 6) (sB + 8)) :: Δu))
    (ih_step0 : ∀ (sVars : Fin (k + 2) → Nat) (Z : Nat) {Γ0 Δ0 : List SOForm},
      (∀ j, sVars j < sB + 8 ∨ sB + 8 + pv1StrSpan step0 ≤ sVars j) →
      sB + 8 + pv1StrSpan step0 ≤ Z → (∀ j, Z ≠ sVars j) →
      V1SOProof Γ0 (.exStr Z (polyBoundNumTerm (lenPoly step0) (sumInputLens sVars))
        (pv1FuncEval step0 sVars Z (nB + 6) (sB + 8)) :: Δ0))
    (ih_step1 : ∀ (sVars : Fin (k + 2) → Nat) (Z : Nat) {Γ1 Δ1 : List SOForm},
      (∀ j, sVars j < sB + 8 ∨ sB + 8 + pv1StrSpan step1 ≤ sVars j) →
      sB + 8 + pv1StrSpan step1 ≤ Z → (∀ j, Z ≠ sVars j) →
      V1SOProof Γ1 (.exStr Z (polyBoundNumTerm (lenPoly step1) (sumInputLens sVars))
        (pv1FuncEval step1 sVars Z (nB + 6) (sB + 8)) :: Δ1)) :
    V1SOProof (substNumSO xInd (.var yInd) (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)) :: Γ)
      (substNumSO xInd (.add (.var yInd) .one)
        (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)) :: Δ) := by
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let X0 := iv 0
  let restVars : Fin k → Nat := fun j => iv j.succ
  let tM := sumInputLens iv
  let tLrn := polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM
  let tW := NumTerm.add tLrn .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htLrn_mv : tLrn.maxVar = 0 := maxVar_polyBoundNumTerm _ _ htM_mv
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [htLrn_mv]; rfl
  have htW_s0 : tW.hasStrVar sB = false := by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  have htW_st : ∀ Z, finMaxNat iv < Z → tW.hasStrVar Z = false := fun Z hZ => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_finMaxNat iv i) hZ))]; rfl
  have hInvY1 := v1_lrn_inv_subst base step0 step1 bound iv nB sB yL R0 xInd (.var yInd)
    hyL_raw hx_raw hx_yL hx_nb (fun _ => rfl) fun z hz => by
      rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
      exact ⟨by omega, by omega, hasSOBinder_of_gt (Nat.lt_trans hx_raw hy_gt)⟩
  have hInvY2 := v1_lrn_inv_subst base step0 step1 bound iv nB sB yL R0 xInd (.add (.var yInd) .one)
    hyL_raw hx_raw hx_yL hx_nb (fun _ => rfl) fun z hz => by
      dsimp only [hasNumVarTerm] at hz; rw [Bool.or_false, decide_eq_true_eq] at hz; subst hz
      exact ⟨by omega, by omega, hasSOBinder_of_gt (Nat.lt_trans hx_raw hy_gt)⟩
  refine .cut (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yInd))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hInvY1.1) ?_
  refine .cut (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.add (.var yInd) .one))
    ?_ (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hInvY2.2)
  refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
    fun m => List.Mem.tail _ (List.Mem.tail _ m)) ?_
  let Γ_in := lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yInd) ::
    substNumSO xInd (.var yInd) (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)) :: Γ
  let Δ_in := lrnInvBody base step0 step1 bound iv nB sB yL R0 (.add (.var yInd) .one) :: Δ
  obtain ⟨flZT, hfl_R0, hfl_sp, hfl_iv, hfl_raw, _, _⟩ :=
    exists_gt6 R0 (sB + span) (finMaxNat iv) (maxStrVarSO innerRaw) (maxStrList Γ_in) (maxStrList Δ_in)
  dsimp only [lrnInvBody]
  refine v1_exStrL_any flZT fun ZT hZT _ => ?_
  have hZT_sp : sB + span < ZT := Nat.lt_trans hfl_sp hZT
  have hZT_raw : maxStrVarSO innerRaw < ZT := Nat.lt_trans hfl_raw hZT
  have hZT_iv : finMaxNat iv < ZT := Nat.lt_trans hfl_iv hZT
  have hZT_R0 : R0 < ZT := Nat.lt_trans hfl_R0 hZT
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_bAll,
    show renameStrTerm sB ZT (.var yInd) = .var yInd from rfl]
  refine v1_wSwapL (.andL ?_)
  have hR0_rc_back : V1SOProof [.s0 (renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero))]
      [.s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero)] :=
    v1_s0_1 (Γ := [renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)])
      (d := lrnRowCopyForm (nB + 3) R0 ZT tW .zero) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_renameStrS0'] at h
        dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
        intro q hq
        rw [evalLen_updateStr_unused' _ _ _ htW_s0,
          updateEnv_ne _ _ (by dsimp only [pv1StrSpan] at hR0_sp; omega : R0 ≠ sB)] at h
        exact h q hq
  refine v1_cut1L (.s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hR0_rc_back) ?_
  have hsp_le_lt : V1SOProof [] [.s0 (.le (.var yL) (.var yInd)), .s0 (.lt (.var yInd) (.var yL))] := by
    have h0 := v1_s0_valid ([] : List SigmaB0Form) [.le (.var yL) (.var yInd), .lt (.var yInd) (.var yL)]
      fun ρ _ _ => by
        rcases Nat.lt_or_ge (ρ yInd) (ρ yL) with hlt | hle
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hlt⟩
        · exact ⟨_, List.mem_cons_self, decide_eq_true hle⟩
    rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil] at h0; exact h0
  refine v1_cut1L (.or (.s0 (.le (.var yL) (.var yInd))) (.s0 (.lt (.var yInd) (.var yL))))
    (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) (.orR hsp_le_lt)) ?_
  refine .orL ?_ ?_
  · refine v1_lrn_inv_step_le base step0 step1 bound iv nB sB yL yInd R0 ZT hIn hR0_sp hZT_raw hyL_nb
      (by (iterate 4 apply List.Mem.tail); exact List.mem_cons_self)
      (List.Mem.tail _ List.mem_cons_self)
      (by (iterate 3 apply List.Mem.tail); exact List.mem_cons_self)
      List.mem_cons_self
  · let Γ2 := .s0 (.lt (.var yInd) (.var yL)) :: .s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero) ::
      .s0 (renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) ::
      .bAll (nB + 1) (.var yInd) (.or (.s0 (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
        (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw))) ::
      .s0 (.eq (.len ZT) tTbl) :: substNumSO xInd (.var yInd) (lrnInvBody base step0 step1 bound iv nB sB yL R0
        (.var xInd)) :: Γ
    obtain ⟨flD1, hD1_yL, hD1_yInd, hD1_nb, hD1_raw, _, _⟩ :=
      exists_gt6 yL yInd (nB + 5) (maxNumVarSO innerRaw) (maxNumList Γ2) (maxNumList Δ)
    refine v1_cut1L (.bEx flD1 (.var yL) (.s0 (.eq (.add (.add (.var flD1) (.var yInd)) .one) (.var yL))))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m => List.Mem.tail _ m)
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_sub1_exists yL yInd flD1 (by omega) (by omega))) ?_
    refine v1_bExL_any flD1 fun vd1 hvd1 _ => ?_
    have hvd1_nb : nB + 5 < vd1 := Nat.lt_trans hD1_nb hvd1
    have hvd1_raw : maxNumVarSO innerRaw < vd1 := Nat.lt_trans hD1_raw hvd1
    dsimp only [substNumSO]
    have hvd_eq0 := v1_s0_1 (Γ := [(SigmaB0Form.eq (.add (.add (.var flD1) (.var yInd)) .one)
        (.var yL)).substNum flD1 (.var vd1)])
      (d := .eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL)) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum] at h
        dsimp only [satSigmaB0] at h ⊢; rw [decide_eq_true_eq] at h ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
        rwa [updateEnv_same, updateEnv_ne _ _ (by omega : yInd ≠ flD1),
          updateEnv_ne _ _ (by omega : yL ≠ flD1)] at h
    rw [List.map_cons, List.map_nil] at hvd_eq0
    refine v1_cut1L (.s0 (.eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL)))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hvd_eq0) ?_
    have hvd_lt0 := v1_s0_1 (Γ := [.lt (.var vd1) (.var yL),
        .eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL),
        .lt (.var yL) (.add (.len X0) .one)])
      (d := .lt (.var vd1) (.len X0)) fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨_, heq, hlt, _⟩ := hall
        dsimp only [satSigmaB0] at heq hlt ⊢; rw [decide_eq_true_eq] at heq hlt ⊢
        dsimp only [NumTerm.eval, NumTerm.evalLen] at heq hlt ⊢; omega
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hvd_lt0
    refine v1_cut1L (.s0 (.lt (.var vd1) (.len X0)))
      (.weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.tail _ List.mem_cons_self
          rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.head _
          rcases List.mem_cons.mp m2 with rfl | m0
          · repeat (first | exact hYL_lt | apply List.Mem.tail)
          exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hvd_lt0) ?_
    let vj := vd1 + 1
    let Γ3 := .s0 (.lt (.var vd1) (.len X0)) :: .s0 (.eq (.add (.add (.var vd1) (.var yInd)) .one) (.var yL)) ::
      .s0 (.lt (.var vd1) (.var yL)) ::
      .s0 ((SigmaB0Form.eq (.add (.add (.var flD1) (.var yInd)) .one) (.var yL)).substNum flD1 (.var vd1)) :: Γ2
    obtain ⟨flZC, hZC_ZT, hZC_iv, _, _, _⟩ :=
      exists_gt5 ZT (finMaxNat iv) (maxStrVarSO innerRaw) (maxStrList Γ3) (maxStrList Δ)
    let shF : SigmaB0Form := .mem (.add (.var vd1) (.var vj)) X0
    have hX0_flZC : X0 ≠ flZC := Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_finMaxNat iv 0) hZC_iv)
    have hshF_flZC : shF.hasStrVar flZC = false := by
      dsimp only [shF, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; rw [decide_eq_false hX0_flZC]; rfl
    refine .cut (.exStr flZC (.len X0) (.s0 (.bAll vj (.len X0) (.iff (.mem (.var vj) flZC) shF))))
      (.compR flZC vj (.len X0) shF (by dsimp only [NumTerm.hasStrVar]; exact decide_eq_false hX0_flZC)
        hshF_flZC (by dsimp only [NumTerm.maxVar]; omega)) ?_
    refine v1_exStrL_any flZC fun ZC1 hZC1 _ => ?_
    have hZC1_ZT : ZT < ZC1 := Nat.lt_trans hZC_ZT hZC1
    dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
    rw [ite_eq_right hX0_flZC, renameStrS0_unused _ _ _ hshF_flZC, ite_eq_left rfl]
    let Γ4 := .s0 (.eq (.len ZC1) (.len X0)) ::
      .s0 (.bAll vj (.len X0) (.iff (.mem (.var vj) ZC1) shF)) :: Γ3
    obtain ⟨flZP, hZP_ZC, hZP_iv, _, _, _⟩ :=
      exists_gt5 ZC1 (finMaxNat iv) (maxStrVarSO innerRaw) (maxStrList Γ4) (maxStrList Δ)
    let rowP : SigmaB0Form := .mem (.add (.mul (.var yInd) tW) (.var vj)) ZT
    have hZT_flZP : ZT ≠ flZP := Nat.ne_of_lt (Nat.lt_trans hZC1_ZT hZP_ZC)
    have htW_flZP : tW.hasStrVar flZP = false := htW_st flZP hZP_iv
    have hrowP_flZP : rowP.hasStrVar flZP = false := by
      dsimp only [rowP, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; rw [htW_flZP, decide_eq_false hZT_flZP]; rfl
    refine .cut (.exStr flZP tW (.s0 (.bAll vj tW (.iff (.mem (.var vj) flZP) rowP))))
      (.compR flZP vj tW rowP htW_flZP hrowP_flZP (by rw [htW_mv]; omega)) ?_
    refine v1_exStrL_any flZP fun ZP1 hZP1 _ => ?_
    have hZP1_ZC1 : ZC1 < ZP1 := Nat.lt_trans hZP_ZC hZP1
    dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
    rw [renameStrTerm_unused _ htW_flZP, renameStrS0_unused _ _ _ hrowP_flZP, ite_eq_left rfl]
    have hZP_rc0 := v1_s0_1 (Γ := [.eq (.len ZP1) tW, .bAll vj tW (.iff (.mem (.var vj) ZP1) rowP)])
        (d := lrnRowCopyForm vj ZP1 ZT tW (.var yInd)) fun ρ σ hall => by
      have h1 := hall _ List.mem_cons_self
      have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at h1; rw [decide_eq_true_eq] at h1
      dsimp only [rowP, lrnRowCopyForm, satSigmaB0] at h2 ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h2 ⊢
      intro q hq
      have hq' := h2 q hq
      rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
        updateEnv_ne _ _ (by omega : yInd ≠ vj)] at hq' ⊢
      exact hq'
    rw [List.map_cons, List.map_cons, List.map_nil] at hZP_rc0
    refine v1_cut1L (.s0 (lrnRowCopyForm vj ZP1 ZT tW (.var yInd)))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hZP_rc0) ?_
    let Γ5 := .s0 (lrnRowCopyForm vj ZP1 ZT tW (.var yInd)) :: .s0 (.eq (.len ZP1) tW) ::
      .s0 (.bAll vj tW (.iff (.mem (.var vj) ZP1) rowP)) :: Γ4
    let nRec := nB + 6; let sRec := sB + 8
    let bVars : Fin (k + 1) → Nat := Fin.cases ZC1 restVars
    let tPadB := polyBoundNumTerm (lenPoly bound) (.add tM .one)
    have htPadB_mv : tPadB.maxVar = 0 :=
      maxVar_polyBoundNumTerm _ _ (by dsimp only [NumTerm.maxVar]; rw [htM_mv]; rfl)
    have htPadB_maxSt : maxStrVarTerm tPadB ≤ finMaxNat iv := by
      dsimp only [tPadB]; exact Nat.le_trans (maxStrVarTerm_polyBound _ _)
        (Nat.max_le.mpr ⟨maxStrVarTerm_sumInputLens iv, Nat.zero_le _⟩)
    have hbVars_ok : ∀ j, bVars j < sRec ∨ sRec + pv1StrSpan bound ≤ bVars j := fun j => by
      cases j using Fin.cases with
      | zero => simp only [bVars, Fin.cases_zero]
                exact Or.inr (by dsimp only [sRec, span, pv1StrSpan] at hZT_sp ⊢; omega)
      | succ r =>
          simp only [bVars, Fin.cases_succ, restVars]
          exact (hIn r.succ).elim (fun h => Or.inl (by dsimp only [sRec]; omega))
            (fun h => Or.inr (by dsimp only [sRec, pv1StrSpan] at h ⊢; omega))
    obtain ⟨flZBr, hZBr_sp, hZBr_ZP, hZBr_iv, _, _⟩ :=
      exists_gt5 (sRec + pv1StrSpan bound) ZP1 (finMaxNat iv) (maxStrList Γ5) (maxStrList Δ)
    refine .cut (.exStr flZBr (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars))
        (pv1FuncEval bound bVars flZBr nRec sRec))
      (ih_bound bVars flZBr hbVars_ok (by omega) fun j => by
        cases j using Fin.cases with
        | zero => simp only [bVars, Fin.cases_zero]; omega
        | succ r => simp only [bVars, Fin.cases_succ, restVars]
                    have := le_finMaxNat iv r.succ; omega) ?_
    refine v1_exStrL_any flZBr fun ZB_raw hZBr _ => ?_
    have hZBr_sp' : sRec + pv1StrSpan bound ≤ ZB_raw := by omega
    rw [renameFreeStrSO_pv1FuncEval flZBr ZB_raw bound bVars flZBr nRec sRec (Or.inr (by omega)),
      show (fun j => if bVars j = flZBr then ZB_raw else bVars j) = bVars from funext fun j => by
        cases j using Fin.cases with
        | zero => simp only [bVars, Fin.cases_zero]; exact ite_eq_right (by omega)
        | succ r => simp only [bVars, Fin.cases_succ, restVars]
                    have := le_finMaxNat iv r.succ; exact ite_eq_right (by omega),
      ite_eq_left rfl]
    have hZB_sum : V1SOProof [pv1FuncEval bound bVars ZB_raw nRec sRec]
        [.s0 (hasBitLenLeForm ZB_raw (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars)) nRec)] :=
      v1_pv1FuncEval_sumLenBound bound bVars ZB_raw nRec sRec nRec (by omega) (by omega) hbVars_ok (Or.inr hZBr_sp')
    have hZB_pad_bl : V1SOProof (.s0 (.eq (.len ZB_raw) (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars))) ::
        pv1FuncEval bound bVars ZB_raw nRec sRec :: Γ5) [.s0 (hasBitLenLeForm ZB_raw tPadB nRec)] := by
      have h0 := v1_s0_1 (Γ := [hasBitLenLeForm ZB_raw (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars)) nRec,
          .eq (.len ZC1) (.len X0)]) (d := hasBitLenLeForm ZB_raw tPadB nRec) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [sat_hasBitLenLeForm (maxVar_polyBoundNumTerm_lt _ (by rw [maxVar_sumInputLens]; omega)),
          decide_eq_true_eq, eval_polyBoundNumTerm] at h1
        rw [sat_hasBitLenLeForm (by rw [htPadB_mv]; omega), decide_eq_true_eq]
        dsimp only [satSigmaB0] at h2; rw [decide_eq_true_eq] at h2
        dsimp only [NumTerm.eval, NumTerm.evalLen, X0] at h2
        have heq_m : (sumInputLens bVars).evalLen ρ (fun X => (σ X).length) =
            tM.evalLen ρ (fun X => (σ X).length) := by
          change (sumInputLens bVars).eval ρ σ = tM.eval ρ σ
          dsimp only [bVars]; rw [eval_sumInputLens_cases ZC1 restVars ρ σ]
          dsimp only [tM, sumInputLens, restVars, NumTerm.eval, NumTerm.evalLen]
          rw [h2]
        dsimp only [tPadB]; rw [eval_polyBoundNumTerm]
        exact Nat.le_trans h1 (PolyBound.eval_mono _ (by
          dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [heq_m]; exact Nat.le_succ _))
      rw [List.map_cons, List.map_cons, List.map_nil] at h0
      exact v1_cut1L (.s0 (hasBitLenLeForm ZB_raw (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars)) nRec))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hZB_sum)
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
            rcases List.mem_cons.mp m1 with rfl | m0
            · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
            · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) h0)
    refine v1_pv1FuncEval_padOut bound bVars ZB_raw nRec sRec tPadB (by omega) htPadB_mv hbVars_ok hZBr_sp'
      (fun Z _ _ hZ => Nat.lt_of_le_of_lt htPadB_maxSt (by omega))
      (List.Mem.tail _ List.mem_cons_self) hZB_pad_bl fun ZB1 hZB1_raw _ _ => ?_
    have hZB1_ZP1 : ZP1 < ZB1 := Nat.lt_trans (Nat.lt_trans hZBr_ZP hZBr) hZB1_raw
    have hZB1_bl0 := v1_s0_1 (Γ := [binEqForm ZB1 ZB_raw 1,
        hasBitLenLeForm ZB_raw (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars)) nRec,
        .eq (.len ZC1) (.len X0)]) (d := hasBitLenLeForm ZB1 tW nRec) fun ρ σ hall => by
      have h1 := hall _ List.mem_cons_self
      have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [sat_binEqForm, decide_eq_true_eq] at h1
      rw [sat_hasBitLenLeForm (maxVar_polyBoundNumTerm_lt _ (by rw [maxVar_sumInputLens]; omega)),
        decide_eq_true_eq, eval_polyBoundNumTerm] at h2
      dsimp only [satSigmaB0] at h3; rw [decide_eq_true_eq] at h3
      dsimp only [NumTerm.eval, NumTerm.evalLen, X0] at h3
      rw [sat_hasBitLenLeForm (by rw [htW_mv]; omega), decide_eq_true_eq]
      have heq_m : (sumInputLens bVars).evalLen ρ (fun X => (σ X).length) =
          tM.evalLen ρ (fun X => (σ X).length) := by
        change (sumInputLens bVars).eval ρ σ = tM.eval ρ σ
        dsimp only [bVars]; rw [eval_sumInputLens_cases ZC1 restVars ρ σ]
        dsimp only [tM, sumInputLens, restVars, NumTerm.eval, NumTerm.evalLen]
        rw [h3]
      dsimp only [tW, NumTerm.eval, NumTerm.evalLen]
      change bitLen (binWordToNat (σ ZB1)) ≤ tLrn.eval ρ σ + 1
      dsimp only [tLrn]; rw [eval_polyBoundNumTerm, h1]
      dsimp only [NumTerm.eval] at h2; rw [heq_m] at h2
      exact Nat.le_trans h2 (Nat.le_trans (PolyBound.le_eval_max_right _ _ _) (Nat.le_succ _))
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hZB1_bl0
    refine v1_cut1L (.s0 (hasBitLenLeForm ZB1 tW nRec))
      (v1_cut1L (.s0 (hasBitLenLeForm ZB_raw (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars)) nRec))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail)))
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hZB_sum)
        (.weaken (fun _ mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
            rcases List.mem_cons.mp m1 with rfl | m2
            · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
            rcases List.mem_cons.mp m2 with rfl | m0
            · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
            · exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hZB1_bl0)) ?_
    have hbit_sp : V1SOProof [] [.s0 (.mem (.var vd1) X0), .s0 (.neg (.mem (.var vd1) X0))] := by
      have h0 := v1_s0_valid ([] : List SigmaB0Form) [.mem (.var vd1) X0, .neg (.mem (.var vd1) X0)]
        fun ρ σ _ => by
          cases h : OracleCircuit.lookup (σ X0) (ρ vd1)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
              dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [h]; rfl⟩
          · exact ⟨_, List.mem_cons_self, by
              dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; exact h⟩
      rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil] at h0; exact h0
    refine v1_cut1L (.or (.s0 (.mem (.var vd1) X0)) (.s0 (.neg (.mem (.var vd1) X0))))
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) (.orR hbit_sp)) ?_
    refine .orL ?_ ?_
    · refine v1_lrn_ind_branch2 base step0 step1 bound true iv nB sB yL yInd vd1 vj R0 ZT ZC1 ZP1 ZB1
        hp hIn hyL_nb hyL_raw (by omega) (by omega) (by omega) hvd1_nb hvd1_raw (by omega) hZT_raw
        ⟨by dsimp only [span, pv1StrSpan] at hR0_sp; omega, hR0_iv, hZT_R0, hZC1_ZT, hZP1_ZC1, hZB1_ZP1⟩
        (by repeat (first | exact hYL_lt | apply List.Mem.tail))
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
        List.mem_cons_self
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        ih_step1
    · refine v1_lrn_ind_branch2 base step0 step1 bound false iv nB sB yL yInd vd1 vj R0 ZT ZC1 ZP1 ZB1
        hp hIn hyL_nb hyL_raw (by omega) (by omega) (by omega) hvd1_nb hvd1_raw (by omega) hZT_raw
        ⟨by dsimp only [span, pv1StrSpan] at hR0_sp; omega, hR0_iv, hZT_R0, hZC1_ZT, hZP1_ZC1, hZB1_ZP1⟩
        (by repeat (first | exact hYL_lt | apply List.Mem.tail))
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
        List.mem_cons_self
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        ih_step0

private theorem mem_filterNumOps' {z : Nat} {op : SubOp} : ∀ {ops : List SubOp},
    op ∈ filterNumOps z ops → op ∈ ops
  | [], h => h
  | .inl (x, s) :: ops, h => by
      dsimp only [filterNumOps] at h; rcases Decidable.em (z = x) with hzx | hzx
      · simp only [hzx, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (mem_filterNumOps' h)
      · simp only [hzx, ↓reduceIte] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterNumOps')
  | .inr _ :: _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
      (List.mem_cons_of_mem _ ∘ mem_filterNumOps')

private theorem mem_filterStrOps' {Y : Nat} {op : SubOp} : ∀ {ops : List SubOp},
    op ∈ filterStrOps Y ops → op ∈ ops
  | [], h => h
  | .inl _ :: _, h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self)
      (List.mem_cons_of_mem _ ∘ mem_filterStrOps')
  | .inr (A, B) :: ops, h => by
      dsimp only [filterStrOps] at h; rcases Decidable.em (Y = A) with hYA | hYA
      · simp only [hYA, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (mem_filterStrOps' h)
      · simp only [hYA, ↓reduceIte] at h
        exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ∘ mem_filterStrOps')

private theorem opsAvoidNum_of_binders (w : Nat) : ∀ {ops : List SubOp},
    (∀ x s, .inl (x, s) ∈ ops → hasNumVarTerm w s = false) → opsAvoidNum w ops
  | [], _ => trivial
  | .inl (x, s) :: ops, hn =>
      ⟨fun _ => hn x s List.mem_cons_self,
        opsAvoidNum_of_binders (ops := ops) w fun a b m => hn a b (List.mem_cons_of_mem _ m)⟩
  | .inr _ :: ops, hn =>
      opsAvoidNum_of_binders (ops := ops) w fun a b m => hn a b (List.mem_cons_of_mem _ m)

private theorem opsAvoidStr_of_binders (Y : Nat) : ∀ {ops : List SubOp},
    (∀ x s, .inl (x, s) ∈ ops → s.hasStrVar Y = false) →
    (∀ A B, .inr (A, B) ∈ ops → B ≠ Y) → opsAvoidStr Y ops
  | [], _, _ => trivial
  | .inl (x, s) :: ops, hn, hs =>
      ⟨hn x s List.mem_cons_self, opsAvoidStr_of_binders (ops := ops) Y
        (fun a b m => hn a b (List.mem_cons_of_mem _ m)) (fun A B m => hs A B (List.mem_cons_of_mem _ m))⟩
  | .inr (A, B) :: ops, hn, hs =>
      ⟨fun _ => hs A B List.mem_cons_self, opsAvoidStr_of_binders (ops := ops) Y
        (fun a b m => hn a b (List.mem_cons_of_mem _ m)) (fun C D m => hs C D (List.mem_cons_of_mem _ m))⟩

/-- Derives `opsNoCapture ops φ` directly from `hasSOBinder` and `hasBoundStrSO` exclusion. -/
theorem opsNoCapture_of_binders : ∀ {φ : SOForm} {ops : List SubOp},
    (∀ x s, .inl (x, s) ∈ ops →
      (∀ z, hasNumVarTerm z s = true → hasSOBinder z φ = false) ∧
      (∀ X, s.hasStrVar X = true → hasBoundStrSO X φ = false)) →
    (∀ A B, .inr (A, B) ∈ ops → hasBoundStrSO B φ = false) →
    opsNoCapture ops φ
  | .s0 _, _, _, _ => trivial
  | .and φ ψ, ops, hn, hs | .or φ ψ, ops, hn, hs =>
      ⟨opsNoCapture_of_binders
          (fun x s m => let ⟨h1, h2⟩ := hn x s m
            ⟨fun z hz => (Bool.or_eq_false_iff.mp (h1 z hz)).1,
             fun X hX => (Bool.or_eq_false_iff.mp (h2 X hX)).1⟩)
          (fun A B m => (Bool.or_eq_false_iff.mp (hs A B m)).1),
       opsNoCapture_of_binders
          (fun x s m => let ⟨h1, h2⟩ := hn x s m
            ⟨fun z hz => (Bool.or_eq_false_iff.mp (h1 z hz)).2,
             fun X hX => (Bool.or_eq_false_iff.mp (h2 X hX)).2⟩)
          (fun A B m => (Bool.or_eq_false_iff.mp (hs A B m)).2)⟩
  | .bAll w _ φ, ops, hn, hs | .bEx w _ φ, ops, hn, hs =>
      ⟨opsAvoidNum_of_binders w fun x s m => by
          cases hw : hasNumVarTerm w s with
          | false => rfl
          | true =>
              have hb := (hn x s m).1 w hw
              dsimp only [hasSOBinder] at hb; simp at hb,
       opsNoCapture_of_binders
          (fun x s m => let ⟨h1, h2⟩ := hn x s (mem_filterNumOps' m)
            ⟨fun z hz => (Bool.or_eq_false_iff.mp (h1 z hz)).2, h2⟩)
          (fun A B m => hs A B (mem_filterNumOps' m))⟩
  | .exStr Y _ φ, ops, hn, hs | .allStr Y _ φ, ops, hn, hs =>
      ⟨opsAvoidStr_of_binders Y
          (fun x s m => by
            cases hY : s.hasStrVar Y with
            | false => rfl
            | true =>
                have hb := (hn x s m).2 Y hY
                dsimp only [hasBoundStrSO] at hb; simp at hb)
          (fun A B m hBY => by
            subst hBY
            have hb := hs A B m
            dsimp only [hasBoundStrSO] at hb; simp at hb),
       opsNoCapture_of_binders
          (fun x s m => let ⟨h1, h2⟩ := hn x s (mem_filterStrOps' m)
            ⟨h1, fun X hX => (Bool.or_eq_false_iff.mp (h2 X hX)).2⟩)
          (fun A B m => (Bool.or_eq_false_iff.mp (hs A B (mem_filterStrOps' m))).2)⟩

/-- `maxNumVarSO φ ≤ maxNumVarSO (.bEx x b φ)`. -/
theorem maxNumVarSO_bEx_le (x : Nat) (b : NumTerm) (φ : SOForm) :
    maxNumVarSO φ ≤ maxNumVarSO (.bEx x b φ) :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- `maxNumVarSO φ ≤ maxNumVarSO (.exStr X t φ)`. -/
theorem maxNumVarSO_exStr_le (X : Nat) (t : NumTerm) (φ : SOForm) :
    maxNumVarSO φ ≤ maxNumVarSO (.exStr X t φ) :=
  Nat.le_max_right _ _

/-- `maxNumVarSO φ ≤ maxNumVarSO (.and φ ψ)`. -/
theorem maxNumVarSO_and_left (φ ψ : SOForm) : maxNumVarSO φ ≤ maxNumVarSO (.and φ ψ) :=
  Nat.le_max_left _ _

/-- `maxNumVarSO ψ ≤ maxNumVarSO (.and φ ψ)`. -/
theorem maxNumVarSO_and_right (φ ψ : SOForm) : maxNumVarSO ψ ≤ maxNumVarSO (.and φ ψ) :=
  Nat.le_max_right _ _

private theorem v1_lrn_inv_finish {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (outVar nB sB yL R0 : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nB) (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (ho : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ outVar) (ho_in : ∀ i, outVar ≠ iv i)
    (hR0_sp : sB + pv1StrSpan (.lrn base step0 step1 bound) < R0)
    (hyL_nb : nB + 5 < yL) (hyL_raw : maxNumVarSO (lrnInnerRaw base step0 step1 bound iv nB sB) < yL)
    (hyL_eval : maxNumVarSO (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB) < yL)
    (hR0_bl : .s0 (hasBitLenLeForm R0 (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) (nB + 4)) ∈ Γ)
    (hR0_len : .s0 (.eq (.len R0) (.add (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound))
      (sumInputLens iv)) .one)) ∈ Γ)
    (hR0_ev : pv1FuncEval base (fun j => iv j.succ) R0 (nB + 6) (sB + 8) ∈ Γ)
    (hYL_bl : .s0 (isBinBitLenForm (iv 0) (.var yL) (nB + 4)) ∈ Γ)
    (hYL_lt : .s0 (.lt (.var yL) (.add (.len (iv 0)) .one)) ∈ Γ) :
    V1SOProof (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yL) :: Γ)
      (.exStr outVar (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv))
        (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB) :: Δ) := by
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let X0 := iv 0
  let restVars : Fin k → Nat := fun j => iv j.succ
  let tM := sumInputLens iv
  let tLrn := polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM
  let tW := NumTerm.add tLrn .one
  let tTbl := NumTerm.mul (.add (.len X0) .one) tW
  let nRec := nB + 6; let sRec := sB + 8
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  let ebnd := pv1FuncEval bound (Fin.cases (sB + 3) restVars) (sB + 6) nRec sRec
  let est0 := pv1FuncEval step0 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let est1 := pv1FuncEval step1 (Fin.cases (sB + 3) (Fin.cases (sB + 4) restVars)) (sB + 7) nRec sRec
  let stB := lrnStepBodyForm X0 sB tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1) nB sB ebnd est0 est1
  let goalOut := SOForm.exStr outVar tLrn (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB)
  have htLrn_mv : tLrn.maxVar = 0 := maxVar_polyBoundNumTerm _ _ (maxVar_sumInputLens iv)
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [htLrn_mv]; rfl
  have htW_st : ∀ Z, finMaxNat iv < Z → tW.hasStrVar Z = false := fun Z hZ => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      Nat.ne_of_lt (Nat.lt_of_le_of_lt (le_finMaxNat iv i) hZ))]; rfl
  have htW_s : ∀ r, r < 8 → tW.hasStrVar (sB + r) = false := fun r hr => by
    dsimp only [tW, NumTerm.hasStrVar]
    rw [hasStrVarTerm_polyBound_eq_false _ (hasStrVarTerm_sumInputLens_eq_false iv fun i =>
      (hIn i).elim (fun h => by omega) (fun h => by dsimp only [pv1StrSpan] at h; omega))]; rfl
  have hRest_rec : ∀ j, restVars j < sRec ∨ sRec + pv1StrSpan base ≤ restVars j := fun j =>
    (hIn j.succ).elim (fun h => Or.inl (by dsimp only [restVars]; omega))
      (fun h => Or.inr (by dsimp only [sRec, restVars, pv1StrSpan] at h ⊢; omega))
  obtain ⟨flZT, hfl_R0, hfl_ov, hfl_sp, _, hfl_raw, _, _⟩ :=
    exists_gt7 R0 outVar (sB + span) (finMaxNat iv) (maxStrVarSO innerRaw)
      (maxStrList (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yL) :: Γ)) (maxStrList (goalOut :: Δ))
  dsimp only [lrnInvBody]
  refine v1_exStrL_any flZT fun ZT hZT _ => ?_
  have hZT_sp : sB + span < ZT := Nat.lt_trans hfl_sp hZT
  have hZT_raw : maxStrVarSO innerRaw < ZT := Nat.lt_trans hfl_raw hZT
  have hZT_ov : outVar < ZT := Nat.lt_trans hfl_ov hZT
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_bAll, renameFreeStrSO_or,
    renameFreeStrSO_s0, show renameStrTerm sB ZT (.var yL) = .var yL from rfl]
  refine v1_wSwapL (.andL ?_)
  have hR0_rc_back : V1SOProof [.s0 (renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero))]
      [.s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero)] :=
    v1_s0_1 (Γ := [renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)])
      (d := lrnRowCopyForm (nB + 3) R0 ZT tW .zero) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_renameStrS0'] at h
        dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
        intro q hq
        rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
          updateEnv_ne _ _ (by dsimp only [pv1StrSpan] at hR0_sp; omega : R0 ≠ sB)] at h
        exact h q hq
  refine v1_cut1L (.s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hR0_rc_back) ?_
  have hAll_or : V1SOProof [.bAll (nB + 1) (.var yL) (.or (.s0 (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw)))]
      [.bAll (nB + 1) (.var yL) (.or (.s0 (.le (.var yL) (.var (nB + 1))))
        (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw)))] :=
    .ax List.mem_cons_self List.mem_cons_self
  refine v1_cut1L (applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_lrn_step_of_orAll base step0 step1 bound iv nB sB yL ZT hyL_nb hyL_raw List.mem_cons_self)) ?_
  let Γ_st := applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB ::
    .s0 (lrnRowCopyForm (nB + 3) R0 ZT tW .zero) ::
    .s0 (renameStrS0 sB ZT (lrnRowCopyForm (nB + 3) R0 sB tW .zero)) ::
    .bAll (nB + 1) (.var yL) (.or (.s0 (renameStrS0 sB ZT (.le (.var yL) (.var (nB + 1)))))
      (renameFreeStrSO sB ZT (substNumSO nB (.var yL) innerRaw))) ::
    .s0 (.eq (.len ZT) tTbl) :: Γ
  obtain ⟨flZR, hZR_ZT, hZR_iv, hZR_ov, _, _, _⟩ :=
    exists_gt6 ZT (finMaxNat iv) outVar (maxStrVarSO innerRaw) (maxStrList Γ_st) (maxStrList (goalOut :: Δ))
  let bitR : SigmaB0Form := .and (.lt (.var (nB + 4)) tW) (.mem (.add (.mul (.var yL) tW) (.var (nB + 4))) ZT)
  have htW_flZR : tW.hasStrVar flZR = false := htW_st flZR hZR_iv
  have hbitR_flZR : bitR.hasStrVar flZR = false := by
    dsimp only [bitR, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    rw [htW_flZR, decide_eq_false (Nat.ne_of_lt hZR_ZT)]; rfl
  refine .cut (.exStr flZR tW (.s0 (.bAll (nB + 4) tW (.iff (.mem (.var (nB + 4)) flZR) bitR))))
    (.compR flZR (nB + 4) tW bitR htW_flZR hbitR_flZR (by rw [htW_mv]; omega)) ?_
  refine v1_exStrL_any flZR fun ZR hZR _ => ?_
  dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
  rw [renameStrTerm_unused _ htW_flZR, renameStrS0_unused _ _ _ hbitR_flZR, ite_eq_left rfl]
  have hZR_rc : V1SOProof [.s0 (.eq (.len ZR) tW), .s0 (.bAll (nB + 4) tW (.iff (.mem (.var (nB + 4)) ZR) bitR)),
      .s0 (.lt (.var yL) (.add (.len X0) .one)), .s0 (.eq (.len ZT) tTbl)]
      [.s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL))] :=
    v1_s0_1 (Γ := [.eq (.len ZR) tW, .bAll (nB + 4) tW (.iff (.mem (.var (nB + 4)) ZR) bitR),
        .lt (.var yL) (.add (.len X0) .one), .eq (.len ZT) tTbl])
      (d := lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)) fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨hlr, hcp, hy, hlt, _⟩ := hall
        dsimp only [satSigmaB0] at hlr hy hlt; rw [decide_eq_true_eq] at hlr hy hlt
        dsimp only [NumTerm.eval, NumTerm.evalLen] at hlr hy hlt
        dsimp only [bitR, lrnRowCopyForm, satSigmaB0] at hcp ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hcp ⊢
        intro q hq
        have hq' := hcp q hq
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          updateEnv_ne _ _ (by omega : yL ≠ nB + 4), decide_eq_true hq, Bool.true_and] at hq'
        rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
          updateEnv_ne _ _ (by omega : yL ≠ nB + 3)]
        exact hq'
  refine v1_cut1L (.s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)))
    (.weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
        rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.tail _ List.mem_cons_self
        rcases List.mem_cons.mp m2 with rfl | m3; · repeat (first | exact hYL_lt | apply List.Mem.tail)
        rcases List.mem_cons.mp m3 with rfl | m0; · repeat (first | exact List.mem_cons_self | apply List.Mem.tail)
        exact False.elim (List.not_mem_nil m0)) (fun _ m => m) hZR_rc) ?_
  refine v1_cut1L (.s0 (hasBitLenLeForm ZR tLrn (nB + 4)))
    (v1_lrn_row_bitLen base step0 step1 bound iv nB sB yL R0 ZT ZR hp hIn hyL_nb hyL_raw hZT_sp hZT_raw
      (by repeat (first | exact hR0_bl | apply List.Mem.tail))
      (by repeat (first | exact hR0_len | apply List.Mem.tail))
      (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
      (List.Mem.tail _ List.mem_cons_self)
      List.mem_cons_self
      (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))) ?_
  let Γ_zr := .s0 (hasBitLenLeForm ZR tLrn (nB + 4)) :: .s0 (lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)) ::
    .s0 (.eq (.len ZR) tW) :: .s0 (.bAll (nB + 4) tW (.iff (.mem (.var (nB + 4)) ZR) bitR)) :: Γ_st
  obtain ⟨Wout, hWout_ZR, hWout_sp, hWout_ov, hWout_iv, hWout_G, hWout_D⟩ :=
    exists_gt6 ZR (sB + span) outVar (finMaxNat iv) (maxStrList Γ_zr) (maxStrList (goalOut :: Δ))
  have htLrn_Wout : maxStrVarTerm tLrn < Wout := Nat.lt_of_le_of_lt
    (Nat.le_trans (maxStrVarTerm_polyBound _ _) (maxStrVarTerm_sumInputLens iv)) hWout_iv
  refine v1_compR_copy Wout (by rw [htLrn_mv]; omega) (Nat.ne_of_lt hWout_ZR) htLrn_Wout
    hWout_G hWout_D (.ax List.mem_cons_self List.mem_cons_self) ?_
  have hWout_eq := v1_s0_1 (Γ := [binEqForm Wout ZR 1]) (d := binEqForm Wout ZR (nB + 4)) fun ρ σ hall => by
    have h := hall _ List.mem_cons_self; rw [sat_binEqForm, decide_eq_true_eq] at h ⊢; exact h
  rw [List.map_cons, List.map_nil] at hWout_eq
  refine v1_cut1L (.s0 (binEqForm Wout ZR (nB + 4)))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hWout_eq) ?_
  have hWout_bs : hasBoundStrSO Wout (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB) = false :=
    hasBoundStrSO_pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB Wout (Or.inr (Nat.le_of_lt hWout_sp))
  refine .exStrR Wout hWout_bs (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self) ?_
  rw [renameFreeStrSO_pv1FuncEval outVar Wout (.lrn base step0 step1 bound) iv outVar nB sB (Or.inr ho),
    show (fun i => if iv i = outVar then Wout else iv i) = iv from
      funext fun i => ite_eq_right (ho_in i).symm, ite_eq_left rfl]
  dsimp only [pv1FuncEval]
  refine .bExR (.var yL)
    (noCaptureSubstSO_var_of_gt (x := nB) (Nat.lt_of_le_of_lt (by
        dsimp only [pv1FuncEval] at hyL_eval
        dsimp only [maxNumVarSO] at hyL_eval ⊢
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hyL_eval))
    (.ax (by repeat (first | exact hYL_lt | apply List.Mem.tail)) List.mem_cons_self) ?_
  rw [substNumSO_and, substNumSO_s0, substNumSO_exStr,
    show (NumTerm.mul (.add (.len X0) .one) tW).substNum nB (.var yL) = tTbl from by
      dsimp only [NumTerm.substNum]; rw [substNumTerm_unused (by rw [htW_mv]; exact hp)]]
  refine .andR ?_ ?_
  · have hbl_fwd := v1_s0_1 (Γ := [isBinBitLenForm X0 (.var yL) (nB + 4)])
        (d := (isBinBitLenForm X0 (.var nB) (nB + 4)).substNum nB (.var yL)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [sat_isBinBitLenForm_var (by omega)] at h
      rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega)]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h ⊢
      exact h
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ (by repeat (first | exact hYL_bl | apply List.Mem.tail)))
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
      hbl_fwd
  · refine .exStrR ZT ?_ (.ax (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
      List.mem_cons_self) ?_
    · rw [hasBoundStrSO_substNumSO]
      dsimp only [lrnTableBodyForm, hasBoundStrSO]
      simp only [Bool.or_eq_false_iff, Bool.false_or, Bool.or_false]
      have hZT_sRec_b : ZT < sB + 8 ∨ sB + 8 + pv1StrSpan base ≤ ZT :=
        Or.inr (by dsimp only [span, pv1StrSpan] at hZT_sp; omega)
      have hZT_st_b : hasBoundStrSO ZT stB = false := by
        have hZT_in := (soForm_freshStr_of_gt hZT_raw).2
        dsimp only [stB, lrnStepBodyForm, hasBoundStrSO]
        exact hZT_in
      refine ⟨⟨decide_eq_false (by dsimp only [span, pv1StrSpan] at hZT_sp; omega),
          hasBoundStrSO_pv1FuncEval base restVars (sB + 1) nRec sRec ZT hZT_sRec_b⟩,
        ⟨hZT_st_b, decide_eq_false (by dsimp only [span, pv1StrSpan] at hZT_sp; omega)⟩⟩
    have htW_mv' : tW.substNum nB (.var yL) = tW := substNumTerm_unused (by rw [htW_mv]; exact hp)
    dsimp only [lrnTableBodyForm]
    rw [substNumSO_and, substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and]
    refine .andR ?_ (.andR ?_ ?_)
    · rw [substNumSO_exStr]
      dsimp only [renameFreeStrSO]
      have hR0_bs_eb : hasBoundStrSO R0 (substNumSO nB (.var yL)
          (pv1FuncEval base restVars (sB + 1) nRec sRec)) = false := by
        rw [hasBoundStrSO_substNumSO]
        exact hasBoundStrSO_pv1FuncEval base restVars (sB + 1) nRec sRec R0
          (Or.inr (by dsimp only [span, pv1StrSpan] at hR0_sp; omega))
      rw [htW_mv', renameStrTerm_unused _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
        ite_eq_right (by omega : sB + 1 ≠ sB)]
      refine .exStrR R0 ?_
        (.ax (by repeat (first | exact hR0_len | apply List.Mem.tail)) List.mem_cons_self) ?_
      · rw [substNumSO_and, renameFreeStrSO_and]; dsimp only [hasBoundStrSO]
        rw [hasBoundStrSO_renameFreeStrSO_ne (by dsimp only [span, pv1StrSpan] at hR0_sp hZT_sp; omega) _
          hR0_bs_eb]; rfl
      rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and]
      refine .andR ?_ ?_
      · rw [substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
        have hrc0 := v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) R0 ZT tW .zero])
          (d := renameStrS0 (sB + 1) R0 (renameStrS0 sB ZT
            (SigmaB0Form.substNum nB (.var yL) (lrnRowCopyForm (nB + 3) (sB + 1) sB tW .zero))))
          fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum]
            dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
            simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same, Nat.zero_mul, Nat.zero_add] at h ⊢
            rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
              evalLen_updateStr_unused' _ _ _ (htW_s 1 (by omega)),
              evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
              updateEnv_ne _ _ (by omega : sB + 1 ≠ sB), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [span, pv1StrSpan] at hZT_sp; omega : ZT ≠ sB + 1)]
            exact h
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail)))
            fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hrc0
      · have hsp_b : 8 + pv1StrSpan base ≤ span := by dsimp only [span, pv1StrSpan]; omega
        have hR0_rec_sp : sB + 8 + pv1StrSpan base ≤ R0 := by omega
        have hZT_rec_sp : sB + 8 + pv1StrSpan base ≤ ZT := by omega
        have hj_s0 : ∀ j, restVars j ≠ sB := fun j =>
          (hIn j.succ).elim (fun h => by dsimp only [restVars]; omega)
            (fun h => by dsimp only [restVars] at h ⊢; have := hsp_b; omega)
        have hj_s1 : ∀ j, restVars j ≠ sB + 1 := fun j =>
          (hIn j.succ).elim (fun h => by dsimp only [restVars]; omega)
            (fun h => by dsimp only [restVars] at h ⊢; have := hsp_b; omega)
        let eb := pv1FuncEval base restVars (sB + 1) nRec sRec
        have heb_yL : maxNumVarSO eb < yL := by
          dsimp only [pv1FuncEval, lrnTableBodyForm] at hyL_eval
          exact Nat.lt_of_le_of_lt
            (Nat.le_trans (maxNumVarSO_and_right _ _)
              (Nat.le_trans (maxNumVarSO_exStr_le _ _ _)
                (Nat.le_trans (maxNumVarSO_and_left _ _)
                  (Nat.le_trans (maxNumVarSO_exStr_le _ _ _)
                    (Nat.le_trans (maxNumVarSO_and_right _ _)
                      (maxNumVarSO_bEx_le _ _ _))))))
            hyL_eval
        have hnc1 : opsNoCapture [.inr (sB + 1, R0), .inr (sB, ZT), .inl (nB, .var yL)] eb :=
          opsNoCapture_of_binders
            (fun x s m => by
              rcases List.mem_cons.mp m with h1 | m1
              · cases h1
              rcases List.mem_cons.mp m1 with h2 | m2
              · cases h2
              rcases List.mem_cons.mp m2 with h3 | m0
              · cases h3
                exact ⟨fun z hz => by
                    rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
                    exact hasSOBinder_of_gt heb_yL,
                  fun _ hX => Bool.noConfusion hX⟩
              · exact False.elim (List.not_mem_nil m0))
            (fun A B m => by
              rcases List.mem_cons.mp m with h1 | m1
              · cases h1; exact hasBoundStrSO_pv1FuncEval base restVars (sB + 1) nRec sRec R0 (Or.inr hR0_rec_sp)
              rcases List.mem_cons.mp m1 with h2 | m2
              · cases h2; exact hasBoundStrSO_pv1FuncEval base restVars (sB + 1) nRec sRec ZT (Or.inr hZT_rec_sp)
              rcases List.mem_cons.mp m2 with h3 | m0
              · cases h3
              · exact False.elim (List.not_mem_nil m0))
        have hnc2 : opsNoCapture [.inr (sB + 1, R0)] eb :=
          opsNoCapture_of_binders (fun _ _ m => (List.mem_cons.mp m).elim (fun h => by cases h)
              fun m0 => False.elim (List.not_mem_nil m0))
            (fun A B m => (List.mem_cons.mp m).elim (fun h => by
              cases h; exact hasBoundStrSO_pv1FuncEval base restVars (sB + 1) nRec sRec R0 (Or.inr hR0_rec_sp))
              fun m0 => False.elim (List.not_mem_nil m0))
        have heq_eb := v1_peel_ops_pv1 base restVars (sB + 1) nRec sRec
          [.inr (sB + 1, R0), .inr (sB, ZT), .inl (nB, .var yL)] [.inr (sB + 1, R0)] hnc1 hnc2
          fun ρ σ => ⟨fun j => by
              dsimp only [evalOps]
              rw [updateEnv_ne _ _ (hj_s0 j), updateEnv_ne _ _ (hj_s1 j)],
            by dsimp only [evalOps]; rw [updateEnv_ne _ _ (by omega : sB + 1 ≠ sB), updateEnv_same]⟩
        have heq_ren : renameFreeStrSO (sB + 1) R0 eb = pv1FuncEval base restVars R0 nRec sRec := by
          rw [renameFreeStrSO_pv1FuncEval (sB + 1) R0 base restVars (sB + 1) nRec sRec
              (Or.inl (by dsimp only [sRec]; omega)),
            show (fun j => if restVars j = sB + 1 then R0 else restVars j) = restVars from
              funext fun j => ite_eq_right (hj_s1 j),
            ite_eq_left rfl]
        have himp : V1SOProof [pv1FuncEval base restVars R0 nRec sRec]
            [renameFreeStrSO (sB + 1) R0 (renameFreeStrSO sB ZT (substNumSO nB (.var yL) eb))] := by
          have hm := heq_eb.2
          change V1SOProof [renameFreeStrSO (sB + 1) R0 eb]
            [renameFreeStrSO (sB + 1) R0 (renameFreeStrSO sB ZT (substNumSO nB (.var yL) eb))] at hm
          rwa [heq_ren] at hm
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ (by repeat (first | exact hR0_ev | apply List.Mem.tail)))
            fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) himp
    · change V1SOProof _ (applyOps [.inr (sB, ZT), .inl (nB, .var yL)] stB :: Δ)
      exact .ax (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail)) List.mem_cons_self
    · rw [substNumSO_exStr]
      dsimp only [renameFreeStrSO]
      rw [htW_mv', renameStrTerm_unused _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
        ite_eq_right (by omega : sB + 2 ≠ sB)]
      refine .exStrR ZR rfl (.ax (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail))
        List.mem_cons_self) ?_
      rw [substNumSO_and, renameFreeStrSO_and, renameFreeStrSO_and]
      refine .andR ?_ ?_
      · rw [substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
        have hrc_y := v1_s0_1 (Γ := [lrnRowCopyForm (nB + 3) ZR ZT tW (.var yL)])
          (d := renameStrS0 (sB + 2) ZR (renameStrS0 sB ZT
            (SigmaB0Form.substNum nB (.var yL) (lrnRowCopyForm (nB + 3) (sB + 2) sB tW (.var nB)))))
          fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum]
            dsimp only [lrnRowCopyForm, satSigmaB0] at h ⊢
            simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h ⊢
            intro q hq
            rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
              evalLen_updateStr_unused' _ _ _ (htW_s 2 (by omega)),
              evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega))] at hq
            have hq' := h q hq
            rw [evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
              updateEnv_ne _ _ (by omega : yL ≠ nB + 3)] at hq'
            rw [evalLen_updateStr_unused' _ _ _ (Nat.add_zero sB ▸ htW_s 0 (by omega)),
              evalLen_updateStr_unused' _ _ _ (htW_s 2 (by omega)),
              evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
              evalLen_updateNum_unused _ _ _ (hasNumVarTerm_of_maxVar_lt (by rw [htW_mv]; omega)),
              updateEnv_ne _ _ (by omega : nB ≠ nB + 3),
              updateEnv_ne _ _ (by omega : sB + 2 ≠ sB), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [span, pv1StrSpan] at hZT_sp; omega : ZT ≠ sB + 2),
              updateEnv_same]
            exact hq'
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ (by repeat (first | exact List.mem_cons_self | apply List.Mem.tail)))
            fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hrc_y
      · rw [substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
        refine .weaken (fun _ mg => (List.mem_cons.mp mg).elim
            (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) ?_
        exact v1_s0_1 (Γ := [binEqForm Wout ZR (nB + 4)])
          (d := renameStrS0 (sB + 2) ZR (renameStrS0 sB ZT
            (SigmaB0Form.substNum nB (.var yL) (binEqForm Wout (sB + 2) (nB + 4)))))
          fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [sat_binEqForm, decide_eq_true_eq] at h
            rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum,
              sat_binEqForm, decide_eq_true_eq]
            rw [updateEnv_ne _ _ (by omega : Wout ≠ sB),
              updateEnv_ne _ _ (by omega : Wout ≠ sB + 2),
              updateEnv_ne _ _ (by omega : sB + 2 ≠ sB),
              updateEnv_same]
            exact h

private theorem v1_pv1FuncEval_exists_lrn {k : Nat} (base : PV1Func false k)
    (step0 step1 : PV1Func false (k + 2)) (bound : PV1Func false (k + 1))
    (iv : Fin (k + 1) → Nat) (outVar nB sB : Nat) {Γ Δ : List SOForm} (hp : 0 < nB)
    (hIn : ∀ i, iv i < sB ∨ sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ iv i)
    (ho : sB + pv1StrSpan (.lrn base step0 step1 bound) ≤ outVar)
    (ho_in : ∀ i, outVar ≠ iv i)
    (ih_base : ∀ (rVars : Fin k → Nat) (Z : Nat) {Γb Δb : List SOForm},
      (∀ j, rVars j < sB + 8 ∨ sB + 8 + pv1StrSpan base ≤ rVars j) →
      sB + 8 + pv1StrSpan base ≤ Z → (∀ j, Z ≠ rVars j) →
      V1SOProof Γb (.exStr Z (polyBoundNumTerm (lenPoly base) (sumInputLens rVars))
        (pv1FuncEval base rVars Z (nB + 6) (sB + 8)) :: Δb))
    (ih_bound : ∀ (bVars : Fin (k + 1) → Nat) (Z : Nat) {Γu Δu : List SOForm},
      (∀ j, bVars j < sB + 8 ∨ sB + 8 + pv1StrSpan bound ≤ bVars j) →
      sB + 8 + pv1StrSpan bound ≤ Z → (∀ j, Z ≠ bVars j) →
      V1SOProof Γu (.exStr Z (polyBoundNumTerm (lenPoly bound) (sumInputLens bVars))
        (pv1FuncEval bound bVars Z (nB + 6) (sB + 8)) :: Δu))
    (ih_step0 : ∀ (sVars : Fin (k + 2) → Nat) (Z : Nat) {Γ0 Δ0 : List SOForm},
      (∀ j, sVars j < sB + 8 ∨ sB + 8 + pv1StrSpan step0 ≤ sVars j) →
      sB + 8 + pv1StrSpan step0 ≤ Z → (∀ j, Z ≠ sVars j) →
      V1SOProof Γ0 (.exStr Z (polyBoundNumTerm (lenPoly step0) (sumInputLens sVars))
        (pv1FuncEval step0 sVars Z (nB + 6) (sB + 8)) :: Δ0))
    (ih_step1 : ∀ (sVars : Fin (k + 2) → Nat) (Z : Nat) {Γ1 Δ1 : List SOForm},
      (∀ j, sVars j < sB + 8 ∨ sB + 8 + pv1StrSpan step1 ≤ sVars j) →
      sB + 8 + pv1StrSpan step1 ≤ Z → (∀ j, Z ≠ sVars j) →
      V1SOProof Γ1 (.exStr Z (polyBoundNumTerm (lenPoly step1) (sumInputLens sVars))
        (pv1FuncEval step1 sVars Z (nB + 6) (sB + 8)) :: Δ1)) :
    V1SOProof Γ (.exStr outVar (polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) (sumInputLens iv))
      (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB) :: Δ) := by
  let span := pv1StrSpan (.lrn base step0 step1 bound)
  let X0 := iv 0
  let restVars : Fin k → Nat := fun j => iv j.succ
  let tM := sumInputLens iv
  let tLrn := polyBoundNumTerm (lenPoly (.lrn base step0 step1 bound)) tM
  let tW := NumTerm.add tLrn .one
  let nRec := nB + 6; let sRec := sB + 8
  let innerRaw := lrnInnerRaw base step0 step1 bound iv nB sB
  let goalOut := SOForm.exStr outVar tLrn (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB)
  let Δg := goalOut :: Δ
  have hsp_b : 8 + pv1StrSpan base ≤ span := by dsimp only [span, pv1StrSpan]; omega
  have htM_mv : tM.maxVar = 0 := maxVar_sumInputLens iv
  have htLrn_mv : tLrn.maxVar = 0 := maxVar_polyBoundNumTerm _ _ htM_mv
  have htW_mv : tW.maxVar = 0 := by dsimp only [tW, NumTerm.maxVar]; rw [htLrn_mv]; rfl
  have htW_maxSt : maxStrVarTerm tW ≤ finMaxNat iv := by
    dsimp only [tW, maxStrVarTerm]
    exact Nat.max_le.mpr ⟨Nat.le_trans (maxStrVarTerm_polyBound _ _) (maxStrVarTerm_sumInputLens iv), Nat.zero_le _⟩
  have hRest_rec : ∀ j, restVars j < sRec ∨ sRec + pv1StrSpan base ≤ restVars j := fun j =>
    (hIn j.succ).elim (fun h => Or.inl (by dsimp only [restVars]; omega))
      (fun h => Or.inr (by dsimp only [sRec, restVars]; omega))
  obtain ⟨flYL, hflYL_nb, hflYL_raw, _, hflYL_Dg⟩ :=
    exists_gt4 (nB + 5) (maxNumVarSO innerRaw) (maxNumList Γ) (maxNumList Δg)
  refine .cut (.bEx flYL (.add (.len X0) .one) (.s0 (isBinBitLenForm X0 (.var flYL) (nB + 4))))
    (v1_bitLen_exists X0 flYL (nB + 4) (by omega)) ?_
  refine v1_bExL_any flYL fun yL hyL _ => ?_
  dsimp only [substNumSO]
  have hyL_nb : nB + 5 < yL := Nat.lt_trans hflYL_nb hyL
  have hyL_raw : maxNumVarSO innerRaw < yL := Nat.lt_trans hflYL_raw hyL
  have hyL_eval : maxNumVarSO (pv1FuncEval (.lrn base step0 step1 bound) iv outVar nB sB) < yL := by
    have hg : maxNumVarSO goalOut ≤ maxNumList Δg := maxNumVarSO_le_maxNumList List.mem_cons_self
    dsimp only [goalOut, maxNumVarSO] at hg
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) hg) (Nat.lt_trans hflYL_Dg hyL)
  have hyL_bl_sub : V1SOProof [.s0 ((isBinBitLenForm X0 (.var flYL) (nB + 4)).substNum flYL (.var yL))]
      [.s0 (isBinBitLenForm X0 (.var yL) (nB + 4))] :=
    v1_s0_1 (Γ := [(isBinBitLenForm X0 (.var flYL) (nB + 4)).substNum flYL (.var yL)])
      (d := isBinBitLenForm X0 (.var yL) (nB + 4)) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega)] at h
        rw [sat_isBinBitLenForm_var (by omega)]
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h
        exact h
  refine v1_cut1L (.s0 (isBinBitLenForm X0 (.var yL) (nB + 4)))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hyL_bl_sub) ?_
  let Γ_yl := .s0 (isBinBitLenForm X0 (.var yL) (nB + 4)) :: .s0 (.lt (.var yL) (.add (.len X0) .one)) ::
    .s0 ((isBinBitLenForm X0 (.var flYL) (nB + 4)).substNum flYL (.var yL)) :: Γ
  obtain ⟨flR0, hflR0_sp, hflR0_iv, hflR0_ov, _, _, _⟩ :=
    exists_gt6 (sB + span) (finMaxNat iv) outVar (maxStrVarSO innerRaw) (maxStrList Γ_yl) (maxStrList Δg)
  refine .cut (.exStr flR0 (polyBoundNumTerm (lenPoly base) (sumInputLens restVars))
      (pv1FuncEval base restVars flR0 nRec sRec))
    (ih_base restVars flR0 (Γb := Γ_yl) (Δb := Δg) hRest_rec (by omega)
      fun j => by have := le_finMaxNat iv j.succ; dsimp only [restVars]; omega) ?_
  refine v1_exStrL_any flR0 fun R0_raw hR0_raw _ => ?_
  have hR0_iv : finMaxNat iv < R0_raw := Nat.lt_trans hflR0_iv hR0_raw
  have hR0_sp : sRec + pv1StrSpan base ≤ R0_raw := by omega
  rw [renameFreeStrSO_pv1FuncEval flR0 R0_raw base restVars flR0 nRec sRec (Or.inr (by omega)),
    show (fun j => if restVars j = flR0 then R0_raw else restVars j) = restVars from funext fun j => by
      have := le_finMaxNat iv j.succ; dsimp only [restVars]; exact ite_eq_right (by omega),
    ite_eq_left rfl]
  have hR0_pad_bl : V1SOProof (.s0 (.eq (.len R0_raw) (polyBoundNumTerm (lenPoly base) (sumInputLens restVars))) ::
      pv1FuncEval base restVars R0_raw nRec sRec :: Γ_yl) [.s0 (hasBitLenLeForm R0_raw tW nRec)] := by
    have hb0 := v1_pv1FuncEval_sumLenBound base restVars R0_raw nRec sRec nRec (by omega) (by omega)
      hRest_rec (Or.inr hR0_sp)
    have hlt_le := v1_s0_1
      (Γ := [hasBitLenLeForm R0_raw (polyBoundNumTerm (lenPoly base) (sumInputLens restVars)) nRec])
      (d := hasBitLenLeForm R0_raw tW nRec) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        rw [sat_hasBitLenLeForm (maxVar_polyBoundNumTerm_lt _ (by rw [maxVar_sumInputLens]; omega)),
          decide_eq_true_eq, eval_polyBoundNumTerm] at h1
        rw [sat_hasBitLenLeForm (by rw [htW_mv]; omega), decide_eq_true_eq]
        have hsum : (sumInputLens restVars).eval ρ σ ≤ tM.eval ρ σ := by
          dsimp only [tM, sumInputLens, restVars, NumTerm.eval, NumTerm.evalLen]; omega
        dsimp only [tW, NumTerm.eval, NumTerm.evalLen]
        change bitLen (binWordToNat (σ R0_raw)) ≤ tLrn.eval ρ σ + 1
        dsimp only [tLrn]; rw [eval_polyBoundNumTerm]
        exact Nat.le_trans h1 (Nat.le_trans (PolyBound.eval_mono _ hsum)
          (Nat.le_trans (PolyBound.le_eval_max_left _ _ _) (Nat.le_succ _)))
    rw [List.map_cons, List.map_nil] at hlt_le
    exact v1_cut1L (.s0 (hasBitLenLeForm R0_raw (polyBoundNumTerm (lenPoly base) (sumInputLens restVars)) nRec))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hb0)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hlt_le)
  refine v1_pv1FuncEval_padOut base restVars R0_raw nRec sRec tW (by omega) htW_mv hRest_rec hR0_sp
    (fun Z _ _ hZ => Nat.lt_of_le_of_lt htW_maxSt (by omega))
    (List.Mem.tail _ List.mem_cons_self) hR0_pad_bl fun R0 hR0_raw_lt _ _ => ?_
  have hR0_iv' : finMaxNat iv < R0 := Nat.lt_trans hR0_iv hR0_raw_lt
  have hR0_sp' : sB + span < R0 := Nat.lt_trans (Nat.lt_trans hflR0_sp hR0_raw) hR0_raw_lt
  have hR0_ov : outVar < R0 := Nat.lt_trans (Nat.lt_trans hflR0_ov hR0_raw) hR0_raw_lt
  have hR0_bl0 : V1SOProof [pv1FuncEval base restVars R0 nRec sRec]
      [.s0 (hasBitLenLeForm R0 tLrn (nB + 4))] := by
    have hb0 := v1_pv1FuncEval_sumLenBound base restVars R0 nRec sRec (nB + 4) (by omega) (by omega)
      hRest_rec (Or.inr (by omega))
    have hlt_le := v1_s0_1
      (Γ := [hasBitLenLeForm R0 (polyBoundNumTerm (lenPoly base) (sumInputLens restVars)) (nB + 4)])
      (d := hasBitLenLeForm R0 tLrn (nB + 4)) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        rw [sat_hasBitLenLeForm (maxVar_polyBoundNumTerm_lt _ (by rw [maxVar_sumInputLens]; omega)),
          decide_eq_true_eq, eval_polyBoundNumTerm] at h1
        rw [sat_hasBitLenLeForm (by rw [htLrn_mv]; omega), decide_eq_true_eq]
        dsimp only [tLrn]; rw [eval_polyBoundNumTerm]
        have hsum : (sumInputLens restVars).eval ρ σ ≤ tM.eval ρ σ := by
          dsimp only [tM, sumInputLens, restVars, NumTerm.eval, NumTerm.evalLen]; omega
        exact Nat.le_trans h1 (Nat.le_trans (PolyBound.eval_mono _ hsum) (PolyBound.le_eval_max_left _ _ _))
    rw [List.map_cons, List.map_nil] at hlt_le
    exact v1_cut1L (.s0 (hasBitLenLeForm R0 (polyBoundNumTerm (lenPoly base) (sumInputLens restVars)) (nB + 4)))
      hb0 (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hlt_le)
  refine v1_cut1L (.s0 (hasBitLenLeForm R0 tLrn (nB + 4)))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hR0_bl0) ?_
  let Γ0 := .s0 (hasBitLenLeForm R0 tLrn (nB + 4)) :: .s0 (.eq (.len R0) tW) :: .s0 (binEqForm R0 R0_raw 1) ::
    pv1FuncEval base restVars R0 nRec sRec ::
    .s0 (.eq (.len R0_raw) (polyBoundNumTerm (lenPoly base) (sumInputLens restVars))) ::
    pv1FuncEval base restVars R0_raw nRec sRec :: Γ_yl
  obtain ⟨xInd, hxInd_yL, hxInd_nb, hxInd_raw, hxInd_sub, hxInd_G0, hxInd_Dg⟩ :=
    exists_gt6 yL (nB + 5) (maxNumVarSO innerRaw) (maxNumVarSO (substNumSO nB (.var yL) innerRaw))
      (maxNumList Γ0) (maxNumList Δg)
  let yInd := xInd + 1
  let invRaw := lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var xInd)
  have hInv_sig : IsSigma11b invRaw = true := by
    dsimp only [invRaw, lrnInvBody, IsSigma11b]
    rw [Bool.true_and, isSigma11b_substNumSO, isSigma11b_lrnInnerRaw]; rfl
  have hInv_cap : noCaptureSubstSO xInd (.var yL) invRaw = true := by
    refine noCaptureSubstSO_of_hasSOBinder xInd (.var yL) (fun _ => rfl) fun z hz => ?_
    rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
    dsimp only [invRaw, lrnInvBody, hasSOBinder]
    rw [decide_eq_false (by omega : nB + 1 ≠ yL), Bool.false_or, Bool.false_or, hasSOBinder_substNumSO]
    exact hasSOBinder_of_gt hyL_raw
  have hInv_y : maxNumVarSO invRaw < yInd :=
    maxNumVarSO_lrnInvBody base step0 step1 bound iv nB sB yL R0 xInd hxInd_nb hxInd_yL hxInd_sub
  have hInd : V1SOProof Γ0 (substNumSO xInd (.var yL) invRaw :: Δg) :=
    V1SOProof.indSigma11b (Γ := Γ0) (Δ := Δg) xInd yInd (.var yL) invRaw hInv_sig hInv_cap
      ⟨hInv_y, fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hxInd_G0 (by omega)),
        fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hxInd_Dg (by omega))⟩
      (v1_lrn_inv_base base step0 step1 bound iv nB sB yL R0 xInd hIn hR0_sp'
        hyL_raw hxInd_raw hxInd_yL hxInd_nb (List.Mem.tail _ List.mem_cons_self))
      (v1_lrn_inv_step base step0 step1 bound iv nB sB yL yInd R0 xInd hp hIn hR0_sp' hR0_iv'
        hyL_nb hyL_raw hxInd_raw hxInd_yL hxInd_nb (by omega)
        (by (iterate 7 apply List.Mem.tail); exact List.mem_cons_self)
        ih_bound ih_step0 ih_step1)
  have hInvYL := v1_lrn_inv_subst base step0 step1 bound iv nB sB yL R0 xInd (.var yL)
    hyL_raw hxInd_raw hxInd_yL hxInd_nb (fun _ => rfl) fun z hz => by
      rw [hasNumVarTerm_var_iff, decide_eq_true_eq] at hz; subst hz
      exact ⟨by omega, Nat.ne_of_lt hxInd_yL, hasSOBinder_of_gt hyL_raw⟩
  have hInd_w : V1SOProof Γ0 (substNumSO xInd (.var yL) invRaw ::
      lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yL) :: Δg) :=
    .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hInd
  have hInvYL_w : V1SOProof (substNumSO xInd (.var yL) invRaw :: Γ0)
      (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yL) :: Δg) :=
    .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hInvYL.1
  exact .cut (lrnInvBody base step0 step1 bound iv nB sB yL R0 (.var yL))
    (.cut (substNumSO xInd (.var yL) invRaw) hInd_w hInvYL_w)
    (v1_lrn_inv_finish base step0 step1 bound iv outVar nB sB yL R0 hp hIn ho ho_in
      hR0_sp' hyL_nb hyL_raw hyL_eval
      List.mem_cons_self
      (List.Mem.tail _ List.mem_cons_self)
      (by (iterate 3 apply List.Mem.tail); exact List.mem_cons_self)
      (by (iterate 6 apply List.Mem.tail); exact List.mem_cons_self)
      (by (iterate 7 apply List.Mem.tail); exact List.mem_cons_self))

/-- **Existence of `pv1FuncEval` Output String in `V¹`:** for every pure `PV₁` function `f`,
`V¹` proves that `∃ Z ≤ polyBoundNumTerm (lenPoly f) (sumInputLens inVars), pv1FuncEval f inVars Z`. -/
theorem v1_pv1FuncEval_exists : ∀ {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase : Nat) {Γ Δ : List SOForm},
    (0 < nBase) →
    (∀ i, inVars i < sBase ∨ sBase + pv1StrSpan f ≤ inVars i) →
    (sBase + pv1StrSpan f ≤ outVar) →
    (∀ i, outVar ≠ inVars i) →
    V1SOProof Γ
      (.exStr outVar (polyBoundNumTerm (lenPoly f) (sumInputLens inVars))
        (pv1FuncEval f inVars outVar nBase sBase) :: Δ)
  | _, .zero _, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base (.zero _) iv ov nB _
        (fun w => binZeroForm w nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .proj i, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base (.proj i) iv ov nB _
        (fun w => binEqForm w (iv i) nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .s0, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .s0 iv ov nB _
        (fun w => codeEqOutForm iv (.s0 (.cvar 0)) w nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .s1, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .s1 iv ov nB _
        (fun w => codeEqOutForm iv (.s1 (.cvar 0)) w nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .half, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .half iv ov nB _
        (fun w => codeEqOutForm iv (.half (.cvar 0)) w nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .smash, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .smash iv ov nB _
        (fun w => codeEqOutForm iv (.smash (.cvar 0) (.cvar 1)) w nB) (fun _ _ => rfl) hp rfl ho_in
  | _, .cond, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .cond iv ov nB _
        (fun w => .or (.and (binZeroForm (iv 0) nB) (binEqForm w (iv 2) nB))
          (.and (.neg (binZeroForm (iv 0) nB)) (binEqForm w (iv 1) nB)))
        (fun _ _ => rfl) hp rfl ho_in
  | _, .eqB, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .eqB iv ov nB _
        (fun w => .or (.and (binEqForm (iv 0) (iv 1) nB) (binOneForm w nB))
          (.and (.neg (binEqForm (iv 0) (iv 1) nB)) (binZeroForm w nB)))
        (fun _ _ => rfl) hp rfl ho_in
  | _, .leB, iv, ov, nB, _, _, _, hp, _, _, ho_in =>
      v1_pv1FuncEval_exists_base .leB iv ov nB _
        (fun w => .or (.and (binLeForm (iv 0) (iv 1) nB) (binOneForm w nB))
          (.and (.neg (binLeForm (iv 0) (iv 1) nB)) (binZeroForm w nB)))
        (fun _ _ => rfl) hp rfl ho_in
  | _, .comp (m := m) g hs, iv, ov, nB, sB, _, _, hp, hIn, ho, ho_in => by
      dsimp only [pv1StrSpan] at hIn ho
      have hmg := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs j))
      refine v1_pv1FuncEval_exists_comp g hs iv ov nB sB hp hIn ho ho_in
        (fun i Z {Γi Δi} h1 h2 h3 => v1_pv1FuncEval_exists (hs i) iv Z nB (sB + m) hp h1 h2 h3)
        (fun mid Zg {Γg Δg} h1 h2 h3 => v1_pv1FuncEval_exists g mid Zg nB (sB + m) hp h1 h2 h3)
  | _ + 1, .lrn base step0 step1 bound, iv, ov, nB, sB, _, _, hp, hIn, ho, ho_in =>
      v1_pv1FuncEval_exists_lrn base step0 step1 bound iv ov nB sB hp hIn ho ho_in
        (fun rVars Z {Γb Δb} h1 h2 h3 => v1_pv1FuncEval_exists base rVars Z (nB + 6) (sB + 8) (by omega) h1 h2 h3)
        (fun bVars Z {Γu Δu} h1 h2 h3 => v1_pv1FuncEval_exists bound bVars Z (nB + 6) (sB + 8) (by omega) h1 h2 h3)
        (fun sVars Z {Γ0 Δ0} h1 h2 h3 => v1_pv1FuncEval_exists step0 sVars Z (nB + 6) (sB + 8) (by omega) h1 h2 h3)
        (fun sVars Z {Γ1 Δ1} h1 h2 h3 => v1_pv1FuncEval_exists step1 sVars Z (nB + 6) (sB + 8) (by omega) h1 h2 h3)
  | _, .oracleF hb, _, _, _, _, _, _, _, _, _, _ | _, .oracleG hb, _, _, _, _, _, _, _, _, _, _ => by cases hb

end PNP.RSUVIsomorphism
