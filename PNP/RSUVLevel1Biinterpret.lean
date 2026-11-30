/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVPV1ExistenceV1

/-!
# Bidirectional Level-1 RSUV Bi-Interpretability (`V¹ ≃_{RSUV} S¹₂`)

This module completes the Takeuti–Razborov–Cook–Nguyen Level-1 RSUV isomorphism
(`V¹ ≃_{RSUV} S¹₂`) constructively without `Classical.choice` (`[propext, Quot.sound]`).

## Main Theorems

1. **Polarity, Alpha-Equivalence & Substitution Laws for `rsuvBussAux`:**
   Constructive `V1SOProof` derivations of LEM/contradiction (`v1_rsuvBussAux_lem`,
   `v1_rsuvBussAux_contra`), variable congruence (`v1_rsuvBussAux_alpha`), and term
   substitution (`v1_rsuvBussAux_subst_iff`).
2. **Backward Level-1 RSUV Proof Compiler (`s12_to_v1_rsuv`, `s12Proof_to_v1_rsuv`):**
   Applies Gentzen–Buss free-cut elimination (`foS12_free_cut_elimination`) followed by
   rule-by-rule compilation (`boundedFOS12_to_v1_rsuv`), yielding `v1_rsuv_biinterpretable_s12`
   and `v1_roundTrip_iff`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1B: Counter-Table & `bindNumToBinForm` Witnesses in `V¹` -/

private def counterTablePrefixForm (C Z nBase : Nat) (tLim : NumTerm) : SigmaB0Form :=
  let tL := NumTerm.add (.len Z) .one
  let r := nBase; let j := nBase + 1; let k := nBase + 2
  .and (.bAll j tL (.neg (.mem (.var j) C)))
    (.bAll r tL (.or (.neg (.lt (.var r) tLim)) (.bAll j tL
      (.iff (.mem (.add (.mul (.add (.var r) .one) tL) (.var j)) C)
        (SigmaB0Form.xorForm (.mem (.add (.mul (.var r) tL) (.var j)) C)
          (.bAll k (.var j) (.mem (.add (.mul (.var r) tL) (.var k)) C)))))))

private theorem maxVar_iff_eq (a b : SigmaB0Form) :
    (SigmaB0Form.iff a b).maxVar = max a.maxVar b.maxVar := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar]; omega

private theorem maxVar_xorForm_eq (a b : SigmaB0Form) :
    (SigmaB0Form.xorForm a b).maxVar = max a.maxVar b.maxVar := by
  dsimp only [SigmaB0Form.xorForm, SigmaB0Form.maxVar]; omega

private theorem maxVar_counterTablePrefix_le (C Z nBase : Nat) (tLim : NumTerm) :
    (counterTablePrefixForm C Z nBase tLim).maxVar ≤ max (nBase + 2) tLim.maxVar := by
  dsimp only [counterTablePrefixForm, SigmaB0Form.maxVar]
  rw [maxVar_iff_eq, maxVar_xorForm_eq]
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

/-- Constructive existence of the `(L + 1) × L` binary counter table satisfying
`isCounterTableForm C Z nBase` (`L = |Z| + 1`) inside `V¹` (`V1SOProof`). -/
theorem v1_counterTable_exists (Z C nBase : Nat) {Γ Δ : List SOForm}
    (hZC : Z ≠ C) :
    V1SOProof Γ
      (.exStr C (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))
        (.s0 (isCounterTableForm C Z nBase)) :: Δ) := by
  let tL := NumTerm.add (.len Z) .one
  let tLen := NumTerm.mul (.add tL .one) tL
  let inv (tLim : NumTerm) : SOForm :=
    .exStr C tLen (.s0 (counterTablePrefixForm C Z nBase tLim))
  obtain ⟨xInd, hx_nb, _, hx_G, hx_D⟩ :=
    exists_gt4 (nBase + 4) 0 (maxNumList Γ) (maxNumList Δ)
  let yInd := xInd + 1
  have hinv_sig : IsSigma11b (inv (.var xInd)) = true := rfl
  have hinv_cap : noCaptureSubstSO xInd tL (inv (.var xInd)) = true := by
    dsimp only [inv, noCaptureSubstSO, tL, NumTerm.hasStrVar]; rw [decide_eq_false hZC]; rfl
  have hinv_y : maxNumVarSO (inv (.var xInd)) < yInd := by
    dsimp only [inv, tLen, tL, maxNumVarSO, NumTerm.maxVar]
    have hm := maxVar_counterTablePrefix_le C Z nBase (.var xInd)
    dsimp only [NumTerm.maxVar] at hm; omega
  have hbase : V1SOProof Γ (substNumSO xInd .zero (inv (.var xInd)) :: Δ) := by
    dsimp only [inv]
    rw [substNumSO_exStr, substNumSO_s0, substNumTerm_unused (by dsimp [tLen, tL, NumTerm.maxVar]; omega)]
    obtain ⟨flC0, hC0_Z, hC0_C, hC0_G, hC0_D⟩ :=
      exists_gt4 Z C (maxStrList Γ) (maxStrList Δ)
    let q := nBase + 3
    refine .cut (.exStr flC0 tLen (.s0 (.bAll q tLen (.iff (.mem (.var q) flC0) (.const false)))))
      (.compR flC0 q tLen (.const false)
        (by dsimp [tLen, tL, NumTerm.hasStrVar]; rw [decide_eq_false (Nat.ne_of_lt hC0_Z)]; rfl)
        rfl (by dsimp [tLen, tL, NumTerm.maxVar]; omega)) ?_
    refine v1_exStrL_any flC0 fun C0 hC0 _ => ?_
    have hC0_Z' : Z ≠ C0 := Nat.ne_of_lt (Nat.lt_trans hC0_Z hC0)
    dsimp only [renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
    rw [renameStrTerm_unused _
        (by dsimp [tLen, tL, NumTerm.hasStrVar]; rw [decide_eq_false (Nat.ne_of_lt hC0_Z)]; rfl),
      ite_eq_left rfl]
    refine .exStrR C0 rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
    rw [renameFreeStrSO_s0]
    have h0 := v1_s0_1 (Γ := [.bAll q tLen (.iff (.mem (.var q) C0) (.const false))])
      (d := renameStrS0 C C0 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd .zero))
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_renameStrS0', satSigmaB0_substNum]
        dsimp only [counterTablePrefixForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          satSigmaB0_iff, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
          updateEnv_ne _ _ hZC, updateEnv_same, Bool.or_eq_true, decide_eq_false_iff_not] at h ⊢
        have hne_jq : nBase + 1 ≠ q := by omega
        have hne_rq : nBase ≠ q := by omega
        refine ⟨fun j hj => ?_, fun r _ => Or.inl ?_⟩
        · have hj_lt : j < ((σ Z).length + 1 + 1) * ((σ Z).length + 1) := by
            have h1 : 1 * ((σ Z).length + 1) ≤ ((σ Z).length + 1 + 1) * ((σ Z).length + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.one_mul] at h1; exact Nat.lt_of_lt_of_le hj h1
          have hfj := h j hj_lt
          exact hfj
        · rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same]; exact Nat.not_lt_zero _
    rw [List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) h0
  have hstep : V1SOProof (substNumSO xInd (.var yInd) (inv (.var xInd)) :: Γ)
      (substNumSO xInd (.add (.var yInd) .one) (inv (.var xInd)) :: Δ) := by
    dsimp only [inv]; rw [substNumSO_exStr, substNumSO_exStr, substNumSO_s0, substNumSO_s0,
      substNumTerm_unused (by dsimp [tLen, tL, NumTerm.maxVar]; omega),
      substNumTerm_unused (by dsimp [tLen, tL, NumTerm.maxVar]; omega)]
    obtain ⟨flC0, hC0_Z, hC0_C, hC0_G, hC0_D⟩ :=
      exists_gt4 Z C (maxStrList Γ) (maxStrList Δ)
    refine v1_exStrL_any flC0 fun C0 hC0 _ => ?_
    rw [renameFreeStrSO_s0]
    have hdec : V1SOProof [] [.s0 (.lt (.var yInd) tL), .s0 (.le tL (.var yInd))] := by
      have h0 := v1_s0_valid ([] : List SigmaB0Form) [.lt (.var yInd) tL, .le tL (.var yInd)]
        fun ρ σ _ => by
          rcases Nat.lt_or_ge (ρ yInd) (tL.eval ρ σ) with hlt | hle
          · exact ⟨_, List.mem_cons_self, decide_eq_true hlt⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hle⟩
      rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil] at h0; exact h0
    refine v1_cut1L (.or (.s0 (.lt (.var yInd) tL)) (.s0 (.le tL (.var yInd))))
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) (.orR hdec)) ?_
    refine .orL ?_ ?_
    · let Γ_c0 := .s0 (.lt (.var yInd) tL) :: .s0 (.eq (.len C0) tLen) ::
        .s0 (renameStrS0 C C0 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd (.var yInd))) :: Γ
      obtain ⟨flC1, hC1_Z, hC1_C, hC1_C0, hC1_G, hC1_D⟩ :=
        exists_gt5 Z C C0 (maxStrList Γ_c0) (maxStrList Δ)
      let q := nBase + 3; let j := nBase + 1; let k := nBase + 2
      let bitC1 : SigmaB0Form :=
        .or (.and (.lt (.var q) (.mul (.add (.var yInd) .one) tL)) (.mem (.var q) C0))
          (.bEx j tL (.and (.eq (.var q) (.add (.mul (.add (.var yInd) .one) tL) (.var j)))
            (SigmaB0Form.xorForm (.mem (.add (.mul (.var yInd) tL) (.var j)) C0)
              (.bAll k (.var j) (.mem (.add (.mul (.var yInd) tL) (.var k)) C0)))))
      have hbit_fl : bitC1.hasStrVar flC1 = false := by
        dsimp only [bitC1, SigmaB0Form.xorForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, tL]
        rw [decide_eq_false (Nat.ne_of_lt hC1_Z), decide_eq_false (Nat.ne_of_lt hC1_C0)]; rfl
      refine .cut (.exStr flC1 tLen (.s0 (.bAll q tLen (.iff (.mem (.var q) flC1) bitC1))))
        (.compR flC1 q tLen bitC1
          (by dsimp [tLen, tL, NumTerm.hasStrVar]; rw [decide_eq_false (Nat.ne_of_lt hC1_Z)]; rfl)
          hbit_fl (by dsimp [tLen, tL, NumTerm.maxVar]; omega)) ?_
      refine v1_exStrL_any flC1 fun C1 hC1 _ => ?_
      rw [renameFreeStrSO_s0]
      refine .exStrR C1 rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
      rw [renameFreeStrSO_s0]
      have hstep_s0 := v1_s0_1
        (Γ := [renameStrS0 flC1 C1 (.bAll q tLen (.iff (.mem (.var q) flC1) bitC1)), .lt (.var yInd) tL,
          renameStrS0 C C0 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd (.var yInd))])
        (d := renameStrS0 C C1 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd (.add (.var yInd) .one)))
        fun ρ σ hall => by
          simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
          obtain ⟨hbit, hylt, hprev, _⟩ := hall
          rw [satSigmaB0_renameStrS0'] at hbit
          rw [satSigmaB0_renameStrS0', satSigmaB0_substNum] at hprev ⊢
          dsimp only [satSigmaB0] at hylt; rw [decide_eq_true_eq] at hylt
          dsimp only [tL, NumTerm.eval, NumTerm.evalLen] at hylt
          let L := (σ Z).length + 1
          let y := ρ yInd
          have hyL : y < L := hylt
          have hne_yx : yInd ≠ xInd := Nat.ne_of_gt (Nat.lt_succ_self xInd)
          have hne_flC1_Z : Z ≠ flC1 := Nat.ne_of_lt hC1_Z
          have hne_flC1_C0 : C0 ≠ flC1 := Nat.ne_of_lt hC1_C0
          have hC1_agree : ∀ idx < (y + 1) * L,
              OracleCircuit.lookup (σ C1) idx = OracleCircuit.lookup (σ C0) idx := fun idx hidx => by
            dsimp only [bitC1, tLen, tL, satSigmaB0] at hbit
            simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ hne_flC1_Z, updateEnv_ne _ _ hne_flC1_C0] at hbit
            have hidx_len : idx < (L + 1) * L := Nat.lt_of_lt_of_le hidx (Nat.mul_le_mul_right L (by omega))
            have hbi := hbit idx hidx_len
            rw [updateEnv_ne _ _ (by omega : yInd ≠ q), decide_eq_true hidx, Bool.true_and] at hbi
            cases hC0v : OracleCircuit.lookup (σ C0) idx
            · rw [hC0v, Bool.false_or] at hbi
              rw [hbi, Bool.eq_false_iff]; intro ht
              obtain ⟨j', _, hjp⟩ := List.any_eq_true.mp ht
              rw [Bool.and_eq_true, decide_eq_true_eq,
                updateEnv_ne _ _ (by omega : q ≠ j),
                updateEnv_ne _ _ (by omega : yInd ≠ j),
                updateEnv_ne _ _ (by omega : yInd ≠ q), updateEnv_same] at hjp
              dsimp only [y, L] at hidx; omega
            · rw [hC0v, Bool.true_or] at hbi; exact hbi
          have hC1_row : ∀ jv < L, OracleCircuit.lookup (σ C1) ((y + 1) * L + jv) =
              xor (OracleCircuit.lookup (σ C0) (y * L + jv))
                ((List.range jv).all fun kv => OracleCircuit.lookup (σ C0) (y * L + kv)) := fun jv hjv => by
            dsimp only [bitC1, tLen, tL, satSigmaB0] at hbit
            simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
              NumTerm.eval, NumTerm.evalLen, updateEnv_same,
              updateEnv_ne _ _ hne_flC1_Z, updateEnv_ne _ _ hne_flC1_C0] at hbit
            have hidx_len : (y + 1) * L + jv < (L + 1) * L := row_col_lt (r := y + 1) (by omega) hjv
            have hbi := hbit ((y + 1) * L + jv) hidx_len
            rw [updateEnv_ne _ _ (by omega : yInd ≠ q),
              decide_eq_false (by omega : ¬(y + 1) * L + jv < (y + 1) * L), Bool.false_and, Bool.false_or] at hbi
            rw [hbi]; apply Bool.eq_iff_iff.mpr
            rw [List.any_eq_true]; simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
              updateEnv_ne _ _ (by omega : q ≠ j), updateEnv_ne _ _ (by omega : yInd ≠ j),
              updateEnv_ne _ _ (by omega : yInd ≠ q), updateEnv_same]
            constructor
            · rintro ⟨j', hj', heq_j, hxor⟩
              have hj'_eq : j' = jv := by dsimp only [y, L] at heq_j; omega
              subst hj'_eq
              rw [satSigmaB0_xorForm] at hxor
              simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ hne_flC1_C0, updateEnv_ne _ _ hne_flC1_Z,
                updateEnv_ne _ _ (by omega : yInd ≠ k), updateEnv_ne _ _ (by omega : yInd ≠ j),
                updateEnv_ne _ _ (by omega : yInd ≠ q), updateEnv_same] at hxor
              exact hxor
            · intro hxt
              refine ⟨jv, hjv, by dsimp only [y, L], ?_⟩
              rw [satSigmaB0_xorForm]
              simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen,
                updateEnv_ne _ _ hne_flC1_C0, updateEnv_ne _ _ hne_flC1_Z,
                updateEnv_ne _ _ (by omega : yInd ≠ k), updateEnv_ne _ _ (by omega : yInd ≠ j),
                updateEnv_ne _ _ (by omega : yInd ≠ q), updateEnv_same]
              exact hxt
          dsimp only [counterTablePrefixForm, tL, satSigmaB0] at hprev ⊢
          simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            satSigmaB0_iff, satSigmaB0_xorForm, satSigmaB0, beq_iff_eq,
            NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hZC,
            updateEnv_same, Bool.or_eq_true, decide_eq_false_iff_not] at hprev ⊢
          refine ⟨fun jv hjv => ?_, fun rv hrv => ?_⟩
          · have hlt_row0 : jv < (y + 1) * L := by
              have h1 : 1 * L ≤ (y + 1) * L := Nat.mul_le_mul_right L (by omega)
              rw [Nat.one_mul] at h1; omega
            rw [hC1_agree jv hlt_row0]; exact hprev.1 jv hjv
          · rcases Nat.lt_or_ge rv (y + 1) with hry1 | hry1
            · rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same]
              refine Or.inr fun jv hjv => ?_
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hry1) with hry | rfl
              · have hp_r := (hprev.2 rv hrv).elim
                  (fun hnot => by
                    exfalso; apply hnot
                    rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same]; exact hry)
                  (fun h => h jv hjv)
                simp only [updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1),
                  updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2), updateEnv_same] at hp_r ⊢
                have hlt_ag : ∀ r' j', r' ≤ y → j' < L → r' * L + j' < (y + 1) * L := fun r' j' hr' hj' =>
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _)
                    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L (Nat.succ_le_succ hr'))
                rw [hC1_agree ((rv + 1) * L + jv) (hlt_ag (rv + 1) jv (by dsimp only [y] at *; omega) hjv),
                  hC1_agree (rv * L + jv) (hlt_ag rv jv (by dsimp only [y] at *; omega) hjv), hp_r]
                congr 1; apply Bool.eq_iff_iff.mpr
                simp only [List.all_eq_true, List.mem_range]
                constructor
                · intro h k hk
                  exact (hC1_agree (rv * L + k)
                    (hlt_ag rv k (by dsimp only [y] at *; omega) (Nat.lt_trans hk hjv))) ▸ h k hk
                · intro h k hk
                  exact (hC1_agree (rv * L + k)
                    (hlt_ag rv k (by dsimp only [y] at *; omega) (Nat.lt_trans hk hjv))).symm ▸ h k hk
              · simp only [updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1),
                  updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2), updateEnv_same]
                change OracleCircuit.lookup (σ C1) ((y + 1) * L + jv) =
                  (OracleCircuit.lookup (σ C1) (y * L + jv) ^^
                    (List.range jv).all fun kv => OracleCircuit.lookup (σ C1) (y * L + kv))
                have hlt_ag : ∀ j', j' < L → y * L + j' < (y + 1) * L := fun j' hj' =>
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' _) (Nat.le_of_eq (Nat.succ_mul y L).symm)
                rw [hC1_row jv hjv, hC1_agree (y * L + jv) (hlt_ag jv hjv)]
                congr 1; apply Bool.eq_iff_iff.mpr
                simp only [List.all_eq_true, List.mem_range]
                constructor
                · intro h k hk
                  exact (hC1_agree (y * L + k) (hlt_ag k (Nat.lt_trans hk hjv))).symm ▸ h k hk
                · intro h k hk
                  exact (hC1_agree (y * L + k) (hlt_ag k (Nat.lt_trans hk hjv))) ▸ h k hk
            · refine Or.inl ?_
              rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same]
              dsimp only [y] at hry1; omega
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hstep_s0
      exact .weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1; · exact .tail _ List.mem_cons_self
          rcases List.mem_cons.mp m1 with rfl | m2; · exact .tail _ (.tail _ List.mem_cons_self)
          rcases List.mem_cons.mp m2 with rfl | m0
          · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) hstep_s0
    · refine .exStrR C0 rfl (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self) ?_
      rw [renameFreeStrSO_s0]
      have hkeep := v1_s0_1
        (Γ := [.le tL (.var yInd),
          renameStrS0 C C0 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd (.var yInd))])
        (d := renameStrS0 C C0 ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd (.add (.var yInd) .one)))
        fun ρ σ hall => by
          simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
          obtain ⟨hle, hprev, _⟩ := hall
          dsimp only [satSigmaB0, tL, NumTerm.eval, NumTerm.evalLen] at hle
          have hle' : (σ Z).length + 1 ≤ ρ yInd := of_decide_eq_true hle
          rw [satSigmaB0_renameStrS0', satSigmaB0_substNum] at hprev ⊢
          dsimp only [counterTablePrefixForm, tL, satSigmaB0] at hprev ⊢
          simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            satSigmaB0_iff, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
            updateEnv_ne _ _ hZC, updateEnv_same, Bool.or_eq_true, decide_eq_false_iff_not] at hprev ⊢
          refine ⟨hprev.1, fun rv hrv => ?_⟩
          rcases (hprev.2 rv hrv) with hnot | hok
          · left; rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same] at hnot
            exact absurd (by omega : rv < ρ yInd) hnot
          · refine Or.inr fun jv hjv => ?_
            have hok' := hok jv hjv
            simpa only [satSigmaB0_xorForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
              updateEnv_ne _ _ (by omega : nBase ≠ xInd),
              updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1),
              updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2), updateEnv_same] using hok'
      rw [List.map_cons, List.map_cons, List.map_nil] at hkeep
      exact .weaken (fun _ mg => by
          rcases List.mem_cons.mp mg with rfl | m1; · exact List.mem_cons_self
          rcases List.mem_cons.mp m1 with rfl | m0
          · (iterate 2 apply List.Mem.tail); exact List.mem_cons_self
          · exact False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) hkeep
  have hind := V1SOProof.indSigma11b (Γ := Γ) (Δ := Δ) xInd yInd tL (inv (.var xInd))
    hinv_sig hinv_cap
    ⟨hinv_y, fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hx_G (by omega)),
      fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hx_D (by omega))⟩
    hbase hstep
  refine .cut (substNumSO xInd tL (inv (.var xInd)))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hind) ?_
  dsimp only [inv]; rw [substNumSO_exStr, substNumTerm_unused (by dsimp [tLen, tL, NumTerm.maxVar]; omega)]
  obtain ⟨flCw, hCw_Z, hCw_C, _, _⟩ := exists_gt4 Z C (maxStrList Γ) (maxStrList Δ)
  refine v1_exStrL_any flCw fun Cw hCw _ => ?_
  rw [substNumSO_s0, renameFreeStrSO_s0]
  refine .exStrR Cw rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [renameFreeStrSO_s0]
  have hfin := v1_s0_1
    (Γ := [renameStrS0 C Cw ((counterTablePrefixForm C Z nBase (.var xInd)).substNum xInd tL)])
    (d := renameStrS0 C Cw (isCounterTableForm C Z nBase)) fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0', satSigmaB0_substNum] at h
      rw [satSigmaB0_renameStrS0']
      dsimp only [counterTablePrefixForm, isCounterTableForm, tL, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        satSigmaB0_iff, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
        updateEnv_ne _ _ hZC, updateEnv_same, Bool.or_eq_true, decide_eq_false_iff_not] at h ⊢
      refine ⟨h.1, fun rv hrv jv hjv => ?_⟩
      rcases h.2 rv hrv with hnot | hok
      · rw [updateEnv_ne _ _ (by omega : xInd ≠ nBase), updateEnv_same] at hnot
        exact absurd hrv hnot
      · have hok' := hok jv hjv
        simpa only [satSigmaB0_xorForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
          updateEnv_ne _ _ (by omega : nBase ≠ xInd),
          updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1),
          updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2), updateEnv_same] using hok'
  rw [List.map_cons, List.map_nil] at hfin
  exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hfin

/-- Constructive uniqueness of `bindNumToBinForm` extracted bitstrings (`binEqForm X₁ X₂ vj`)
for any two `isCounterTableForm` tables `C₁, C₂` evaluated at equal indices `y₁ = y₂ ≤ |Z| + 1`. -/
theorem v1_bindNumToBin_unique (Z C₁ X₁ C₂ X₂ y₁ y₂ n₁ n₂ vj : Nat) {Γ Δ : List SOForm}
    (hn1 : y₁ ≠ n₁) (hn2 : y₂ ≠ n₂)
    (hCT1 : .s0 (isCounterTableForm C₁ Z n₁) ∈ Γ)
    (hX1 : .s0 (.eq (.len X₁) (.add (.len Z) .one)) ∈ Γ)
    (hRow1 : .s0 (.bAll n₁ (.add (.len Z) .one)
      (.iff (.mem (.var n₁) X₁) (.mem (.add (.mul (.var y₁) (.add (.len Z) .one)) (.var n₁)) C₁))) ∈ Γ)
    (hCT2 : .s0 (isCounterTableForm C₂ Z n₂) ∈ Γ)
    (hX2 : .s0 (.eq (.len X₂) (.add (.len Z) .one)) ∈ Γ)
    (hRow2 : .s0 (.bAll n₂ (.add (.len Z) .one)
      (.iff (.mem (.var n₂) X₂) (.mem (.add (.mul (.var y₂) (.add (.len Z) .one)) (.var n₂)) C₂))) ∈ Γ)
    (hEq : .s0 (.eq (.var y₁) (.var y₂)) ∈ Γ)
    (hLe : .s0 (.le (.var y₁) (.add (.len Z) .one)) ∈ Γ) :
    V1SOProof Γ (.s0 (binEqForm X₁ X₂ vj) :: Δ) := by
  let tL := NumTerm.add (.len Z) .one
  let invS0 (tR : NumTerm) : SigmaB0Form :=
    .or (.neg (.le tR tL))
      (.bAll vj tL (.iff (.mem (.add (.mul tR tL) (.var vj)) C₁) (.mem (.add (.mul tR tL) (.var vj)) C₂)))
  obtain ⟨xInd, hx_vj, hx_n1, hx_G, hx_D⟩ :=
    exists_gt4 vj (max n₁ n₂) (maxNumList Γ) (maxNumList Δ)
  let yInd := xInd + 1
  have hbase : V1SOProof Γ [substNumSO xInd .zero (.s0 (invS0 (.var xInd)))] := by
    rw [substNumSO_s0]
    have h0 := v1_s0_1 (Γ := [isCounterTableForm C₁ Z n₁, isCounterTableForm C₂ Z n₂])
      (d := (invS0 (.var xInd)).substNum xInd .zero) fun ρ σ hall => by
        have h1 := hall _ List.mem_cons_self
        have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [satSigmaB0_substNum]
        dsimp only [isCounterTableForm, invS0, tL, satSigmaB0] at h1 h2 ⊢
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          satSigmaB0_iff, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
          updateEnv_same, Bool.or_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢
        refine Or.inr fun j hj => ?_
        have a1 := h1.1 j hj
        have a2 := h2.1 j hj
        simp only [updateEnv_ne _ _ (by omega : xInd ≠ vj), updateEnv_same, Nat.zero_mul, Nat.zero_add]
        rw [a1, a2]
    rw [List.map_cons, List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hCT1)
        fun m => (List.mem_cons.mp m).elim (· ▸ hCT2) fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) h0
  have hstep : V1SOProof (substNumSO xInd (.var yInd) (.s0 (invS0 (.var xInd))) :: Γ)
      [substNumSO xInd (.add (.var yInd) .one) (.s0 (invS0 (.var xInd)))] := by
    rw [substNumSO_s0, substNumSO_s0]
    have h0 := v1_s0_1
      (Γ := [(invS0 (.var xInd)).substNum xInd (.var yInd), isCounterTableForm C₁ Z n₁, isCounterTableForm C₂ Z n₂])
      (d := (invS0 (.var xInd)).substNum xInd (.add (.var yInd) .one)) fun ρ σ hall => by
        simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
        obtain ⟨hp, h1, h2, _⟩ := hall
        rw [satSigmaB0_substNum] at hp ⊢
        dsimp only [isCounterTableForm, invS0, tL, satSigmaB0] at hp h1 h2 ⊢
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          satSigmaB0_iff, satSigmaB0_xorForm, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, updateEnv_same, Bool.or_eq_true,
          decide_eq_false_iff_not] at hp h1 h2 ⊢
        rcases Nat.lt_or_ge ((σ Z).length + 1) (ρ yInd + 1) with hgt | hle
        · left; omega
        · right; intro j hj
          have hylt : ρ yInd < (σ Z).length + 1 := by omega
          have hp' : ∀ j' < (σ Z).length + 1,
              OracleCircuit.lookup (σ C₁) (ρ yInd * ((σ Z).length + 1) + j') =
                OracleCircuit.lookup (σ C₂) (ρ yInd * ((σ Z).length + 1) + j') := fun j' hj' => by
            rcases hp with hnot | hok
            · exfalso; apply hnot; exact Nat.le_of_lt hylt
            · have hjv := hok j' hj'
              rwa [updateEnv_ne _ _ (by omega : xInd ≠ vj), updateEnv_same] at hjv
          have s1 := h1.2 (ρ yInd) hylt j hj
          have s2 := h2.2 (ρ yInd) hylt j hj
          rw [updateEnv_ne _ _ (by omega : n₁ ≠ n₁ + 1), updateEnv_same] at s1
          rw [updateEnv_ne _ _ (by omega : n₂ ≠ n₂ + 1), updateEnv_same] at s2
          rw [updateEnv_ne _ _ (by omega : xInd ≠ vj), updateEnv_same]
          have h1eq : OracleCircuit.lookup (σ C₁) ((ρ yInd + 1) * ((σ Z).length + 1) + j) =
              xor (OracleCircuit.lookup (σ C₁) (ρ yInd * ((σ Z).length + 1) + j))
                ((List.range j).all fun k => OracleCircuit.lookup (σ C₁) (ρ yInd * ((σ Z).length + 1) + k)) := by
            refine s1.trans (congrArg (xor _) (congrArg (List.all _) (funext fun k => ?_)))
            rw [updateEnv_ne _ _ (by omega : n₁ ≠ n₁ + 2), updateEnv_ne _ _ (by omega : n₁ ≠ n₁ + 1),
              updateEnv_same]
          have h2eq : OracleCircuit.lookup (σ C₂) ((ρ yInd + 1) * ((σ Z).length + 1) + j) =
              xor (OracleCircuit.lookup (σ C₂) (ρ yInd * ((σ Z).length + 1) + j))
                ((List.range j).all fun k => OracleCircuit.lookup (σ C₂) (ρ yInd * ((σ Z).length + 1) + k)) := by
            refine s2.trans (congrArg (xor _) (congrArg (List.all _) (funext fun k => ?_)))
            rw [updateEnv_ne _ _ (by omega : n₂ ≠ n₂ + 2), updateEnv_ne _ _ (by omega : n₂ ≠ n₂ + 1),
              updateEnv_same]
          rw [h1eq, h2eq, hp' j hj]; congr 1
          apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range]
          constructor
          · intro h k hk; exact (hp' k (Nat.lt_trans hk hj)) ▸ h k hk
          · intro h k hk; exact (hp' k (Nat.lt_trans hk hj)).symm ▸ h k hk
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
        rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.tail _ hCT1
        rcases List.mem_cons.mp m2 with rfl | m0; · exact List.Mem.tail _ hCT2
        exact False.elim (List.not_mem_nil m0))
      (fun _ m => m) h0
  have hind := V1SOProof.indSigma11b (Γ := Γ) (Δ := []) xInd yInd (.var y₁) (.s0 (invS0 (.var xInd)))
    rfl rfl
    ⟨by dsimp only [invS0, maxNumVarSO, SigmaB0Form.maxVar]
        rw [maxVar_iff_eq]
        dsimp only [tL, SigmaB0Form.maxVar, NumTerm.maxVar]; omega,
     fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hx_G (by omega)),
     fun _ m => False.elim (List.not_mem_nil m)⟩
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hbase)
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hstep)
  refine v1_cut1L (substNumSO xInd (.var y₁) (.s0 (invS0 (.var xInd))))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hind) ?_
  rw [substNumSO_s0]
  have hfin := v1_s0_1
    (Γ := [(invS0 (.var xInd)).substNum xInd (.var y₁), .le (.var y₁) tL, .eq (.var y₁) (.var y₂),
      .eq (.len X₁) tL, .bAll n₁ tL (.iff (.mem (.var n₁) X₁) (.mem (.add (.mul (.var y₁) tL) (.var n₁)) C₁)),
      .eq (.len X₂) tL, .bAll n₂ tL (.iff (.mem (.var n₂) X₂) (.mem (.add (.mul (.var y₂) tL) (.var n₂)) C₂))])
    (d := binEqForm X₁ X₂ vj) fun ρ σ hall => by
      simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies] at hall
      obtain ⟨hinv, hle, heq, hl1, hr1, hl2, hr2, _⟩ := hall
      rw [satSigmaB0_substNum] at hinv
      dsimp only [tL, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hle heq hl1 hl2
      have hle' : ρ y₁ ≤ (σ Z).length + 1 := of_decide_eq_true hle
      have heq' : ρ y₁ = ρ y₂ := of_decide_eq_true heq
      have hl1' : (σ X₁).length = (σ Z).length + 1 := of_decide_eq_true hl1
      have hl2' : (σ X₂).length = (σ Z).length + 1 := of_decide_eq_true hl2
      rw [sat_binEqForm, decide_eq_true_eq]
      dsimp only [invS0, tL, satSigmaB0] at hinv hr1 hr2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
        updateEnv_same] at hinv hr1 hr2
      have hagree : ∀ j < (σ Z).length + 1,
          OracleCircuit.lookup (σ C₁) (ρ y₁ * ((σ Z).length + 1) + j) =
            OracleCircuit.lookup (σ C₂) (ρ y₁ * ((σ Z).length + 1) + j) := fun j hj => by
        rcases hinv with hnot | hok
        · exact absurd hle' hnot
        · have hjv := hok j hj
          rwa [updateEnv_ne _ _ (by omega : xInd ≠ vj), updateEnv_same] at hjv
      apply Nat.eq_of_testBit_eq; intro q
      rw [testBit_binWordToNat, testBit_binWordToNat]
      rcases Nat.lt_or_ge q ((σ Z).length + 1) with hq | hq
      · have a1 := hr1 q hq
        have a2 := hr2 q hq
        rw [updateEnv_ne _ _ hn1] at a1
        rw [updateEnv_ne _ _ hn2] at a2
        rw [a1, a2, ← heq']; exact hagree q hq
      · unfold OracleCircuit.lookup
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil] at hfin
  exact .weaken (fun _ mg => by
      rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.head _
      rcases List.mem_cons.mp m1 with rfl | m2; · exact List.Mem.tail _ hLe
      rcases List.mem_cons.mp m2 with rfl | m3; · exact List.Mem.tail _ hEq
      rcases List.mem_cons.mp m3 with rfl | m4; · exact List.Mem.tail _ hX1
      rcases List.mem_cons.mp m4 with rfl | m5; · exact List.Mem.tail _ hRow1
      rcases List.mem_cons.mp m5 with rfl | m6; · exact List.Mem.tail _ hX2
      rcases List.mem_cons.mp m6 with rfl | m0; · exact List.Mem.tail _ hRow2
      exact False.elim (List.not_mem_nil m0))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hfin

/-- Constructive introduction rule for `bindNumToBinForm` in `V¹` (`V1SOProof`). -/
theorem v1_bindNumToBin_exists (yVar Z C Xnew nBase : Nat) (body : SOForm)
    {Γ Δ : List SOForm} (hnb : 0 < nBase) (hZC : Z ≠ C) (hZX : Z ≠ Xnew) (hCX : C ≠ Xnew)
    (hbody : ∀ Cw Xw, Z < Cw → Cw < Xw → hasBoundStrSO Cw body = false → hasBoundStrSO Xw body = false →
      V1SOProof
        (.s0 (.eq (.len Xw) (.add (.len Z) .one)) ::
          .s0 (.bAll nBase (.add (.len Z) .one)
            (.iff (.mem (.var nBase) Xw) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) Cw))) ::
          .s0 (.eq (.len Cw) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ::
          .s0 (isCounterTableForm Cw Z nBase) :: Γ)
        (renameFreeStrSO Xnew Xw (renameFreeStrSO C Cw body) :: Δ)) :
    V1SOProof Γ (bindNumToBinForm yVar Z C Xnew nBase body :: Δ) := by
  let tL := NumTerm.add (.len Z) .one
  let tLen := NumTerm.mul (.add tL .one) tL
  obtain ⟨flC, hC_Z, hC_C, hC_X, hC_body, hC_G, hC_D⟩ :=
    exists_gt6 Z C Xnew (maxStrVarSO body) (maxStrList Γ) (maxStrList Δ)
  refine .cut (.exStr flC tLen (.s0 (isCounterTableForm flC Z nBase)))
    (v1_counterTable_exists Z flC nBase (Nat.ne_of_lt hC_Z)) ?_
  refine v1_exStrL_any flC fun Cw hCw _ => ?_
  have hCw_Z : Z < Cw := Nat.lt_trans hC_Z hCw
  have hCw_X : Xnew < Cw := Nat.lt_trans hC_X hCw
  have hCw_body : maxStrVarSO body < Cw := Nat.lt_trans hC_body hCw
  rw [renameFreeStrSO_s0]
  have hct_clean : V1SOProof
      (.s0 (.eq (.len Cw) tLen) :: .s0 (renameStrS0 flC Cw (isCounterTableForm flC Z nBase)) :: Γ)
      [.s0 (isCounterTableForm Cw Z nBase)] := by
    have h0 := v1_s0_1 (Γ := [renameStrS0 flC Cw (isCounterTableForm flC Z nBase)])
      (d := isCounterTableForm Cw Z nBase) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_renameStrS0'] at h
        dsimp only [isCounterTableForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          satSigmaB0_iff, satSigmaB0_xorForm, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
          updateEnv_ne _ _ (Nat.ne_of_lt hC_Z), updateEnv_same] at h ⊢
        exact h
    rw [List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) h0
  refine .cut (.s0 (isCounterTableForm Cw Z nBase))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hct_clean) ?_
  let Γ_c := .s0 (isCounterTableForm Cw Z nBase) :: .s0 (.eq (.len Cw) tLen) ::
    .s0 (renameStrS0 flC Cw (isCounterTableForm flC Z nBase)) :: Γ
  obtain ⟨flX, hX_Cw, hX_C, hX_X, hX_body, hX_G, hX_D⟩ :=
    exists_gt6 Cw C Xnew (maxStrVarSO body) (maxStrList Γ_c) (maxStrList Δ)
  let rowF : SigmaB0Form := .mem (.add (.mul (.var yVar) tL) (.var nBase)) Cw
  refine .cut (.exStr flX tL (.s0 (.bAll nBase tL (.iff (.mem (.var nBase) flX) rowF))))
    (.compR flX nBase tL rowF
      (by dsimp [tL, NumTerm.hasStrVar]; rw [decide_eq_false (Nat.ne_of_lt (Nat.lt_trans hCw_Z hX_Cw))]; rfl)
      (by dsimp [rowF, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, tL]
          rw [decide_eq_false (Nat.ne_of_lt (Nat.lt_trans hCw_Z hX_Cw)),
            decide_eq_false (Nat.ne_of_lt hX_Cw)]; rfl)
      (by dsimp [tL, NumTerm.maxVar]; exact hnb)) ?_
  refine v1_exStrL_any flX fun Xw hXw _ => ?_
  have hXw_Cw : Cw < Xw := Nat.lt_trans hX_Cw hXw
  have hXw_C : C < Xw := Nat.lt_trans hX_C hXw
  have hXw_body : maxStrVarSO body < Xw := Nat.lt_trans hX_body hXw
  rw [renameFreeStrSO_s0]
  have hrow_clean : V1SOProof
      (.s0 (.eq (.len Xw) tL) ::
        .s0 (renameStrS0 flX Xw (.bAll nBase tL (.iff (.mem (.var nBase) flX) rowF))) :: Γ_c)
      [.s0 (.bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF))] := by
    have h0 := v1_s0_1 (Γ := [renameStrS0 flX Xw (.bAll nBase tL (.iff (.mem (.var nBase) flX) rowF))])
      (d := .bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF)) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_renameStrS0'] at h
        dsimp only [rowF, tL, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen,
          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hCw_Z hX_Cw)),
          updateEnv_ne _ _ (Nat.ne_of_lt hX_Cw), updateEnv_same] at h ⊢
        exact h
    rw [List.map_cons, List.map_nil] at h0
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ m => m) h0
  refine .cut (.s0 (.bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF)))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hrow_clean) ?_
  have hCw_bs : hasBoundStrSO Cw body = false := (soForm_freshStr_of_gt hCw_body).2
  have hXw_bs : hasBoundStrSO Xw body = false := (soForm_freshStr_of_gt hXw_body).2
  have hb : V1SOProof
      (.s0 (.bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF)) ::
        .s0 (.eq (.len Xw) tL) ::
        .s0 (renameStrS0 flX Xw (.bAll nBase tL (.iff (.mem (.var nBase) flX) rowF))) :: Γ_c)
      (renameFreeStrSO Xnew Xw (renameFreeStrSO C Cw body) :: Δ) :=
    .weaken (fun _ mg => by
        rcases List.mem_cons.mp mg with rfl | m1; · exact List.Mem.tail _ List.mem_cons_self
        rcases List.mem_cons.mp m1 with rfl | m2; · exact List.mem_cons_self
        rcases List.mem_cons.mp m2 with rfl | m3
        · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
        rcases List.mem_cons.mp m3 with rfl | m4
        · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
        exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ m4))))))
      (fun _ m => m) (hbody Cw Xw hCw_Z hXw_Cw hCw_bs hXw_bs)
  dsimp only [bindNumToBinForm]
  refine .exStrR Cw ?_
    (.ax (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) List.mem_cons_self) ?_
  · simp only [hasBoundStrSO, Bool.false_or, Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (Nat.ne_of_lt hCw_X), hCw_bs⟩
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_exStr_ne hCX.symm]
  refine .andR (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ .tail _ (.tail _ (.tail _ List.mem_cons_self)))
      fun m0 => False.elim (List.not_mem_nil m0))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0))
    (v1_s0_1 (Γ := [isCounterTableForm Cw Z nBase]) (d := renameStrS0 C Cw (isCounterTableForm C Z nBase))
      fun ρ σ hall => by
        have h := hall _ List.mem_cons_self; rw [satSigmaB0_renameStrS0']
        dsimp only [isCounterTableForm, satSigmaB0] at h ⊢
        simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          satSigmaB0_iff, satSigmaB0_xorForm, satSigmaB0, beq_iff_eq, NumTerm.eval, NumTerm.evalLen,
          updateEnv_ne _ _ hZC, updateEnv_same] at h ⊢
        exact h)) ?_
  rw [renameStrTerm_unused _ (by dsimp [tL, NumTerm.hasStrVar]; rw [decide_eq_false hZC]; rfl)]
  refine .exStrR Xw (hasBoundStrSO_renameFreeStrSO_ne (Nat.ne_of_gt hXw_Cw)
    (.and (.s0 (.bAll nBase tL (.iff (.mem (.var nBase) Xnew)
      (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C)))) body)
    (by dsimp [hasBoundStrSO]; exact hXw_bs))
    (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_s0]
  have hrow_s0 := v1_s0_1 (Γ := [.bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF)])
    (d := renameStrS0 Xnew Xw (renameStrS0 C Cw (.bAll nBase tL
      (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C)))))
    fun ρ σ hall => by
      have h := hall _ List.mem_cons_self
      rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0']
      dsimp only [rowF, tL, satSigmaB0] at h ⊢
      simp only [List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen,
        updateEnv_ne _ _ hZC, updateEnv_ne _ _ hZX, updateEnv_ne _ _ hCX.symm,
        updateEnv_ne _ _ (Nat.ne_of_gt hCw_X), updateEnv_same] at h ⊢
      exact h
  have hrow_and : V1SOProof
      (.s0 (.bAll nBase tL (.iff (.mem (.var nBase) Xw) rowF)) ::
        .s0 (.eq (.len Xw) tL) ::
        .s0 (renameStrS0 flX Xw (.bAll nBase tL (.iff (.mem (.var nBase) flX) rowF))) :: Γ_c)
      (renameFreeStrSO Xnew Xw (renameFreeStrSO C Cw (.s0 (.bAll nBase tL
          (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C))))) :: Δ) := by
    rw [renameFreeStrSO_s0, renameFreeStrSO_s0]
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hrow_s0
  exact .andR hrow_and hb

/-! ## Section 1C: Disjoint `pv1FuncEval` Witnesses, `Σ^B_0` Witness Extraction, & `PV₁` Substitution -/

private theorem renameStrTerm_powNumTerm' (Y Z : Nat) (t : NumTerm) :
    ∀ d : Nat, renameStrTerm Y Z (powNumTerm t d) = powNumTerm (renameStrTerm Y Z t) d
  | 0 => rfl
  | d + 1 => by
      dsimp only [powNumTerm, renameStrTerm]; rw [renameStrTerm_powNumTerm' Y Z t d]

private theorem renameStrTerm_natConst' (Y Z : Nat) : ∀ n : Nat,
    renameStrTerm Y Z (natConstNumTerm n) = natConstNumTerm n
  | 0 | 1 => rfl
  | n + 2 => by
      dsimp only [natConstNumTerm, renameStrTerm]
      have ih := renameStrTerm_natConst' Y Z (n + 1)
      dsimp only [natConstNumTerm] at ih ⊢
      rw [renameStrTerm] at *
      exact congrArg (NumTerm.add · .one) ih

private theorem renameStrTerm_polyBoundNumTerm' (Y Z : Nat) (p : PolyBound) (t : NumTerm) :
    renameStrTerm Y Z (polyBoundNumTerm p t) = polyBoundNumTerm p (renameStrTerm Y Z t) := by
  dsimp only [polyBoundNumTerm, renameStrTerm]
  rw [renameStrTerm_natConst', renameStrTerm_powNumTerm']
  rfl

private theorem renameStrTerm_sumInputLens' (Y Z : Nat) :
    ∀ {k : Nat} (iv : Fin k → Nat),
      renameStrTerm Y Z (sumInputLens iv) = sumInputLens (fun i => if iv i = Y then Z else iv i)
  | 0, _ => rfl
  | k + 1, iv => by
      dsimp only [sumInputLens, renameStrTerm]
      rw [renameStrTerm_sumInputLens' Y Z (fun j : Fin k => iv j.succ)]

/-- Disjoint-output wrapper for `v1_pv1FuncEval_exists`, permitting `outVar < sBase` as well as
`sBase + pv1StrSpan f ≤ outVar`. -/
theorem v1_pv1FuncEval_exists_disjoint {k : Nat} (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase : Nat) {Γ Δ : List SOForm}
    (hp : 0 < nBase)
    (hIn : ∀ i, inVars i < sBase ∨ sBase + pv1StrSpan f ≤ inVars i)
    (ho : outVar < sBase ∨ sBase + pv1StrSpan f ≤ outVar)
    (ho_in : ∀ i, outVar ≠ inVars i) :
    V1SOProof Γ
      (.exStr outVar (polyBoundNumTerm (lenPoly f) (sumInputLens inVars))
        (pv1FuncEval f inVars outVar nBase sBase) :: Δ) := by
  rcases ho with hlt | hge
  · let tL := polyBoundNumTerm (lenPoly f) (sumInputLens inVars)
    let Wbig := max (sBase + pv1StrSpan f) (finMaxNat inVars) + 1
    have hw_ex : V1SOProof Γ [(.exStr Wbig tL (pv1FuncEval f inVars Wbig nBase sBase))] :=
      v1_pv1FuncEval_exists f inVars Wbig nBase sBase hp hIn (by omega)
        (fun i => by have := le_finMaxNat inVars i; omega)
    refine .cut (.exStr Wbig tL (pv1FuncEval f inVars Wbig nBase sBase))
      (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hw_ex) ?_
    let fl := max (maxStrVarSO (pv1FuncEval f inVars outVar nBase sBase))
      (max (sBase + pv1StrSpan f) (finMaxNat inVars))
    refine v1_exStrL_any fl fun Zw hZw _ => ?_
    have hin_wb : (fun j => if inVars j = Wbig then Zw else inVars j) = inVars :=
      funext fun j => by
        have := le_finMaxNat inVars j
        simp only [show inVars j ≠ Wbig by omega, ↓reduceIte]
    have hin_ov : (fun j => if inVars j = outVar then Zw else inVars j) = inVars :=
      funext fun j => by simp only [(ho_in j).symm, ↓reduceIte]
    rw [renameFreeStrSO_pv1FuncEval Wbig Zw f inVars Wbig nBase sBase (Or.inr (by omega)), hin_wb]
    simp only [↓reduceIte]
    refine .exStrR Zw (soForm_freshStr_of_gt (by omega :
        maxStrVarSO (pv1FuncEval f inVars outVar nBase sBase) < Zw)).2
      (.ax List.mem_cons_self List.mem_cons_self) ?_
    rw [renameFreeStrSO_pv1FuncEval outVar Zw f inVars outVar nBase sBase (Or.inl hlt), hin_ov]
    simp only [↓reduceIte]
    exact .ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self
  · exact v1_pv1FuncEval_exists f inVars outVar nBase sBase hp hIn hge ho_in

private theorem evalLen_substNum_unused' {x : Nat} {s t : NumTerm} (h : t.maxVar < x)
    (ρ : Nat → Nat) (L : Nat → Nat) : (t.substNum x s).evalLen ρ L = t.evalLen ρ L := by
  rw [substNumTerm_unused h]

private theorem substNumSO_bEx_ne' {x y : Nat} (hne : y ≠ x) (s b : NumTerm) (φ : SOForm) :
    substNumSO x s (.bEx y b φ) = .bEx y (b.substNum x s) (substNumSO x s φ) := by
  dsimp only [substNumSO]; simp only [hne, ↓reduceIte]

/-- Internal `Σ^B_0` bounded-existential extraction: `.s0 (.bEx x b θ) ⊢ .bEx x b (.s0 θ)` inside
`V1SOProof` via `indSigma11b`. -/
theorem v1_s0_bEx_to_so {Γ Δ : List SOForm} (x : Nat) (b : NumTerm) (θ : SigmaB0Form) :
    V1SOProof Γ (.s0 (.bEx x b θ) :: Δ) → V1SOProof Γ (.bEx x b (.s0 θ) :: Δ) := by
  intro hroot
  let z := max x (max b.maxVar θ.maxVar) + 1
  let θz := θ.substNum x (.var z)
  obtain ⟨xInd, hx_z, hx_thz, hx_G, hx_D⟩ :=
    exists_gt4 z θz.maxVar (maxNumList Γ) (maxNumList Δ)
  let yInd := xInd + 1
  let inv : SOForm := .or (.s0 (.neg (.bEx z (.var xInd) θz))) (.bEx z (.var xInd) (.s0 θz))
  have hinv_sig : IsSigma11b inv = true := rfl
  have hinv_cap : noCaptureSubstSO xInd b inv = true := by
    dsimp only [inv, noCaptureSubstSO]
    simp only [show z ≠ xInd by omega, ↓reduceIte, Bool.true_and, Bool.and_true, Bool.not_eq_true']
    exact hasNumVarTerm_false_of_gt (by omega : b.maxVar < z)
  have hinv_y : maxNumVarSO inv < yInd := by
    dsimp only [inv, maxNumVarSO, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hbase : V1SOProof Γ [substNumSO xInd .zero inv] := by
    dsimp only [inv]; rw [substNumSO_or, substNumSO_s0, substNumSO_bEx_ne' (by omega)]
    refine .orR (.weaken (fun _ mg => False.elim (List.not_mem_nil mg))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (v1_s0_1 (Γ := []) (d := (SigmaB0Form.neg (.bEx z (.var xInd) θz)).substNum xInd .zero) fun ρ σ _ => by
        rw [satSigmaB0_substNum]; dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same]; rfl))
  have hs0_un : ∀ (s : NumTerm) (ρ : Nat → Nat) (σ : Nat → List Bool),
      satSigmaB0 ρ σ (θz.substNum xInd s) = satSigmaB0 ρ σ θz := fun s ρ σ => by
    rw [satSigmaB0_substNum]
    exact satSigmaB0_congr_env σ θz _ ρ fun u hu => updateEnv_ne _ _ (by omega : u ≠ xInd)
  have hstep : V1SOProof (substNumSO xInd (.var yInd) inv :: Γ)
      [substNumSO xInd (.add (.var yInd) .one) inv] := by
    dsimp only [inv]
    rw [substNumSO_or, substNumSO_or, substNumSO_s0, substNumSO_s0,
      substNumSO_bEx_ne' (by omega), substNumSO_bEx_ne' (by omega),
      substNumSO_s0, substNumSO_s0]
    dsimp only [NumTerm.substNum]; simp only [↓reduceIte]
    refine .orL ?_ ?_
    · have hdec : V1SOProof [] [.s0 (θz.substNum z (.var yInd)), .s0 (.neg (θz.substNum z (.var yInd)))] := by
        have h0 := v1_s0_valid ([] : List SigmaB0Form)
          [θz.substNum z (.var yInd), .neg (θz.substNum z (.var yInd))] fun ρ σ _ => by
            cases hth : satSigmaB0 ρ σ (θz.substNum z (.var yInd)) with
            | true => exact ⟨_, List.mem_cons_self, hth⟩
            | false =>
                refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
                dsimp only [satSigmaB0]; rw [hth]; rfl
        rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil] at h0; exact h0
      refine v1_cut1L (.or (.s0 (θz.substNum z (.var yInd))) (.s0 (.neg (θz.substNum z (.var yInd)))))
        (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) (.orR hdec)) ?_
      refine .orL (.orR ?_) (.orR ?_)
      · refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
            (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) ?_
        refine .bExR (.var yInd) rfl
          (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
            (v1_s0_1 (Γ := []) (d := .lt (.var yInd) (.add (.var yInd) .one)) fun ρ _ _ => by
              dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen]
              exact decide_eq_true (Nat.lt_succ_self _))) ?_
        rw [substNumSO_s0]
        refine v1_wL1 (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ md => (List.mem_cons.mp md).elim
            (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
          (v1_s0_1 (Γ := [θz.substNum z (.var yInd)])
            (d := (θz.substNum xInd (.add (.var yInd) .one)).substNum z (.var yInd)) fun ρ σ hall => by
              have h := hall _ List.mem_cons_self
              rw [satSigmaB0_substNum] at h ⊢; dsimp only [NumTerm.eval] at h ⊢
              rw [hs0_un]; exact h)) List.mem_cons_self
      · refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) ?_
        have hs0 := v1_s0_1 (Γ := [.neg (θz.substNum z (.var yInd)),
            (SigmaB0Form.neg (.bEx z (.var xInd) θz)).substNum xInd (.var yInd)])
          (d := (SigmaB0Form.neg (.bEx z (.var xInd) θz)).substNum xInd (.add (.var yInd) .one)) fun ρ σ hall => by
            have h1 := hall _ List.mem_cons_self
            have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [satSigmaB0] at h1
            rw [Bool.not_eq_true'] at h1
            rw [satSigmaB0_substNum] at h1 h2 ⊢
            dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h1 h2 ⊢
            simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, updateEnv_same] at h2 ⊢
            intro w hw hpos
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
            · apply h2 w hlt
              rw [← hpos]
              exact satSigmaB0_congr_env σ θz _ _ fun u hu => by
                rcases Decidable.em (u = z) with rfl | huz
                · simp only [updateEnv_same]
                · simp only [updateEnv_ne _ _ huz, updateEnv_ne _ _ (by omega : u ≠ xInd)]
            · have h1' : satSigmaB0 (updateEnv ρ z (ρ yInd)) σ θz = true := by
                rw [← hpos]
                exact satSigmaB0_congr_env σ θz _ _ fun u hu => by
                  rcases Decidable.em (u = z) with rfl | huz
                  · simp only [updateEnv_same]
                  · simp only [updateEnv_ne _ _ huz, updateEnv_ne _ _ (by omega : u ≠ xInd)]
              rw [h1'] at h1; exact Bool.noConfusion h1
        rw [List.map_cons, List.map_cons, List.map_nil] at hs0
        exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hs0
    · refine .orR (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
          (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) ?_)
      refine v1_bExL_any (max xInd (max (θz.substNum xInd (.var yInd)).maxVar (max (maxNumList Γ) yInd)))
        fun w hw _ => ?_
      refine .bExR (.var w) rfl ?_ ?_
      · exact v1_wL1 (v1_s0_1 (Γ := [.lt (.var w) (.var yInd)])
          (d := .lt (.var w) (.add (.var yInd) .one)) fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h ⊢
            exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h))) List.mem_cons_self
      · rw [substNumSO_s0]
        refine v1_wL1 (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ md => (List.mem_cons.mp md).elim
            (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
          (v1_s0_1 (Γ := [(θz.substNum xInd (.var yInd)).substNum z (.var w)])
            (d := (θz.substNum xInd (.add (.var yInd) .one)).substNum z (.var w)) fun ρ σ hall => by
              have h := hall _ List.mem_cons_self
              rw [satSigmaB0_substNum, satSigmaB0_substNum] at h ⊢
              dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
              rw [← h]
              refine satSigmaB0_congr_env σ θz _ _ fun u hu => ?_
              rcases Decidable.em (u = z) with rfl | huz
              · simp only [updateEnv_ne _ _ (by omega : z ≠ xInd), updateEnv_same]
              · simp only [updateEnv_ne _ _ (by omega : u ≠ xInd), updateEnv_ne _ _ huz]))
          (List.Mem.tail _ List.mem_cons_self)
  have hind := V1SOProof.indSigma11b (Γ := Γ) (Δ := Δ) xInd yInd b inv
    hinv_sig hinv_cap
    ⟨hinv_y, fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hx_G (by omega)),
      fun _ m => Nat.lt_of_le_of_lt (maxNumVarSO_le_maxNumList m) (Nat.lt_trans hx_D (by omega))⟩
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hbase)
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m0 => False.elim (List.not_mem_nil m0)) hstep)
  have hdisj : V1SOProof Γ (.s0 (.neg (.bEx z b θz)) :: .bEx z b (.s0 θz) :: Δ) := by
    dsimp only [inv] at hind
    rw [substNumSO_or, substNumSO_s0, substNumSO_bEx_ne' (by omega),
      substNumSO_s0] at hind
    dsimp only [NumTerm.substNum] at hind; simp only [↓reduceIte] at hind
    refine .cut (.or (.s0 ((SigmaB0Form.neg (.bEx z (.var xInd) θz)).substNum xInd b))
        (.bEx z b (.s0 (θz.substNum xInd b))))
      (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) hind) ?_
    refine .orL ?_ ?_
    · refine .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_s0_1 (Γ := [(SigmaB0Form.neg (.bEx z (.var xInd) θz)).substNum xInd b])
          (d := .neg (.bEx z b θz)) fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [satSigmaB0_substNum] at h
            dsimp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at h ⊢
            simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, updateEnv_same] at h ⊢
            intro w hw hsat
            apply h w hw
            rw [← hsat]
            exact satSigmaB0_congr_env σ θz _ _ fun u hu => by
              rcases Decidable.em (u = z) with rfl | huz
              · simp only [updateEnv_same]
              · simp only [updateEnv_ne _ _ huz, updateEnv_ne _ _ (by omega : u ≠ xInd)])
    · refine .weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim
          (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) ?_
      refine v1_bExL_any (max z θz.maxVar) fun w hw _ => ?_
      refine .bExR (.var w) rfl
        (.ax List.mem_cons_self List.mem_cons_self) ?_
      rw [substNumSO_s0, substNumSO_s0]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (v1_s0_1 (Γ := [(θz.substNum xInd b).substNum z (.var w)]) (d := θz.substNum z (.var w))
          fun ρ σ hall => by
            have h := hall _ List.mem_cons_self
            rw [satSigmaB0_substNum, satSigmaB0_substNum] at h
            rw [satSigmaB0_substNum]
            dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
            rw [← h]
            exact satSigmaB0_congr_env σ θz _ _ fun u hu => by
              rcases Decidable.em (u = z) with rfl | huz
              · simp only [updateEnv_ne _ _ (by omega : z ≠ xInd), updateEnv_same]
              · simp only [updateEnv_ne _ _ (by omega : u ≠ xInd), updateEnv_ne _ _ huz])
  have hfalse_ex : V1SOProof [.s0 (.neg (.bEx z b θz)), .s0 (.bEx x b θ)] [.s0 (.const false)] := by
    have h0 := v1_s0_1 (Γ := [.neg (.bEx z b θz), .bEx x b θ]) (d := .const false) fun ρ σ hall => by
      have h1 := hall _ List.mem_cons_self
      have h2 := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only [satSigmaB0] at h1 h2
      rw [Bool.not_eq_true', List.any_eq_false] at h1
      obtain ⟨v, hv, hsat⟩ := List.any_eq_true.mp h2
      have hv' := h1 v hv
      dsimp only [θz] at hv'
      rw [satSigmaB0_substNum] at hv'
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hv'
      have hcongr : satSigmaB0 (updateEnv (updateEnv ρ z v) x (updateEnv ρ z v z)) σ θ =
          satSigmaB0 (updateEnv ρ x v) σ θ := by
        rw [updateEnv_same]
        exact satSigmaB0_congr_env σ θ _ _ fun u hu => by
          rcases Decidable.em (u = x) with rfl | hux
          · rw [updateEnv_same, updateEnv_same]
          · have huz : u ≠ z := by omega
            simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ huz]
      rw [hcongr, hsat] at hv'; exact False.elim (hv' rfl)
    rw [List.map_cons, List.map_cons, List.map_nil] at h0; exact h0
  have hcut_ex : V1SOProof (.s0 (.bEx x b θ) :: Γ) (.bEx z b (.s0 θz) :: Δ) :=
    .cut (.s0 (.neg (.bEx z b θz)))
      (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ md => (List.mem_cons.mp md).elim
        (· ▸ List.mem_cons_self)
        fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m' => List.Mem.tail _ (List.Mem.tail _ m')) hdisj)
      (.cut (.or (.s0 (.const false)) (.bEx z b (.s0 θz)))
        (.orR (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m => (List.mem_cons.mp m).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
              fun m0 => False.elim (List.not_mem_nil m0))
          (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hfalse_ex))
        (.orL (v1_wL1 (.weaken (fun _ m => m) (fun _ md => False.elim (List.not_mem_nil md))
            (v1_s0_0 (Γ := [.const false]) fun _ _ h => Bool.noConfusion (h _ List.mem_cons_self)))
            List.mem_cons_self)
          (.ax List.mem_cons_self List.mem_cons_self)))
  have hconv : V1SOProof (.bEx z b (.s0 θz) :: Γ) (.bEx x b (.s0 θ) :: Δ) := by
    refine v1_bExL_any (max z θ.maxVar) (fun w hw _ => ?_)
    refine .bExR (.var w) rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
    rw [substNumSO_s0, substNumSO_s0]
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0))
      (v1_s0_1 (Γ := [θz.substNum z (.var w)]) (d := θ.substNum x (.var w)) fun ρ σ hall => by
        have h := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum] at h; rw [satSigmaB0_substNum]
        dsimp only [θz] at h; rw [satSigmaB0_substNum] at h
        dsimp only [NumTerm.eval, NumTerm.evalLen] at h ⊢
        rw [← h]
        refine satSigmaB0_congr_env σ θ _ _ fun u hu => ?_
        rcases Decidable.em (u = x) with rfl | hux
        · rw [updateEnv_same, updateEnv_same, updateEnv_same]
        · have huz : u ≠ z := by omega
          simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ huz])
  exact .cut (.s0 (.bEx x b θ))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hroot)
    (.cut (.bEx z b (.s0 θz))
      (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m => List.Mem.tail _ (List.Mem.tail _ m)) hcut_ex)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m => List.Mem.tail _ (List.Mem.tail _ m)) (fun _ m => m) hconv))

/-- Constructive introduction of `bindPV1Term t sMap Z nBase sNext body` in `V¹` (`V1SOProof`) when
`sMap` is disjoint from `[sNext, sNext + pv1StrSpan t.toFunc)` and `Z < sNext`. -/
theorem v1_bindPV1Term_exists {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z nBase sNext : Nat) (body : SOForm) {Γ Δ : List SOForm}
    (hp : 0 < nBase) (hsMap : ∀ i, sMap i < sNext ∨ sNext + pv1StrSpan t.toFunc ≤ sMap i)
    (hZ : Z < sNext) (hZs : ∀ i, Z ≠ sMap i)
    (hbody : ∀ W : Nat, max sNext (maxStrVarSO body) < W →
      V1SOProof (pv1FuncEval t.toFunc sMap W nBase sNext ::
        .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) :: Γ)
        (renameFreeStrSO Z W body :: Δ)) :
    V1SOProof Γ (bindPV1Term t sMap Z nBase sNext body :: Δ) := by
  let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  have hex : V1SOProof Γ (.exStr Z tL (pv1FuncEval t.toFunc sMap Z nBase sNext) :: Δ) :=
    v1_pv1FuncEval_exists_disjoint t.toFunc sMap Z nBase sNext hp hsMap (Or.inl hZ) hZs
  refine .cut (.exStr Z tL (pv1FuncEval t.toFunc sMap Z nBase sNext))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hex) ?_
  let fl := max sNext (max (maxStrVarSO (pv1FuncEval t.toFunc sMap Z nBase sNext))
    (max (maxStrVarSO body) (max (maxStrList Γ) (maxStrList Δ))))
  refine v1_exStrL_any fl fun W hW _ => ?_
  have hinW : (fun j => if sMap j = Z then W else sMap j) = sMap :=
    funext fun j => by simp only [(hZs j).symm, ↓reduceIte]
  rw [renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  dsimp only [bindPV1Term]
  refine .exStrR W (soForm_freshStr_of_gt (by dsimp only [maxStrVarSO]; omega)).2
    (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  exact .andR (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
        fun m' => List.Mem.tail _ (List.Mem.tail _ m')) (fun _ m => m)
      (hbody W (by omega)))

/-- Constructive elimination of `bindPV1Term t sMap Z nBase sNext body` in `V¹` (`V1SOProof`). -/
theorem v1_bindPV1Term_elim {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z nBase sNext : Nat) (body : SOForm) {Γ Δ : List SOForm}
    (hZ : Z < sNext) (hZs : ∀ i, Z ≠ sMap i)
    (hbody : ∀ W : Nat, sNext < W → maxStrVarSO body < W →
      V1SOProof (pv1FuncEval t.toFunc sMap W nBase sNext ::
        renameFreeStrSO Z W body ::
        .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) :: Γ) Δ) :
    V1SOProof (bindPV1Term t sMap Z nBase sNext body :: Γ) Δ := by
  dsimp only [bindPV1Term]
  refine v1_exStrL_any sNext fun W hW hmax => ?_
  have hmax_body : maxStrVarSO body < W := by dsimp only [maxStrVarSO] at hmax; omega
  have hinW : (fun j => if sMap j = Z then W else sMap j) = sMap :=
    funext fun j => by simp only [(hZs j).symm, ↓reduceIte]
  rw [renameFreeStrSO_and, renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  exact v1_wSwapL (.andL (v1_wSwapL (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
      (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
        fun m2 => List.Mem.tail _ (List.Mem.tail _ m2))
    (fun _ m => m) (hbody W hW hmax_body))))

/-- Floor-parameterized constructive elimination of `bindPV1Term` in `V¹` (`V1SOProof`). -/
theorem v1_bindPV1Term_elim_any {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z nBase sNext floor : Nat) (body : SOForm) {Γ Δ : List SOForm}
    (hZ : Z < sNext) (hZs : ∀ i, Z ≠ sMap i)
    (hbody : ∀ W : Nat, max sNext floor < W → maxStrVarSO body < W →
      V1SOProof (pv1FuncEval t.toFunc sMap W nBase sNext ::
        renameFreeStrSO Z W body ::
        .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) :: Γ) Δ) :
    V1SOProof (bindPV1Term t sMap Z nBase sNext body :: Γ) Δ := by
  dsimp only [bindPV1Term]
  refine v1_exStrL_any (max sNext floor) fun W hW hmax => ?_
  have hmax_body : maxStrVarSO body < W := by dsimp only [maxStrVarSO] at hmax; omega
  have hinW : (fun j => if sMap j = Z then W else sMap j) = sMap :=
    funext fun j => by simp only [(hZs j).symm, ↓reduceIte]
  rw [renameFreeStrSO_and, renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  exact v1_wSwapL (.andL (v1_wSwapL (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
      (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
      (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
        fun m2 => List.Mem.tail _ (List.Mem.tail _ m2))
    (fun _ m => m) (hbody W hW hmax_body))))

/-- Dropping an unused renaming of an absent free string variable is an identity on `SOForm`. -/
theorem renameFreeStrSO_unused {Y Z : Nat} :
    ∀ {φ : SOForm}, hasFreeStrSO Y φ = false → renameFreeStrSO Y Z φ = φ
  | .s0 θ, h => by
      dsimp only [hasFreeStrSO] at h
      dsimp only [renameFreeStrSO]; rw [renameStrS0_unused Y Z θ h]
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at h
      dsimp only [renameFreeStrSO]; rw [renameFreeStrSO_unused h.1, renameFreeStrSO_unused h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at h
      dsimp only [renameFreeStrSO]; rw [renameStrTerm_unused b h.1, renameFreeStrSO_unused h.2]
  | .exStr X b φ, h => by
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at h
      dsimp only [renameFreeStrSO]; rw [renameStrTerm_unused b h.1]
      rcases Decidable.em (X = Y) with rfl | hXY
      · simp only [↓reduceIte]
      · have hb : hasFreeStrSO Y φ = false := by simpa [hXY] using h.2
        simp only [hXY, ↓reduceIte]; rw [renameFreeStrSO_unused hb]
  | .allStr X b φ, h => by
      simp only [hasFreeStrSO, Bool.or_eq_false_iff] at h
      dsimp only [renameFreeStrSO]; rw [renameStrTerm_unused b h.1]
      rcases Decidable.em (X = Y) with rfl | hXY
      · simp only [↓reduceIte]
      · have hb : hasFreeStrSO Y φ = false := by simpa [hXY] using h.2
        simp only [hXY, ↓reduceIte]; rw [renameFreeStrSO_unused hb]

private theorem hasStrVar_polyBoundNumTerm' (p : PolyBound) {t : NumTerm} {Z : Nat}
    (ht : t.hasStrVar Z = false) : (polyBoundNumTerm p t).hasStrVar Z = false := by
  have hc : ∀ c, (natConstNumTerm c).hasStrVar Z = false := by
    intro c; induction c with | zero => rfl | succ _ ih => dsimp [natConstNumTerm, NumTerm.hasStrVar]; rw [ih]; rfl
  have hp : ∀ e u, u.hasStrVar Z = false → (powNumTerm u e).hasStrVar Z = false := by
    intro e; induction e with
    | zero => intro _ _; rfl
    | succ _ ih => intro u hu; dsimp [powNumTerm, NumTerm.hasStrVar]; rw [ih u hu, hu]; rfl
  dsimp [polyBoundNumTerm, NumTerm.hasStrVar]; rw [hc, hp _ _ (by dsimp [NumTerm.hasStrVar]; rw [ht]; rfl)]; rfl

private theorem hasStrVar_sumInputLens' {Z : Nat} : ∀ {k : Nat} (vs : Fin k → Nat),
    (∀ i, vs i ≠ Z) → (sumInputLens vs).hasStrVar Z = false
  | 0, _, _ => rfl
  | _ + 1, vs, h => by
      dsimp [sumInputLens, NumTerm.hasStrVar]
      rw [decide_eq_false (h 0), hasStrVar_sumInputLens' (fun j => vs j.succ) (fun j => h j.succ)]; rfl

private theorem hasNumVarTerm_polyBoundNumTerm' (p : PolyBound) {t : NumTerm} {x : Nat}
    (ht : hasNumVarTerm x t = false) : hasNumVarTerm x (polyBoundNumTerm p t) = false := by
  have hc : ∀ c, hasNumVarTerm x (natConstNumTerm c) = false := by
    intro c; induction c with
    | zero => rfl
    | succ _ ih => dsimp [natConstNumTerm, hasNumVarTerm]; rw [ih]; rfl
  have hp : ∀ e u, hasNumVarTerm x u = false → hasNumVarTerm x (powNumTerm u e) = false := by
    intro e; induction e with
    | zero => intro _ _; rfl
    | succ _ ih => intro u hu; dsimp [powNumTerm, hasNumVarTerm]; rw [ih u hu, hu]; rfl
  dsimp [polyBoundNumTerm, hasNumVarTerm]; rw [hc, hp _ _ (by dsimp [hasNumVarTerm]; rw [ht]; rfl)]; rfl

private theorem hasNumVarTerm_sumInputLens' {x : Nat} : ∀ {k : Nat} (vs : Fin k → Nat),
    hasNumVarTerm x (sumInputLens vs) = false
  | 0, _ => rfl
  | _ + 1, vs => by
      dsimp [sumInputLens, hasNumVarTerm]; rw [hasNumVarTerm_sumInputLens' (fun j => vs j.succ)]; rfl

private theorem v1_comp_diff_unique {k₁ k₂ m : Nat}
    (g : PV1Func false m) (hs₁ : Fin m → PV1Func false k₁) (hs₂ : Fin m → PV1Func false k₂)
    (in₁ : Fin k₁ → Nat) (in₂ : Fin k₂ → Nat) (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat)
    (Γ_eq : List SOForm)
    (hIn₁ : ∀ i, in₁ i < sB₁ ∨ sB₁ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))) ≤ in₁ i)
    (ho₁ : out₁ < sB₁ ∨ sB₁ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))) ≤ out₁)
    (hIn₂ : ∀ i, in₂ i < sB₂ ∨ sB₂ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))) ≤ in₂ i)
    (ho₂ : out₂ < sB₂ ∨ sB₂ + (m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))) ≤ out₂)
    (hhs : ∀ (i : Fin m) (Z₁ Z₂ : Nat),
      (Z₁ < sB₁ + m ∨ sB₁ + m + pv1StrSpan (hs₁ i) ≤ Z₁) →
      (Z₂ < sB₂ + m ∨ sB₂ + m + pv1StrSpan (hs₂ i) ≤ Z₂) →
      V1SOProof (pv1FuncEval (hs₁ i) in₁ Z₁ nB₁ (sB₁ + m) :: pv1FuncEval (hs₂ i) in₂ Z₂ nB₂ (sB₂ + m) :: Γ_eq)
        [.s0 (binEqForm Z₁ Z₂ vj)])
    (hg : ∀ (mid₁ mid₂ : Fin m → Nat),
      (∀ j, mid₁ j < sB₁ + m ∨ sB₁ + m + pv1StrSpan g ≤ mid₁ j) →
      (∀ j, mid₂ j < sB₂ + m ∨ sB₂ + m + pv1StrSpan g ≤ mid₂ j) →
      V1SOProof (pv1FuncEval g mid₁ out₁ nB₁ (sB₁ + m) :: pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m) ::
        (List.finRange m).map (fun j => .s0 (binEqForm (mid₁ j) (mid₂ j) vj)))
        [.s0 (binEqForm out₁ out₂ vj)]) :
    V1SOProof (pv1FuncEval (.comp g hs₁) in₁ out₁ nB₁ sB₁ :: pv1FuncEval (.comp g hs₂) in₂ out₂ nB₂ sB₂ :: Γ_eq)
      [.s0 (binEqForm out₁ out₂ vj)] := by
  dsimp only [pv1FuncEval]
  have hren_bc : ∀ {k : Nat} (hs : Fin m → PV1Func false k) (iv : Fin k → Nat) (ov nB sB : Nat)
      (rem idx W Z : Nat) (midVars : Fin m → Nat),
      rem + idx ≤ m → W < sB + idx → (∀ i, iv i ≠ W) → ov ≠ W →
      renameFreeStrSO W Z
        (bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
          (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
          (pv1FuncEval g midVars ov nB (sB + m)) sB rem idx) =
      bindCompArgs m (fun i V => pv1FuncEval (hs i) iv V nB (sB + m))
        (fun i => polyBoundNumTerm (lenPoly (hs i)) (sumInputLens iv))
        (pv1FuncEval g (fun j => if midVars j = W then Z else midVars j) ov nB (sB + m))
        sB rem idx := by
    intro k hs iv ov nB sB rem; induction rem with
    | zero =>
        intro idx W Z midVars _ hW _ hov; dsimp only [bindCompArgs]
        rw [renameFreeStrSO_pv1FuncEval W Z g midVars ov nB (sB + m) (Or.inl (by omega))]
        simp only [hov, ↓reduceIte]
    | succ rem ih =>
        intro idx W Z midVars hle hW hWin hov; have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte, renameFreeStrSO]
        have hne : sB + idx ≠ W := by omega
        simp only [hne, ↓reduceIte, renameStrTerm_polyBoundNumTerm', renameStrTerm_sumInputLens']
        have hfin : (fun j => if iv j = W then Z else iv j) = iv :=
          funext fun j => by simp only [hWin j, ↓reduceIte]
        rw [hfin, renameFreeStrSO_pv1FuncEval W Z (hs ⟨idx, hlt⟩) iv (sB + idx) nB (sB + m) (Or.inl (by omega)),
          hfin, ih (idx + 1) W Z midVars (by omega) (by omega) hWin hov]
        simp only [hne, ↓reduceIte]
  have hrec : ∀ (rem idx : Nat) (mid₁ mid₂ : Fin m → Nat) (Γacc : List SOForm),
      rem + idx = m →
      (∀ j : Fin m, mid₁ j < sB₁ + m ∨ sB₁ + m + pv1StrSpan g ≤ mid₁ j) →
      (∀ j : Fin m, mid₂ j < sB₂ + m ∨ sB₂ + m + pv1StrSpan g ≤ mid₂ j) →
      (∀ j : Fin m, idx ≤ j.val → mid₁ j = sB₁ + j.val ∧ mid₂ j = sB₂ + j.val) →
      (∀ j : Fin m, j.val < idx → sB₁ + m ≤ mid₁ j ∧ sB₂ + m ≤ mid₂ j) →
      (∀ j : Fin m, j.val < idx → .s0 (binEqForm (mid₁ j) (mid₂ j) vj) ∈ Γacc) →
      V1SOProof
        (bindCompArgs m (fun i W => pv1FuncEval (hs₁ i) in₁ W nB₁ (sB₁ + m))
          (fun i => polyBoundNumTerm (lenPoly (hs₁ i)) (sumInputLens in₁))
          (pv1FuncEval g mid₁ out₁ nB₁ (sB₁ + m)) sB₁ rem idx ::
         bindCompArgs m (fun i W => pv1FuncEval (hs₂ i) in₂ W nB₂ (sB₂ + m))
          (fun i => polyBoundNumTerm (lenPoly (hs₂ i)) (sumInputLens in₂))
          (pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m)) sB₂ rem idx ::
         Γ_eq ++ Γacc)
        [.s0 (binEqForm out₁ out₂ vj)] := by
    intro rem; induction rem with
    | zero =>
        intro idx mid₁ mid₂ Γacc hsum hm1 hm2 _ _ hacc; dsimp only [bindCompArgs]
        exact .weaken (fun g' mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self) fun m2 => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp m2
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hacc j (by omega))))) (fun _ m => m) (hg mid₁ mid₂ hm1 hm2)
    | succ rem ih =>
        intro idx mid₁ mid₂ Γacc hsum hm1 hm2 hge hgt hacc; have hlt : idx < m := by omega
        dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
        let fl1 := sB₁ + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))
        refine v1_exStrL_any fl1 fun Z₁ hZ1_fl _ => ?_
        refine v1_wSwapL (.andL ?_)
        have hW1_in : ∀ i, in₁ i ≠ sB₁ + idx := fun i => by rcases hIn₁ i with h1 | h2 <;> omega
        have hW1_ov : out₁ ≠ sB₁ + idx := by rcases ho₁ with h1 | h2 <;> omega
        have hfin1 : (fun j => if in₁ j = sB₁ + idx then Z₁ else in₁ j) = in₁ :=
          funext fun j => by simp only [hW1_in j, ↓reduceIte]
        rw [renameFreeStrSO_pv1FuncEval (sB₁ + idx) Z₁ (hs₁ ⟨idx, hlt⟩) in₁ (sB₁ + idx) nB₁ (sB₁ + m) (Or.inl
          (by omega)),
          hfin1, hren_bc hs₁ in₁ out₁ nB₁ sB₁ rem (idx + 1) (sB₁ + idx) Z₁ mid₁ (by omega) (by omega) hW1_in hW1_ov]
        simp only [↓reduceIte]
        let mid₁' := fun j => if mid₁ j = sB₁ + idx then Z₁ else mid₁ j
        refine v1_focusL (A := .exStr (sB₂ + idx) (polyBoundNumTerm (lenPoly (hs₂ ⟨idx, hlt⟩)) (sumInputLens in₂))
          (.and (pv1FuncEval (hs₂ ⟨idx, hlt⟩) in₂ (sB₂ + idx) nB₂ (sB₂ + m))
            (bindCompArgs m (fun i W => pv1FuncEval (hs₂ i) in₂ W nB₂ (sB₂ + m))
              (fun i => polyBoundNumTerm (lenPoly (hs₂ i)) (sumInputLens in₂))
              (pv1FuncEval g mid₂ out₂ nB₂ (sB₂ + m)) sB₂ rem (idx + 1)))) ?_
          (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
        let fl2 := sB₂ + m + max (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))
        refine v1_exStrL_any fl2 fun Z₂ hZ2_fl _ => ?_
        refine v1_wSwapL (.andL ?_)
        have hW2_in : ∀ i, in₂ i ≠ sB₂ + idx := fun i => by rcases hIn₂ i with h1 | h2 <;> omega
        have hW2_ov : out₂ ≠ sB₂ + idx := by rcases ho₂ with h1 | h2 <;> omega
        have hfin2 : (fun j => if in₂ j = sB₂ + idx then Z₂ else in₂ j) = in₂ :=
          funext fun j => by simp only [hW2_in j, ↓reduceIte]
        rw [renameFreeStrSO_pv1FuncEval (sB₂ + idx) Z₂ (hs₂ ⟨idx, hlt⟩) in₂ (sB₂ + idx) nB₂ (sB₂ + m) (Or.inl
          (by omega)),
          hfin2, hren_bc hs₂ in₂ out₂ nB₂ sB₂ rem (idx + 1) (sB₂ + idx) Z₂ mid₂ (by omega) (by omega) hW2_in hW2_ov]
        simp only [↓reduceIte]
        have hi1_le : pv1StrSpan (hs₁ ⟨idx, hlt⟩) ≤ finMaxNat (fun j => pv1StrSpan (hs₁ j)) :=
          le_finMaxNat (fun j => pv1StrSpan (hs₁ j)) ⟨idx, hlt⟩
        have hi2_le : pv1StrSpan (hs₂ ⟨idx, hlt⟩) ≤ finMaxNat (fun j => pv1StrSpan (hs₂ j)) :=
          le_finMaxNat (fun j => pv1StrSpan (hs₂ j)) ⟨idx, hlt⟩
        have hEqZ := hhs ⟨idx, hlt⟩ Z₁ Z₂ (Or.inr (by omega)) (Or.inr (by omega))
        refine v1_cut1L (.s0 (binEqForm Z₁ Z₂ vj))
          (.weaken (fun _ mg => by
              simp only [List.mem_cons] at mg
              rcases mg with rfl | rfl | m2
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              · exact List.Mem.head _
              · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ m2))))))))
            (fun _ m => m) hEqZ) ?_
        let mid₂' := fun j => if mid₂ j = sB₂ + idx then Z₂ else mid₂ j
        have hmg1 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₁ j))
        have hmg2 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (hs₂ j))
        have hnext := ih (idx + 1) mid₁' mid₂' (.s0 (binEqForm Z₁ Z₂ vj) :: Γacc) (by omega)
          (fun j => by dsimp only [mid₁']; split <;> [exact Or.inr (by omega); exact hm1 j])
          (fun j => by dsimp only [mid₂']; split <;> [exact Or.inr (by omega); exact hm2 j])
          (fun j hj => by
            obtain ⟨e1, e2⟩ := hge j (by omega); dsimp only [mid₁', mid₂']; rw [e1, e2]
            exact ⟨by simp only [show sB₁ + j.val ≠ sB₁ + idx by omega, ↓reduceIte],
                   by simp only [show sB₂ + j.val ≠ sB₂ + idx by omega, ↓reduceIte]⟩)
          (fun j hj => by
            dsimp only [mid₁', mid₂']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | heq'
            · obtain ⟨g1, g2⟩ := hgt j hlt'
              simp only [show mid₁ j ≠ sB₁ + idx by omega, show mid₂ j ≠ sB₂ + idx by omega, ↓reduceIte]; exact ⟨g1, g2⟩
            · obtain ⟨e1, e2⟩ := hge j (by omega); rw [e1, e2, heq']; simp only [↓reduceIte]
              exact ⟨by omega, by omega⟩)
          (fun j hj => by
            dsimp only [mid₁', mid₂']
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | heq'
            · obtain ⟨g1, g2⟩ := hgt j hlt'
              simp only [show mid₁ j ≠ sB₁ + idx by omega, show mid₂ j ≠ sB₂ + idx by omega, ↓reduceIte]
              exact List.mem_cons_of_mem _ (hacc j hlt')
            · obtain ⟨e1, e2⟩ := hge j (by omega); rw [e1, e2, heq']; simp only [↓reduceIte]; exact List.mem_cons_self)
        exact .weaken (fun _ mg => by
            simp only [List.mem_cons, List.mem_append] at mg
            rcases mg with (rfl | rfl | mL) | rfl | mR'
            · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
            · repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_left _ mL))))))))
            · exact List.Mem.head _
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_append_right _ mR')))))))))
          (fun _ m => m) hnext
  have hfin := hrec m 0 (fun j => sB₁ + j.val) (fun j => sB₂ + j.val) [] (Nat.add_zero m)
    (fun j => Or.inl (by omega)) (fun j => Or.inl (by omega)) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
  rwa [List.append_nil] at hfin

/-- Context-renaming congruence of `pv1FuncEval` in `V¹` (`V1SOProof`) for any `PV1Term false ctx₁`. -/
theorem v1_pv1Term_rename_unique {ctx₁ ctx₂ : Nat} (t : PV1Term false ctx₁)
    (r : Fin ctx₁ → Fin ctx₂) (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat) {Γ_eq : List SOForm}
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hIn₁ : ∀ j, sMap₁ j < sB₁ ∨ sB₁ + pv1StrSpan (t.rename r).toFunc ≤ sMap₁ j)
    (ho₁ : out₁ < sB₁ ∨ sB₁ + pv1StrSpan (t.rename r).toFunc ≤ out₁)
    (hIn₂ : ∀ i, sMap₂ i < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ sMap₂ i)
    (ho₂ : out₂ < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ out₂)
    (hr : ∀ i : Fin ctx₁, .s0 (binEqForm (sMap₁ (r i)) (sMap₂ i) vj) ∈ Γ_eq) :
    V1SOProof (pv1FuncEval (t.rename r).toFunc sMap₁ out₁ nB₁ sB₁ ::
      pv1FuncEval t.toFunc sMap₂ out₂ nB₂ sB₂ :: Γ_eq) [.s0 (binEqForm out₁ out₂ vj)] := by
  induction t generalizing out₁ out₂ sB₁ sB₂ with
  | var i =>
      dsimp only [PV1Term.rename, PV1Term.toFunc, pv1FuncEval]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ List.Mem.tail _ List.mem_cons_self) fun m2 =>
            (List.mem_cons.mp m2).elim (fun e => e ▸ List.Mem.tail _ (List.Mem.tail _ (hr i)))
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm out₁ (sMap₁ (r i)) nB₁, binEqForm out₂ (sMap₂ i) nB₂,
            binEqForm (sMap₁ (r i)) (sMap₂ i) vj]) (d := binEqForm out₁ out₂ vj) fun ρ σ hall => by
          have ha := hall _ List.mem_cons_self
          have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hc := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [sat_binEqForm, decide_eq_true_eq] at ha hb hc ⊢
          exact ha.trans (hc.trans hb.symm))
  | @app m g args ih =>
      dsimp only [PV1Term.rename, PV1Term.toFunc, pv1StrSpan] at hIn₁ ho₁ hIn₂ ho₂ ⊢
      have hmg1 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan ((args j).rename r).toFunc)
      have hmg2 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (args j).toFunc)
      refine v1_comp_diff_unique g (fun j => ((args j).rename r).toFunc) (fun j => (args j).toFunc)
        sMap₁ sMap₂ out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj Γ_eq hIn₁ ho₁ hIn₂ ho₂
        (fun i Z₁ Z₂ hZ1 hZ2 =>
          have hi1 := le_finMaxNat (fun j => pv1StrSpan ((args j).rename r).toFunc) i
          have hi2 := le_finMaxNat (fun j => pv1StrSpan (args j).toFunc) i
          ih i Z₁ Z₂ (sB₁ + m) (sB₂ + m)
            (fun j => (hIn₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ1
            (fun j => (hIn₂ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ2)
        (fun mid₁ mid₂ hm1 hm2 => v1_pv1FuncEval_unique g mid₁ mid₂ out₁ out₂ nB₁ (sB₁ + m) nB₂ (sB₂ + m) vj hp₁ hp₂
          hm1 (ho₁.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          hm2 (ho₂.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))

/-- Simultaneous term-substitution congruence of `pv1FuncEval` in `V¹` (`V1SOProof`). -/
theorem v1_pv1Term_subst_unique {ctx₁ ctx₂ : Nat} (t : PV1Term false ctx₁)
    (σ : Fin ctx₁ → PV1Term false ctx₂) (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj : Nat) {Γ₀ : List SOForm}
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hIn₁ : ∀ j, sMap₁ j < sB₁ ∨ sB₁ + pv1StrSpan (t.subst σ).toFunc ≤ sMap₁ j)
    (ho₁ : out₁ < sB₁ ∨ sB₁ + pv1StrSpan (t.subst σ).toFunc ≤ out₁)
    (hIn₂ : ∀ i, sMap₂ i < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ sMap₂ i)
    (ho₂ : out₂ < sB₂ ∨ sB₂ + pv1StrSpan t.toFunc ≤ out₂)
    (hσ : ∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) vj)]) :
    V1SOProof (pv1FuncEval (t.subst σ).toFunc sMap₁ out₁ nB₁ sB₁ ::
      pv1FuncEval t.toFunc sMap₂ out₂ nB₂ sB₂ :: Γ₀) [.s0 (binEqForm out₁ out₂ vj)] := by
  induction t generalizing out₁ out₂ sB₁ sB₂ with
  | var i =>
      dsimp only [PV1Term.subst, PV1Term.toFunc] at hIn₁ ho₁ hIn₂ ho₂ ⊢
      dsimp only [pv1FuncEval]
      have hi := hσ i out₁ nB₁ sB₁ hp₁ hIn₁ ho₁
      refine v1_cut1L (.s0 (binEqForm out₁ (sMap₂ i) vj))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m => List.Mem.tail _ (List.Mem.tail _ m)) (fun _ m => m) hi) ?_
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm out₁ (sMap₂ i) vj, binEqForm out₂ (sMap₂ i) nB₂])
          (d := binEqForm out₁ out₂ vj) fun ρ σ0 hall => by
            have ha := hall _ List.mem_cons_self
            have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [sat_binEqForm, decide_eq_true_eq] at ha hb ⊢; exact ha.trans hb.symm)
  | @app m g args ih =>
      dsimp only [PV1Term.subst, PV1Term.toFunc, pv1StrSpan] at hIn₁ ho₁ hIn₂ ho₂ ⊢
      have hmg1 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan ((args j).subst σ).toFunc)
      have hmg2 := Nat.le_max_left (pv1StrSpan g) (finMaxNat fun j => pv1StrSpan (args j).toFunc)
      refine v1_comp_diff_unique g (fun j => ((args j).subst σ).toFunc) (fun j => (args j).toFunc)
        sMap₁ sMap₂ out₁ out₂ nB₁ sB₁ nB₂ sB₂ vj Γ₀ hIn₁ ho₁ hIn₂ ho₂
        (fun i Z₁ Z₂ hZ1 hZ2 =>
          have hi1 := le_finMaxNat (fun j => pv1StrSpan ((args j).subst σ).toFunc) i
          have hi2 := le_finMaxNat (fun j => pv1StrSpan (args j).toFunc) i
          ih i Z₁ Z₂ (sB₁ + m) (sB₂ + m)
            (fun j => (hIn₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ1
            (fun j => (hIn₂ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) hZ2)
        (fun mid₁ mid₂ hm1 hm2 => v1_pv1FuncEval_unique g mid₁ mid₂ out₁ out₂ nB₁ (sB₁ + m) nB₂ (sB₂ + m) vj hp₁ hp₂
          hm1 (ho₁.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          hm2 (ho₂.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))

/-- Number of consecutive bound string variable slots `[sBase, sBase + rsuvStrSpan φ)`
used by `rsuvBussAux pol sMap nBase sBase φ`. -/
def rsuvStrSpan : ∀ {ctx : Nat}, BussForm ctx → Nat
  | _, .bot | _, .top => 0
  | _, .eq t₁ t₂ | _, .le t₁ t₂ => 2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  | _, .neg φ => rsuvStrSpan φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => max (rsuvStrSpan φ) (rsuvStrSpan ψ)
  | _, .exB t φ | _, .allB t φ => 2 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
  | _, .exSharp t φ | _, .allSharp t φ => 3 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ)

private theorem hasBoundStrSO_bindPV1Term {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Zout nB sN : Nat) (body : SOForm) (W : Nat) (hZW : Zout ≠ W)
    (hW_pv : hasBoundStrSO W (pv1FuncEval t.toFunc sMap Zout nB sN) = false)
    (hW_b : hasBoundStrSO W body = false) :
    hasBoundStrSO W (bindPV1Term t sMap Zout nB sN body) = false := by
  dsimp only [bindPV1Term, hasBoundStrSO]
  simp only [decide_eq_false hZW, hW_pv, hW_b]; rfl

private theorem hasBoundStrSO_bindNumToBinForm (yVar Zt C Xnew nB : Nat) (body : SOForm) (W : Nat)
    (hCW : C ≠ W) (hXW : Xnew ≠ W) (hW_b : hasBoundStrSO W body = false) :
    hasBoundStrSO W (bindNumToBinForm yVar Zt C Xnew nB body) = false := by
  dsimp only [bindNumToBinForm, hasBoundStrSO]
  simp only [decide_eq_false hCW, decide_eq_false hXW, hW_b]; rfl

/-- Any string variable `W` outside `[sBase, sBase + rsuvStrSpan φ)` is never bound inside
`rsuvBussAux pol sMap nBase sBase φ`. -/
theorem hasBoundStrSO_rsuvBussAux : ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nBase sBase W : Nat),
    (W < sBase ∨ sBase + rsuvStrSpan φ ≤ W) →
    hasBoundStrSO W (rsuvBussAux pol sMap nBase sBase φ) = false
  | _, .bot, _, _, _, _, _, _ | _, .top, _, _, _, _, _, _ => rfl
  | _, .eq t₁ t₂, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      dsimp only [rsuvBussAux, rsuvAtomAux]
      have hm1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      refine hasBoundStrSO_bindPV1Term t₁ sMap sB nB (sB + 2) _ W (by rcases hW with h1 | h2 <;> omega)
        (hasBoundStrSO_pv1FuncEval t₁.toFunc sMap sB nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by omega))))
        (hasBoundStrSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) _ W (by rcases hW with h1 | h2 <;> omega)
          (hasBoundStrSO_pv1FuncEval t₂.toFunc sMap (sB + 1) nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by omega))))
          (by cases pol <;> rfl))
  | _, .le t₁ t₂, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      dsimp only [rsuvBussAux, rsuvAtomAux]
      have hm1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      refine hasBoundStrSO_bindPV1Term t₁ sMap sB nB (sB + 2) _ W (by rcases hW with h1 | h2 <;> omega)
        (hasBoundStrSO_pv1FuncEval t₁.toFunc sMap sB nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by omega))))
        (hasBoundStrSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) _ W (by rcases hW with h1 | h2 <;> omega)
          (hasBoundStrSO_pv1FuncEval t₂.toFunc sMap (sB + 1) nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by omega))))
          (by cases pol <;> rfl))
  | _, .neg φ, pol, sMap, nB, sB, W, hW =>
      hasBoundStrSO_rsuvBussAux φ (!pol) sMap nB sB W hW
  | _, .conj φ ψ, pol, sMap, nB, sB, W, hW | _, .disj φ ψ, pol, sMap, nB, sB, W, hW
  | _, .impl φ ψ, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      have hm1 := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hm2 := Nat.le_max_right (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have ih1 := fun p => hasBoundStrSO_rsuvBussAux φ p sMap nB sB W (hW.elim Or.inl fun h => Or.inr (by omega))
      have ih2 := fun p => hasBoundStrSO_rsuvBussAux ψ p sMap nB sB W (hW.elim Or.inl fun h => Or.inr (by omega))
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, hasBoundStrSO, ih1, ih2] <;> rfl
  | _, .exB t φ, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ W := by rcases hW with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ W := by rcases hW with h1 | h2 <;> omega
      have ih := hasBoundStrSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) W
        (hW.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega))
      cases pol <;> dsimp only [rsuvBussAux, rsuvQuantBAux] <;>
        refine hasBoundStrSO_bindPV1Term t sMap sB nB (sB + 2) _ W h0
          (hasBoundStrSO_pv1FuncEval t.toFunc sMap sB nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by omega)))) ?_
      all_goals
        simp only [hasBoundStrSO, decide_eq_false h1, ih]; rfl
  | _, .allB t φ, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ W := by rcases hW with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ W := by rcases hW with h1 | h2 <;> omega
      have ih := hasBoundStrSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) W
        (hW.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega))
      cases pol <;> dsimp only [rsuvBussAux, rsuvQuantBAux] <;>
        refine hasBoundStrSO_bindPV1Term t sMap sB nB (sB + 2) _ W h0
          (hasBoundStrSO_pv1FuncEval t.toFunc sMap sB nB (sB + 2) W (hW.elim (fun h => Or.inl (by omega))
            (fun h => Or.inr (by omega)))) ?_
      all_goals
        simp only [hasBoundStrSO, decide_eq_false h1, ih]; rfl
  | _, .exSharp t φ, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      dsimp only [rsuvBussAux, rsuvQuantSharpAux]
      refine hasBoundStrSO_bindPV1Term t sMap sB (nB + 2) (sB + 3) _ W (by rcases hW with h1 | h2 <;> omega)
        (hasBoundStrSO_pv1FuncEval t.toFunc sMap sB (nB + 2) (sB + 3) W (hW.elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by omega)))) ?_
      have ih := hasBoundStrSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) W
        (hW.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega))
      have hbn := hasBoundStrSO_bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) _ W
        (by rcases hW with h1 | h2 <;> omega) (by rcases hW with h1 | h2 <;> omega) ih
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, hasBoundStrSO, hbn] <;> rfl
  | _, .allSharp t φ, pol, sMap, nB, sB, W, hW => by
      dsimp only [rsuvStrSpan] at hW
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      dsimp only [rsuvBussAux, rsuvQuantSharpAux]
      refine hasBoundStrSO_bindPV1Term t sMap sB (nB + 2) (sB + 3) _ W (by rcases hW with h1 | h2 <;> omega)
        (hasBoundStrSO_pv1FuncEval t.toFunc sMap sB (nB + 2) (sB + 3) W (hW.elim (fun h => Or.inl (by omega))
          (fun h => Or.inr (by omega)))) ?_
      have ih := hasBoundStrSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) W
        (hW.elim (fun h => Or.inl (by omega)) fun h => Or.inr (by omega))
      have hbn := hasBoundStrSO_bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) _ W
        (by rcases hW with h1 | h2 <;> omega) (by rcases hW with h1 | h2 <;> omega) ih
      cases pol <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hasBoundStrSO, hbn] <;>
        rfl

private theorem hasFreeStrSO_bindPV1Term {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Zout nB sN Y : Nat) (body : SOForm) (hs : ∀ i, sMap i ≠ Y)
    (hb : Zout = Y ∨ hasFreeStrSO Y body = false) :
    hasFreeStrSO Y (bindPV1Term t sMap Zout nB sN body) = false := by
  dsimp only [bindPV1Term, hasFreeStrSO]
  rw [hasStrVar_polyBoundNumTerm' _ (hasStrVar_sumInputLens' sMap hs), Bool.false_or]
  rcases hb with rfl | hb'
  · simp only [↓reduceIte]
  · rcases Decidable.em (Zout = Y) with rfl | hZY
    · simp only [↓reduceIte]
    · simp only [hZY, ↓reduceIte, hasFreeStrSO_pv1FuncEval t.toFunc sMap Zout nB sN Y hs hZY, hb']; rfl

private theorem hasFreeStrSO_bindNumToBinForm (yVar Zt C Xnew nB Y : Nat) (body : SOForm)
    (hZY : Zt ≠ Y) (hb : Xnew = Y ∨ hasFreeStrSO Y body = false) :
    hasFreeStrSO Y (bindNumToBinForm yVar Zt C Xnew nB body) = false := by
  dsimp only [bindNumToBinForm, hasFreeStrSO, NumTerm.hasStrVar]
  simp only [decide_eq_false hZY, Bool.false_or, Bool.or_false]
  rcases Decidable.em (C = Y) with rfl | hCY
  · simp only [↓reduceIte]
  · have hct : (isCounterTableForm C Zt nB).hasStrVar Y = false := by
      dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp only [decide_eq_false hZY, decide_eq_false hCY, Bool.or_self]
    simp only [hCY, ↓reduceIte, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hct,
      decide_eq_false hZY, Bool.false_or, Bool.or_false]
    rcases hb with rfl | hb'
    · simp only [↓reduceIte]
    · rcases Decidable.em (Xnew = Y) with rfl | hXY
      · simp only [↓reduceIte]
      · simp only [hXY, ↓reduceIte, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar,
          NumTerm.hasStrVar, decide_false, decide_eq_false hCY, decide_eq_false hZY, hb', Bool.or_self]

private theorem hasFreeStrSO_rsuvQuantBAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB Y : Nat) (body : SOForm) (hs : ∀ i, sMap i ≠ Y)
    (hb : sB + 1 = Y ∨ hasFreeStrSO Y body = false) :
    hasFreeStrSO Y (rsuvQuantBAux useEx t sMap nB sB body) = false := by
  cases useEx <;> dsimp only [rsuvQuantBAux] <;>
    refine hasFreeStrSO_bindPV1Term t sMap sB nB (sB + 2) Y _ hs ?_
  all_goals
    rcases Decidable.em (sB = Y) with rfl | h0
    · exact Or.inl rfl
    · refine Or.inr ?_
      simp only [hasFreeStrSO, NumTerm.hasStrVar, decide_eq_false h0, Bool.false_or]
      rcases hb with h1 | hb'
      · simp only [h1, ↓reduceIte]
      · rcases Decidable.em (sB + 1 = Y) with h1 | h1
        · simp only [h1, ↓reduceIte]
        · simp only [h1, ↓reduceIte, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, binLeForm, binEqForm,
            SigmaB0Form.iff, SigmaB0Form.imp, decide_eq_false h0, decide_false, Bool.or_self, hb']

private theorem hasFreeStrSO_rsuvQuantSharpAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB Y : Nat) (body : SOForm) (hs : ∀ i, sMap i ≠ Y)
    (hb : sB + 2 = Y ∨ hasFreeStrSO Y body = false) :
    hasFreeStrSO Y (rsuvQuantSharpAux useEx t sMap nB sB body) = false := by
  dsimp only [rsuvQuantSharpAux]
  refine hasFreeStrSO_bindPV1Term t sMap sB (nB + 2) (sB + 3) Y _ hs ?_
  rcases Decidable.em (sB = Y) with rfl | h0; · exact Or.inl rfl
  refine Or.inr ?_
  have hbl : (isBinBitLenForm sB (.var nB) (nB + 2)).hasStrVar Y = false := by
    simp [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar,
      decide_eq_false h0]
  have hbn := hasFreeStrSO_bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) Y body h0 hb
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, hasFreeStrSO, NumTerm.hasStrVar,
    decide_eq_false h0, hbl, hbn] <;> rfl

/-- Any string variable `Y` outside the range of `sMap` is never free in
`rsuvBussAux pol sMap nBase sBase φ`. -/
theorem hasFreeStrSO_rsuvBussAux : ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nBase sBase Y : Nat),
    (∀ i, sMap i ≠ Y) →
    hasFreeStrSO Y (rsuvBussAux pol sMap nBase sBase φ) = false
  | _, .bot, _, _, _, _, _, _ | _, .top, _, _, _, _, _, _ => by cases ‹Bool› <;> rfl
  | _, .eq t₁ t₂, pol, sMap, nB, sB, Y, hs | _, .le t₁ t₂, pol, sMap, nB, sB, Y, hs => by
      dsimp only [rsuvBussAux, rsuvAtomAux]
      rcases Decidable.em (sB = Y) with rfl | h0
      · exact hasFreeStrSO_bindPV1Term t₁ sMap sB nB (sB + 2) sB _ hs (Or.inl rfl)
      · refine hasFreeStrSO_bindPV1Term t₁ sMap sB nB (sB + 2) Y _ hs (Or.inr ?_)
        rcases Decidable.em (sB + 1 = Y) with h1 | h1
        · exact hasFreeStrSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) Y _ hs (Or.inl h1)
        · refine hasFreeStrSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) Y _ hs (Or.inr ?_)
          cases pol <;>
            simp [hasFreeStrSO, binEqForm, binLeForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar,
              NumTerm.hasStrVar, decide_eq_false h0, decide_eq_false h1]
  | _, .neg φ, pol, sMap, nB, sB, Y, hs => hasFreeStrSO_rsuvBussAux φ (!pol) sMap nB sB Y hs
  | _, .conj φ ψ, pol, sMap, nB, sB, Y, hs | _, .disj φ ψ, pol, sMap, nB, sB, Y, hs
  | _, .impl φ ψ, pol, sMap, nB, sB, Y, hs => by
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, hasFreeStrSO,
        hasFreeStrSO_rsuvBussAux φ _ sMap nB sB Y hs, hasFreeStrSO_rsuvBussAux ψ _ sMap nB sB Y hs] <;> rfl
  | _, .exB t φ, pol, sMap, nB, sB, Y, hs =>
      hasFreeStrSO_rsuvQuantBAux pol t sMap nB sB Y _ hs
        (Decidable.em (sB + 1 = Y) |>.imp id fun h1 =>
          hasFreeStrSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) Y
            (Fin.cases (motive := fun i => Fin.cases (sB + 1) sMap i ≠ Y) h1 hs))
  | _, .allB t φ, pol, sMap, nB, sB, Y, hs =>
      hasFreeStrSO_rsuvQuantBAux (!pol) t sMap nB sB Y _ hs
        (Decidable.em (sB + 1 = Y) |>.imp id fun h1 =>
          hasFreeStrSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) Y
            (Fin.cases (motive := fun i => Fin.cases (sB + 1) sMap i ≠ Y) h1 hs))
  | _, .exSharp t φ, pol, sMap, nB, sB, Y, hs =>
      hasFreeStrSO_rsuvQuantSharpAux pol t sMap nB sB Y _ hs
        (Decidable.em (sB + 2 = Y) |>.imp id fun h2 =>
          hasFreeStrSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) Y
            (Fin.cases (motive := fun i => Fin.cases (sB + 2) sMap i ≠ Y) h2 hs))
  | _, .allSharp t φ, pol, sMap, nB, sB, Y, hs =>
      hasFreeStrSO_rsuvQuantSharpAux (!pol) t sMap nB sB Y _ hs
        (Decidable.em (sB + 2 = Y) |>.imp id fun h2 =>
          hasFreeStrSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) Y
            (Fin.cases (motive := fun i => Fin.cases (sB + 2) sMap i ≠ Y) h2 hs))

private theorem hasFreeNumS0_binEqForm (A B nB x : Nat) :
    hasFreeNumS0 x (binEqForm A B nB) = false := by
  dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
  rcases Decidable.em (nB = x) with rfl | h0
  · simp only [↓reduceIte, Bool.or_self]
  · simp only [h0, ↓reduceIte, decide_false, Bool.or_self]

private theorem hasFreeNumS0_binLeForm (A B nB x : Nat) :
    hasFreeNumS0 x (binLeForm A B nB) = false := by
  dsimp only [binLeForm, SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
  rw [hasFreeNumS0_binEqForm]
  rcases Decidable.em (nB = x) with rfl | h0
  · simp only [↓reduceIte, Bool.or_self]
  · simp only [h0, ↓reduceIte, decide_false, Bool.or_self]
    rcases Decidable.em (nB + 1 = x) with h1 | h1
    · simp only [h1, ↓reduceIte, Bool.or_self]
    · simp only [h1, ↓reduceIte, decide_false, Bool.or_self]

private theorem hasFreeNumS0_isBinBitLenForm (Z vK nRec x : Nat) (hx : x ≠ vK) :
    hasFreeNumS0 x (isBinBitLenForm Z (.var vK) nRec) = false := by
  dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
  simp only [decide_eq_false hx.symm, Bool.or_self]
  rcases Decidable.em (nRec = x) with rfl | h0
  · simp only [↓reduceIte, Bool.or_self]
  · simp only [h0, ↓reduceIte, decide_false, Bool.or_self]
    rcases Decidable.em (nRec + 1 = x) with h1 | h1
    · simp only [h1, ↓reduceIte, Bool.or_self]
    · simp only [h1, ↓reduceIte, decide_false, Bool.or_self]

private theorem hasFreeNumS0_isCounterTableForm (C Z nB x : Nat) :
    hasFreeNumS0 x (isCounterTableForm C Z nB) = false := by
  dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
    hasFreeNumS0, hasNumVarTerm]
  rcases Decidable.em (nB = x) with rfl | h0
  · simp only [show nB + 1 ≠ nB by omega, ↓reduceIte, decide_false, Bool.or_self]
  · simp only [h0, ↓reduceIte, decide_false, Bool.or_self]
    rcases Decidable.em (nB + 1 = x) with h1 | h1
    · simp only [h1, ↓reduceIte, Bool.or_self]
    · simp only [h1, ↓reduceIte, decide_false, Bool.or_self]
      rcases Decidable.em (nB + 2 = x) with h2 | h2
      · simp only [h2, ↓reduceIte, Bool.or_self]
      · simp only [h2, ↓reduceIte, decide_false, Bool.or_self]

private theorem hasFreeNumSO_bindPV1Term {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Zout nB sN x : Nat) (body : SOForm) (hb : hasFreeNumSO x body = false) :
    hasFreeNumSO x (bindPV1Term t sMap Zout nB sN body) = false := by
  dsimp only [bindPV1Term, hasFreeNumSO]
  rw [hasNumVarTerm_polyBoundNumTerm' _ (hasNumVarTerm_sumInputLens' sMap),
    hasFreeNumSO_pv1FuncEval t.toFunc sMap Zout nB sN x, hb]; rfl

private theorem hasFreeNumSO_bindNumToBinForm (yVar Zt C Xnew nB x : Nat) (body : SOForm)
    (hyx : x ≠ yVar) (hb : hasFreeNumSO x body = false) :
    hasFreeNumSO x (bindNumToBinForm yVar Zt C Xnew nB body) = false := by
  dsimp only [bindNumToBinForm, hasFreeNumSO, hasNumVarTerm]
  rw [hasFreeNumS0_isCounterTableForm C Zt nB x]
  rcases Decidable.em (nB = x) with rfl | h0
  · simp only [hasFreeNumS0, hasNumVarTerm, ↓reduceIte, hb, Bool.or_self]
  · simp only [h0, ↓reduceIte, hasFreeNumS0, SigmaB0Form.iff, SigmaB0Form.imp,
      hasNumVarTerm, decide_false, decide_eq_false hyx.symm, hb, Bool.or_self]

private theorem hasFreeNumSO_rsuvQuantBAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB x : Nat) (body : SOForm) (hb : hasFreeNumSO x body = false) :
    hasFreeNumSO x (rsuvQuantBAux useEx t sMap nB sB body) = false := by
  cases useEx <;> dsimp only [rsuvQuantBAux] <;>
    exact hasFreeNumSO_bindPV1Term t sMap sB nB (sB + 2) x _ (by
      simp only [hasFreeNumSO, hasFreeNumS0, hasFreeNumS0_binLeForm, hb]; rfl)

private theorem hasFreeNumSO_rsuvQuantSharpAux {ctx : Nat} (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB x : Nat) (body : SOForm) (hb : hasFreeNumSO x body = false) :
    hasFreeNumSO x (rsuvQuantSharpAux useEx t sMap nB sB body) = false := by
  dsimp only [rsuvQuantSharpAux]
  refine hasFreeNumSO_bindPV1Term t sMap sB (nB + 2) (sB + 3) x _ ?_
  dsimp only [hasFreeNumSO, hasNumVarTerm]
  rcases Decidable.em (nB = x) with rfl | h0
  · simp only [↓reduceIte, Bool.or_false]
  · simp only [h0, ↓reduceIte, hasFreeNumS0_isBinBitLenForm sB nB (nB + 2) x (Ne.symm h0), Bool.false_or]
    rcases Decidable.em (nB + 1 = x) with h1 | h1
    · cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, hasFreeNumSO, hasNumVarTerm,
        decide_eq_false h0, h1] <;> rfl
    · have hbn := hasFreeNumSO_bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) x body (Ne.symm h1) hb
      cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, hasFreeNumSO, hasNumVarTerm,
        decide_eq_false h0, h1, hbn] <;> rfl

/-- `rsuvBussAux pol sMap nBase sBase φ` has no free first-sort number variables. -/
theorem hasFreeNumSO_rsuvBussAux : ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nBase sBase x : Nat),
    hasFreeNumSO x (rsuvBussAux pol sMap nBase sBase φ) = false
  | _, .bot, _, _, _, _, _ | _, .top, _, _, _, _, _ => by cases ‹Bool› <;> rfl
  | _, .eq t₁ t₂, pol, sMap, nB, sB, x => by
      dsimp only [rsuvBussAux, rsuvAtomAux]
      refine hasFreeNumSO_bindPV1Term t₁ sMap sB nB (sB + 2) x _
        (hasFreeNumSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) x _ ?_)
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, hasFreeNumSO, hasFreeNumS0,
        hasFreeNumS0_binEqForm]
  | _, .le t₁ t₂, pol, sMap, nB, sB, x => by
      dsimp only [rsuvBussAux, rsuvAtomAux]
      refine hasFreeNumSO_bindPV1Term t₁ sMap sB nB (sB + 2) x _
        (hasFreeNumSO_bindPV1Term t₂ sMap (sB + 1) nB (sB + 2) x _ ?_)
      cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, hasFreeNumSO, hasFreeNumS0,
        hasFreeNumS0_binLeForm]
  | _, .neg φ, pol, sMap, nB, sB, x => hasFreeNumSO_rsuvBussAux φ (!pol) sMap nB sB x
  | _, .conj φ ψ, pol, sMap, nB, sB, x | _, .disj φ ψ, pol, sMap, nB, sB, x
  | _, .impl φ ψ, pol, sMap, nB, sB, x => by
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, hasFreeNumSO,
        hasFreeNumSO_rsuvBussAux φ _ sMap nB sB x, hasFreeNumSO_rsuvBussAux ψ _ sMap nB sB x] <;> rfl
  | _, .exB t φ, pol, sMap, nB, sB, x =>
      hasFreeNumSO_rsuvQuantBAux pol t sMap nB sB x _
        (hasFreeNumSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) x)
  | _, .allB t φ, pol, sMap, nB, sB, x =>
      hasFreeNumSO_rsuvQuantBAux (!pol) t sMap nB sB x _
        (hasFreeNumSO_rsuvBussAux φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2) x)
  | _, .exSharp t φ, pol, sMap, nB, sB, x =>
      hasFreeNumSO_rsuvQuantSharpAux pol t sMap nB sB x _
        (hasFreeNumSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) x)
  | _, .allSharp t φ, pol, sMap, nB, sB, x =>
      hasFreeNumSO_rsuvQuantSharpAux (!pol) t sMap nB sB x _
        (hasFreeNumSO_rsuvBussAux φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3) x)

private theorem renameFreeStrSO_bindPV1Term {ctx : Nat} (Y W : Nat) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (Zout nB sN : Nat) (body : SOForm)
    (hYZ : Y < sN ∨ sN + pv1StrSpan t.toFunc ≤ Y) (hZ : Zout ≠ Y) :
    renameFreeStrSO Y W (bindPV1Term t sMap Zout nB sN body) =
      bindPV1Term t (fun i => if sMap i = Y then W else sMap i) Zout nB sN (renameFreeStrSO Y W body) := by
  dsimp only [bindPV1Term, renameFreeStrSO]
  simp only [hZ, ↓reduceIte, renameStrTerm_polyBoundNumTerm', renameStrTerm_sumInputLens',
    renameFreeStrSO_pv1FuncEval Y W t.toFunc sMap Zout nB sN hYZ]

private theorem renameFreeStrSO_bindNumToBinForm (Y W yVar Zt C Xnew nB : Nat) (body : SOForm)
    (hZY : Zt ≠ Y) (hCY : C ≠ Y) (hXY : Xnew ≠ Y) :
    renameFreeStrSO Y W (bindNumToBinForm yVar Zt C Xnew nB body) =
      bindNumToBinForm yVar Zt C Xnew nB (renameFreeStrSO Y W body) := by
  dsimp only [bindNumToBinForm, renameFreeStrSO, renameStrS0, SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm]
  have hct : renameStrS0 Y W (isCounterTableForm C Zt nB) = isCounterTableForm C Zt nB := by
    dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
      renameStrS0, renameStrTerm]
    simp only [hZY, hCY, ↓reduceIte]
  simp only [hZY, hCY, hXY, hct, ↓reduceIte]

private theorem renameFreeStrSO_rsuvQuantBAux {ctx : Nat} (Y W : Nat) (useEx : Bool) (t : PV1Term false ctx)
    (sMap : Fin ctx → Nat) (nB sB : Nat) (body : SOForm)
    (hYZ : Y < sB + 2 ∨ sB + 2 + pv1StrSpan t.toFunc ≤ Y) (h0 : sB ≠ Y) (h1 : sB + 1 ≠ Y) :
    renameFreeStrSO Y W (rsuvQuantBAux useEx t sMap nB sB body) =
      rsuvQuantBAux useEx t (fun i => if sMap i = Y then W else sMap i) nB sB (renameFreeStrSO Y W body) := by
  have hbl : renameStrS0 Y W (binLeForm (sB + 1) sB nB) = binLeForm (sB + 1) sB nB := by
    dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [h0, h1, ↓reduceIte]
  cases useEx <;> dsimp only [rsuvQuantBAux] <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    rw [renameFreeStrSO_bindPV1Term Y W t sMap sB nB (sB + 2) _ hYZ h0]
  · simp only [renameFreeStrSO, renameStrS0, renameStrTerm, h0, h1, ↓reduceIte, hbl]
  · simp only [renameFreeStrSO, renameStrTerm, h0, h1, ↓reduceIte, hbl]

private theorem renameFreeStrSO_rsuvQuantSharpAux {ctx : Nat} (Y W : Nat) (useEx : Bool)
    (t : PV1Term false ctx) (sMap : Fin ctx → Nat) (nB sB : Nat) (body : SOForm)
    (hYZ : Y < sB + 3 ∨ sB + 3 + pv1StrSpan t.toFunc ≤ Y)
    (h0 : sB ≠ Y) (h1 : sB + 1 ≠ Y) (h2 : sB + 2 ≠ Y) :
    renameFreeStrSO Y W (rsuvQuantSharpAux useEx t sMap nB sB body) =
      rsuvQuantSharpAux useEx t (fun i => if sMap i = Y then W else sMap i) nB sB
        (renameFreeStrSO Y W body) := by
  have hbl : renameStrS0 Y W (isBinBitLenForm sB (.var nB) (nB + 2)) =
      isBinBitLenForm sB (.var nB) (nB + 2) := by
    dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [h0, ↓reduceIte]
  have hbn := renameFreeStrSO_bindNumToBinForm Y W (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) body h0 h1 h2
  dsimp only [rsuvQuantSharpAux]
  rw [renameFreeStrSO_bindPV1Term Y W t sMap sB (nB + 2) (sB + 3) _ hYZ h0]
  cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrTerm, h0, hbl, hbn]

/-- Renaming a string variable `Y` outside `[sBase, sBase + rsuvStrSpan φ)` pushes cleanly onto
`sMap` inside `rsuvBussAux pol sMap nBase sBase φ`. -/
theorem renameFreeStrSO_rsuvBussAux (Y W : Nat) : ∀ {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nBase sBase : Nat),
    (Y < sBase ∨ sBase + rsuvStrSpan φ ≤ Y) →
    renameFreeStrSO Y W (rsuvBussAux pol sMap nBase sBase φ) =
      rsuvBussAux pol (fun i => if sMap i = Y then W else sMap i) nBase sBase φ
  | _, .bot, _, _, _, _, _ | _, .top, _, _, _, _, _ => by cases ‹Bool› <;> rfl
  | _, .eq t₁ t₂, pol, sMap, nB, sB, hY | _, .le t₁ t₂, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hm1 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have hm2 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
      have h0 : sB ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ Y := by rcases hY with h1 | h2 <;> omega
      dsimp only [rsuvBussAux, rsuvAtomAux]
      rw [renameFreeStrSO_bindPV1Term Y W t₁ sMap sB nB (sB + 2) _
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h0,
        renameFreeStrSO_bindPV1Term Y W t₂ sMap (sB + 1) nB (sB + 2) _
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1]
      cases pol <;>
        simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrS0, binEqForm, binLeForm,
          SigmaB0Form.iff, SigmaB0Form.imp, renameStrTerm, h0, h1]
  | _, .neg φ, pol, sMap, nB, sB, hY => renameFreeStrSO_rsuvBussAux Y W φ (!pol) sMap nB sB hY
  | _, .conj φ ψ, pol, sMap, nB, sB, hY | _, .disj φ ψ, pol, sMap, nB, sB, hY
  | _, .impl φ ψ, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hm1 := Nat.le_max_left (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have hm2 := Nat.le_max_right (rsuvStrSpan φ) (rsuvStrSpan ψ)
      have ih1 := fun p => renameFreeStrSO_rsuvBussAux Y W φ p sMap nB sB
        (hY.elim Or.inl fun h => Or.inr (by omega))
      have ih2 := fun p => renameFreeStrSO_rsuvBussAux Y W ψ p sMap nB sB
        (hY.elim Or.inl fun h => Or.inr (by omega))
      cases pol <;> simp only [rsuvBussAux, ↓reduceIte, Bool.false_eq_true, renameFreeStrSO, ih1, ih2]
  | _, .exB t φ, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ Y := by rcases hY with h1 | h2 <;> omega
      dsimp only [rsuvBussAux]
      rw [renameFreeStrSO_rsuvQuantBAux Y W pol t sMap nB sB _
        (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h0 h1,
        renameFreeStrSO_rsuvBussAux Y W φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2)
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
      have hfc : (fun i => if Fin.cases (sB + 1) sMap i = Y then W else Fin.cases (sB + 1) sMap i) =
          Fin.cases (sB + 1) (fun i => if sMap i = Y then W else sMap i) :=
        funext (Fin.cases (by simp [h1]) fun _ => rfl)
      rw [hfc]
  | _, .allB t φ, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ Y := by rcases hY with h1 | h2 <;> omega
      dsimp only [rsuvBussAux]
      rw [renameFreeStrSO_rsuvQuantBAux Y W (!pol) t sMap nB sB _
        (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h0 h1,
        renameFreeStrSO_rsuvBussAux Y W φ pol (Fin.cases (sB + 1) sMap) nB (sB + 2)
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
      have hfc : (fun i => if Fin.cases (sB + 1) sMap i = Y then W else Fin.cases (sB + 1) sMap i) =
          Fin.cases (sB + 1) (fun i => if sMap i = Y then W else sMap i) :=
        funext (Fin.cases (by simp [h1]) fun _ => rfl)
      rw [hfc]
  | _, .exSharp t φ, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h2 : sB + 2 ≠ Y := by rcases hY with h1 | h2 <;> omega
      dsimp only [rsuvBussAux]
      rw [renameFreeStrSO_rsuvQuantSharpAux Y W pol t sMap nB sB _
        (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h0 h1 h2,
        renameFreeStrSO_rsuvBussAux Y W φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
      have hfc : (fun i => if Fin.cases (sB + 2) sMap i = Y then W else Fin.cases (sB + 2) sMap i) =
          Fin.cases (sB + 2) (fun i => if sMap i = Y then W else sMap i) :=
        funext (Fin.cases (by simp [h2]) fun _ => rfl)
      rw [hfc]
  | _, .allSharp t φ, pol, sMap, nB, sB, hY => by
      dsimp only [rsuvStrSpan] at hY
      have hmt := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have hmφ := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
      have h0 : sB ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h1 : sB + 1 ≠ Y := by rcases hY with h1 | h2 <;> omega
      have h2 : sB + 2 ≠ Y := by rcases hY with h1 | h2 <;> omega
      dsimp only [rsuvBussAux]
      rw [renameFreeStrSO_rsuvQuantSharpAux Y W (!pol) t sMap nB sB _
        (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h0 h1 h2,
        renameFreeStrSO_rsuvBussAux Y W φ pol (Fin.cases (sB + 2) sMap) (nB + 2) (sB + 3)
          (hY.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
      have hfc : (fun i => if Fin.cases (sB + 2) sMap i = Y then W else Fin.cases (sB + 2) sMap i) =
          Fin.cases (sB + 2) (fun i => if sMap i = Y then W else sMap i) :=
        funext (Fin.cases (by simp [h2]) fun _ => rfl)
      rw [hfc]

/-! ## Section 2: `rsuvBussAux` Congruence, Polarity, & Substitution Laws in `V¹` -/

/-- Re-introduce `bindPV1Term t sMap Z nBase sNext body` in `V1SOProof` reusing an already
available evaluation witness `W` in `Γ`. -/
theorem v1_bindPV1Term_reuse {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z W nBase sNext : Nat) (body : SOForm) {Γ Δ : List SOForm}
    (hZ : Z < sNext) (hZs : ∀ i, Z ≠ sMap i)
    (hW_pv : W < sNext ∨ sNext + pv1StrSpan t.toFunc ≤ W)
    (hW_b : hasBoundStrSO W body = false)
    (hEval : pv1FuncEval t.toFunc sMap W nBase sNext ∈ Γ)
    (hLen : .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) ∈ Γ)
    (hBody : V1SOProof Γ (renameFreeStrSO Z W body :: Δ)) :
    V1SOProof Γ (bindPV1Term t sMap Z nBase sNext body :: Δ) := by
  dsimp only [bindPV1Term]
  have hinW : (fun j => if sMap j = Z then W else sMap j) = sMap :=
    funext fun j => by simp only [(hZs j).symm, ↓reduceIte]
  have hb : hasBoundStrSO W (.and (pv1FuncEval t.toFunc sMap Z nBase sNext) body) = false := by
    dsimp only [hasBoundStrSO]
    rw [hasBoundStrSO_pv1FuncEval t.toFunc sMap Z nBase sNext W hW_pv, hW_b]; rfl
  refine .exStrR W hb (.ax hLen List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  exact .andR (.ax hEval List.mem_cons_self) hBody

/-- Constructive introduction of `bindPV1Term` with an explicit minimum floor on the fresh
witness string variable `W`. -/
theorem v1_bindPV1Term_exists_any {ctx : Nat} (t : PV1Term false ctx) (sMap : Fin ctx → Nat)
    (Z nBase sNext : Nat) (body : SOForm) {Γ Δ : List SOForm} (floor : Nat := 0)
    (hp : 0 < nBase) (hsMap : ∀ i, sMap i < sNext ∨ sNext + pv1StrSpan t.toFunc ≤ sMap i)
    (hZ : Z < sNext) (hZs : ∀ i, Z ≠ sMap i)
    (hbody : ∀ W : Nat, max floor (max sNext (maxStrVarSO body)) < W →
      V1SOProof (pv1FuncEval t.toFunc sMap W nBase sNext ::
        .s0 (.eq (.len W) (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap))) :: Γ)
        (renameFreeStrSO Z W body :: Δ)) :
    V1SOProof Γ (bindPV1Term t sMap Z nBase sNext body :: Δ) := by
  let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  have hex : V1SOProof Γ (.exStr Z tL (pv1FuncEval t.toFunc sMap Z nBase sNext) :: Δ) :=
    v1_pv1FuncEval_exists_disjoint t.toFunc sMap Z nBase sNext hp hsMap (Or.inl hZ) hZs
  refine .cut (.exStr Z tL (pv1FuncEval t.toFunc sMap Z nBase sNext))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hex) ?_
  let fl := max floor (max sNext (max (maxStrVarSO (pv1FuncEval t.toFunc sMap Z nBase sNext))
    (max (maxStrVarSO body) (max (maxStrList Γ) (maxStrList Δ)))))
  refine v1_exStrL_any fl fun W hW _ => ?_
  have hinW : (fun j => if sMap j = Z then W else sMap j) = sMap :=
    funext fun j => by simp only [(hZs j).symm, ↓reduceIte]
  rw [renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  dsimp only [bindPV1Term]
  refine .exStrR W (soForm_freshStr_of_gt (by dsimp only [maxStrVarSO]; omega)).2
    (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_pv1FuncEval Z W t.toFunc sMap Z nBase sNext (Or.inl hZ), hinW]
  simp only [↓reduceIte]
  exact .andR (.ax (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
      fun m => (List.mem_cons.mp m).elim (· ▸ List.mem_cons_self)
        fun m' => List.Mem.tail _ (List.Mem.tail _ m')) (fun _ m => m)
      (hbody W (by omega)))

/-- Disjointness of a string-variable map `sMap` from an allocated span `[sBase, sBase + span)`. -/
def DisjointStrMap {ctx : Nat} (sMap : Fin ctx → Nat) (sBase span : Nat) : Prop :=
  ∀ i : Fin ctx, sMap i < sBase ∨ sBase + span ≤ sMap i

private theorem disjointStrMap_mono {ctx : Nat} {sMap : Fin ctx → Nat} {sBase₁ sBase₂ span₁ span₂ : Nat}
    (h : DisjointStrMap sMap sBase₁ span₁) (hs : sBase₁ ≤ sBase₂)
    (he : sBase₂ + span₂ ≤ sBase₁ + span₁) : DisjointStrMap sMap sBase₂ span₂ :=
  fun i => (h i).elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega))

private theorem disjointStrMap_ne {ctx : Nat} {sMap : Fin ctx → Nat} {sBase span Y : Nat}
    (h : DisjointStrMap sMap sBase span) (hY₁ : sBase ≤ Y) (hY₂ : Y < sBase + span) :
    ∀ i : Fin ctx, sMap i ≠ Y :=
  fun i => by rcases h i with h1 | h2 <;> omega

private theorem nat_lt_two_pow_self : ∀ L : Nat, L < 2 ^ L
  | 0 => Nat.zero_lt_one
  | n + 1 => by
      have ih := nat_lt_two_pow_self n
      rw [Nat.pow_succ]; omega

/-- Copy and truncate a bounded bitstring `X₁ ≤ W₁` into a fresh bitstring `Xnew` of length `|W₂|`
whenever `binEqForm W₁ W₂ vj` holds in `V¹` (`V1SOProof`). -/
theorem v1_binCopy_trunc (X₁ W₁ W₂ Xnew nB vj : Nat) {Γ Δ : List SOForm}
    (hX : X₁ ≠ Xnew) (hW : W₂ ≠ Xnew)
    (hLe : .s0 (binLeForm X₁ W₁ nB) ∈ Γ) (hEq : .s0 (binEqForm W₁ W₂ vj) ∈ Γ) :
    V1SOProof Γ
      (.exStr Xnew (.len W₂) (.and (.s0 (binEqForm X₁ Xnew vj)) (.s0 (binLeForm Xnew W₂ nB))) :: Δ) := by
  let Y := max X₁ (max W₁ (max W₂ Xnew)) + 1
  let i := max nB vj + 1
  have hcomp : V1SOProof Γ
      (.exStr Y (.len W₂) (.s0 (.bAll i (.len W₂) (.iff (.mem (.var i) Y) (.mem (.var i) X₁)))) :: Δ) :=
    .compR Y i (.len W₂) (.mem (.var i) X₁)
      (by simp [NumTerm.hasStrVar]; omega)
      (by simp [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega)
  refine .cut (.exStr Y (.len W₂) (.s0 (.bAll i (.len W₂) (.iff (.mem (.var i) Y) (.mem (.var i) X₁)))))
    (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
      fun m => List.Mem.tail _ (List.Mem.tail _ m)) hcomp) ?_
  let fl := max X₁ (max W₁ (max W₂ (max Xnew (max nB vj))))
  refine v1_exStrL_any fl fun Y' hY' _ => ?_
  have hren : renameFreeStrSO Y Y' (.s0 (.bAll i (.len W₂) (.iff (.mem (.var i) Y) (.mem (.var i) X₁)))) =
      .s0 (.bAll i (.len W₂) (.iff (.mem (.var i) Y') (.mem (.var i) X₁))) := by
    dsimp only [renameFreeStrSO, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [show X₁ ≠ Y by omega, show W₂ ≠ Y by omega, ↓reduceIte]
  rw [hren]
  refine .exStrR Y' rfl (.ax List.mem_cons_self List.mem_cons_self) ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_s0]
  have hb_eq : renameStrS0 Xnew Y' (binEqForm X₁ Xnew vj) = binEqForm X₁ Y' vj := by
    dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [hX, ↓reduceIte]
  have hb_le : renameStrS0 Xnew Y' (binLeForm Xnew W₂ nB) = binLeForm Y' W₂ nB := by
    dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [hW, ↓reduceIte]
  rw [hb_eq, hb_le]
  have hs_all := v1_s0_1 (Γ := [.eq (.len Y') (.len W₂),
      .bAll i (.len W₂) (.iff (.mem (.var i) Y') (.mem (.var i) X₁)),
      binLeForm X₁ W₁ nB, binEqForm W₁ W₂ vj])
    (d := .and (binEqForm X₁ Y' vj) (binLeForm Y' W₂ nB)) fun ρ σ hall => by
      have hlen := hall _ List.mem_cons_self
      have hbits := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hle := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have heq := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
        NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hbits
      dsimp only [satSigmaB0] at hlen
      rw [decide_eq_true_eq] at hlen
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hlen
      rw [sat_binLeForm, decide_eq_true_eq] at hle
      rw [sat_binEqForm, decide_eq_true_eq] at heq
      have hle2 : binWordToNat (σ X₁) ≤ binWordToNat (σ W₂) := heq ▸ hle
      have hlt2 : binWordToNat (σ X₁) < 2 ^ (σ W₂).length :=
        Nat.lt_of_le_of_lt hle2 (binWordToNat_lt_two_pow (σ W₂))
      have hval : binWordToNat (σ X₁) = binWordToNat (σ Y') := by
        rw [binWordToNat_eq_iff_bits]
        intro j _
        rcases Nat.lt_or_ge j (σ W₂).length with hj | hj
        · exact (hbits j hj).symm
        · have hf1 : OracleCircuit.lookup (σ X₁) j = false := by
            rw [← testBit_binWordToNat]
            have hltj : binWordToNat (σ X₁) < 2 ^ j :=
              Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (Nat.le_succ 1) hj)
            simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hltj]; rfl
          have hf2 : OracleCircuit.lookup (σ Y') j = false := by
            unfold OracleCircuit.lookup; rw [List.getElem?_eq_none (hlen ▸ hj)]; rfl
          rw [hf1, hf2]
      dsimp only [satSigmaB0]
      rw [Bool.and_eq_true, sat_binEqForm, sat_binLeForm, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hval, hval ▸ hle2⟩
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hs_all
  refine .weaken (fun _ mg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mg
      rcases mg with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ hLe)
      · exact List.Mem.tail _ (List.Mem.tail _ hEq))
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0))
    (.cut (.s0 (.and (binEqForm X₁ Y' vj) (binLeForm Y' W₂ nB)))
      (.weaken (fun _ m => m) (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) hs_all) ?_)
  exact .andR
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_1 (Γ := [.and (binEqForm X₁ Y' vj) (binLeForm Y' W₂ nB)]) (d := binEqForm X₁ Y' vj)
        fun ρ σ h => ((Bool.and_eq_true _ _).mp (h _ List.mem_cons_self)).1))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
        fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_1 (Γ := [.and (binEqForm X₁ Y' vj) (binLeForm Y' W₂ nB)]) (d := binLeForm Y' W₂ nB)
        fun ρ σ h => ((Bool.and_eq_true _ _).mp (h _ List.mem_cons_self)).2))

/-- Uniqueness of `bindNumToBinForm` across two counter-table bases `Z₁, Z₂` in `V¹` (`V1SOProof`). -/
theorem v1_bindNumToBin_unique2 (Z₁ Z₂ C₁ X₁ C₂ X₂ y₁ y₂ n₁ n₂ vj : Nat) {Γ Δ : List SOForm}
    (hZC1 : Z₁ ≠ C₁) (hZC2 : Z₂ ≠ C₂) (hn1 : y₁ ≠ n₁) (hn2 : y₂ ≠ n₂)
    (hCT1 : .s0 (isCounterTableForm C₁ Z₁ n₁) ∈ Γ)
    (hCL1 : .s0 (.eq (.len C₁) (.mul (.add (.add (.len Z₁) .one) .one) (.add (.len Z₁) .one))) ∈ Γ)
    (hX1 : .s0 (.eq (.len X₁) (.add (.len Z₁) .one)) ∈ Γ)
    (hRow1 : .s0 (.bAll n₁ (.add (.len Z₁) .one)
      (.iff (.mem (.var n₁) X₁) (.mem (.add (.mul (.var y₁) (.add (.len Z₁) .one)) (.var n₁)) C₁))) ∈ Γ)
    (hCT2 : .s0 (isCounterTableForm C₂ Z₂ n₂) ∈ Γ)
    (hCL2 : .s0 (.eq (.len C₂) (.mul (.add (.add (.len Z₂) .one) .one) (.add (.len Z₂) .one))) ∈ Γ)
    (hX2 : .s0 (.eq (.len X₂) (.add (.len Z₂) .one)) ∈ Γ)
    (hRow2 : .s0 (.bAll n₂ (.add (.len Z₂) .one)
      (.iff (.mem (.var n₂) X₂) (.mem (.add (.mul (.var y₂) (.add (.len Z₂) .one)) (.var n₂)) C₂))) ∈ Γ)
    (hEqY : .s0 (.eq (.var y₁) (.var y₂)) ∈ Γ)
    (hLe1 : .s0 (.le (.var y₁) (.add (.len Z₁) .one)) ∈ Γ)
    (hLe2 : .s0 (.le (.var y₂) (.add (.len Z₂) .one)) ∈ Γ) :
    V1SOProof Γ (.s0 (binEqForm X₁ X₂ vj) :: Δ) := by
  let gL : List SigmaB0Form :=
    [isCounterTableForm C₁ Z₁ n₁,
     .eq (.len C₁) (.mul (.add (.add (.len Z₁) .one) .one) (.add (.len Z₁) .one)),
     .eq (.len X₁) (.add (.len Z₁) .one),
     .bAll n₁ (.add (.len Z₁) .one)
       (.iff (.mem (.var n₁) X₁) (.mem (.add (.mul (.var y₁) (.add (.len Z₁) .one)) (.var n₁)) C₁)),
     isCounterTableForm C₂ Z₂ n₂,
     .eq (.len C₂) (.mul (.add (.add (.len Z₂) .one) .one) (.add (.len Z₂) .one)),
     .eq (.len X₂) (.add (.len Z₂) .one),
     .bAll n₂ (.add (.len Z₂) .one)
       (.iff (.mem (.var n₂) X₂) (.mem (.add (.mul (.var y₂) (.add (.len Z₂) .one)) (.var n₂)) C₂)),
     .eq (.var y₁) (.var y₂),
     .le (.var y₁) (.add (.len Z₁) .one),
     .le (.var y₂) (.add (.len Z₂) .one)]
  have h0 := v1_s0_1 (Γ := gL) (d := binEqForm X₁ X₂ vj) fun ρ σ hall => by
    have hct1 := hall _ List.mem_cons_self
    have hcl1 := hall _ (by (iterate 1 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hx1 := hall _ (by (iterate 2 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hrow1 := hall _ (by (iterate 3 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hct2 := hall _ (by (iterate 4 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hcl2 := hall _ (by (iterate 5 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hx2 := hall _ (by (iterate 6 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hrow2 := hall _ (by (iterate 7 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have heqy := hall _ (by (iterate 8 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hle1 := hall _ (by (iterate 9 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    have hle2 := hall _ (by (iterate 10 apply List.mem_cons_of_mem); exact List.mem_cons_self)
    dsimp only [satSigmaB0] at hcl1 hx1 hcl2 hx2 heqy hle1 hle2
    rw [decide_eq_true_eq] at hcl1 hx1 hcl2 hx2 heqy hle1 hle2
    dsimp only [NumTerm.eval, NumTerm.evalLen] at hcl1 hx1 hcl2 hx2 heqy hle1 hle2
    have hup1 : updateEnv σ C₁ (σ C₁) = σ := funext fun U => by
      rcases Decidable.em (U = C₁) with rfl | hne <;> [exact updateEnv_same _ _ _; exact updateEnv_ne _ _ hne]
    have hup2 : updateEnv σ C₂ (σ C₂) = σ := funext fun U => by
      rcases Decidable.em (U = C₂) with rfl | hne <;> [exact updateEnv_same _ _ _; exact updateEnv_ne _ _ hne]
    have hs1 := (counterTableWord_spec ρ σ C₁ Z₁ n₁ hZC1).2.2 (σ C₁) hcl1 (by rwa [hup1])
    have hs2 := (counterTableWord_spec ρ σ C₂ Z₂ n₂ hZC2).2.2 (σ C₂) hcl2 (by rwa [hup2])
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hn1] at hrow1
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
      NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hn2] at hrow2
    let L₁ := (σ Z₁).length + 1; let L₂ := (σ Z₂).length + 1
    have hval1 : binWordToNat (σ X₁) = ρ y₁ := by
      unfold binWordToNat; rw [hx1]
      have hcon : sumPow2Bits L₁ (OracleCircuit.lookup (σ X₁)) = sumPow2Bits L₁ (fun j => (ρ y₁).testBit j) :=
        sumPow2Bits_congr fun j hj => by rw [hrow1 j hj, hs1 (ρ y₁) hle1 j hj]
      rw [hcon]; exact sumPow2Bits_testBit_eq_of_lt L₁ (ρ y₁) (Nat.lt_of_le_of_lt hle1 (nat_lt_two_pow_self L₁))
    have hval2 : binWordToNat (σ X₂) = ρ y₂ := by
      unfold binWordToNat; rw [hx2]
      have hcon : sumPow2Bits L₂ (OracleCircuit.lookup (σ X₂)) = sumPow2Bits L₂ (fun j => (ρ y₂).testBit j) :=
        sumPow2Bits_congr fun j hj => by rw [hrow2 j hj, hs2 (ρ y₂) hle2 j hj]
      rw [hcon]; exact sumPow2Bits_testBit_eq_of_lt L₂ (ρ y₂) (Nat.lt_of_le_of_lt hle2 (nat_lt_two_pow_self L₂))
    rw [sat_binEqForm, decide_eq_true_eq, hval1, hval2, heqy]
  exact .weaken (fun _ mg => by
      simp only [gL, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at mg
      obtain ⟨s, hs, rfl⟩ := mg
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) h0

/-- Constructive elimination of `bindNumToBinForm yVar Z C Xnew nBase body` in `V¹` (`V1SOProof`). -/
theorem v1_bindNumToBin_elim (yVar Z C Xnew nBase : Nat) (body : SOForm) {Γ Δ : List SOForm}
    (floor : Nat := 0) (hZC : Z ≠ C) (hZX : Z ≠ Xnew) (hCX : C ≠ Xnew)
    (hbody : ∀ Cw Xw : Nat, max floor (max Z (max C (max Xnew (maxStrVarSO body)))) < Cw →
      Cw < Xw →
      V1SOProof
        (.s0 (.eq (.len Xw) (.add (.len Z) .one)) ::
          .s0 (.bAll nBase (.add (.len Z) .one)
            (.iff (.mem (.var nBase) Xw) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) Cw))) ::
          .s0 (.eq (.len Cw) (.mul (.add (.add (.len Z) .one) .one) (.add (.len Z) .one))) ::
          .s0 (isCounterTableForm Cw Z nBase) ::
          renameFreeStrSO Xnew Xw (renameFreeStrSO C Cw body) :: Γ) Δ) :
    V1SOProof (bindNumToBinForm yVar Z C Xnew nBase body :: Γ) Δ := by
  dsimp only [bindNumToBinForm]
  let fl := max floor (max Z (max C (max Xnew (maxStrVarSO body))))
  refine v1_exStrL_any fl fun Cw hCw _ => ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_s0]
  dsimp only [renameFreeStrSO, renameStrTerm]
  simp only [hZC, hCX.symm, ↓reduceIte]
  have hct : renameStrS0 C Cw (isCounterTableForm C Z nBase) = isCounterTableForm Cw Z nBase := by
    dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
      renameStrS0, renameStrTerm]
    simp only [hZC, ↓reduceIte]
  have hrow_c : renameStrS0 C Cw (.bAll nBase (.add (.len Z) .one)
      (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) C))) =
      .bAll nBase (.add (.len Z) .one)
        (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) Cw)) := by
    dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [hZC, hCX.symm, ↓reduceIte]
  rw [hct]
  refine v1_wSwapL (.andL (v1_wSwapL ?_))
  refine v1_exStrL_any (max fl Cw) fun Xw hXw _ => ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_s0, hrow_c]
  have hrow_x : renameStrS0 Xnew Xw (.bAll nBase (.add (.len Z) .one)
      (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) Cw))) =
      .bAll nBase (.add (.len Z) .one)
        (.iff (.mem (.var nBase) Xw) (.mem (.add (.mul (.var yVar) (.add (.len Z) .one)) (.var nBase)) Cw)) := by
    dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [hZX, show Cw ≠ Xnew by omega, ↓reduceIte]
  rw [hrow_x]
  refine v1_wSwapL (.andL ?_)
  exact .weaken (fun _ mg => by
      simp only [List.mem_cons] at mg
      rcases mg with rfl | rfl | rfl | rfl | rfl | m
      · exact List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      · exact List.Mem.tail _ List.mem_cons_self
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m)))))
    (fun _ m => m) (hbody Cw Xw (by omega) (by omega))

/-- Substituting the bound row index variable inside `bindNumToBinForm` rebinds the counter lookup. -/
theorem v1_substNumSO_bindNumToBinForm {yVar Z C Xnew nRec vJ : Nat} {body : SOForm}
    (hZC : Z ≠ C) (_hZX : Z ≠ Xnew) (hCX : C ≠ Xnew)
    (hyn : yVar < nRec) (_hvJ_y : yVar < vJ) (hvJ_n : nRec < vJ)
    (hb_free : hasFreeNumSO yVar body = false)
    (hb_cap : noCaptureSubstSO yVar (.var vJ) body = true) :
    V1Iff [] (substNumSO yVar (.var vJ) (bindNumToBinForm yVar Z C Xnew nRec body))
      (bindNumToBinForm vJ Z C Xnew nRec body) := by
  dsimp only [bindNumToBinForm]
  rw [substNumSO_exStr, substNumSO_and, substNumSO_exStr, substNumSO_and]
  dsimp only [NumTerm.substNum]
  refine v1_exStr_congr (floor := max Z (max C (max Xnew (maxStrVarSO body))))
    (v1_s0_1 (Γ := []) (d := .eq _ _) fun _ _ _ => by simp only [satSigmaB0, decide_eq_true_eq])
    fun Cw hCw _ _ _ _ _ => ?_
  rw [renameFreeStrSO_and, renameFreeStrSO_and]
  have hex_ren : ∀ φ : SOForm,
      renameFreeStrSO C Cw (.exStr Xnew (.add (.len Z) .one) φ) =
      .exStr Xnew (.add (.len Z) .one) (renameFreeStrSO C Cw φ) := fun φ => by
    dsimp only [renameFreeStrSO, renameStrTerm]; simp only [hZC, hCX.symm, ↓reduceIte]
  rw [hex_ren, hex_ren]
  refine V1Iff.and ?_ ?_
  · refine ⟨?_, ?_⟩
    · have hct := v1_applyOps_congr (.s0 (isCounterTableForm C Z nRec))
          [.inr (C, Cw), .inl (yVar, .var vJ)] [.inr (C, Cw)] trivial trivial fun ρ σ =>
        ⟨fun x hx => by
            have hne : x ≠ yVar := fun e => by
              rw [e] at hx; dsimp only [hasFreeNumSO] at hx
              rw [hasFreeNumS0_isCounterTableForm] at hx; exact Bool.noConfusion hx
            exact updateEnv_ne _ _ hne,
         fun _ _ => rfl⟩
      rw [applyOps_s0, applyOps_s0] at hct
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hct.1
    · have hct := v1_applyOps_congr (.s0 (isCounterTableForm C Z nRec))
          [.inr (C, Cw), .inl (yVar, .var vJ)] [.inr (C, Cw)] trivial trivial fun ρ σ =>
        ⟨fun x hx => by
            have hne : x ≠ yVar := fun e => by
              rw [e] at hx; dsimp only [hasFreeNumSO] at hx
              rw [hasFreeNumS0_isCounterTableForm] at hx; exact Bool.noConfusion hx
            exact updateEnv_ne _ _ hne,
         fun _ _ => rfl⟩
      rw [applyOps_s0, applyOps_s0] at hct
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hct.2
  · refine v1_exStr_congr (floor := max Z (max C (max Cw (max Xnew (maxStrVarSO body)))))
        (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
          (v1_s0_1 (Γ := []) (d := .eq (.add (.len Z) .one) (.add (.len Z) .one))
            fun _ _ _ => by simp only [satSigmaB0, decide_eq_true_eq]))
        fun Xw hXw _ _ _ _ _ => ?_
    rw [renameFreeStrSO_and, renameFreeStrSO_and]
    refine V1Iff.and ?_ ?_
    · rw [substNumSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0, renameFreeStrSO_s0]
      let row : Nat → SigmaB0Form := fun y =>
        .bAll nRec (.add (.len Z) .one)
          (.iff (.mem (.var nRec) Xnew) (.mem (.add (.mul (.var y) (.add (.len Z) .one)) (.var nRec)) C))
      refine ⟨.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_1 (Γ := [renameStrS0 Xnew Xw (renameStrS0 C Cw ((row yVar).substNum yVar (.var vJ)))])
            (d := renameStrS0 Xnew Xw (renameStrS0 C Cw (row vJ))) fun ρ σ hall => ?_),
        .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_1 (Γ := [renameStrS0 Xnew Xw (renameStrS0 C Cw (row vJ))])
            (d := renameStrS0 Xnew Xw (renameStrS0 C Cw ((row yVar).substNum yVar (.var vJ)))) fun ρ σ hall => ?_)⟩
      · have h := hall _ List.mem_cons_self
        rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum] at h
        rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0']
        simp only [row, satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true, List.mem_range,
          satSigmaB0_iff, beq_iff_eq] at h ⊢
        intro u hu; have hu' := h u hu
        simp only [updateEnv_same, updateEnv_ne _ _ (by omega : yVar ≠ nRec),
          updateEnv_ne _ _ (by omega : vJ ≠ nRec)] at hu' ⊢
        exact hu'
      · have h := hall _ List.mem_cons_self
        rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0', satSigmaB0_substNum]
        rw [satSigmaB0_renameStrS0', satSigmaB0_renameStrS0'] at h
        simp only [row, satSigmaB0, NumTerm.eval, NumTerm.evalLen, List.all_eq_true, List.mem_range,
          satSigmaB0_iff, beq_iff_eq] at h ⊢
        intro u hu; have hu' := h u hu
        simp only [updateEnv_same, updateEnv_ne _ _ (by omega : yVar ≠ nRec),
          updateEnv_ne _ _ (by omega : vJ ≠ nRec)] at hu' ⊢
        exact hu'
    · have hb := v1_applyOps_congr body
          [.inr (Xnew, Xw), .inr (C, Cw), .inl (yVar, .var vJ)] [.inr (Xnew, Xw), .inr (C, Cw)]
          (opsNoCapture_cons_str (by omega) (opsNoCapture_cons_str (by omega) (opsNoCapture_single_num hb_cap)))
          (opsNoCapture_cons_str (by omega) (opsNoCapture_cons_str (by omega) (opsNoCapture_nil body)))
          fun ρ σ => ⟨fun x hx => by
            have hne : x ≠ yVar := fun e => by rw [e, hb_free] at hx; exact Bool.noConfusion hx
            exact updateEnv_ne _ _ hne, fun _ _ => rfl⟩
      exact ⟨.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hb.1,
        .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hb.2⟩

private theorem v1_rsuvBussAux_substNum_unused {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nB sB x y : Nat)
    (hy : maxNumVarSO (rsuvBussAux pol sMap nB sB φ) < y) :
    V1Iff [] (substNumSO x (.var y) (rsuvBussAux pol sMap nB sB φ)) (rsuvBussAux pol sMap nB sB φ) :=
  v1_substNumSO_unused_iff (hasFreeNumSO_rsuvBussAux φ pol sMap nB sB x) (noCaptureSubstSO_var_of_gt hy)

private theorem renameStrS0_binEqForm_right {X Y Z vj : Nat} (hX : X ≠ Y) :
    renameStrS0 Y Z (binEqForm X Y vj) = binEqForm X Z vj := by
  dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  simp only [hX, ↓reduceIte]

private theorem renameStrS0_binEqForm_left {Y Z W vj : Nat} (hW : W ≠ Y) :
    renameStrS0 Y Z (binEqForm Y W vj) = binEqForm Z W vj := by
  dsimp only [binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  simp only [hW, ↓reduceIte]

private theorem renameStrS0_binLeForm_left {Y Z W nB : Nat} (hW : W ≠ Y) :
    renameStrS0 Y Z (binLeForm Y W nB) = binLeForm Z W nB := by
  dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  simp only [hW, ↓reduceIte]

private theorem renameStrS0_binLeForm_right {X Y Z nB : Nat} (hX : X ≠ Y) :
    renameStrS0 Y Z (binLeForm X Y nB) = binLeForm X Z nB := by
  dsimp only [binLeForm, binEqForm, SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
  simp only [hX, ↓reduceIte]

private theorem v1_quantB_imp {ctx₁ ctx₂ : Nat} (useEx : Bool) (t₁ : PV1Term false ctx₁) (t₂ : PV1Term false ctx₂)
    (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (P Q : SOForm) (Γ₀ : List SOForm)
    (floor₁ floor₂ : Nat := 0)
    (_hp1 : 0 < nB₁) (hp2 : 0 < nB₂)
    (_hs1 : ∀ i, sMap₁ i < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁.toFunc ≤ sMap₁ i)
    (hs2 : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂.toFunc ≤ sMap₂ i)
    (hz1 : ∀ i, sB₁ ≠ sMap₁ i) (hz2 : ∀ i, sB₂ ≠ sMap₂ i)
    (hFree1 : hasFreeStrSO sB₁ P = false) (hFree2 : hasFreeStrSO sB₂ Q = false)
    (hBnd1 : ∀ X, sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P) < X → hasBoundStrSO X P = false)
    (hBnd2 : ∀ X, sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X → hasBoundStrSO X Q = false)
    (hEq_t : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hPQ : ∀ X₁ X₂ : Nat,
      max floor₁ (sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P)) < X₁ →
      max floor₂ (sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q)) < X₂ →
      V1SOProof (renameFreeStrSO (sB₁ + 1) X₁ P :: .s0 (binEqForm X₁ X₂ 0) :: Γ₀)
        [renameFreeStrSO (sB₂ + 1) X₂ Q]) :
    V1SOProof (rsuvQuantBAux useEx t₁ sMap₁ nB₁ sB₁ P :: Γ₀)
      [rsuvQuantBAux useEx t₂ sMap₂ nB₂ sB₂ Q] := by
  let fl1 := max floor₁ (sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P))
  let fl2 := max floor₂ (sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q))
  cases useEx <;> dsimp only [rsuvQuantBAux] <;>
    refine v1_bindPV1Term_elim_any t₁ sMap₁ sB₁ nB₁ (sB₁ + 2) (sB₁ + 2 + pv1StrSpan t₁.toFunc) _
      (by omega) hz1 fun W₁ hW1 _ => ?_ <;>
    refine v1_bindPV1Term_exists_any t₂ sMap₂ sB₂ nB₂ (sB₂ + 2) _ (max fl1 (max fl2 W₁)) hp2 hs2 (by omega) hz2
      fun W₂ hW2 => ?_
  · have hr1 : renameFreeStrSO sB₁ W₁ (.allStr (sB₁ + 1) (.len sB₁)
        (.or (.s0 (.neg (binLeForm (sB₁ + 1) sB₁ nB₁))) P)) =
        .allStr (sB₁ + 1) (.len W₁) (.or (.s0 (.neg (binLeForm (sB₁ + 1) W₁ nB₁))) P) := by
      dsimp only [renameFreeStrSO, renameStrTerm]; simp only [show sB₁ + 1 ≠ sB₁ by omega, ↓reduceIte]
      rw [renameFreeStrSO_unused hFree1]
      congr 2; dsimp only [renameStrS0]; rw [renameStrS0_binLeForm_right (show sB₁ + 1 ≠ sB₁ by omega)]
    have hr2 : renameFreeStrSO sB₂ W₂ (.allStr (sB₂ + 1) (.len sB₂)
        (.or (.s0 (.neg (binLeForm (sB₂ + 1) sB₂ nB₂))) Q)) =
        .allStr (sB₂ + 1) (.len W₂) (.or (.s0 (.neg (binLeForm (sB₂ + 1) W₂ nB₂))) Q) := by
      dsimp only [renameFreeStrSO, renameStrTerm]; simp only [show sB₂ + 1 ≠ sB₂ by omega, ↓reduceIte]
      rw [renameFreeStrSO_unused hFree2]
      congr 2; dsimp only [renameStrS0]; rw [renameStrS0_binLeForm_right (show sB₂ + 1 ≠ sB₂ by omega)]
    rw [hr1, hr2]
    dsimp only [fl1, fl2] at hW2
    refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m2 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m2)))))
        (fun _ m => m) (hEq_t W₁ W₂ (Or.inr (by omega)) (Or.inr (by omega)))) ?_
    refine v1_allStrR_any (max fl1 (max fl2 (max W₁ W₂))) fun X₂ hX2 _ => ?_
    have hX2_m2 : max fl2 (max W₁ W₂) < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2
    have hX2_fl2 : fl2 < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2_m2
    have hX2_bnd2 : sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X₂ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2_fl2
    have hW2_m1 : max fl1 (max fl2 W₁) < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2
    have hW2_m2 : max fl2 W₁ < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_m1
    have hW2_fl2 : fl2 < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2_m2
    have hW2_bnd2 : sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < W₂ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl2
    have hW2_ne : W₂ ≠ sB₂ + 1 := Nat.ne_of_gt (by omega)
    rw [renameFreeStrSO_or, renameFreeStrSO_s0]
    have hle2 : renameStrS0 (sB₂ + 1) X₂ (.neg (binLeForm (sB₂ + 1) W₂ nB₂)) = .neg (binLeForm X₂ W₂ nB₂) := by
      dsimp only [renameStrS0]; rw [renameStrS0_binLeForm_left hW2_ne]
    rw [hle2]
    refine .orR ?_
    have hdec : V1SOProof [.s0 (.eq (.len X₂) (.len W₂))]
        [.s0 (.neg (binLeForm X₂ W₂ nB₂)), .s0 (binLeForm X₂ W₂ nB₂)] := by
      have hv := v1_s0_valid ([] : List SigmaB0Form) [.neg (binLeForm X₂ W₂ nB₂), binLeForm X₂ W₂ nB₂] fun ρ σ _ => by
        cases hb : satSigmaB0 ρ σ (binLeForm X₂ W₂ nB₂) with
        | true => exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩
        | false => refine ⟨_, List.mem_cons_self, ?_⟩; dsimp only [satSigmaB0]; rw [hb]; rfl
      rw [List.map_nil, List.map_cons, List.map_cons, List.map_nil] at hv
      exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m) hv
    refine .cut (.s0 (binLeForm X₂ W₂ nB₂))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) hdec) ?_
    refine v1_cut1L (.s0 (binEqForm W₂ W₁ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ m => m) (v1_s0_1 (Γ := [binEqForm W₁ W₂ 0]) (d := binEqForm W₂ W₁ 0) fun ρ σ h => by
          have ha := h _ List.mem_cons_self; simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha.symm)) ?_
    refine .cut (.exStr (sB₁ + 1) (.len W₁) (.and (.s0 (binEqForm X₂ (sB₁ + 1) 0)) (.s0 (binLeForm (sB₁ + 1) W₁ nB₂))))
      (v1_binCopy_trunc X₂ W₂ W₁ (sB₁ + 1) nB₂ 0 (by omega) (by omega)
        (List.Mem.tail _ List.mem_cons_self) List.mem_cons_self) ?_
    refine v1_exStrL_any (max fl1 (max fl2 (max W₁ (max W₂ X₂)))) fun X₁ hX1 _ => ?_
    have hX1_fl1 : fl1 < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
    have hX1_bnd1 : sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P) < X₁ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX1_fl1
    have hX2_ne_sb1 : X₂ ≠ sB₁ + 1 := by
      have hX2_fl1 : fl1 < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
      have hX2_bnd1 : sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P) < X₂ :=
        Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2_fl1
      omega
    have hW1_ne : W₁ ≠ sB₁ + 1 := by
      have hW1_span : sB₁ + 2 + pv1StrSpan t₁.toFunc < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
      omega
    rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_s0,
      renameStrS0_binEqForm_right hX2_ne_sb1,
      renameStrS0_binLeForm_left hW1_ne]
    refine v1_wSwapL (.andL ?_)
    refine v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm X₂ X₁ 0]) (d := binEqForm X₁ X₂ 0) fun ρ σ h => by
          have ha := h _ List.mem_cons_self; simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha.symm)) ?_
    refine v1_focusL (A := .allStr (sB₁ + 1) (.len W₁) (.or (.s0 (.neg (binLeForm (sB₁ + 1) W₁ nB₁))) P))
      ?all_in (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail))
    refine .allStrL X₁ (hBnd1 X₁ hX1_bnd1)
      (.ax (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))) List.mem_cons_self) ?_
    rw [renameFreeStrSO_or, renameFreeStrSO_s0]
    have hle1 : renameStrS0 (sB₁ + 1) X₁ (.neg (binLeForm (sB₁ + 1) W₁ nB₁)) = .neg (binLeForm X₁ W₁ nB₁) := by
      dsimp only [renameStrS0]; rw [renameStrS0_binLeForm_left hW1_ne]
    rw [hle1]
    refine .orL ?_ ?_
    · have hs0 : V1SOProof [.s0 (.neg (binLeForm X₁ W₁ nB₁)), .s0 (binLeForm X₁ W₁ nB₂)] [] := by
        have h := v1_s0_0 (Γ := [.neg (binLeForm X₁ W₁ nB₁), binLeForm X₁ W₁ nB₂]) fun ρ σ h => by
          have ha := h _ List.mem_cons_self
          have hb := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [satSigmaB0] at ha
          rw [sat_binLeForm, Bool.not_eq_true', decide_eq_false_iff_not] at ha
          rw [sat_binLeForm, decide_eq_true_eq] at hb; exact ha hb
        simpa [List.map_cons, List.map_nil] using h
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            List.mem_cons_self))) fun m0 => False.elim (List.not_mem_nil m0))
        (fun _ m => False.elim (List.not_mem_nil m)) hs0
    · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m => by
            simp only [List.mem_cons, m, or_true])
        (fun _ md => (List.mem_cons.mp md).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
          fun m0 => False.elim (List.not_mem_nil m0))
        (hPQ X₁ X₂ hX1_fl1 hX2_fl2)
  · have hr1 : renameFreeStrSO sB₁ W₁ (.exStr (sB₁ + 1) (.len sB₁) (.and (.s0 (binLeForm (sB₁ + 1) sB₁ nB₁)) P)) =
        .exStr (sB₁ + 1) (.len W₁) (.and (.s0 (binLeForm (sB₁ + 1) W₁ nB₁)) P) := by
      dsimp only [renameFreeStrSO, renameStrTerm]; simp only [show sB₁ + 1 ≠ sB₁ by omega, ↓reduceIte]
      rw [renameStrS0_binLeForm_right (show sB₁ + 1 ≠ sB₁ by omega), renameFreeStrSO_unused hFree1]
    have hr2 : renameFreeStrSO sB₂ W₂ (.exStr (sB₂ + 1) (.len sB₂) (.and (.s0 (binLeForm (sB₂ + 1) sB₂ nB₂)) Q)) =
        .exStr (sB₂ + 1) (.len W₂) (.and (.s0 (binLeForm (sB₂ + 1) W₂ nB₂)) Q) := by
      dsimp only [renameFreeStrSO, renameStrTerm]; simp only [show sB₂ + 1 ≠ sB₂ by omega, ↓reduceIte]
      rw [renameStrS0_binLeForm_right (show sB₂ + 1 ≠ sB₂ by omega), renameFreeStrSO_unused hFree2]
    rw [hr1, hr2]
    have hW1_span : sB₁ + 2 + pv1StrSpan t₁.toFunc < W₁ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
    have hW2_m1 : max fl1 (max fl2 W₁) < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2
    have hW2_m2 : max fl2 W₁ < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_m1
    have hW2_fl2 : fl2 < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2_m2
    have hW2_bnd2 : sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < W₂ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl2
    have hW1_ne : W₁ ≠ sB₁ + 1 := Nat.ne_of_gt (by omega)
    have hW2_ne : W₂ ≠ sB₂ + 1 := Nat.ne_of_gt (by omega)
    have hW2_span : sB₂ + 2 + pv1StrSpan t₂.toFunc ≤ W₂ := by omega
    refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
          fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
            fun m2 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m2)))))
        (fun _ m => m) (hEq_t W₁ W₂ (Or.inr (Nat.le_of_lt hW1_span)) (Or.inr hW2_span))) ?_
    refine v1_focusL (A := .exStr (sB₁ + 1) (.len W₁) (.and (.s0 (binLeForm (sB₁ + 1) W₁ nB₁)) P))
      ?ex_in (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
    refine v1_exStrL_any (max fl1 (max fl2 (max W₁ W₂))) fun X₁ hX1 _ => ?_
    have hX1_fl1 : fl1 < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
    have hX1_m2 : max fl2 (max W₁ W₂) < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX1
    have hX1_fl2 : fl2 < X₁ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1_m2
    have hX1_bnd2 : sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X₁ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX1_fl2
    have hX1_ne_sb2 : X₁ ≠ sB₂ + 1 := Nat.ne_of_gt (by omega)
    rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameStrS0_binLeForm_left hW1_ne]
    refine v1_wSwapL (.andL ?_)
    refine .cut (.exStr (sB₂ + 1) (.len W₂) (.and (.s0 (binEqForm X₁ (sB₂ + 1) 0)) (.s0 (binLeForm (sB₂ + 1) W₂ nB₁))))
      (v1_binCopy_trunc X₁ W₁ W₂ (sB₂ + 1) nB₁ 0 hX1_ne_sb2 hW2_ne
        List.mem_cons_self (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))) ?_
    refine v1_exStrL_any (max fl1 (max fl2 (max W₁ (max W₂ X₁)))) fun X₂ hX2 _ => ?_
    have hX2_m2 : max fl2 (max W₁ (max W₂ X₁)) < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2
    have hX2_fl2 : fl2 < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2_m2
    have hX2_bnd2 : sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X₂ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2_fl2
    rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameFreeStrSO_s0,
      renameStrS0_binEqForm_right hX1_ne_sb2,
      renameStrS0_binLeForm_left hW2_ne]
    refine v1_wSwapL (.andL ?_)
    refine .exStrR X₂ (by dsimp only [hasBoundStrSO]; simp only [hBnd2 X₂ hX2_bnd2]; rfl)
      (.ax (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)) List.mem_cons_self) ?_
    rw [renameFreeStrSO_and, renameFreeStrSO_s0, renameStrS0_binLeForm_left hW2_ne]
    refine .andR ?_ ?_
    · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binLeForm X₂ W₂ nB₁]) (d := binLeForm X₂ W₂ nB₂) fun ρ σ h => by
          have ha := h _ List.mem_cons_self; rwa [sat_binLeForm] at ha ⊢)
    · exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m => by
            simp only [List.mem_cons, m, or_true])
        (fun _ m => m) (hPQ X₁ X₂ hX1_fl1 hX2_fl2)

/-- Equivalence of bounded string quantifiers `rsuvQuantBAux` under term/body equivalence. -/
theorem v1_quantB_equiv {ctx₁ ctx₂ : Nat} (useEx : Bool) (t₁ : PV1Term false ctx₁) (t₂ : PV1Term false ctx₂)
    (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (P Q : SOForm) (Γ₀ : List SOForm)
    (floor₁ floor₂ : Nat := 0) (hp1 : 0 < nB₁) (hp2 : 0 < nB₂)
    (hs1 : ∀ i, sMap₁ i < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁.toFunc ≤ sMap₁ i)
    (hs2 : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂.toFunc ≤ sMap₂ i)
    (hz1 : ∀ i, sB₁ ≠ sMap₁ i) (hz2 : ∀ i, sB₂ ≠ sMap₂ i)
    (hFree1 : hasFreeStrSO sB₁ P = false) (hFree2 : hasFreeStrSO sB₂ Q = false)
    (hBnd1 : ∀ X, sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P) < X → hasBoundStrSO X P = false)
    (hBnd2 : ∀ X, sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X → hasBoundStrSO X Q = false)
    (hEq_t : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hPQ : ∀ X₁ X₂ : Nat,
      max floor₁ (sB₁ + 2 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P)) < X₁ →
      max floor₂ (sB₂ + 2 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q)) < X₂ →
      V1Iff (.s0 (binEqForm X₁ X₂ 0) :: Γ₀) (renameFreeStrSO (sB₁ + 1) X₁ P) (renameFreeStrSO (sB₂ + 1) X₂ Q)) :
    V1Iff Γ₀ (rsuvQuantBAux useEx t₁ sMap₁ nB₁ sB₁ P) (rsuvQuantBAux useEx t₂ sMap₂ nB₂ sB₂ Q) := by
  constructor
  · exact v1_quantB_imp useEx t₁ t₂ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ P Q Γ₀ floor₁ floor₂ hp1 hp2 hs1 hs2
      hz1 hz2 hFree1 hFree2 hBnd1 hBnd2 hEq_t
      fun X₁ X₂ h1 h2 => .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m => List.Mem.tail _
          (List.Mem.tail _ m)) (fun _ m => m) (hPQ X₁ X₂ h1 h2).1
  · refine v1_quantB_imp useEx t₂ t₁ sMap₂ sMap₁ nB₂ sB₂ nB₁ sB₁ Q P Γ₀ floor₂ floor₁ hp2 hp1 hs2 hs1
      hz2 hz1 hFree2 hFree1 hBnd2 hBnd1
      (fun W₂ W₁ h2 h1 => v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
        (v1_wSwapL (hEq_t W₁ W₂ h1 h2))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m0 =>
            False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_1 (Γ := [binEqForm W₁ W₂ 0]) (d := binEqForm W₂ W₁ 0) fun ρ σ h => by
            have ha := h _ List.mem_cons_self; simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha.symm)))
      fun X₂ X₁ h2 h1 =>
      v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self)
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m)
          (v1_s0_1 (Γ := [binEqForm X₂ X₁ 0]) (d := binEqForm X₁ X₂ 0) fun ρ σ h => by
            have ha := h _ List.mem_cons_self; simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢; exact ha.symm))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m =>
              List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) (fun _ m => m) (hPQ X₁ X₂ h1 h2).2)

private theorem hasFreeNumS0_row {yVar nRec Zt C Xnew x : Nat} (hx : x ≠ yVar) :
    hasFreeNumS0 x (.bAll nRec (.add (.len Zt) .one)
      (.iff (.mem (.var nRec) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len Zt) .one)) (.var nRec)) C))) =
      false := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, hasFreeNumS0, hasNumVarTerm]
  simp only [decide_eq_false hx.symm, Bool.or_false, Bool.false_or]
  rcases Decidable.em (nRec = x) with rfl | hnx
  · simp only [↓reduceIte]
  · simp only [hnx, ↓reduceIte, decide_false, Bool.or_self]

private theorem maxNumVarS0_isCounterTableForm (C Z nRec : Nat) :
    (isCounterTableForm C Z nRec).maxVar ≤ nRec + 2 := by
  dsimp only [isCounterTableForm, SigmaB0Form.maxVar]
  rw [maxVar_iff_eq, maxVar_xorForm_eq]
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega

/-- Maximum numeric variable index inside `bindNumToBinForm` is bounded by its binders and body. -/
theorem maxNumVarSO_bindNumToBinForm (yVar Zt C Xnew nRec : Nat) (body : SOForm) :
    maxNumVarSO (bindNumToBinForm yVar Zt C Xnew nRec body) ≤
      max yVar (max (nRec + 2) (maxNumVarSO body)) := by
  dsimp only [bindNumToBinForm, maxNumVarSO]
  have hct := maxNumVarS0_isCounterTableForm C Zt nRec
  have hrow : SigmaB0Form.maxVar (.bAll nRec (.add (.len Zt) .one)
      (.iff (.mem (.var nRec) Xnew)
        (.mem (.add (.mul (.var yVar) (.add (.len Zt) .one)) (.var nRec)) C))) ≤ max yVar nRec := by
    dsimp only [SigmaB0Form.maxVar]; rw [maxVar_iff_eq]; dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  dsimp only [NumTerm.maxVar]; omega

/-- Dropping an unused numeric variable substitution beneath a `bindNumToBinForm` variable binding. -/
theorem v1_subst2_bindNumToBinForm_drop {z y Zt C Xnew nRec k j : Nat} {body : SOForm}
    (hzy : z ≠ y) (hzb : hasFreeNumSO z body = false)
    (hmax : maxNumVarSO (bindNumToBinForm y Zt C Xnew nRec body) < min k j) :
    V1Iff []
      (substNumSO y (.var j) (substNumSO z (.var k) (bindNumToBinForm y Zt C Xnew nRec body)))
      (substNumSO y (.var j) (bindNumToBinForm y Zt C Xnew nRec body)) := by
  refine v1_applyOps_congr (bindNumToBinForm y Zt C Xnew nRec body)
    [.inl (y, .var j), .inl (z, .var k)] [.inl (y, .var j)]
    (opsNoCapture_cons_num (Nat.lt_of_lt_of_le hmax (Nat.min_le_right _ _))
      (opsNoCapture_cons_num (Nat.lt_of_lt_of_le hmax (Nat.min_le_left _ _)) (opsNoCapture_nil _)))
    (opsNoCapture_cons_num (Nat.lt_of_lt_of_le hmax (Nat.min_le_right _ _)) (opsNoCapture_nil _))
    fun ρ σ => ⟨fun x hx => by
      have hne : x ≠ z := fun e => by
        rw [e, hasFreeNumSO_bindNumToBinForm y Zt C Xnew nRec z body hzy hzb] at hx; exact Bool.noConfusion hx
      dsimp only [evalOps]
      rcases Decidable.em (x = y) with rfl | hxy
      · rw [updateEnv_ne _ _ hzy.symm]
      · rw [updateEnv_ne _ _ hne, updateEnv_ne _ _ hxy], fun _ _ => rfl⟩

/-- Renaming the base string variable of `bindNumToBinForm` updates its base slot cleanly. -/
theorem renameFreeStrSO_bindNumToBinForm_base {Zt W C Xnew yVar nRec : Nat} (P : SOForm)
    (hZC : Zt ≠ C) (hZX : Zt ≠ Xnew) (hP : hasFreeStrSO Zt P = false) :
    renameFreeStrSO Zt W (bindNumToBinForm yVar Zt C Xnew nRec P) =
      bindNumToBinForm yVar W C Xnew nRec P := by
  dsimp only [bindNumToBinForm, renameFreeStrSO, renameStrTerm]
  simp only [hZC.symm, hZX.symm, ↓reduceIte]
  have hct : renameStrS0 Zt W (isCounterTableForm C Zt nRec) = isCounterTableForm C W nRec := by
    dsimp only [isCounterTableForm, SigmaB0Form.xorForm, SigmaB0Form.iff, SigmaB0Form.imp,
      renameStrS0, renameStrTerm]; simp only [hZC.symm, ↓reduceIte]
  have hrow : renameStrS0 Zt W (.bAll nRec (.add (.len Zt) .one)
      (.iff (.mem (.var nRec) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len Zt) .one)) (.var nRec)) C))) =
      .bAll nRec (.add (.len W) .one)
        (.iff (.mem (.var nRec) Xnew) (.mem (.add (.mul (.var yVar) (.add (.len W) .one)) (.var nRec)) C)) := by
    dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, renameStrS0, renameStrTerm]
    simp only [hZC.symm, hZX.symm, ↓reduceIte]
  rw [hct, hrow, renameFreeStrSO_unused hP]

private theorem v1_quantSharp_imp {ctx₁ ctx₂ : Nat} (useEx : Bool) (t₁ : PV1Term false ctx₁) (t₂ : PV1Term false ctx₂)
    (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (P Q : SOForm) (Γ₀ : List SOForm)
    (floor₁ floor₂ : Nat := 0)
    (hs2 : ∀ i, sMap₂ i < sB₂ + 3 ∨ sB₂ + 3 + pv1StrSpan t₂.toFunc ≤ sMap₂ i)
    (hz1 : ∀ i, sB₁ ≠ sMap₁ i) (hz2 : ∀ i, sB₂ ≠ sMap₂ i)
    (hFree1Z : hasFreeStrSO sB₁ P = false) (hFree1C : hasFreeStrSO (sB₁ + 1) P = false)
    (hFree2Z : hasFreeStrSO sB₂ Q = false) (hFree2C : hasFreeStrSO (sB₂ + 1) Q = false)
    (hNumFree1K : hasFreeNumSO nB₁ P = false) (hNumFree1J : hasFreeNumSO (nB₁ + 1) P = false)
    (hNumFree2K : hasFreeNumSO nB₂ Q = false) (hNumFree2J : hasFreeNumSO (nB₂ + 1) Q = false)
    (hEq_t : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 3 ∨ sB₁ + 3 + pv1StrSpan t₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 3 ∨ sB₂ + 3 + pv1StrSpan t₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁.toFunc sMap₁ W₁ (nB₁ + 2) (sB₁ + 3) ::
        pv1FuncEval t₂.toFunc sMap₂ W₂ (nB₂ + 2) (sB₂ + 3) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hPQ : ∀ X₁ X₂ : Nat,
      max floor₁ (sB₁ + 3 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P)) < X₁ →
      max floor₂ (sB₂ + 3 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q)) < X₂ →
      V1SOProof (renameFreeStrSO (sB₁ + 2) X₁ P :: .s0 (binEqForm X₁ X₂ 0) :: Γ₀)
        [renameFreeStrSO (sB₂ + 2) X₂ Q]) :
    V1SOProof (rsuvQuantSharpAux useEx t₁ sMap₁ nB₁ sB₁ P :: Γ₀)
      [rsuvQuantSharpAux useEx t₂ sMap₂ nB₂ sB₂ Q] := by
  let fl1 := max floor₁ (sB₁ + 3 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P))
  let fl2 := max floor₂ (sB₂ + 3 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q))
  let flN := max (nB₁ + 6) (max (nB₂ + 6) (max (maxNumVarSO P) (max (maxNumVarSO Q) (maxNumList Γ₀))))
  dsimp only [rsuvQuantSharpAux]
  refine v1_bindPV1Term_elim_any t₁ sMap₁ sB₁ (nB₁ + 2) (sB₁ + 3) (sB₁ + 3 + pv1StrSpan t₁.toFunc) _
    (by omega) hz1 fun W₁ hW1 _ => ?_
  refine v1_bindPV1Term_exists_any t₂ sMap₂ sB₂ (nB₂ + 2) (sB₂ + 3) _ (max fl1 (max fl2 W₁))
    (by omega) hs2 (by omega) hz2 fun W₂ hW2 => ?_
  have hW1_span : sB₁ + 3 + pv1StrSpan t₁.toFunc < W₁ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW1
  have hW2_m1 : max fl1 (max fl2 W₁) < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2
  have hW2_m2 : max fl2 W₁ < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_m1
  have hW2_fl2 : fl2 < W₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hW2_m2
  have hW2_bnd2 : sB₂ + 3 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < W₂ :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hW2_fl2
  have hW2_span : sB₂ + 3 + pv1StrSpan t₂.toFunc ≤ W₂ := by omega
  have hr_sub : ∀ (useEx : Bool) (nB sB W : Nat) (B : SOForm),
      sB + 2 < W → hasFreeStrSO sB B = false →
      renameFreeStrSO sB W (.bEx nB (.add (.len sB) .one)
        (.and (.s0 (isBinBitLenForm sB (.var nB) (nB + 2)))
          (if useEx then .bEx (nB + 1) (.add (.var nB) .one) (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)
           else .bAll (nB + 1) (.add (.var nB) .one) (bindNumToBinForm (nB + 1) sB (sB + 1) (sB + 2) (nB + 2) B)))) =
      .bEx nB (.add (.len W) .one)
        (.and (.s0 (isBinBitLenForm W (.var nB) (nB + 2)))
          (if useEx then .bEx (nB + 1) (.add (.var nB) .one) (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B)
           else .bAll (nB + 1) (.add (.var nB) .one) (bindNumToBinForm (nB + 1) W (sB + 1) (sB + 2) (nB + 2) B))) := by
    intro ue nB sB W B hW hFB
    have hbl : renameStrS0 sB W (isBinBitLenForm sB (.var nB) (nB + 2)) =
        isBinBitLenForm W (.var nB) (nB + 2) := by
      dsimp only [isBinBitLenForm, maxBitLenPredForm, SigmaB0Form.imp, renameStrS0, renameStrTerm]
      simp only [↓reduceIte]
    have hbn := renameFreeStrSO_bindNumToBinForm_base (Zt := sB) (W := W) (C := sB + 1)
      (Xnew := sB + 2) (yVar := nB + 1) (nRec := nB + 2) B
      (by omega : sB ≠ sB + 1) (by omega : sB ≠ sB + 2) hFB
    cases ue <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      dsimp only [renameFreeStrSO, renameStrTerm] <;>
      simp only [↓reduceIte, hbl, hbn]
  rw [hr_sub useEx nB₁ sB₁ W₁ P (by omega) hFree1Z, hr_sub useEx nB₂ sB₂ W₂ Q (by omega) hFree2Z]
  refine v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        fun m1 => (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self)
          fun m2 => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m2)))))
      (fun _ m => m) (hEq_t W₁ W₂ (Or.inr (Nat.le_of_lt hW1_span)) (Or.inr hW2_span))) ?_
  refine v1_focusL (A := .bEx nB₁ (.add (.len W₁) .one) _) ?_
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))))
  refine v1_bExL_any flN fun k₁ hk₁ _ => ?_
  refine v1_wSwapL (.andL ?_)
  have hk1_nb1 : nB₁ + 4 < k₁ := by omega
  have hk1_nb2 : nB₂ + 4 < k₁ := by omega
  have hmax_inner2 : maxNumVarSO
      (if useEx then .bEx (nB₂ + 1) (.add (.var nB₂) .one)
          (bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q)
        else .bAll (nB₂ + 1) (.add (.var nB₂) .one)
          (bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q)) < k₁ := by
    have hm2 := maxNumVarSO_bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q
    cases useEx <;> simp only [↓reduceIte, Bool.false_eq_true, maxNumVarSO, NumTerm.maxVar] <;> omega
  have hcap2 : noCaptureSubstSO nB₂ (.var k₁) _ = true :=
    noCaptureSubstSO_var_of_gt hmax_inner2
  have hlt_k1_W2 : V1SOProof
      [.s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)), .s0 (binEqForm W₁ W₂ 0)]
      [.s0 (.lt (.var k₁) (.add (.len W₂) .one))] :=
    v1_s0_1 (Γ := [isBinBitLenForm W₁ (.var k₁) (nB₁ + 2), binEqForm W₁ W₂ 0])
      (d := .lt (.var k₁) (.add (.len W₂) .one)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB₁ + 2), decide_eq_true_eq] at ha
      rw [sat_binEqForm, decide_eq_true_eq] at hb
      dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
      dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [ha, hb]
      exact Nat.lt_succ_of_le (bitLen_binWordToNat_le (σ W₂))
  have hbl2 : V1SOProof
      [.s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)), .s0 (binEqForm W₁ W₂ 0)]
      [.s0 ((isBinBitLenForm W₂ (.var nB₂) (nB₂ + 2)).substNum nB₂ (.var k₁))] :=
    v1_s0_1 (Γ := [isBinBitLenForm W₁ (.var k₁) (nB₁ + 2), binEqForm W₁ W₂ 0])
      (d := (isBinBitLenForm W₂ (.var nB₂) (nB₂ + 2)).substNum nB₂ (.var k₁)) fun ρ σ hall => by
      have ha := hall _ List.mem_cons_self
      have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB₁ + 2), decide_eq_true_eq] at ha
      rw [sat_binEqForm, decide_eq_true_eq] at hb
      rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB₂ ≠ nB₂ + 2),
        decide_eq_true_eq, updateEnv_same]
      dsimp only [NumTerm.eval, NumTerm.evalLen]; rw [ha, hb]
  refine v1_cut1L (.s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)))
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m0 =>
        False.elim (List.not_mem_nil m0)) (fun _ m => m)
      (v1_s0_1 (Γ := [(isBinBitLenForm W₁ (.var nB₁) (nB₁ + 2)).substNum nB₁ (.var k₁)])
        (d := isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)) fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        rw [satSigmaB0_substNum, sat_isBinBitLenForm_var (by omega : nB₁ ≠ nB₁ + 2),
          decide_eq_true_eq, updateEnv_same] at ha
        rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB₁ + 2), decide_eq_true_eq]; exact ha)) ?_
  refine .bExR (.var k₁)
    (by dsimp only [noCaptureSubstSO]; rw [Bool.true_and]; exact hcap2)
    (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self))))
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hlt_k1_W2)
    (.andR (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ List.mem_cons_self))))
          fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hbl2) ?_)
  refine v1_focusL (A := substNumSO nB₁ (.var k₁) _) ?_
    (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
  have hCore : ∀ (j : Nat) (Γ_j : List SOForm),
      max flN k₁ < j →
      .s0 (.lt (.var j) (.add (.var k₁) .one)) ∈ Γ_j →
      substNumSO (nB₁ + 1) (.var j) (substNumSO nB₁ (.var k₁)
        (bindNumToBinForm (nB₁ + 1) W₁ (sB₁ + 1) (sB₁ + 2) (nB₁ + 2) P)) ∈ Γ_j →
      .s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)) ∈ Γ_j →
      .s0 (binEqForm W₁ W₂ 0) ∈ Γ_j →
      (∀ a, a ∈ Γ₀ → a ∈ Γ_j) →
      V1SOProof Γ_j
        [substNumSO (nB₂ + 1) (.var j) (substNumSO nB₂ (.var k₁)
          (bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q))] := by
    intro j Γ_j hj hlt_j hinst_j hbl_j heq_j hΓ₀_j
    have hj_k1 : k₁ < j := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj
    have hj_flN : flN < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj
    have hd1 := v1_subst2_bindNumToBinForm_drop (z := nB₁) (y := nB₁ + 1) (Zt := W₁)
      (C := sB₁ + 1) (Xnew := sB₁ + 2) (nRec := nB₁ + 2) (k := k₁) (j := j) (body := P)
      (by omega) hNumFree1K
      (Nat.lt_of_le_of_lt (maxNumVarSO_bindNumToBinForm _ _ _ _ _ _) (by omega))
    have hd2 := v1_subst2_bindNumToBinForm_drop (z := nB₂) (y := nB₂ + 1) (Zt := W₂)
      (C := sB₂ + 1) (Xnew := sB₂ + 2) (nRec := nB₂ + 2) (k := k₁) (j := j) (body := Q)
      (by omega) hNumFree2K
      (Nat.lt_of_le_of_lt (maxNumVarSO_bindNumToBinForm _ _ _ _ _ _) (by omega))
    have hs1 := v1_substNumSO_bindNumToBinForm (yVar := nB₁ + 1) (Z := W₁) (C := sB₁ + 1)
      (Xnew := sB₁ + 2) (nRec := nB₁ + 2) (vJ := j) (body := P)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumFree1J
      (noCaptureSubstSO_var_of_gt (by omega))
    have hs2' := v1_substNumSO_bindNumToBinForm (yVar := nB₂ + 1) (Z := W₂) (C := sB₂ + 1)
      (Xnew := sB₂ + 2) (nRec := nB₂ + 2) (vJ := j) (body := Q)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hNumFree2J
      (noCaptureSubstSO_var_of_gt (by omega))
    have he1 := V1Iff.trans hd1 hs1
    have he2 := V1Iff.trans hd2 hs2'
    refine v1_cut1L (bindNumToBinForm j W₁ (sB₁ + 1) (sB₁ + 2) (nB₁ + 2) P)
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ hinst_j) fun m0 =>
          False.elim (List.not_mem_nil m0)) (fun _ m => m) he1.1) ?_
    refine v1_cut1R (A := bindNumToBinForm j W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q) ?_
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m0 =>
          False.elim (List.not_mem_nil m0)) (fun _ m => m) he2.2)
    refine v1_bindNumToBin_elim j W₁ (sB₁ + 1) (sB₁ + 2) (nB₁ + 2) P
      (max fl1 (max fl2 (max W₁ W₂))) (by omega) (by omega) (by omega) fun Cw₁ X₁ hCw1 hX1 => ?_
    have hCw1_fl1 : fl1 < Cw₁ :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw1)
    have hX1_fl1 : fl1 < X₁ := Nat.lt_trans hCw1_fl1 hX1
    have hCw1_fl2 : fl2 < Cw₁ :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hCw1))
    have hX1_fl2 : fl2 < X₁ := Nat.lt_trans hCw1_fl2 hX1
    rw [renameFreeStrSO_unused hFree1C]
    refine v1_bindNumToBin_exists j W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q
      (by omega) (by omega) (by omega) (by omega)
      fun Cw₂ X₂ hCw2 hX2 _ _ => ?_
    have hX2_fl2 : fl2 < X₂ := Nat.lt_trans hW2_fl2 (Nat.lt_trans hCw2 hX2)
    have hX2_bnd2 : sB₂ + 3 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q) < X₂ :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hX2_fl2
    rw [renameFreeStrSO_unused hFree2C]
    have hLe1 : V1SOProof
        [.s0 (.lt (.var j) (.add (.var k₁) .one)), .s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2))]
        [.s0 (.le (.var j) (.add (.len W₁) .one))] :=
      v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one), isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)])
        (d := .le (.var j) (.add (.len W₁) .one)) fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [satSigmaB0] at ha; rw [decide_eq_true_eq] at ha
        dsimp only [NumTerm.eval, NumTerm.evalLen] at ha
        rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB₁ + 2), decide_eq_true_eq] at hb
        dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        have hbl := bitLen_binWordToNat_le (σ W₁)
        exact Nat.le_trans (Nat.le_of_lt_succ (hb ▸ ha)) (Nat.le_trans hbl (Nat.le_succ _))
    have hLe2 : V1SOProof
        [.s0 (.lt (.var j) (.add (.var k₁) .one)), .s0 (isBinBitLenForm W₁ (.var k₁) (nB₁ + 2)),
          .s0 (binEqForm W₁ W₂ 0)]
        [.s0 (.le (.var j) (.add (.len W₂) .one))] :=
      v1_s0_1 (Γ := [.lt (.var j) (.add (.var k₁) .one), isBinBitLenForm W₁ (.var k₁) (nB₁ + 2),
          binEqForm W₁ W₂ 0]) (d := .le (.var j) (.add (.len W₂) .one)) fun ρ σ hall => by
        have ha := hall _ List.mem_cons_self
        have hb := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hc := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [satSigmaB0] at ha; rw [decide_eq_true_eq] at ha
        dsimp only [NumTerm.eval, NumTerm.evalLen] at ha
        rw [sat_isBinBitLenForm_var (by omega : k₁ ≠ nB₁ + 2), decide_eq_true_eq] at hb
        rw [sat_binEqForm, decide_eq_true_eq] at hc
        dsimp only [satSigmaB0]; rw [decide_eq_true_eq]
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        have hbl := bitLen_binWordToNat_le (σ W₂)
        exact Nat.le_trans (Nat.le_of_lt_succ (hc ▸ hb ▸ ha)) (Nat.le_trans hbl (Nat.le_succ _))
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₁) .one)))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (fun e => e ▸ by simp only [List.mem_cons, hlt_j, or_true]) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ by simp only [List.mem_cons, hbl_j, or_true])
            fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hLe1) ?_
    refine v1_cut1L (.s0 (.le (.var j) (.add (.len W₂) .one)))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
          (fun e => e ▸ by simp only [List.mem_cons, hlt_j, or_true]) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ by simp only [List.mem_cons, hbl_j, or_true]) fun m2 =>
            (List.mem_cons.mp m2).elim (fun e => e ▸ by simp only [List.mem_cons, heq_j, or_true])
              fun m0 => False.elim (List.not_mem_nil m0)) (fun _ m => m) hLe2) ?_
    refine v1_cut1L (.s0 (.eq (.var j) (.var j)))
      (.weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
        (v1_s0_1 (Γ := []) (d := .eq (.var j) (.var j)) fun _ _ _ => by simp only [satSigmaB0, decide_eq_true_eq])) ?_
    refine v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
      (v1_bindNumToBin_unique2 (Δ := [])
        W₁ W₂ Cw₁ X₁ Cw₂ X₂ j j (nB₁ + 2) (nB₂ + 2) 0
        (by omega) (by omega) (by omega) (by omega)
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        (by simp only [List.mem_cons, or_true, true_or])
        List.mem_cons_self
        (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
        (List.Mem.tail _ List.mem_cons_self)) ?_
    exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim
        (· ▸ by simp only [List.mem_cons, or_true, true_or]) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m => by
          simp only [List.mem_cons, hΓ₀_j _ m, or_true])
      (fun _ m => m) (hPQ X₁ X₂ hX1_fl1 hX2_fl2)
  let flJ := max flN (max k₁
    (max (maxNumVarSO (substNumSO nB₁ (.var k₁)
        (bindNumToBinForm (nB₁ + 1) W₁ (sB₁ + 1) (sB₁ + 2) (nB₁ + 2) P)))
      (maxNumVarSO (substNumSO nB₂ (.var k₁)
        (bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q)))))
  cases useEx
  · simp only [↓reduceIte, Bool.false_eq_true, substNumSO, NumTerm.substNum,
      show nB₁ + 1 ≠ nB₁ by omega, show nB₂ + 1 ≠ nB₂ by omega]
    refine v1_bAllR_any flJ fun j hj _ => ?_
    have hj_k1 : k₁ < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj)
    have hj_flN : flN < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj
    have hm_in1 : maxNumVarSO (substNumSO nB₁ (.var k₁)
        (bindNumToBinForm (nB₁ + 1) W₁ (sB₁ + 1) (sB₁ + 2) (nB₁ + 2) P)) < j :=
      Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj))
    refine v1_wSwapL (.bAllL (.var j) (noCaptureSubstSO_var_of_gt hm_in1)
      (.ax List.mem_cons_self List.mem_cons_self) ?_)
    refine hCore j _ (max_lt hj_flN hj_k1)
      (List.Mem.tail _ List.mem_cons_self)
      List.mem_cons_self
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      fun a ha => by simp only [List.mem_cons, ha, or_true]
  · simp only [↓reduceIte, substNumSO, NumTerm.substNum,
      show nB₁ + 1 ≠ nB₁ by omega, show nB₂ + 1 ≠ nB₂ by omega]
    refine v1_bExL_any flJ fun j hj _ => ?_
    have hj_k1 : k₁ < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj)
    have hj_flN : flN < j := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj
    have hm_in2 : maxNumVarSO (substNumSO nB₂ (.var k₁)
        (bindNumToBinForm (nB₂ + 1) W₂ (sB₂ + 1) (sB₂ + 2) (nB₂ + 2) Q)) < j :=
      Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj))
    refine .bExR (.var j) (noCaptureSubstSO_var_of_gt hm_in2) (.ax List.mem_cons_self List.mem_cons_self) ?_
    refine hCore j _ (max_lt hj_flN hj_k1)
      List.mem_cons_self
      (List.Mem.tail _ List.mem_cons_self)
      (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ List.mem_cons_self))))))
      fun a ha => by simp only [List.mem_cons, ha, or_true]

private theorem v1_s0_binEq_symm {Γ : List SOForm} (A B : Nat) (h : .s0 (binEqForm A B 0) ∈ Γ) :
    V1SOProof Γ [.s0 (binEqForm B A 0)] :=
  v1_wL1 (v1_s0_1 (Γ := [binEqForm A B 0]) (d := binEqForm B A 0) fun _ _ hm => by
    have ha := hm _ List.mem_cons_self; simp only [sat_binEqForm, decide_eq_true_eq] at ha ⊢
    exact ha.symm) h

/-- Bidirectional equivalence version of `v1_quantSharp_imp` for sharply bounded quantifiers. -/
theorem v1_quantSharp_equiv {ctx₁ ctx₂ : Nat} (useEx : Bool) (t₁ : PV1Term false ctx₁)
    (t₂ : PV1Term false ctx₂) (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (P Q : SOForm) (Γ₀ : List SOForm) (floor₁ floor₂ : Nat := 0)
    (hs1 : ∀ i, sMap₁ i < sB₁ + 3 ∨ sB₁ + 3 + pv1StrSpan t₁.toFunc ≤ sMap₁ i)
    (hs2 : ∀ i, sMap₂ i < sB₂ + 3 ∨ sB₂ + 3 + pv1StrSpan t₂.toFunc ≤ sMap₂ i)
    (hz1 : ∀ i, sB₁ ≠ sMap₁ i) (hz2 : ∀ i, sB₂ ≠ sMap₂ i)
    (hFree1Z : hasFreeStrSO sB₁ P = false) (hFree1C : hasFreeStrSO (sB₁ + 1) P = false)
    (hFree2Z : hasFreeStrSO sB₂ Q = false) (hFree2C : hasFreeStrSO (sB₂ + 1) Q = false)
    (hNumFree1K : hasFreeNumSO nB₁ P = false) (hNumFree1J : hasFreeNumSO (nB₁ + 1) P = false)
    (hNumFree2K : hasFreeNumSO nB₂ Q = false) (hNumFree2J : hasFreeNumSO (nB₂ + 1) Q = false)
    (hEq_t : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 3 ∨ sB₁ + 3 + pv1StrSpan t₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 3 ∨ sB₂ + 3 + pv1StrSpan t₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁.toFunc sMap₁ W₁ (nB₁ + 2) (sB₁ + 3) ::
        pv1FuncEval t₂.toFunc sMap₂ W₂ (nB₂ + 2) (sB₂ + 3) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hPQ : ∀ X₁ X₂ : Nat,
      max floor₁ (sB₁ + 3 + max (pv1StrSpan t₁.toFunc) (maxStrVarSO P)) < X₁ →
      max floor₂ (sB₂ + 3 + max (pv1StrSpan t₂.toFunc) (maxStrVarSO Q)) < X₂ →
      V1Iff (.s0 (binEqForm X₁ X₂ 0) :: Γ₀) (renameFreeStrSO (sB₁ + 2) X₁ P) (renameFreeStrSO (sB₂ + 2) X₂ Q)) :
    V1Iff Γ₀ (rsuvQuantSharpAux useEx t₁ sMap₁ nB₁ sB₁ P) (rsuvQuantSharpAux useEx t₂ sMap₂ nB₂ sB₂ Q) := by
  constructor
  · exact v1_quantSharp_imp useEx t₁ t₂ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ P Q Γ₀ floor₁ floor₂
      hs2 hz1 hz2 hFree1Z hFree1C hFree2Z hFree2C hNumFree1K hNumFree1J hNumFree2K hNumFree2J hEq_t
      fun X₁ X₂ h1 h2 => .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
        (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m =>
          List.Mem.tail _ (List.Mem.tail _ m)) (fun _ m => m) (hPQ X₁ X₂ h1 h2).1
  · refine v1_quantSharp_imp useEx t₂ t₁ sMap₂ sMap₁ nB₂ sB₂ nB₁ sB₁ Q P Γ₀ floor₂ floor₁
      hs1 hz2 hz1 hFree2Z hFree2C hFree1Z hFree1C hNumFree2K hNumFree2J hNumFree1K hNumFree1J
      (fun W₂ W₁ h2 h1 => v1_cut1L (.s0 (binEqForm W₁ W₂ 0))
        (v1_wSwapL (hEq_t W₁ W₂ h1 h2)) (v1_s0_binEq_symm W₁ W₂ List.mem_cons_self))
      fun X₂ X₁ h2 h1 =>
      v1_cut1L (.s0 (binEqForm X₁ X₂ 0))
        (v1_s0_binEq_symm X₂ X₁ (List.Mem.tail _ List.mem_cons_self))
        (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m1 =>
            (List.mem_cons.mp m1).elim (· ▸ List.mem_cons_self) fun m =>
              List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ m))) (fun _ m => m) (hPQ X₁ X₂ h1 h2).2)

private theorem renameFreeStrSO_rsuvAtomBody (pol isLe : Bool) (sB nB W₁ W₂ : Nat)
    (hW : W₁ ≠ sB + 1) :
    renameFreeStrSO (sB + 1) W₂ (renameFreeStrSO sB W₁
      (.s0 (if pol then (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)
            else .neg (if isLe then binLeForm sB (sB + 1) nB else binEqForm sB (sB + 1) nB)))) =
      .s0 (if pol then (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)
            else .neg (if isLe then binLeForm W₁ W₂ nB else binEqForm W₁ W₂ nB)) := by
  cases pol <;> cases isLe <;>
    simp only [↓reduceIte, Bool.false_eq_true, renameFreeStrSO, renameStrS0,
      renameStrS0_binLeForm_left (Nat.succ_ne_self sB), renameStrS0_binLeForm_right hW,
      renameStrS0_binEqForm_left (Nat.succ_ne_self sB), renameStrS0_binEqForm_right hW]

/-- Congruence implication for translated `rsuvAtomAux` equality and inequality atoms in `V¹`. -/
theorem v1_atom_subst_imp (pol isLe : Bool) {ctx₁ ctx₂ : Nat}
    (t₁₁ t₁₂ : PV1Term false ctx₁) (t₂₁ t₂₂ : PV1Term false ctx₂)
    (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₂ : 0 < nB₂)
    (hs₂₁ : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₁.toFunc ≤ sMap₂ i)
    (hs₂₂ : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₂.toFunc ≤ sMap₂ i)
    (hz₁₀ : ∀ i, sB₁ ≠ sMap₁ i) (hz₁₁ : ∀ i, sB₁ + 1 ≠ sMap₁ i)
    (hz₂₀ : ∀ i, sB₂ ≠ sMap₂ i) (hz₂₁ : ∀ i, sB₂ + 1 ≠ sMap₂ i)
    (hEq₁ : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₁.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁₁.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂₁.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hEq₂ : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₂.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁₂.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂₂.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)]) :
    V1SOProof (rsuvAtomAux pol isLe t₁₁ t₁₂ sMap₁ nB₁ sB₁ :: Γ₀)
      [rsuvAtomAux pol isLe t₂₁ t₂₂ sMap₂ nB₂ sB₂] := by
  dsimp only [rsuvAtomAux]
  let fl₁ := sB₁ + 2 + max (pv1StrSpan t₁₁.toFunc) (pv1StrSpan t₁₂.toFunc)
  let fl₂ := sB₂ + 2 + max (pv1StrSpan t₂₁.toFunc) (pv1StrSpan t₂₂.toFunc)
  refine v1_bindPV1Term_elim_any t₁₁ sMap₁ sB₁ nB₁ (sB₁ + 2) fl₁ _ (by omega) hz₁₀ fun W₁ hW1 _ => ?_
  have hs1_id0 : (fun i => if sMap₁ i = sB₁ then W₁ else sMap₁ i) = sMap₁ :=
    funext fun i => by simp only [(hz₁₀ i).symm, ↓reduceIte]
  rw [renameFreeStrSO_bindPV1Term sB₁ W₁ t₁₂ sMap₁ (sB₁ + 1) nB₁ (sB₁ + 2) _
      (Or.inl (by omega)) (by omega), hs1_id0]
  refine v1_wSwapL (v1_bindPV1Term_elim_any t₁₂ sMap₁ (sB₁ + 1) nB₁ (sB₁ + 2) (max W₁ fl₁) _
    (by omega) hz₁₁ fun W₂ hW2 _ => ?_)
  rw [renameFreeStrSO_rsuvAtomBody pol isLe sB₁ nB₁ W₁ W₂ (by omega)]
  refine v1_bindPV1Term_exists_any t₂₁ sMap₂ sB₂ nB₂ (sB₂ + 2) _ fl₂ hp₂ hs₂₁ (by omega) hz₂₀
    fun Z₁ hZ1 => ?_
  have hs2_id0 : (fun i => if sMap₂ i = sB₂ then Z₁ else sMap₂ i) = sMap₂ :=
    funext fun i => by simp only [(hz₂₀ i).symm, ↓reduceIte]
  rw [renameFreeStrSO_bindPV1Term sB₂ Z₁ t₂₂ sMap₂ (sB₂ + 1) nB₂ (sB₂ + 2) _
      (Or.inl (by omega)) (by omega), hs2_id0]
  refine v1_bindPV1Term_exists_any t₂₂ sMap₂ (sB₂ + 1) nB₂ (sB₂ + 2) _ (max Z₁ fl₂) hp₂ hs₂₂
    (by omega) hz₂₁ fun Z₂ hZ2 => ?_
  rw [renameFreeStrSO_rsuvAtomBody pol isLe sB₂ nB₂ Z₁ Z₂ (by omega)]
  have hm11 : pv1StrSpan t₁₁.toFunc ≤ max (pv1StrSpan t₁₁.toFunc) (pv1StrSpan t₁₂.toFunc) :=
    Nat.le_max_left _ _
  have hm12 : pv1StrSpan t₁₂.toFunc ≤ max (pv1StrSpan t₁₁.toFunc) (pv1StrSpan t₁₂.toFunc) :=
    Nat.le_max_right _ _
  have hm21 : pv1StrSpan t₂₁.toFunc ≤ max (pv1StrSpan t₂₁.toFunc) (pv1StrSpan t₂₂.toFunc) :=
    Nat.le_max_left _ _
  have hm22 : pv1StrSpan t₂₂.toFunc ≤ max (pv1StrSpan t₂₁.toFunc) (pv1StrSpan t₂₂.toFunc) :=
    Nat.le_max_right _ _
  refine v1_cut1L (.s0 (binEqForm W₁ Z₁ 0))
    (.weaken (fun _ mg => by
        simp only [List.mem_cons] at mg
        rcases mg with rfl | rfl | m <;> simp only [List.mem_cons, *, or_true, true_or])
      (fun _ m => m) (hEq₁ W₁ Z₁ (Or.inr (by omega)) (Or.inr (by omega)))) ?_
  refine v1_cut1L (.s0 (binEqForm W₂ Z₂ 0))
    (.weaken (fun _ mg => by
        simp only [List.mem_cons] at mg
        rcases mg with rfl | rfl | m <;> simp only [List.mem_cons, *, or_true, true_or])
      (fun _ m => m) (hEq₂ W₂ Z₂ (Or.inr (by omega)) (Or.inr (by omega)))) ?_
  refine .weaken (fun _ mg => by
      simp only [List.map_cons, List.map_nil, List.mem_cons] at mg
      rcases mg with rfl | rfl | rfl | m0
      · simp only [List.mem_cons, true_or]
      · simp only [List.mem_cons, or_true, true_or]
      · simp only [List.mem_cons, or_true, true_or]
      · exact False.elim (List.not_mem_nil m0)) (fun _ m => m)
    (v1_s0_1 (Γ := [binEqForm W₂ Z₂ 0, binEqForm W₁ Z₁ 0,
        if pol then (if isLe then binLeForm W₁ W₂ nB₁ else binEqForm W₁ W₂ nB₁)
        else .neg (if isLe then binLeForm W₁ W₂ nB₁ else binEqForm W₁ W₂ nB₁)])
      (d := if pol then (if isLe then binLeForm Z₁ Z₂ nB₂ else binEqForm Z₁ Z₂ nB₂)
        else .neg (if isLe then binLeForm Z₁ Z₂ nB₂ else binEqForm Z₁ Z₂ nB₂)) fun ρ σ h => by
      have h2 := h _ List.mem_cons_self
      have h1 := h _ (List.Mem.tail _ List.mem_cons_self)
      have ha := h _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      simp only [sat_binEqForm, decide_eq_true_eq] at h1 h2
      cases pol <;> cases isLe <;>
        simp only [↓reduceIte, Bool.false_eq_true, satSigmaB0, sat_binEqForm, sat_binLeForm,
          decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ha ⊢ <;>
        omega)

/-- Bidirectional equivalence version of `v1_atom_subst_imp`. -/
theorem v1_atom_subst_equiv (pol isLe : Bool) {ctx₁ ctx₂ : Nat}
    (t₁₁ t₁₂ : PV1Term false ctx₁) (t₂₁ t₂₂ : PV1Term false ctx₂)
    (sMap₁ : Fin ctx₁ → Nat) (sMap₂ : Fin ctx₂ → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁₁ : ∀ i, sMap₁ i < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₁.toFunc ≤ sMap₁ i)
    (hs₁₂ : ∀ i, sMap₁ i < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₂.toFunc ≤ sMap₁ i)
    (hs₂₁ : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₁.toFunc ≤ sMap₂ i)
    (hs₂₂ : ∀ i, sMap₂ i < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₂.toFunc ≤ sMap₂ i)
    (hz₁₀ : ∀ i, sB₁ ≠ sMap₁ i) (hz₁₁ : ∀ i, sB₁ + 1 ≠ sMap₁ i)
    (hz₂₀ : ∀ i, sB₂ ≠ sMap₂ i) (hz₂₁ : ∀ i, sB₂ + 1 ≠ sMap₂ i)
    (hEq₁ : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₁.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₁.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁₁.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂₁.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)])
    (hEq₂ : ∀ W₁ W₂ : Nat,
      (W₁ < sB₁ + 2 ∨ sB₁ + 2 + pv1StrSpan t₁₂.toFunc ≤ W₁) →
      (W₂ < sB₂ + 2 ∨ sB₂ + 2 + pv1StrSpan t₂₂.toFunc ≤ W₂) →
      V1SOProof (pv1FuncEval t₁₂.toFunc sMap₁ W₁ nB₁ (sB₁ + 2) ::
        pv1FuncEval t₂₂.toFunc sMap₂ W₂ nB₂ (sB₂ + 2) :: Γ₀) [.s0 (binEqForm W₁ W₂ 0)]) :
    V1Iff Γ₀ (rsuvAtomAux pol isLe t₁₁ t₁₂ sMap₁ nB₁ sB₁)
      (rsuvAtomAux pol isLe t₂₁ t₂₂ sMap₂ nB₂ sB₂) := by
  constructor
  · exact v1_atom_subst_imp pol isLe t₁₁ t₁₂ t₂₁ t₂₂ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀
      hp₂ hs₂₁ hs₂₂ hz₁₀ hz₁₁ hz₂₀ hz₂₁ hEq₁ hEq₂
  · refine v1_atom_subst_imp pol isLe t₂₁ t₂₂ t₁₁ t₁₂ sMap₂ sMap₁ nB₂ sB₂ nB₁ sB₁ Γ₀
      hp₁ hs₁₁ hs₁₂ hz₂₀ hz₂₁ hz₁₀ hz₁₁ ?_ ?_
    · intro W₂ W₁ h2 h1
      exact v1_cut1L (.s0 (binEqForm W₁ W₂ 0)) (v1_wSwapL (hEq₁ W₁ W₂ h1 h2))
        (v1_s0_binEq_symm W₁ W₂ List.mem_cons_self)
    · intro W₂ W₁ h2 h1
      exact v1_cut1L (.s0 (binEqForm W₁ W₂ 0)) (v1_wSwapL (hEq₂ W₁ W₂ h1 h2))
        (v1_s0_binEq_symm W₁ W₂ List.mem_cons_self)

/-- Eliminate a list of provable assumptions `xs` from the left of a `V1SOProof` sequent. -/
theorem v1_cut_refl_list : ∀ (xs : List SOForm) {Γ Δ : List SOForm},
    (∀ A ∈ xs, V1SOProof Γ [A]) → V1SOProof (xs ++ Γ) Δ → V1SOProof Γ Δ
  | [], _, _, _, h => h
  | A :: xs, _, _, hx, h =>
      v1_cut_refl_list xs (fun B hB => hx B (List.mem_cons_of_mem _ hB))
        (v1_cut1L A (.weaken (fun _ mg => List.mem_append_right _ mg) (fun _ md => md)
          (hx A List.mem_cons_self)) h)

/-- Lift the substitution equality invariant `hσ` across `liftSubst σ` under a binder `(X₁, X₂)`. -/
theorem v1_pv1Term_liftSubst_hσ {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂)
    (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat) (Γ₀ : List SOForm) (X₁ X₂ : Nat)
    (hσ : ∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) 0)]) :
    ∀ (i : Fin (ctx₁ + 1)) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, Fin.cases X₁ sMap₁ j < sBw ∨
        sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ Fin.cases X₁ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (liftSubst σ i).toFunc (Fin.cases X₁ sMap₁) W nBw sBw ::
        .s0 (binEqForm X₁ X₂ 0) :: Γ₀) [.s0 (binEqForm W (Fin.cases X₂ sMap₂ i) 0)] := by
  intro i W nBw sBw hpn hIn₁ hW
  cases i using Fin.cases with
  | zero =>
      dsimp only [liftSubst, PV1Term.toFunc, pv1FuncEval, Fin.cases_zero]
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (fun e => e ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
            False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm W X₁ nBw, binEqForm X₁ X₂ 0]) (d := binEqForm W X₂ 0)
          fun ρ σ h => by
            have h1 := h _ List.mem_cons_self; have h2 := h _ (List.Mem.tail _ List.mem_cons_self)
            simp only [sat_binEqForm, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
  | succ i' =>
      dsimp only [liftSubst, Fin.cases_succ] at hIn₁ hW ⊢
      let sBw₂ := max W (finMaxNat sMap₁) + 1
      let Z := sBw₂ + pv1StrSpan (σ i').toFunc
      let tL := polyBoundNumTerm (lenPoly (σ i').toFunc) (sumInputLens sMap₁)
      have hsMap₂_lt : ∀ j : Fin ctx₂, sMap₁ j < sBw₂ := fun j =>
        Nat.lt_of_le_of_lt (le_finMaxNat sMap₁ j)
          (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _))
      have hZ_ne : ∀ j : Fin ctx₂, Z ≠ sMap₁ j := fun j => by have := hsMap₂_lt j; omega
      refine .cut (.exStr Z tL (pv1FuncEval (σ i').toFunc sMap₁ Z 1 sBw₂))
        (v1_pv1FuncEval_exists_disjoint (σ i').toFunc sMap₁ Z 1 sBw₂ Nat.one_pos
          (fun j => Or.inl (hsMap₂_lt j)) (Or.inr (Nat.le_refl Z)) hZ_ne) ?_
      refine v1_exStrL_any (max sBw (max sBw₂ Z)) fun Z' hZ'_fl _ => ?_
      have hZ'_ge : sBw₂ + pv1StrSpan (σ i').toFunc ≤ Z' := by
        have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZ'_fl
        have h2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h1; omega
      have hsMap_id : (fun j => if sMap₁ j = Z then Z' else sMap₁ j) = sMap₁ :=
        funext fun j => by simp only [(hZ_ne j).symm, ↓reduceIte]
      rw [renameFreeStrSO_pv1FuncEval Z Z' (σ i').toFunc sMap₁ Z 1 sBw₂ (Or.inr (Nat.le_refl Z)),
        hsMap_id]
      simp only [↓reduceIte]
      let Γ_eq := (List.finRange ctx₂).map (fun j => SOForm.s0 (binEqForm (sMap₁ j) (sMap₁ j) 0))
      refine v1_cut1L (.s0 (binEqForm W Z' 0))
        (v1_cut_refl_list Γ_eq (fun A hA => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hA
          exact .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
            (v1_s0_1 (Γ := []) (d := binEqForm (sMap₁ j) (sMap₁ j) 0) fun _ _ _ => by
              simp only [sat_binEqForm, decide_eq_true_eq]))
          (.weaken (fun _ mg => (List.mem_cons.mp mg).elim
              (fun e => e ▸ List.mem_append_right _
                (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))
              fun m1 => (List.mem_cons.mp m1).elim
                (fun e => e ▸ List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self))
                fun m => List.mem_append_left _ m)
            (fun _ m => m)
            (v1_pv1Term_rename_unique (Γ_eq := Γ_eq) (σ i') Fin.succ (Fin.cases X₁ sMap₁) sMap₁
              W Z' nBw sBw 1 sBw₂ 0 hpn Nat.one_pos hIn₁ hW (fun j => Or.inl (hsMap₂_lt j))
              (Or.inr hZ'_ge) fun j => List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))) ?_
      refine v1_cut1L (.s0 (binEqForm Z' (sMap₂ i') 0))
        (.weaken (fun _ mg => by
            simp only [List.mem_cons] at mg
            rcases mg with rfl | m <;> simp only [List.mem_cons, *, or_true, true_or])
          (fun _ m => m)
          (hσ i' Z' 1 sBw₂ Nat.one_pos (fun j => Or.inl (hsMap₂_lt j)) (Or.inr hZ'_ge))) ?_
      exact .weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
            False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm Z' (sMap₂ i') 0, binEqForm W Z' 0]) (d := binEqForm W (sMap₂ i') 0)
          fun ρ σ h => by
            have h1 := h _ List.mem_cons_self; have h2 := h _ (List.Mem.tail _ List.mem_cons_self)
            simp only [sat_binEqForm, decide_eq_true_eq] at h1 h2 ⊢; exact h2.trans h1)

private theorem v1_rsuvBussAux_atom_subst_step (pol isLe : Bool) {ctx₁ ctx₂ : Nat}
    (t₁ t₂ : PV1Term false ctx₁) (σ : Fin ctx₁ → PV1Term false ctx₂)
    (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm) (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ j, sMap₁ j < sB₁ ∨
      sB₁ + (2 + max (pv1StrSpan (t₁.subst σ).toFunc) (pv1StrSpan (t₂.subst σ).toFunc)) ≤ sMap₁ j)
    (hs₂ : ∀ i, sMap₂ i < sB₂ ∨
      sB₂ + (2 + max (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)) ≤ sMap₂ i)
    (hσ : ∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) 0)]) :
    V1Iff Γ₀ (rsuvAtomAux pol isLe (t₁.subst σ) (t₂.subst σ) sMap₁ nB₁ sB₁)
      (rsuvAtomAux pol isLe t₁ t₂ sMap₂ nB₂ sB₂) := by
  have hm11 := Nat.le_max_left (pv1StrSpan (t₁.subst σ).toFunc) (pv1StrSpan (t₂.subst σ).toFunc)
  have hm12 := Nat.le_max_right (pv1StrSpan (t₁.subst σ).toFunc) (pv1StrSpan (t₂.subst σ).toFunc)
  have hm21 := Nat.le_max_left (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  have hm22 := Nat.le_max_right (pv1StrSpan t₁.toFunc) (pv1StrSpan t₂.toFunc)
  exact v1_atom_subst_equiv pol isLe (t₁.subst σ) (t₂.subst σ) t₁ t₂ sMap₁ sMap₂
    nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
    (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun j => by rcases hs₁ j with h | h <;> omega)
    (fun j => by rcases hs₁ j with h | h <;> omega)
    (fun i => by rcases hs₂ i with h | h <;> omega)
    (fun i => by rcases hs₂ i with h | h <;> omega)
    (fun W₁ W₂ h1 h2 => v1_pv1Term_subst_unique t₁ σ sMap₁ sMap₂ W₁ W₂
      nB₁ (sB₁ + 2) nB₂ (sB₂ + 2) 0 hp₁ hp₂
      (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1
      (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h2 hσ)
    (fun W₁ W₂ h1 h2 => v1_pv1Term_subst_unique t₂ σ sMap₁ sMap₂ W₁ W₂
      nB₁ (sB₁ + 2) nB₂ (sB₂ + 2) 0 hp₁ hp₂
      (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1
      (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h2 hσ)

private theorem finCases_ne_of_ne {k : Nat} {a b : Nat} {f : Fin k → Nat} (hne : a ≠ b)
    (hf : ∀ j, f j ≠ b) : ∀ j, Fin.cases a f j ≠ b := fun j => by
  cases j using Fin.cases with
  | zero => exact hne
  | succ j => exact hf j

private theorem finCases_disj_ge {k : Nat} {a b c : Nat} {f : Fin k → Nat} (ha : b + c ≤ a)
    (hf : ∀ j, f j < b ∨ b + c ≤ f j) : ∀ j, Fin.cases a f j < b ∨ b + c ≤ Fin.cases a f j :=
  fun j => by
  cases j using Fin.cases with
  | zero => exact Or.inr ha
  | succ j => exact hf j

private theorem fun_ite_finCases_eq {k : Nat} {a X : Nat} {f : Fin k → Nat}
    (hf : ∀ j, f j ≠ a) : (fun j => if Fin.cases a f j = a then X else Fin.cases a f j) =
      Fin.cases X f := by
  funext j; cases j using Fin.cases with
  | zero => simp only [Fin.cases_zero, ↓reduceIte]
  | succ j => simp only [Fin.cases_succ, hf j, ↓reduceIte]

private theorem v1_rsuvBussAux_quantB_subst_step (useEx pol : Bool) {ctx₁ ctx₂ : Nat}
    (t : PV1Term false ctx₁) (φ : BussForm (ctx₁ + 1)) (σ : Fin ctx₁ → PV1Term false ctx₂)
    (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm) (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ j, sMap₁ j < sB₁ ∨
      sB₁ + (2 + max (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))) ≤ sMap₁ j)
    (hs₂ : ∀ i, sMap₂ i < sB₂ ∨ sB₂ + (2 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ)) ≤ sMap₂ i)
    (hσ : ∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) 0)])
    (ih : ∀ (sM₁ : Fin (ctx₂ + 1) → Nat) (sM₂ : Fin (ctx₁ + 1) → Nat) (Γ' : List SOForm),
      (∀ j, sM₁ j < sB₁ + 2 ∨ sB₁ + 2 + rsuvStrSpan (φ.subst (liftSubst σ)) ≤ sM₁ j) →
      (∀ i, sM₂ i < sB₂ + 2 ∨ sB₂ + 2 + rsuvStrSpan φ ≤ sM₂ i) →
      (∀ (i : Fin (ctx₁ + 1)) (W nBw sBw : Nat), 0 < nBw →
        (∀ j, sM₁ j < sBw ∨ sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ sM₁ j) →
        (W < sBw ∨ sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ W) →
        V1SOProof (pv1FuncEval (liftSubst σ i).toFunc sM₁ W nBw sBw :: Γ')
          [.s0 (binEqForm W (sM₂ i) 0)]) →
      V1Iff Γ' (rsuvBussAux pol sM₁ nB₁ (sB₁ + 2) (φ.subst (liftSubst σ)))
        (rsuvBussAux pol sM₂ nB₂ (sB₂ + 2) φ)) :
    V1Iff Γ₀
      (rsuvQuantBAux useEx (t.subst σ) sMap₁ nB₁ sB₁
        (rsuvBussAux pol (Fin.cases (sB₁ + 1) sMap₁) nB₁ (sB₁ + 2) (φ.subst (liftSubst σ))))
      (rsuvQuantBAux useEx t sMap₂ nB₂ sB₂
        (rsuvBussAux pol (Fin.cases (sB₂ + 1) sMap₂) nB₂ (sB₂ + 2) φ)) := by
  have hmt1 := Nat.le_max_left (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))
  have hmφ1 := Nat.le_max_right (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))
  have hmt2 := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
  have hmφ2 := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
  have hsMap1_ne1 : ∀ j, sMap₁ j ≠ sB₁ + 1 := fun j => by rcases hs₁ j with h | h <;> omega
  have hsMap2_ne1 : ∀ i, sMap₂ i ≠ sB₂ + 1 := fun i => by rcases hs₂ i with h | h <;> omega
  refine v1_quantB_equiv useEx (t.subst σ) t sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ _ _ Γ₀
    (sB₁ + 2 + rsuvStrSpan (φ.subst (liftSubst σ))) (sB₂ + 2 + rsuvStrSpan φ) hp₁ hp₂
    (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun j => by rcases hs₁ j with h | h <;> omega)
    (fun i => by rcases hs₂ i with h | h <;> omega)
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun j => by rcases hs₁ j with h | h <;> omega))
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun i => by rcases hs₂ i with h | h <;> omega))
    (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2)
    (fun X hX => (soForm_freshStr_of_gt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)) hX)).2)
    (fun W₁ W₂ h1 h2 => v1_pv1Term_subst_unique t σ sMap₁ sMap₂ W₁ W₂
      nB₁ (sB₁ + 2) nB₂ (sB₂ + 2) 0 hp₁ hp₂
      (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1
      (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h2 hσ) ?_
  intro X₁ X₂ hX1 hX2
  have hX1_fl : sB₁ + 2 + rsuvStrSpan (φ.subst (liftSubst σ)) < X₁ :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
  have hX2_fl : sB₂ + 2 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
  rw [renameFreeStrSO_rsuvBussAux (sB₁ + 1) X₁ (φ.subst (liftSubst σ)) pol _ nB₁ (sB₁ + 2)
      (Or.inl (by omega)),
    renameFreeStrSO_rsuvBussAux (sB₂ + 1) X₂ φ pol _ nB₂ (sB₂ + 2) (Or.inl (by omega)),
    fun_ite_finCases_eq hsMap1_ne1, fun_ite_finCases_eq hsMap2_ne1]
  exact ih (Fin.cases X₁ sMap₁) (Fin.cases X₂ sMap₂) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
    (finCases_disj_ge (Nat.le_of_lt hX1_fl) fun j =>
      (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (finCases_disj_ge (Nat.le_of_lt hX2_fl) fun i =>
      (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (v1_pv1Term_liftSubst_hσ σ sMap₁ sMap₂ Γ₀ X₁ X₂ hσ)

private theorem v1_rsuvBussAux_quantSharp_subst_step (useEx pol : Bool) {ctx₁ ctx₂ : Nat}
    (t : PV1Term false ctx₁) (φ : BussForm (ctx₁ + 1)) (σ : Fin ctx₁ → PV1Term false ctx₂)
    (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hs₁ : ∀ j, sMap₁ j < sB₁ ∨
      sB₁ + (3 + max (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))) ≤ sMap₁ j)
    (hs₂ : ∀ i, sMap₂ i < sB₂ ∨ sB₂ + (3 + max (pv1StrSpan t.toFunc) (rsuvStrSpan φ)) ≤ sMap₂ i)
    (hσ : ∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) 0)])
    (ih : ∀ (sM₁ : Fin (ctx₂ + 1) → Nat) (sM₂ : Fin (ctx₁ + 1) → Nat) (Γ' : List SOForm),
      (∀ j, sM₁ j < sB₁ + 3 ∨ sB₁ + 3 + rsuvStrSpan (φ.subst (liftSubst σ)) ≤ sM₁ j) →
      (∀ i, sM₂ i < sB₂ + 3 ∨ sB₂ + 3 + rsuvStrSpan φ ≤ sM₂ i) →
      (∀ (i : Fin (ctx₁ + 1)) (W nBw sBw : Nat), 0 < nBw →
        (∀ j, sM₁ j < sBw ∨ sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ sM₁ j) →
        (W < sBw ∨ sBw + pv1StrSpan (liftSubst σ i).toFunc ≤ W) →
        V1SOProof (pv1FuncEval (liftSubst σ i).toFunc sM₁ W nBw sBw :: Γ')
          [.s0 (binEqForm W (sM₂ i) 0)]) →
      V1Iff Γ' (rsuvBussAux pol sM₁ (nB₁ + 2) (sB₁ + 3) (φ.subst (liftSubst σ)))
        (rsuvBussAux pol sM₂ (nB₂ + 2) (sB₂ + 3) φ)) :
    V1Iff Γ₀
      (rsuvQuantSharpAux useEx (t.subst σ) sMap₁ nB₁ sB₁
        (rsuvBussAux pol (Fin.cases (sB₁ + 2) sMap₁) (nB₁ + 2) (sB₁ + 3) (φ.subst (liftSubst σ))))
      (rsuvQuantSharpAux useEx t sMap₂ nB₂ sB₂
        (rsuvBussAux pol (Fin.cases (sB₂ + 2) sMap₂) (nB₂ + 2) (sB₂ + 3) φ)) := by
  have hmt1 := Nat.le_max_left (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))
  have hmφ1 := Nat.le_max_right (pv1StrSpan (t.subst σ).toFunc) (rsuvStrSpan (φ.subst (liftSubst σ)))
  have hmt2 := Nat.le_max_left (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
  have hmφ2 := Nat.le_max_right (pv1StrSpan t.toFunc) (rsuvStrSpan φ)
  have hsMap1_ne2 : ∀ j, sMap₁ j ≠ sB₁ + 2 := fun j => by rcases hs₁ j with h | h <;> omega
  have hsMap2_ne2 : ∀ i, sMap₂ i ≠ sB₂ + 2 := fun i => by rcases hs₂ i with h | h <;> omega
  refine v1_quantSharp_equiv useEx (t.subst σ) t sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ _ _ Γ₀
    (sB₁ + 3 + rsuvStrSpan (φ.subst (liftSubst σ))) (sB₂ + 3 + rsuvStrSpan φ)
    (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (fun j => by rcases hs₁ j with h | h <;> omega)
    (fun i => by rcases hs₂ i with h | h <;> omega)
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun j => by rcases hs₁ j with h | h <;> omega))
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun j => by rcases hs₁ j with h | h <;> omega))
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun i => by rcases hs₂ i with h | h <;> omega))
    (hasFreeStrSO_rsuvBussAux _ pol _ _ _ _
      (finCases_ne_of_ne (by omega) fun i => by rcases hs₂ i with h | h <;> omega))
    (hasFreeNumSO_rsuvBussAux _ pol _ _ _ _) (hasFreeNumSO_rsuvBussAux _ pol _ _ _ _)
    (hasFreeNumSO_rsuvBussAux _ pol _ _ _ _) (hasFreeNumSO_rsuvBussAux _ pol _ _ _ _)
    (fun W₁ W₂ h1 h2 => v1_pv1Term_subst_unique t σ sMap₁ sMap₂ W₁ W₂
      (nB₁ + 2) (sB₁ + 3) (nB₂ + 2) (sB₂ + 3) 0 (by omega) (by omega)
      (fun j => (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h1
      (fun i => (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))) h2 hσ) ?_
  intro X₁ X₂ hX1 hX2
  have hX1_fl : sB₁ + 3 + rsuvStrSpan (φ.subst (liftSubst σ)) < X₁ :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX1
  have hX2_fl : sB₂ + 3 + rsuvStrSpan φ < X₂ := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hX2
  rw [renameFreeStrSO_rsuvBussAux (sB₁ + 2) X₁ (φ.subst (liftSubst σ)) pol _ (nB₁ + 2) (sB₁ + 3)
      (Or.inl (by omega)),
    renameFreeStrSO_rsuvBussAux (sB₂ + 2) X₂ φ pol _ (nB₂ + 2) (sB₂ + 3) (Or.inl (by omega)),
    fun_ite_finCases_eq hsMap1_ne2, fun_ite_finCases_eq hsMap2_ne2]
  exact ih (Fin.cases X₁ sMap₁) (Fin.cases X₂ sMap₂) (.s0 (binEqForm X₁ X₂ 0) :: Γ₀)
    (finCases_disj_ge (Nat.le_of_lt hX1_fl) fun j =>
      (hs₁ j).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (finCases_disj_ge (Nat.le_of_lt hX2_fl) fun i =>
      (hs₂ i).elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    (v1_pv1Term_liftSubst_hσ σ sMap₁ sMap₂ Γ₀ X₁ X₂ hσ)

private theorem strMap_max_left {k : Nat} (sMap : Fin k → Nat) (sB a b : Nat)
    (h : ∀ j, sMap j < sB ∨ sB + max a b ≤ sMap j) : ∀ j, sMap j < sB ∨ sB + a ≤ sMap j :=
  fun j => (h j).elim Or.inl fun h2 =>
    Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left a b) sB) h2)

private theorem strMap_max_right {k : Nat} (sMap : Fin k → Nat) (sB a b : Nat)
    (h : ∀ j, sMap j < sB ∨ sB + max a b ≤ sMap j) : ∀ j, sMap j < sB ∨ sB + b ≤ sMap j :=
  fun j => (h j).elim Or.inl fun h2 =>
    Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right a b) sB) h2)

/-- Full syntactic-substitution invariance for `rsuvBussAux` in `V¹` (`V1Iff`). -/
theorem v1_rsuvBussAux_subst_iff : ∀ {ctx₁ : Nat} (φ : BussForm ctx₁) (pol : Bool)
    {ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (sMap₁ : Fin ctx₂ → Nat) (sMap₂ : Fin ctx₁ → Nat)
    (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm),
    0 < nB₁ → 0 < nB₂ →
    (∀ j, sMap₁ j < sB₁ ∨ sB₁ + rsuvStrSpan (φ.subst σ) ≤ sMap₁ j) →
    (∀ i, sMap₂ i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ sMap₂ i) →
    (∀ (i : Fin ctx₁) (W nBw sBw : Nat), 0 < nBw →
      (∀ j, sMap₁ j < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ sMap₁ j) →
      (W < sBw ∨ sBw + pv1StrSpan (σ i).toFunc ≤ W) →
      V1SOProof (pv1FuncEval (σ i).toFunc sMap₁ W nBw sBw :: Γ₀) [.s0 (binEqForm W (sMap₂ i) 0)]) →
    V1Iff Γ₀ (rsuvBussAux pol sMap₁ nB₁ sB₁ (φ.subst σ)) (rsuvBussAux pol sMap₂ nB₂ sB₂ φ) := by
  intro ctx₁ φ
  induction φ with
  | bot =>
      intro pol _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp only [BussForm.subst, rsuvBussAux]; exact V1Iff.refl _ _
  | top =>
      intro pol _ _ _ _ _ _ _ _ _ _ _ _ _ _
      dsimp only [BussForm.subst, rsuvBussAux]; exact V1Iff.refl _ _
  | eq t₁ t₂ =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_atom_subst_step pol false t₁ t₂ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀
        hp₁ hp₂ hs₁ hs₂ hσ
  | le t₁ t₂ =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_atom_subst_step pol true t₁ t₂ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀
        hp₁ hp₂ hs₁ hs₂ hσ
  | neg φ ih =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      exact ih (!pol) σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
  | conj φ ψ ihφ ihψ =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      dsimp only [BussForm.subst, rsuvStrSpan] at hs₁ hs₂
      have hφ := fun p => ihφ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_left sMap₁ sB₁ _ _ hs₁) (strMap_max_left sMap₂ sB₂ _ _ hs₂) hσ
      have hψ := fun p => ihψ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_right sMap₁ sB₁ _ _ hs₁) (strMap_max_right sMap₂ sB₂ _ _ hs₂) hσ
      cases pol <;> simp only [BussForm.subst, rsuvBussAux, ↓reduceIte, Bool.false_eq_true]
      · exact (hφ false).or (hψ false)
      · exact (hφ true).and (hψ true)
  | disj φ ψ ihφ ihψ =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      dsimp only [BussForm.subst, rsuvStrSpan] at hs₁ hs₂
      have hφ := fun p => ihφ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_left sMap₁ sB₁ _ _ hs₁) (strMap_max_left sMap₂ sB₂ _ _ hs₂) hσ
      have hψ := fun p => ihψ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_right sMap₁ sB₁ _ _ hs₁) (strMap_max_right sMap₂ sB₂ _ _ hs₂) hσ
      cases pol <;> simp only [BussForm.subst, rsuvBussAux, ↓reduceIte, Bool.false_eq_true]
      · exact (hφ false).and (hψ false)
      · exact (hφ true).or (hψ true)
  | impl φ ψ ihφ ihψ =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      dsimp only [BussForm.subst, rsuvStrSpan] at hs₁ hs₂
      have hφ := fun p => ihφ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_left sMap₁ sB₁ _ _ hs₁) (strMap_max_left sMap₂ sB₂ _ _ hs₂) hσ
      have hψ := fun p => ihψ p σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        (strMap_max_right sMap₁ sB₁ _ _ hs₁) (strMap_max_right sMap₂ sB₂ _ _ hs₂) hσ
      cases pol <;> simp only [BussForm.subst, rsuvBussAux, ↓reduceIte, Bool.false_eq_true]
      · exact (hφ true).and (hψ false)
      · exact (hφ false).or (hψ true)
  | exB t φ ih =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_quantB_subst_step pol pol t φ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        hs₁ hs₂ hσ fun sM₁ sM₂ Γ' h1 h2 hσ' =>
        ih pol (liftSubst σ) sM₁ sM₂ nB₁ (sB₁ + 2) nB₂ (sB₂ + 2) Γ' hp₁ hp₂ h1 h2 hσ'
  | allB t φ ih =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_quantB_subst_step (!pol) pol t φ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
        hs₁ hs₂ hσ fun sM₁ sM₂ Γ' h1 h2 hσ' =>
        ih pol (liftSubst σ) sM₁ sM₂ nB₁ (sB₁ + 2) nB₂ (sB₂ + 2) Γ' hp₁ hp₂ h1 h2 hσ'
  | exSharp t φ ih =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ _ _ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_quantSharp_subst_step pol pol t φ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀
        hs₁ hs₂ hσ fun sM₁ sM₂ Γ' h1 h2 hσ' =>
        ih pol (liftSubst σ) sM₁ sM₂ (nB₁ + 2) (sB₁ + 3) (nB₂ + 2) (sB₂ + 3) Γ'
          (by omega) (by omega) h1 h2 hσ'
  | allSharp t φ ih =>
      intro pol _ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ _ _ hs₁ hs₂ hσ
      exact v1_rsuvBussAux_quantSharp_subst_step (!pol) pol t φ σ sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀
        hs₁ hs₂ hσ fun sM₁ sM₂ Γ' h1 h2 hσ' =>
        ih pol (liftSubst σ) sM₁ sM₂ (nB₁ + 2) (sB₁ + 3) (nB₂ + 2) (sB₂ + 3) Γ'
          (by omega) (by omega) h1 h2 hσ'

/-- Identity variable substitution is a no-op on `PV1Term`. -/
theorem pv1Term_subst_var {ctx : Nat} : ∀ t : PV1Term false ctx, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      dsimp only [PV1Term.subst]; congr 1; funext j; exact pv1Term_subst_var (args j)

private theorem liftSubst_var (ctx : Nat) :
    liftSubst (b := false) (ctx₁ := ctx) PV1Term.var = PV1Term.var :=
  funext fun i => by cases i using Fin.cases with | zero => rfl | succ _ => rfl

/-- Identity variable substitution is a no-op on `BussForm`. -/
theorem bussForm_subst_var : ∀ {ctx : Nat} (φ : BussForm ctx), φ.subst PV1Term.var = φ
  | _, .bot => rfl
  | _, .top => rfl
  | _, .eq t₁ t₂ => by dsimp only [BussForm.subst]; rw [pv1Term_subst_var t₁, pv1Term_subst_var t₂]
  | _, .le t₁ t₂ => by dsimp only [BussForm.subst]; rw [pv1Term_subst_var t₁, pv1Term_subst_var t₂]
  | _, .neg φ => by dsimp only [BussForm.subst]; rw [bussForm_subst_var φ]
  | _, .conj φ ψ => by dsimp only [BussForm.subst]; rw [bussForm_subst_var φ, bussForm_subst_var ψ]
  | _, .disj φ ψ => by dsimp only [BussForm.subst]; rw [bussForm_subst_var φ, bussForm_subst_var ψ]
  | _, .impl φ ψ => by dsimp only [BussForm.subst]; rw [bussForm_subst_var φ, bussForm_subst_var ψ]
  | _, .exB t φ => by
      dsimp only [BussForm.subst]; rw [pv1Term_subst_var t, liftSubst_var, bussForm_subst_var φ]
  | _, .allB t φ => by
      dsimp only [BussForm.subst]; rw [pv1Term_subst_var t, liftSubst_var, bussForm_subst_var φ]
  | _, .exSharp t φ => by
      dsimp only [BussForm.subst]; rw [pv1Term_subst_var t, liftSubst_var, bussForm_subst_var φ]
  | _, .allSharp t φ => by
      dsimp only [BussForm.subst]; rw [pv1Term_subst_var t, liftSubst_var, bussForm_subst_var φ]

/-- Pointwise string-variable congruence for `rsuvBussAux` under provably equal binary codes. -/
theorem v1_rsuvBussAux_strCongr {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap₁ sMap₂ : Fin ctx → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ j, sMap₁ j < sB₁ ∨ sB₁ + rsuvStrSpan φ ≤ sMap₁ j)
    (hs₂ : ∀ i, sMap₂ i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ sMap₂ i)
    (hEq : ∀ i, V1SOProof Γ₀ [.s0 (binEqForm (sMap₁ i) (sMap₂ i) 0)]) :
    V1Iff Γ₀ (rsuvBussAux pol sMap₁ nB₁ sB₁ φ) (rsuvBussAux pol sMap₂ nB₂ sB₂ φ) := by
  have h := v1_rsuvBussAux_subst_iff φ pol PV1Term.var sMap₁ sMap₂ nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂
    (by rw [bussForm_subst_var]; exact hs₁) hs₂ fun i W nBw sBw _ _ _ =>
    v1_cut1L (.s0 (binEqForm (sMap₁ i) (sMap₂ i) 0))
      (.weaken (fun _ mg => List.mem_cons_of_mem _ mg) (fun _ m => m) (hEq i))
      (.weaken (fun _ mg => (List.mem_cons.mp mg).elim (· ▸ List.mem_cons_self) fun m1 =>
          (List.mem_cons.mp m1).elim (· ▸ List.Mem.tail _ List.mem_cons_self) fun m0 =>
            False.elim (List.not_mem_nil m0)) (fun _ m => m)
        (v1_s0_1 (Γ := [binEqForm (sMap₁ i) (sMap₂ i) 0, binEqForm W (sMap₁ i) nBw])
          (d := binEqForm W (sMap₂ i) 0) fun ρ σ hs => by
          have ha := hs _ List.mem_cons_self; have hb := hs _ (List.Mem.tail _ List.mem_cons_self)
          simp only [sat_binEqForm, decide_eq_true_eq] at ha hb ⊢; exact hb.trans ha))
  rwa [bussForm_subst_var] at h

/-- Scratch-base independence (`α`-equivalence) for `rsuvBussAux` across disjoint `(nB, sB)` pairs. -/
theorem v1_rsuvBussAux_alpha {ctx : Nat} (φ : BussForm ctx) (pol : Bool)
    (sMap : Fin ctx → Nat) (nB₁ sB₁ nB₂ sB₂ : Nat) (Γ₀ : List SOForm)
    (hp₁ : 0 < nB₁) (hp₂ : 0 < nB₂)
    (hs₁ : ∀ i, sMap i < sB₁ ∨ sB₁ + rsuvStrSpan φ ≤ sMap i)
    (hs₂ : ∀ i, sMap i < sB₂ ∨ sB₂ + rsuvStrSpan φ ≤ sMap i) :
    V1Iff Γ₀ (rsuvBussAux pol sMap nB₁ sB₁ φ) (rsuvBussAux pol sMap nB₂ sB₂ φ) :=
  v1_rsuvBussAux_strCongr φ pol sMap sMap nB₁ sB₁ nB₂ sB₂ Γ₀ hp₁ hp₂ hs₁ hs₂ fun i =>
    .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
      (v1_s0_1 (Γ := []) (d := binEqForm (sMap i) (sMap i) 0) fun _ _ _ => by
        simp only [sat_binEqForm, decide_eq_true_eq])

end PNP.RSUVIsomorphism
