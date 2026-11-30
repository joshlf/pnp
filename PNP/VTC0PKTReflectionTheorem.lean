/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTReflectionFinal
import PNP.VTC0PKTReflectionAdequacy

/-!
# Cook–Nguyen Chapter X §3: `VTC⁰ ⊢ RFN_d(PKT)` Internal Soundness Proof

This module completes the internal `VTC⁰` reflection theorem for depth-`d` `PKT` refutations on top
of `PNP.VTC0PKTReflectionFinal` and `PNP.VTC0PKTReflectionAdequacy`:

1. **Threshold `ThConsL`/`ThConsR` Evaluation (`v0_pkt_thConsL_eval`, `v0_pkt_thConsR_eval`):**
   Derives the counting contradictions for `ThConsL` and `ThConsR` from `rPktStepThBody`.
2. **Rule-by-Rule Step Soundness (`v0_pkt_step0`..`v0_pkt_step15`, `v0_pkt_step_sound`):**
   Discharges all 16 `PKT` rules, runs bounded induction up to `vM`, and contradicts `v0_pkt_final_empty`.
3. **Public Reflection Principles (`vtc0_proves_pkt_reflection`, `vtc0_proves_pkt_reflection_imp`):**
   Exports `VTC⁰ ⊢ RFN_d(PKT)` in both contradiction and implicational forms.
-/

namespace PNP.VTC0PKTReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

local macro "v0lhs1" : tactic => `(tactic| (first | exact v0mem_nil | refine v0mem_cons ?_ ?_))
local macro "v0lhs8" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step1" : tactic => `(tactic| (first | with_reducible_and_instances exact v0InHead | apply v0InTail))
local macro "v0step8" : tactic => `(tactic| (
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1))
local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append, pktCoreInvs,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D, mem3D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt,
    semVarBody, semC0Body, semC1Body, semAndBody, semOrBody, semThBody]
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8))

local macro "v0m" : tactic =>
  `(tactic| (
    dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
      pktCoreInvs, List.cons_append, List.nil_append]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private def v0_pkt_thGe_of_thGeSucc (d : Nat) (u : NumTerm) :
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
      , .lt u (.var vF)
      , thGeSucc (sCnt d) u ]
      [ thGe (sCnt d) u ] := by
  let a := NumTerm.mul u pktStride
  let kEnd := rowBV sCntThK (.add a pktStride) pktWTerm
  let k0 := rowBV sCntThK a pktWTerm
  let cEnd := rowBV (sCE d |> fun _ => sCnt d) (.add a pktStride) pktWTerm
  let c0 := rowBV (sCnt d) a pktWTerm
  refine v0Cut1 (binLeForm (binSumBV (binSumBV kEnd c0) oneBV) (binSumBV cEnd k0) pktWTerm)
    (v0W (show V0ExtProof [thGeSucc (sCnt d) u]
        [binLeForm (binSumBV (binSumBV kEnd c0) oneBV) (binSumBV cEnd k0) pktWTerm]
      from .ax (thGeSucc (sCnt d) u)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le (.add a pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le a pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd pktCELen pktWTerm)
    (v0Cut1 (zeroAbove kEnd (.add a pktStride) pktWTerm)
      (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a pktStride)) (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono kEnd (.add a pktStride) pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove c0 pktCELen pktWTerm)
    (v0Cut1 (zeroAbove c0 a pktWTerm)
      (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm a) (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono c0 a pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV kEnd c0) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum kEnd c0 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add (.add pktCELen .one) .one) pktWTerm])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm oneBV (binSumBV kEnd c0) pktWTerm))
    (v0W (v0_noCarry_oneBV_of_zeroAbove (binSumBV kEnd c0) (.add pktCELen .one) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV kEnd c0) (binSumBV (binSumBV kEnd c0) oneBV) pktWTerm)
    (v0W (v0_binLe_self_add_one (binSumBV kEnd c0) pktWTerm) (by v0r) (by v0r)) ?_
  dsimp only [thGe]
  exact v0W (v0_binLe_trans (binSumBV kEnd c0) (binSumBV (binSumBV kEnd c0) oneBV)
    (binSumBV cEnd k0) pktWTerm) (by v0r) (by v0r)

/-- Reindexes `.bAll 26 pktStride` slice equivalence on `w3, w2` to the `v0_numOnes_slice_sum_eq` binder. -/
private def v0_pkt_bAll26_to_jv (X : Nat) (w3 w2 : NumTerm)
    (hw3_26 : numTermHasVar 26 w3 = false) (hw2_26 : numTermHasVar 26 w2 = false) :
    let a3 := NumTerm.mul w3 pktStride
    let a2 := NumTerm.mul w2 pktStride
    let jv := max (max a3.maxVar a2.maxVar)
      (max (max pktCELen.maxVar pktCELen.maxVar) (max pktStride.maxVar pktWTerm.maxVar)) + 1
    V0ExtProof
      [ .bAll 26 pktStride (.iff (mem2D X pktStride w3 (.var 26)) (mem2D X pktStride w2 (.var 26))) ]
      [ .bAll jv pktStride (.iff (.mem (.add a3 (.var jv)) X) (.mem (.add a2 (.var jv)) X)) ] := by
  intro a3 a2 jv
  refine v0BAllIntro jv pktStride
      (.iff (.mem (.add a3 (.var jv)) X) (.mem (.add a2 (.var jv)) X))
      (fun z => .iff (.mem (.add a3 (.var z)) X) (.mem (.add a2 (.var z)) X))
      (fun z _ => by
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused jv (.var z) NumTerm.var ρ L pktStride
            (numTermHasVar_lt jv pktStride (by dsimp only [jv]; omega))
        have ha3 : numTermHasVar jv a3 = false := numTermHasVar_lt jv a3 (by dsimp only [jv]; omega)
        have ha2 : numTermHasVar jv a2 = false := numTermHasVar_lt jv a2 (by dsimp only [jv]; omega)
        have ha3' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L a3 = evalSub NumTerm.var ρ L a3 :=
          fun ρ L _ => evalSub_updateEnv_unused jv (.var z) NumTerm.var ρ L a3 ha3
        have ha2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L a2 = evalSub NumTerm.var ρ L a2 :=
          fun ρ L _ => evalSub_updateEnv_unused jv (.var z) NumTerm.var ρ L a2 ha2
        have hjv' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L (.var jv) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ jv (.var z) ρ L, evalSub_id]
        have hadd3 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L (.add a3 (.var jv)) =
              evalSub NumTerm.var ρ L (.add a3 (.var z)) := fun ρ L h => by
          have h1 := ha3' ρ L h; have h2 := hjv' ρ L h
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]
        have hadd2 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var jv (.var z)) ρ L (.add a2 (.var jv)) =
              evalSub NumTerm.var ρ L (.add a2 (.var z)) := fun ρ L h => by
          have h1 := ha2' ρ L h; have h2 := hjv' ρ L h
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]
        exact ⟨⟨⟨rfl, hadd3⟩, ⟨rfl, hadd2⟩⟩, ⟨⟨rfl, hadd2⟩, ⟨rfl, hadd3⟩⟩⟩) ?_
  intro z _
  refine v0BAllUseMem 26 pktStride (.var z)
    (.iff (mem2D X pktStride w3 (.var 26)) (mem2D X pktStride w2 (.var 26)))
    (.iff (mem2D X pktStride w3 (.var z)) (mem2D X pktStride w2 (.var z)))
    (by v0m) (by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hw3' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w3 = evalSub NumTerm.var ρ L w3 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w3 hw3_26
      have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w2 hw2_26
      have h26' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var 26) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
      exact ⟨⟨mem2D_shape X hp' hw3' h26', mem2D_shape X hp' hw2' h26'⟩,
        ⟨mem2D_shape X hp' hw2' h26', mem2D_shape X hp' hw3' h26'⟩⟩)
    (v0W (.ax (.lt (.var z) pktStride)) (by v0r) (by v0r))
    (v0W (.ax (SigmaB0Form.iff (mem2D X pktStride w3 (.var z)) (mem2D X pktStride w2 (.var z))))
      (by v0r) (by v0r))

/-- Threshold rule equivalence for `w3, w2` under `mem2D sThK pktStride w3 .zero` and
shifted `sThK` + unshifted `sCE` agreement. -/
private def v0_pkt_thGe_w3_shift10 (d : Nat) (w3 w2 : NumTerm) (hw3 : cleanTerm w3) (hw2 : cleanTerm w2)
    (hw3_26 : numTermHasVar 26 w3 = false) (hw2_26 : numTermHasVar 26 w2 = false) :
    V0ExtProof
      [ pktValidCode d
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
      , .lt w3 (.var vF), .lt w2 (.var vF)
      , mem2D sThK pktStride w3 .zero
      , .bAll 26 (.var vSm1) (.iff (mem2D sThK pktStride w3 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))
      , .bAll 26 pktStride
          (.iff (mem2D (sCE d) pktStride w3 (.var 26)) (mem2D (sCE d) pktStride w2 (.var 26))) ]
      [ .iff (thGe (sCnt d) w3) (thGeSucc (sCnt d) w2) ] := by
  let a3 := NumTerm.mul w3 pktStride
  let a2 := NumTerm.mul w2 pktStride
  refine v0Cut1 (.neg (mem2D sThK pktStride w2 (.var vSm1)))
    (v0W (v0_pkt_thK_last_false d w2 hw2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV sCntThK (.add a3 pktStride) pktWTerm) (rowBV sCntThK a2 pktWTerm))
      (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm) (rowBV sCntThK (.add a3 .one) pktWTerm))
      pktWTerm)
    (v0W (v0_pkt_slice_shift_diff sThK sCntThK 26 w3 w2 hw3 hw2 hw3_26 hw2_26 (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt a3 pktCELen)
    (v0W (.basicArith (Γ := [.lt w3 (.var vF)]) (Δ := [.lt a3 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a3, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a3 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt w3 (.var vF)]) (Δ := [.le (.add a3 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a3, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a2 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.le (.add a2 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.mem a3 sThK)
    (v0Cut1 (mem2D sThK pktStride w3 .zero |>.iff (.mem a3 sThK))
      (v0W (v0_mem2D_zero_iff_mem sThK w3) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D sThK pktStride w3 .zero, .mem a3 sThK]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm (rowBV sCntThK (.add a3 .one) pktWTerm)
      (binSumBV (rowBV sCntThK a3 pktWTerm) oneBV) pktWTerm)
    (v0Cut1 (.and
        (.imp (.neg (.mem a3 sThK)) (binEqForm (rowBV sCntThK (.add a3 .one) pktWTerm)
          (rowBV sCntThK a3 pktWTerm) pktWTerm))
        (.imp (.mem a3 sThK) (binEqForm (rowBV sCntThK (.add a3 .one) pktWTerm)
          (binSumBV (rowBV sCntThK a3 pktWTerm) oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm a3) (by v0r) (by v0r))
      (v0AndL _ _ (v0_imp_elim_mem (.mem a3 sThK) _
        (List.mem_cons_of_mem _ List.mem_cons_self) (by v0m)))) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV sCntThK (.add a3 pktStride) pktWTerm) (rowBV sCntThK a2 pktWTerm))
      (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm)
        (binSumBV (rowBV sCntThK a3 pktWTerm) oneBV))
      pktWTerm)
    (v0Cut1 (binEqForm (rowBV sCntThK (.add a2 pktStride) pktWTerm)
        (rowBV sCntThK (.add a2 pktStride) pktWTerm) pktWTerm)
      (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm
          (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm) (rowBV sCntThK (.add a3 .one) pktWTerm))
          (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm)
            (binSumBV (rowBV sCntThK a3 pktWTerm) oneBV))
          pktWTerm)
        (v0W (v0_binEq_binSum_congr (rowBV sCntThK (.add a2 pktStride) pktWTerm)
          (rowBV sCntThK (.add a2 pktStride) pktWTerm)
          (rowBV sCntThK (.add a3 .one) pktWTerm)
          (binSumBV (rowBV sCntThK a3 pktWTerm) oneBV) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_trans _ (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm)
          (rowBV sCntThK (.add a3 .one) pktWTerm)) _ pktWTerm) (by v0r) (by v0r)))) ?_
  let jv := max (max a3.maxVar a2.maxVar)
    (max (max pktCELen.maxVar pktCELen.maxVar) (max pktStride.maxVar pktWTerm.maxVar)) + 1
  refine v0Cut1 (.bAll jv pktStride
      (.iff (.mem (.add a3 (.var jv)) (sCE d)) (.mem (.add a2 (.var jv)) (sCE d))))
    (v0W (v0_pkt_bAll26_to_jv (sCE d) w3 w2 hw3_26 hw2_26) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV (sCnt d) (.add a3 pktStride) pktWTerm) (rowBV (sCnt d) a2 pktWTerm))
      (binSumBV (rowBV (sCnt d) (.add a2 pktStride) pktWTerm) (rowBV (sCnt d) a3 pktWTerm))
      pktWTerm)
    (v0W (v0_numOnes_slice_sum_eq (sCE d) (sCnt d) pktCELen (sCE d) (sCnt d) pktCELen
      a3 a2 pktStride pktWTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_thGe_shift10_aux d w3 w2) (by v0r) (by v0r)

/-- Shared witness elimination for the degenerate strict-below-threshold branch in `ThConsL`/`ThConsR`. -/
private def v0_pkt_thGe_of_disj2 (d : Nat) (w2 w3 : NumTerm) (hw2 : cleanTerm w2)
    (hw2_26 : numTermHasVar 26 w2 = false) (hw3_26 : numTermHasVar 26 w3 = false)
    (hw2_27 : numTermHasVar 27 w2 = false) (hw3_27 : numTermHasVar 27 w3 = false)
    (hw2_42 : numTermHasVar 42 w2 = false) (hw2_43 : numTermHasVar 43 w2 = false) :
    V0ExtProof
      [ pktValidCode d, numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm, ceGridAx (sVal d) (sCE d)
      , .lt w2 (.var vF), thGe (sCnt d) w2
      , .bEx 27 (.var vSm1)
          (.and (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
            (.and (.neg (mem2D sChAct pktStride w2 (.var 27)))
              (.and (mem2D sThK pktStride w2 (.var 27))
                (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26))))))) ]
      [] := by
  refine v0BExElimMem 27 (.var vSm1)
    (.and (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
      (.and (.neg (mem2D sChAct pktStride w2 (.var 27)))
        (.and (mem2D sThK pktStride w2 (.var 27))
          (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26)))))))
    (by v0m)
    (fun z =>
      .and (.bAll 26 (.var z) (mem2D sChAct pktStride w2 (.var 26)))
        (.and (.neg (mem2D sChAct pktStride w2 (.var z)))
          (.and (mem2D sThK pktStride w2 (.var z))
            (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26)))))))
    (fun z hz => by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 27 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 27 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 27 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
        fun ρ L _ => evalSub_updateEnv_unused 27 (.var z) NumTerm.var ρ L w2 hw2_27
      have hv27' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 27 (.var z)) ρ L (.var 27) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 27 (.var z) ρ L, evalSub_id]
      have hB1 : SameArithShapeEnv [] (updateEnv NumTerm.var 27 (.var z)) NumTerm.var
          (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
          (.bAll 26 (.var z) (mem2D sChAct pktStride w2 (.var 26))) :=
        ⟨hv27', fun s => mem2D_shape sChAct
          (fun ρ L _ => by
            rw [evalSub_updateEnv_unused 26 s _ ρ L _ (by decide),
                evalSub_updateEnv_unused 26 s _ ρ L _ (by decide),
                evalSub_updateEnv_unused 27 (.var z) _ ρ L _ (by decide)])
          (fun ρ L _ => by
            rw [evalSub_updateEnv_unused 26 s _ ρ L _ hw2_26,
                evalSub_updateEnv_unused 26 s _ ρ L _ hw2_26,
                evalSub_updateEnv_unused 27 (.var z) _ ρ L _ hw2_27])
          (fun ρ L _ => by rw [evalSub_upd_self_len _ 26 s ρ L, evalSub_upd_self_len _ 26 s ρ L])⟩
      have hB4 : SameArithShapeEnv [] (updateEnv NumTerm.var 27 (.var z)) NumTerm.var
          (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26))))
          (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26)))) :=
        ⟨fun ρ L _ => by
            rw [evalSub_updateEnv_unused 27 (.var z) NumTerm.var ρ L pktStride (by decide)],
          fun s => by
            have hp26 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 27 (.var z)) 26 s) ρ L pktStride =
                  evalSub (updateEnv NumTerm.var 26 s) ρ L pktStride := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 26 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 26 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 27 (.var z) _ ρ L _ (by decide)]
            have hw3' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 27 (.var z)) 26 s) ρ L w3 =
                  evalSub (updateEnv NumTerm.var 26 s) ρ L w3 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 26 s _ ρ L _ hw3_26,
                  evalSub_updateEnv_unused 26 s _ ρ L _ hw3_26,
                  evalSub_updateEnv_unused 27 (.var z) _ ρ L _ hw3_27]
            have hw2'' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 27 (.var z)) 26 s) ρ L w2 =
                  evalSub (updateEnv NumTerm.var 26 s) ρ L w2 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 26 s _ ρ L _ hw2_26,
                  evalSub_updateEnv_unused 26 s _ ρ L _ hw2_26,
                  evalSub_updateEnv_unused 27 (.var z) _ ρ L _ hw2_27]
            have h26self : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 27 (.var z)) 26 s) ρ L (.var 26) =
                  evalSub (updateEnv NumTerm.var 26 s) ρ L (.var 26) := fun ρ L _ => by
              rw [evalSub_upd_self_len _ 26 s ρ L, evalSub_upd_self_len _ 26 s ρ L]
            exact ⟨⟨mem2D_shape sThK hp26 hw3' h26self, mem2D_shape sThK hp26 hw2'' h26self⟩,
              ⟨mem2D_shape sThK hp26 hw2'' h26self, mem2D_shape sThK hp26 hw3' h26self⟩⟩⟩
      exact ⟨hB1, ⟨mem2D_shape sChAct hp' hw2' hv27', ⟨mem2D_shape sThK hp' hw2' hv27', hB4⟩⟩⟩) ?_
  intro z hzl
  have hcz : cleanTerm (.var z) := by
    have hc43 := ceGridAx_maxVar_ge_43 (sVal d) (sCE d)
    have hlt := (Nat.max_lt.mp (Nat.max_lt.mp (Nat.max_lt.mp hzl).2).2).1
    dsimp only [listMaxVar] at hlt
    exact cleanTerm_var (Or.inr (by omega))
  refine v0AndLMem (.bAll 26 (.var z) (mem2D sChAct pktStride w2 (.var 26))) _ (by v0m) ?_
  refine v0AndLMem (.neg (mem2D sChAct pktStride w2 (.var z))) _ (by v0m) ?_
  refine v0AndLMem (mem2D sThK pktStride w2 (.var z)) _ (by v0m) ?_
  refine v0Cut1 (.lt (.var z) pktStride)
    (v0W (.basicArith (Γ := [.lt (.var z) (.var vSm1)]) (Δ := [.lt (.var z) pktStride])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_thGe_of_neg_chAct_thK d (sCE d) (sCnt d) w2 (.var z) hw2 hcz hw2_42 hw2_43)
    (by v0r) (by v0r)

/-- Extracts `nodeVal (sVal d) u ↔ thGe (sCnt d) u` for any threshold gate `u < vF`. -/
private def v0_pkt_nodeVal_iff_thGe_of_th (d : Nat) (u : NumTerm) (hu : cleanTerm u)
    (hu15 : numTermHasVar 15 u = false) (hu24 : numTermHasVar 24 u = false)
    (hu25 : numTermHasVar 25 u = false) :
    V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt u (.var vF), .neg (.mem u sKindNeg), .mem u sKindTh ]
      [ .iff (nodeVal (sVal d) u) (thGe (sCnt d) u) ] := by
  have h0 : V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt u (.var vF), .neg (.mem u sKindNeg) ]
      [ .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindTh))
          (.iff (nodeVal (sVal d) u) (thGe (sCnt d) u)) ] :=
    v0_pkt_nonNeg_semNode_at d u 5 hu hu15 hu24 hu25
  exact v0Cut1 (.imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindTh))
      (.iff (nodeVal (sVal d) u) (thGe (sCnt d) u)))
    (v0W h0 (by v0r) (by v0r))
    (v0W (buildV0ExtTT (v0EnvOf [
        .neg (.mem u sKindNeg), .mem u sKindTh, nodeVal (sVal d) u, thGe (sCnt d) u]) 4
      [.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)), .atom 0, .atom 1]
      [.iff (.atom 2) (.atom 3)] rfl) (by v0r) (by v0r))

/-- Soundness of `rPktStepThBody w1 w2 w3 w4` for `ThConsL`: from `nodeVal w1`,
`¬ nodeVal w4 ∨ ¬ nodeVal w2`, and `¬ nodeVal w3`, derives `[]`. -/
def v0_pkt_thConsL_eval (d : Nat) (w1 w2 w3 w4 : NumTerm)
    (hw1 : cleanTerm w1) (hw2 : cleanTerm w2) (hw3 : cleanTerm w3) (hw4 : cleanTerm w4)
    (hw1_15 : numTermHasVar 15 w1 = false) (hw2_15 : numTermHasVar 15 w2 = false) (hw3_15 : numTermHasVar 15 w3 = false)
    (hw1_16 : numTermHasVar 16 w1 = false) (hw2_16 : numTermHasVar 16 w2 = false) (hw3_16 : numTermHasVar 16 w3 = false)
    (hw1_24 : numTermHasVar 24 w1 = false) (hw2_24 : numTermHasVar 24 w2 = false) (hw3_24 : numTermHasVar 24 w3 = false)
    (hw1_25 : numTermHasVar 25 w1 = false) (hw2_25 : numTermHasVar 25 w2 = false) (hw3_25 : numTermHasVar 25 w3 = false)
    (hw1_26 : numTermHasVar 26 w1 = false) (hw2_26 : numTermHasVar 26 w2 = false) (hw3_26 : numTermHasVar 26 w3 = false)
    (hw2_27 : numTermHasVar 27 w2 = false) (hw3_27 : numTermHasVar 27 w3 = false)
    (hw1_42 : numTermHasVar 42 w1 = false) (hw2_42 : numTermHasVar 42 w2 = false)
    (hw3_42 : numTermHasVar 42 w3 = false)
    (hw1_43 : numTermHasVar 43 w1 = false) (hw2_43 : numTermHasVar 43 w2 = false)
    (hw3_43 : numTermHasVar 43 w3 = false) :
    V0ExtProof
      [ pktValidCode d, numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm, ceGridAx (sVal d) (sCE d)
      , semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt w1 (.var vF), .lt w2 (.var vF), .lt w3 (.var vF), .lt w4 (.var vF)
      , rPktStepThBody w1 w2 w3 w4
      , nodeVal (sVal d) w1
      , .or (.neg (nodeVal (sVal d) w4)) (.neg (nodeVal (sVal d) w2))
      , .neg (nodeVal (sVal d) w3) ]
      [] := by
  dsimp only [rPktStepThBody]
  refine v0AndLMem (.neg (.mem w1 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w1 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem w2 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w2 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem w3 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w3 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (mem2D sChAct pktStride w1 .zero) _ (by v0m) ?_
  refine v0AndLMem (mem3D sChId pktStride (.var vF) w1 .zero w4) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 (.var vSm1) _) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 pktStride _) _ (by v0m) ?_
  refine v0AndLMem (mem2D sThK pktStride w1 .zero) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 (.var vSm1) _) _ (by v0m) ?_
  refine v0Cut1 (.neg (mem2D (sCE d) pktStride w2 (.var vSm1)))
    (v0W (v0_pkt_ce_last_false d w2 hw2 hw2_42 hw2_43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bAll 26 (.var vSm1)
      (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26))))
    (v0W (v0_pkt_ce_shift_iff d w1 w2 hw1 hw2 hw1_16 hw2_16 hw1_26 hw2_26 hw1_42 hw2_42 hw1_43 hw2_43)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) w1) (thGe (sCnt d) w1))
    (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w1 hw1 hw1_15 hw1_24 hw1_25) (by v0r) (by v0r)) ?_
  refine v0Cut1 (thGe (sCnt d) w1)
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w1, thGe (sCnt d) w1]) 2
      [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero pktStride)
    (v0W (.basicArith (Γ := []) (Δ := [.lt .zero pktStride])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride w1 .zero) (nodeVal (sVal d) w4))
    (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) w1 .zero w4 hw1 cleanTerm_zero hw4
      hw1_42 hw1_43 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.or (nodeVal (sVal d) w4) (.neg (nodeVal (sVal d) w4)))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w4]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
      (by v0r) (by v0r)) ?_
  refine .orL (nodeVal (sVal d) w4) (.neg (nodeVal (sVal d) w4)) ?_ ?_
  · refine v0Cut1 (.neg (nodeVal (sVal d) w2))
      (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w4, nodeVal (sVal d) w2]) 2
        [.atom 0, .or (.neg (.atom 0)) (.neg (.atom 1))] [.neg (.atom 1)] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (mem2D (sCE d) pktStride w1 .zero)
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, nodeVal (sVal d) w4]) 2
        [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (thGe (sCnt d) w2)
      (v0Cut1 (.iff (thGe (sCnt d) w1) (thGe (sCnt d) w2))
        (v0W (v0_pkt_thGe_shift11 d w1 w2 hw1 hw2 hw1_26 hw2_26) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w1, thGe (sCnt d) w2]) 2
          [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.iff (nodeVal (sVal d) w2) (thGe (sCnt d) w2))
      (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w2 hw2 hw2_15 hw2_24 hw2_25) (by v0r) (by v0r)) ?_
    refine v0Cut1 (nodeVal (sVal d) w2)
      (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w2, thGe (sCnt d) w2]) 2
        [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
    exact v0NegBot (nodeVal (sVal d) w2) (by v0r) (by v0r)
  · refine v0Cut1 (.neg (mem2D (sCE d) pktStride w1 .zero))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, nodeVal (sVal d) w4]) 2
        [.neg (.atom 1), .iff (.atom 0) (.atom 1)] [.neg (.atom 0)] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (thGeSucc (sCnt d) w2)
      (v0Cut1 (.iff (thGe (sCnt d) w1) (thGeSucc (sCnt d) w2))
        (v0W (v0_pkt_thGe_shift10_iff d w1 w2 hw1 hw2 hw1_26 hw2_26) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w1, thGeSucc (sCnt d) w2]) 2
          [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
    refine v0OrLMem
      (.and (mem2D sThK pktStride w3 .zero)
        (.bAll 26 (.var vSm1)
          (.iff (mem2D sThK pktStride w3 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))))
      (.bEx 27 (.var vSm1)
        (.and (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
          (.and (.neg (mem2D sChAct pktStride w2 (.var 27)))
            (.and (mem2D sThK pktStride w2 (.var 27))
              (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26))))))))
      (by v0m) ?_ ?_
    · refine v0AndL (mem2D sThK pktStride w3 .zero) _ ?_
      refine v0Cut1 (.bAll 26 pktStride
          (.iff (mem2D (sCE d) pktStride w3 (.var 26)) (mem2D (sCE d) pktStride w2 (.var 26))))
        (v0W (v0_pkt_ce_congr_iff d w3 w2 hw3 hw2 hw3_16 hw2_16 hw3_26 hw2_26 hw3_42 hw2_42 hw3_43 hw2_43)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (thGe (sCnt d) w3)
        (v0Cut1 (.iff (thGe (sCnt d) w3) (thGeSucc (sCnt d) w2))
          (v0W (v0_pkt_thGe_w3_shift10 d w3 w2 hw3 hw2 hw3_26 hw2_26) (by v0r) (by v0r))
          (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w3, thGeSucc (sCnt d) w2]) 2
            [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r))) ?_
      refine v0Cut1 (.iff (nodeVal (sVal d) w3) (thGe (sCnt d) w3))
        (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w3 hw3 hw3_15 hw3_24 hw3_25) (by v0r) (by v0r)) ?_
      refine v0Cut1 (nodeVal (sVal d) w3)
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w3, thGe (sCnt d) w3]) 2
          [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
      exact v0NegBot (nodeVal (sVal d) w3) (by v0r) (by v0r)
    · refine v0Cut1 (thGe (sCnt d) w2) (v0W (v0_pkt_thGe_of_thGeSucc d w2) (by v0r) (by v0r)) ?_
      exact v0W (v0_pkt_thGe_of_disj2 d w2 w3 hw2 hw2_26 hw3_26 hw2_27 hw3_27 hw2_42 hw2_43) (by v0r) (by v0r)

/-- Soundness of `rPktStepThBody w1 w2 w3 w4` for `ThConsR`: from `¬ nodeVal w1`,
`nodeVal w2`, and `nodeVal w4 ∨ nodeVal w3`, derives `[]`. -/
def v0_pkt_thConsR_eval (d : Nat) (w1 w2 w3 w4 : NumTerm)
    (hw1 : cleanTerm w1) (hw2 : cleanTerm w2) (hw3 : cleanTerm w3) (hw4 : cleanTerm w4)
    (hw1_15 : numTermHasVar 15 w1 = false) (hw2_15 : numTermHasVar 15 w2 = false) (hw3_15 : numTermHasVar 15 w3 = false)
    (hw1_16 : numTermHasVar 16 w1 = false) (hw2_16 : numTermHasVar 16 w2 = false) (hw3_16 : numTermHasVar 16 w3 = false)
    (hw1_24 : numTermHasVar 24 w1 = false) (hw2_24 : numTermHasVar 24 w2 = false) (hw3_24 : numTermHasVar 24 w3 = false)
    (hw1_25 : numTermHasVar 25 w1 = false) (hw2_25 : numTermHasVar 25 w2 = false) (hw3_25 : numTermHasVar 25 w3 = false)
    (hw1_26 : numTermHasVar 26 w1 = false) (hw2_26 : numTermHasVar 26 w2 = false) (hw3_26 : numTermHasVar 26 w3 = false)
    (hw2_27 : numTermHasVar 27 w2 = false) (hw3_27 : numTermHasVar 27 w3 = false)
    (hw1_42 : numTermHasVar 42 w1 = false) (hw2_42 : numTermHasVar 42 w2 = false)
    (hw3_42 : numTermHasVar 42 w3 = false)
    (hw1_43 : numTermHasVar 43 w1 = false) (hw2_43 : numTermHasVar 43 w2 = false)
    (hw3_43 : numTermHasVar 43 w3 = false) :
    V0ExtProof
      [ pktValidCode d, numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm, ceGridAx (sVal d) (sCE d)
      , semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt w1 (.var vF), .lt w2 (.var vF), .lt w3 (.var vF), .lt w4 (.var vF)
      , rPktStepThBody w1 w2 w3 w4
      , .neg (nodeVal (sVal d) w1)
      , nodeVal (sVal d) w2
      , .or (nodeVal (sVal d) w4) (nodeVal (sVal d) w3) ]
      [] := by
  dsimp only [rPktStepThBody]
  refine v0AndLMem (.neg (.mem w1 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w1 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem w2 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w2 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem w3 sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem w3 sKindTh) _ (by v0m) ?_
  refine v0AndLMem (mem2D sChAct pktStride w1 .zero) _ (by v0m) ?_
  refine v0AndLMem (mem3D sChId pktStride (.var vF) w1 .zero w4) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 (.var vSm1) _) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 pktStride _) _ (by v0m) ?_
  refine v0AndLMem (mem2D sThK pktStride w1 .zero) _ (by v0m) ?_
  refine v0AndLMem (.bAll 26 (.var vSm1) _) _ (by v0m) ?_
  refine v0Cut1 (.neg (mem2D (sCE d) pktStride w2 (.var vSm1)))
    (v0W (v0_pkt_ce_last_false d w2 hw2 hw2_42 hw2_43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bAll 26 (.var vSm1)
      (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26))))
    (v0W (v0_pkt_ce_shift_iff d w1 w2 hw1 hw2 hw1_16 hw2_16 hw1_26 hw2_26 hw1_42 hw2_42 hw1_43 hw2_43)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) w1) (thGe (sCnt d) w1))
    (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w1 hw1 hw1_15 hw1_24 hw1_25) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) w2) (thGe (sCnt d) w2))
    (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w2 hw2 hw2_15 hw2_24 hw2_25) (by v0r) (by v0r)) ?_
  refine v0Cut1 (thGe (sCnt d) w2)
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w2, thGe (sCnt d) w2]) 2
      [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero pktStride)
    (v0W (.basicArith (Γ := []) (Δ := [.lt .zero pktStride])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride w1 .zero) (nodeVal (sVal d) w4))
    (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) w1 .zero w4 hw1 cleanTerm_zero hw4
      hw1_42 hw1_43 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.or (nodeVal (sVal d) w4) (.neg (nodeVal (sVal d) w4)))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w4]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
      (by v0r) (by v0r)) ?_
  refine .orL (nodeVal (sVal d) w4) (.neg (nodeVal (sVal d) w4)) ?_ ?_
  · refine v0Cut1 (mem2D (sCE d) pktStride w1 .zero)
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, nodeVal (sVal d) w4]) 2
        [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (thGe (sCnt d) w1)
      (v0Cut1 (.iff (thGe (sCnt d) w1) (thGe (sCnt d) w2))
        (v0W (v0_pkt_thGe_shift11 d w1 w2 hw1 hw2 hw1_26 hw2_26) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w1, thGe (sCnt d) w2]) 2
          [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r))) ?_
    refine v0Cut1 (nodeVal (sVal d) w1)
      (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w1, thGe (sCnt d) w1]) 2
        [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
    exact v0NegBot (nodeVal (sVal d) w1) (by v0r) (by v0r)
  · refine v0Cut1 (nodeVal (sVal d) w3)
      (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w4, nodeVal (sVal d) w3]) 2
        [.neg (.atom 0), .or (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (mem2D (sCE d) pktStride w1 .zero))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, nodeVal (sVal d) w4]) 2
        [.neg (.atom 1), .iff (.atom 0) (.atom 1)] [.neg (.atom 0)] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (thGe (sCnt d) w1))
      (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w1, thGe (sCnt d) w1]) 2
        [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.neg (thGeSucc (sCnt d) w2))
      (v0Cut1 (.iff (thGe (sCnt d) w1) (thGeSucc (sCnt d) w2))
        (v0W (v0_pkt_thGe_shift10_iff d w1 w2 hw1 hw2 hw1_26 hw2_26) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w1, thGeSucc (sCnt d) w2]) 2
          [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r))) ?_
    refine v0OrLMem
      (.and (mem2D sThK pktStride w3 .zero)
        (.bAll 26 (.var vSm1)
          (.iff (mem2D sThK pktStride w3 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))))
      (.bEx 27 (.var vSm1)
        (.and (.bAll 26 (.var 27) (mem2D sChAct pktStride w2 (.var 26)))
          (.and (.neg (mem2D sChAct pktStride w2 (.var 27)))
            (.and (mem2D sThK pktStride w2 (.var 27))
              (.bAll 26 pktStride (.iff (mem2D sThK pktStride w3 (.var 26)) (mem2D sThK pktStride w2 (.var 26))))))))
      (by v0m) ?_ ?_
    · refine v0AndL (mem2D sThK pktStride w3 .zero) _ ?_
      refine v0Cut1 (.bAll 26 pktStride
          (.iff (mem2D (sCE d) pktStride w3 (.var 26)) (mem2D (sCE d) pktStride w2 (.var 26))))
        (v0W (v0_pkt_ce_congr_iff d w3 w2 hw3 hw2 hw3_16 hw2_16 hw3_26 hw2_26 hw3_42 hw2_42 hw3_43 hw2_43)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.iff (nodeVal (sVal d) w3) (thGe (sCnt d) w3))
        (v0W (v0_pkt_nodeVal_iff_thGe_of_th d w3 hw3 hw3_15 hw3_24 hw3_25) (by v0r) (by v0r)) ?_
      refine v0Cut1 (thGe (sCnt d) w3)
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) w3, thGe (sCnt d) w3]) 2
          [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
      refine v0Cut1 (thGeSucc (sCnt d) w2)
        (v0Cut1 (.iff (thGe (sCnt d) w3) (thGeSucc (sCnt d) w2))
          (v0W (v0_pkt_thGe_w3_shift10 d w3 w2 hw3 hw2 hw3_26 hw2_26) (by v0r) (by v0r))
          (v0W (buildV0ExtTT (v0EnvOf [thGe (sCnt d) w3, thGeSucc (sCnt d) w2]) 2
            [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
      exact v0NegBot (thGeSucc (sCnt d) w2) (by v0r) (by v0r)
    · exact v0W (v0_pkt_thGe_of_disj2 d w2 w3 hw2 hw2_26 hw3_26 hw2_27 hw3_27 hw2_42 hw2_43) (by v0r) (by v0r)

/-! ### Section 2: Step-by-Step `PKT` Rule Soundness (`v0_pkt_step0`..`v0_pkt_step15`) -/

private theorem cleanTerm_of_gt45 {z : Nat} (hz : 45 < z) : cleanTerm (.var z) :=
  cleanTerm_var (Or.inr (by omega))

private theorem hasVar_var_of_ne {x z : Nat} (hne : z ≠ x) : numTermHasVar x (.var z) = false := by
  dsimp only [numTermHasVar]; exact decide_eq_false hne

private theorem sameShape_mem2D_vF (X : Nat) (t u : NumTerm) (ht14 : numTermHasVar 14 t = false)
    (_hu14 : numTermHasVar 14 u = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 14 u) NumTerm.var
      (mem2D X (.var vF) t (.var 14)) (mem2D X (.var vF) t u) :=
  mem2D_shape X
    (fun ρ L _ => by
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl)
    (fun ρ L _ => evalSub_updateEnv_unused 14 u NumTerm.var ρ L t ht14)
    (fun ρ L _ => by
      rw [evalSub_upd_self_len _ 14 u ρ L]; rfl)

private theorem sameShape_mem2D_vF_var {X x y : Nat} (t : NumTerm) (hxF : x ≠ vF)
    (ht : numTermHasVar x t = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x (.var y)) NumTerm.var
      (mem2D X (.var vF) t (.var x)) (mem2D X (.var vF) t (.var y)) :=
  mem2D_shape X
    (fun ρ L _ => by
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hxF.symm]; rfl)
    (fun ρ L _ => evalSub_updateEnv_unused x (.var y) NumTerm.var ρ L t ht)
    (fun ρ L _ => by rw [evalSub_upd_self_len _ x (.var y) ρ L]; rfl)

private theorem sameShape_nodeVal_14 (V : Nat) (u : NumTerm) (_hu14 : numTermHasVar 14 u = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 14 u) NumTerm.var
      (nodeVal V (.var 14)) (nodeVal V u) :=
  sameShape_nodeVal V
    (fun ρ L _ => by
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl)
    (fun ρ L _ => by
      rw [evalSub_upd_self_len _ 14 u ρ L]; rfl)
    (by decide) (numTermHasVar_lt _ _ (by omega))

private theorem sameShape_seqFalse_var (d s _tm : Nat) (hs14 : s ≠ 14) (_hs15 : s ≠ 15) (_hsF : s ≠ vF) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 30 (.var s)) NumTerm.var
      (seqFalse d (.var 30)) (seqFalse d (.var s)) := by
  have hF : ∀ ρ L, satArithList [] ρ L →
      evalSub (updateEnv NumTerm.var 30 (.var s)) ρ L (.var vF) =
        evalSub NumTerm.var ρ L (.var vF) := fun ρ L _ => by
    dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vF]; omega)]; rfl
  have h14L : ∀ (z : NumTerm) ρ L, satArithList [] ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var 30 (.var s)) 14 z) ρ L (.var 14) =
        evalSub (updateEnv NumTerm.var 14 z) ρ L (.var 14) := fun z ρ L _ => by
    rw [evalSub_upd_self_len _ 14 z ρ L, evalSub_upd_self_len _ 14 z ρ L]
  have h30 : ∀ (z : NumTerm) ρ L, satArithList [] ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var 30 (.var s)) 14 z) ρ L (.var 30) =
        evalSub (updateEnv NumTerm.var 14 z) ρ L (.var s) := fun z ρ L _ => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ hs14]
  have hF2 : ∀ (z : NumTerm) ρ L, satArithList [] ρ L →
      evalSub (updateEnv (updateEnv NumTerm.var 30 (.var s)) 14 z) ρ L (.var vF) =
        evalSub (updateEnv NumTerm.var 14 z) ρ L (.var vF) := fun z ρ L _ => by
    dsimp only [evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
      updateEnv_ne _ _ (by dsimp only [vF]; omega)]
  have hNV : ∀ z, SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var 30 (.var s)) 14 z)
      (updateEnv NumTerm.var 14 z) (nodeVal (sVal d) (.var 14)) (nodeVal (sVal d) (.var 14)) := fun z =>
    sameShape_nodeVal (sVal d) (hF2 z) (h14L z) (by decide) (by decide)
  dsimp only [seqFalse]
  exact ⟨⟨hF, fun z => ⟨mem2D_shape sL (hF2 z) (h30 z) (h14L z), hNV z⟩⟩,
    ⟨hF, fun z => ⟨mem2D_shape sR (hF2 z) (h30 z) (h14L z), hNV z⟩⟩⟩

private theorem sameShape_seqFalse_eq (d s1 s2 : Nat) (hs1_14 : s1 ≠ 14) (_hs1_15 : s1 ≠ 15) (_hs1F : s1 ≠ vF)
    (hs2_14 : s2 ≠ 14) (_hs2_15 : s2 ≠ 15) (_hs2F : s2 ≠ vF) :
    SameArithShapeEnv [.eq (.var s1) (.var s2)] NumTerm.var NumTerm.var
      (seqFalse d (.var s1)) (seqFalse d (.var s2)) := by
  have heq : ∀ (z : NumTerm) ρ L, satArithList [.eq (.var s1) (.var s2)] ρ L →
      evalSub (updateEnv NumTerm.var 14 z) ρ L (.var s1) =
        evalSub (updateEnv NumTerm.var 14 z) ρ L (.var s2) := fun z ρ L hh => by
    have h0 := of_decide_eq_true (hh _ List.mem_cons_self)
    dsimp only [evalSub, NumTerm.evalLen] at h0 ⊢
    rw [updateEnv_ne _ _ hs1_14, updateEnv_ne _ _ hs2_14]
    exact h0
  dsimp only [seqFalse]
  exact ⟨⟨fun _ _ _ => rfl, fun z => ⟨mem2D_shape sL (fun _ _ _ => rfl) (heq z) (fun _ _ _ => rfl),
      sameShape_nodeVal (sVal d) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (by decide)⟩⟩,
    ⟨fun _ _ _ => rfl, fun z => ⟨mem2D_shape sR (fun _ _ _ => rfl) (heq z) (fun _ _ _ => rfl),
      sameShape_nodeVal (sVal d) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (by decide)⟩⟩⟩

private theorem fresh_gt45_of_lt_vF {q z : Nat} (hq : 45 < q) {b : NumTerm} {φ : SigmaB0Form}
    {Γ Δ : List SigmaB0Form} (hmem : .lt (.var q) (.var vF) ∈ Γ)
    (hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z) : 45 < z := by
  have hm := listMaxVar_mem Γ _ hmem
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
  omega

private theorem fresh_gt45_of_lt_N {x z : Nat} (hx : 45 < x) {b tb : NumTerm} {φ : SigmaB0Form}
    {Γ Δ : List SigmaB0Form} (hmem : .lt (.var x) tb ∈ Γ)
    (hz : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z) : 45 < z := by
  have hm := listMaxVar_mem Γ _ hmem
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
  omega

private theorem sameShape_mem3D_vF_var {X x y : Nat} (u k : NumTerm) (hxF : x ≠ vF) (hxS : x ≠ vSm1)
    (hu : numTermHasVar x u = false) (hk : numTermHasVar x k = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x (.var y)) NumTerm.var
      (mem3D X pktStride (.var vF) u k (.var x)) (mem3D X pktStride (.var vF) u k (.var y)) :=
  mem3D_shape' X
    (fun ρ L _ => evalSub_updateEnv_unused x (.var y) NumTerm.var ρ L pktStride
      (by dsimp only [pktStride, numTermHasVar]; exact Bool.or_eq_false_iff.mpr ⟨decide_eq_false hxS.symm, rfl⟩))
    (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hxF.symm]; rfl)
    (fun ρ L _ => evalSub_updateEnv_unused x (.var y) NumTerm.var ρ L u hu)
    (fun ρ L _ => evalSub_updateEnv_unused x (.var y) NumTerm.var ρ L k hk)
    (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl)

private def v0_pkt_seqFalse_L (d tm : Nat) (u : NumTerm) (htm : 45 < tm) (hu14 : numTermHasVar 14 u = false) :
    V0ExtProof [seqFalse d (.var tm), .lt u (.var vF), mem2D sL (.var vF) (.var tm) u]
      [nodeVal (sVal d) u] := by
  dsimp only [seqFalse]
  refine v0AndL (.bAll 14 (.var vF) (.imp (mem2D sL (.var vF) (.var tm) (.var 14)) (nodeVal (sVal d) (.var 14))))
    _ ?_
  refine v0BAllUseMem 14 (.var vF) u
    (.imp (mem2D sL (.var vF) (.var tm) (.var 14)) (nodeVal (sVal d) (.var 14)))
    (.imp (mem2D sL (.var vF) (.var tm) u) (nodeVal (sVal d) u))
    (by v0m) ⟨sameShape_mem2D_vF sL (.var tm) u (hasVar_var_of_ne (by omega)) hu14,
      sameShape_nodeVal_14 (sVal d) u hu14⟩
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  exact v0_imp_elim_mem (mem2D sL (.var vF) (.var tm) u) (nodeVal (sVal d) u) (by v0m) (by v0m)

private def v0_pkt_seqFalse_R (d tm : Nat) (u : NumTerm) (htm : 45 < tm) (hu14 : numTermHasVar 14 u = false) :
    V0ExtProof [seqFalse d (.var tm), .lt u (.var vF), mem2D sR (.var vF) (.var tm) u]
      [.neg (nodeVal (sVal d) u)] := by
  dsimp only [seqFalse]
  refine v0AndL _
    (.bAll 14 (.var vF) (.imp (mem2D sR (.var vF) (.var tm) (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))) ?_
  refine v0BAllUseMem 14 (.var vF) u
    (.imp (mem2D sR (.var vF) (.var tm) (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
    (.imp (mem2D sR (.var vF) (.var tm) u) (.neg (nodeVal (sVal d) u)))
    (by v0m) ⟨sameShape_mem2D_vF sR (.var tm) u (hasVar_var_of_ne (by omega)) hu14,
      sameShape_nodeVal_14 (sVal d) u hu14⟩
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  exact v0_imp_elim_mem (mem2D sR (.var vF) (.var tm) u) (.neg (nodeVal (sVal d) u)) (by v0m) (by v0m)

private def v0_pkt_contra_prevStep (d s tm : Nat) (hs14 : s ≠ 14) (hs15 : s ≠ 15) (hsF : s ≠ vF) :
    V0ExtProof [.bAll 30 (.var tm) (.neg (seqFalse d (.var 30))), .lt (.var s) (.var tm), seqFalse d (.var s)]
      [] := by
  refine v0BAllUseMem 30 (.var tm) (.var s)
    (.neg (seqFalse d (.var 30))) (.neg (seqFalse d (.var s)))
    (by v0m) (sameShape_seqFalse_var d s tm hs14 hs15 hsF)
    (v0W (.ax (.lt (.var s) (.var tm))) (by v0r) (by v0r)) ?_
  exact v0NegBot (seqFalse d (.var s)) (by v0r) (by v0r)

private def v0_pkt_stepValidAt (d : Nat) (t : NumTerm) (ht : cleanTerm t) :
    V0ExtProof [pktValidCode d, .lt t (.var vM)] [pktStepValidAt t] := by
  have h19 : V0ExtProof [pktValidCode d] [.bAll 10 (.var vM) (pktStepValidAt (.var 10))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 19
  refine v0Cut1 (.bAll 10 (.var vM) (pktStepValidAt (.var 10))) (v0W h19 (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 10 (.var vM) t (pktStepValidAt (.var 10)) (pktStepValidAt t) (by v0m) ?_
    (v0W (.ax (.lt t (.var vM))) (by v0r) (by v0r))
    (v0W (.ax (pktStepValidAt t)) (by v0r) (by v0r))
  have hm := (sameShapeRaw_clean (x := 10) (s := t) (φ := pktStepValidAt (.var 10))
    (by decide) (by decide) ht)
  have heq : (pktStepValidAt (.var 10)).substNumRaw 10 t = pktStepValidAt t := by
    rw [pktStepValidAt_eq (.var 10), pktStepValidAt_eq t]
    simp [rPktStep0, rPktStep1, rPktStep2, rPktStep3, rPktStep4, rPktStep5, rPktStep6, rPktStep7,
      rPktStep8, rPktStep9, rPktStep10, rPktStep11, rPktStep12, rPktStep13, rPktStep14, rPktStep15,
      rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, SigmaB0Form.substNumRaw, SigmaB0Form.iff,
      SigmaB0Form.imp, orListForm, mem2D, mem3D, NumTerm.substNum, pktStride, vF, vC, vN, vSm1]
  rw [← heq]
  exact hm

private def v0_pkt_step0 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep0 (.var tm)]) [] := by
  dsimp only [rPktStep0]
  refine v0BExElimMem 20 (.var vF)
    (.and (mem2D sL (.var vF) (.var tm) (.var 20)) (mem2D sR (.var vF) (.var tm) (.var 20))) (by v0m)
    (fun z => .and (mem2D sL (.var vF) (.var tm) (.var z)) (mem2D sR (.var vF) (.var tm) (.var z)))
    (fun z _ => ⟨sameShape_mem2D_vF_var (.var tm) (by decide) (hasVar_var_of_ne (by omega)),
      sameShape_mem2D_vF_var (.var tm) (by decide) (hasVar_var_of_ne (by omega))⟩) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) (mem2D sR (.var vF) (.var tm) (.var u)) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)

private def v0_pkt_step2 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep2 (.var tm)]) [] := by
  dsimp only [rPktStep2]
  refine v0BExElimMem 20 (.var vF)
    (.and (mem2D sL (.var vF) (.var tm) (.var 20))
      (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC0))) (by v0m)
    (fun z => .and (mem2D sL (.var vF) (.var tm) (.var z))
      (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC0)))
    (fun z _ => ⟨sameShape_mem2D_vF_var (.var tm) (by decide) (hasVar_var_of_ne (by omega)),
      ⟨⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
       ⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩⟩) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) (.mem (.var u) sKindC0) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semC0Body (sVal d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 1 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindC0, nodeVal (sVal d) (.var u)]) 3
      [.imp (.and (.atom 0) (.atom 1)) (.neg (.atom 2)), .atom 0, .atom 1] [.neg (.atom 2)] rfl)
      (by v0r) (by v0r)) ?_
  exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)

private def v0_pkt_step3 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep3 (.var tm)]) [] := by
  dsimp only [rPktStep3]
  refine v0BExElimMem 20 (.var vF)
    (.and (mem2D sR (.var vF) (.var tm) (.var 20))
      (.and (.neg (.mem (.var 20) sKindNeg)) (.mem (.var 20) sKindC1))) (by v0m)
    (fun z => .and (mem2D sR (.var vF) (.var tm) (.var z))
      (.and (.neg (.mem (.var z) sKindNeg)) (.mem (.var z) sKindC1)))
    (fun z _ => ⟨sameShape_mem2D_vF_var (.var tm) (by decide) (hasVar_var_of_ne (by omega)),
      ⟨⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
       ⟨rfl, fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩⟩) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) (.mem (.var u) sKindC1) (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semC1Body (sVal d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 2 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindC1, nodeVal (sVal d) (.var u)]) 3
      [.imp (.and (.atom 0) (.atom 1)) (.atom 2), .atom 0, .atom 1] [.atom 2] rfl)
      (by v0r) (by v0r)) ?_
  exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)

private def v0_pkt_base_var_nodeVal_pos (d q b v : Nat) (hq45 : 45 < q) (hb45 : 45 < b) (_hv45 : 45 < v) :
    V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt (.var q) (.var vF), .lt (.var b) (.var vF), .lt (.var v) (.var vN)
      , mem2D sBase (.var vF) (.var b) (.var q), .mem (.var q) sKindVar
      , mem2D sVarLit (.var vN) (.var q) (.var v), .neg (.mem (.var b) sPar), .mem (.var v) sAlpha ]
      [ nodeVal (sVal d) (.var b) ] := by
  refine v0Cut1 (.neg (.mem (.var q) sKindNeg))
    (v0W (v0_pkt_nonNeg_of_posKind d sKindVar (.var q) (cleanTerm_of_gt45 hq45) (Or.inl rfl)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var q)) (.mem (.var q) (sVal d)))
    (v0W (v0_pkt_nonNeg_nodeVal_iff d (sVal d) (.var q) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semVarBody (sVal d) (.var q))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var q) 0 (cleanTerm_of_gt45 hq45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let vv := max (NumTerm.var q).maxVar vN + 1
  have hvvq : vv ≠ q := by dsimp only [vv, NumTerm.maxVar, vN]; omega
  have hvvN : vv ≠ vN := by dsimp only [vv, vN]; omega
  let varWit : SigmaB0Form :=
    .bEx vv (.var vN) (.and (mem2D sVarLit (.var vN) (.var q) (.var vv)) (.mem (.var vv) sAlpha))
  refine v0Cut1 varWit
    (by
      refine v0BExWit vv (.var vN) (.var v)
        (.and (mem2D sVarLit (.var vN) (.var q) (.var vv)) (.mem (.var vv) sAlpha))
        (.and (mem2D sVarLit (.var vN) (.var q) (.var v)) (.mem (.var v) sAlpha)) ?_
        (v0W (.ax (.lt (.var v) (.var vN))) (by v0r) (by v0r))
        (.andR (mem2D sVarLit (.var vN) (.var q) (.var v)) (.mem (.var v) sAlpha)
          (v0W (.ax (mem2D sVarLit (.var vN) (.var q) (.var v))) (by v0r) (by v0r))
          (v0W (.ax (.mem (.var v) sAlpha)) (by v0r) (by v0r)))
      exact ⟨mem2D_shape sVarLit
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hvvN.symm]; rfl)
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hvvq.symm]; rfl)
          (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl),
        ⟨rfl, fun ρ L _ => by rw [evalSub_upd_self_len]; rfl⟩⟩) ?_
  refine v0Cut1 (.mem (.var q) (sVal d))
    (v0W (buildV0ExtTT (v0EnvOf [.mem (.var q) sKindVar, nodeVal (sVal d) (.var q),
        varWit, .mem (.var q) (sVal d)]) 4
      [.imp (.atom 0) (.iff (.atom 1) (.atom 2)), .atom 0, .atom 2, .iff (.atom 1) (.atom 3)]
      [.atom 3] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var b)) (.neg (.iff (.mem (.var b) sPar) (.mem (.var q) (sVal d)))))
    (v0W (v0_pkt_base_nodeVal_iff d (sVal d) (.var b) (.var q)
      (cleanTerm_of_gt45 hb45) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var b), .mem (.var b) sPar, .mem (.var q) (sVal d)]) 3
    [.iff (.atom 0) (.neg (.iff (.atom 1) (.atom 2))), .neg (.atom 1), .atom 2] [.atom 0] rfl) (by v0r) (by v0r)

private def v0_pkt_base_var_nodeVal_neg (d q b v : Nat) (hq45 : 45 < q) (hb45 : 45 < b) (hv45 : 45 < v) :
    V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt (.var q) (.var vF), .lt (.var b) (.var vF), .lt (.var v) (.var vN)
      , mem2D sBase (.var vF) (.var b) (.var q), .mem (.var q) sKindVar
      , mem2D sVarLit (.var vN) (.var q) (.var v), .mem (.var b) sPar, .neg (.mem (.var v) sAlpha) ]
      [ nodeVal (sVal d) (.var b) ] := by
  refine v0Cut1 (.neg (.mem (.var q) sKindNeg))
    (v0W (v0_pkt_nonNeg_of_posKind d sKindVar (.var q) (cleanTerm_of_gt45 hq45) (Or.inl rfl)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var q)) (.mem (.var q) (sVal d)))
    (v0W (v0_pkt_nonNeg_nodeVal_iff d (sVal d) (.var q) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semVarBody (sVal d) (.var q))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var q) 0 (cleanTerm_of_gt45 hq45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let vv := max (NumTerm.var q).maxVar vN + 1
  have hvvq : vv ≠ q := by dsimp only [vv, NumTerm.maxVar, vN]; omega
  have hvvN : vv ≠ vN := by dsimp only [vv, vN]; omega
  let varWit : SigmaB0Form :=
    .bEx vv (.var vN) (.and (mem2D sVarLit (.var vN) (.var q) (.var vv)) (.mem (.var vv) sAlpha))
  refine v0Cut1 (.neg (.mem (.var q) (sVal d))) ?_ ?_
  · refine .negR (.mem (.var q) (sVal d)) ?_
    refine v0Cut1 varWit
      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var q) sKindVar, nodeVal (sVal d) (.var q),
          varWit, .mem (.var q) (sVal d)]) 4
        [.imp (.atom 0) (.iff (.atom 1) (.atom 2)), .atom 0, .iff (.atom 1) (.atom 3), .atom 3]
        [.atom 2] rfl) (by v0r) (by v0r)) ?_
    refine v0BExElimMem vv (.var vN)
      (.and (mem2D sVarLit (.var vN) (.var q) (.var vv)) (.mem (.var vv) sAlpha)) (by v0m)
      (fun z => .and (mem2D sVarLit (.var vN) (.var q) (.var z)) (.mem (.var z) sAlpha))
      (fun z _ => ⟨mem2D_shape sVarLit
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hvvN.symm]; rfl)
          (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hvvq.symm]; rfl)
          (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl),
        ⟨rfl, fun ρ L _ => by rw [evalSub_upd_self_len]; rfl⟩⟩) ?_
    intro z hz
    have hz45 : 45 < z := fresh_gt45_of_lt_N hq45 (by v0m) hz
    refine v0AndLMem (mem2D sVarLit (.var vN) (.var q) (.var z)) (.mem (.var z) sAlpha) (by v0m) ?_
    refine v0Cut1 (.eq (.var z) (.var v))
      (v0W (v0_pkt_varLit_uniq d (.var q) (.var z) (.var v)
        (cleanTerm_of_gt45 hq45) (cleanTerm_of_gt45 hz45) (cleanTerm_of_gt45 hv45)) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.mem (.var v) sAlpha)
      (v0W (V0ExtProof.basicMemCong (.var z) (.var v) sAlpha) (by v0r) (by v0r)) ?_
    exact v0NegBot (.mem (.var v) sAlpha) (by v0r) (by v0r)
  · refine v0Cut1 (.iff (nodeVal (sVal d) (.var b)) (.neg (.iff (.mem (.var b) sPar) (.mem (.var q) (sVal d)))))
      (v0W (v0_pkt_base_nodeVal_iff d (sVal d) (.var b) (.var q)
        (cleanTerm_of_gt45 hb45) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var b), .mem (.var b) sPar, .mem (.var q) (sVal d)]) 3
      [.iff (.atom 0) (.neg (.iff (.atom 1) (.atom 2))), .atom 1, .neg (.atom 2)] [.atom 0] rfl) (by v0r) (by v0r)

private def v0_pkt_or_nodeVal_of_ch (d u k c : Nat) (hu45 : 45 < u) (hk45 : 45 < k) (hc45 : 45 < c) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) (sCE d), semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt (.var u) (.var vF), .lt (.var k) pktStride, .lt (.var c) (.var vF)
      , .neg (.mem (.var u) sKindNeg), .mem (.var u) sKindOr
      , mem2D sChAct pktStride (.var u) (.var k)
      , mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)
      , nodeVal (sVal d) (.var c) ]
      [ nodeVal (sVal d) (.var u) ] := by
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride (.var u) (.var k)) (nodeVal (sVal d) (.var c)))
    (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) (.var u) (.var k) (.var c)
      (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hk45) (cleanTerm_of_gt45 hc45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (mem2D (sCE d) pktStride (.var u) (.var k))
    (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride (.var u) (.var k), nodeVal (sVal d) (.var c)]) 2
      [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semOrBody (sVal d) (sCE d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 4 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let kv := max (NumTerm.var u).maxVar vSm1 + 1
  have hkvu : kv ≠ u := by dsimp only [kv, NumTerm.maxVar, vSm1]; omega
  have hkvS : kv ≠ vSm1 := by dsimp only [kv, vSm1]; omega
  let orWit : SigmaB0Form :=
    .bEx kv pktStride (.and (mem2D sChAct pktStride (.var u) (.var kv)) (mem2D (sCE d) pktStride (.var u) (.var kv)))
  refine v0Cut1 orWit
    (by
      refine v0BExWit kv pktStride (.var k)
        (.and (mem2D sChAct pktStride (.var u) (.var kv)) (mem2D (sCE d) pktStride (.var u) (.var kv)))
        (.and (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k))) ?_
        (v0W (.ax (.lt (.var k) pktStride)) (by v0r) (by v0r))
        (.andR (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k))
          (v0W (.ax (mem2D sChAct pktStride (.var u) (.var k))) (by v0r) (by v0r))
          (v0W (.ax (mem2D (sCE d) pktStride (.var u) (.var k))) (by v0r) (by v0r)))
      have hp' : ∀ ρ L, satArithList [] ρ L →
          evalSub (updateEnv NumTerm.var kv (.var k)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused kv (.var k) NumTerm.var ρ L pktStride
          (numTermHasVar_lt kv pktStride (by dsimp only [kv, pktStride, NumTerm.maxVar, vSm1]; omega))
      have hu' : ∀ ρ L, satArithList [] ρ L →
          evalSub (updateEnv NumTerm.var kv (.var k)) ρ L (.var u) = evalSub NumTerm.var ρ L (.var u) :=
        fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hkvu.symm]; rfl
      have hkv' : ∀ ρ L, satArithList [] ρ L →
          evalSub (updateEnv NumTerm.var kv (.var k)) ρ L (.var kv) = evalSub NumTerm.var ρ L (.var k) :=
        fun ρ L _ => by rw [evalSub_upd_self_len]; rfl
      exact ⟨mem2D_shape sChAct hp' hu' hkv', mem2D_shape (sCE d) hp' hu' hkv'⟩) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindOr,
      nodeVal (sVal d) (.var u), orWit]) 4
    [.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)), .atom 0, .atom 1, .atom 3]
    [.atom 2] rfl) (by v0r) (by v0r)

private theorem substNumRaw_and (x : Nat) (s : NumTerm) (a b : SigmaB0Form) :
    (a.and b).substNumRaw x s = (a.substNumRaw x s).and (b.substNumRaw x s) := rfl

private theorem substNumRaw_or (x : Nat) (s : NumTerm) (a b : SigmaB0Form) :
    (a.or b).substNumRaw x s = (a.substNumRaw x s).or (b.substNumRaw x s) := rfl

private theorem substNumRaw_neg (x : Nat) (s : NumTerm) (a : SigmaB0Form) :
    a.neg.substNumRaw x s = (a.substNumRaw x s).neg := rfl

private theorem substNumRaw_bEx_ne {y x : Nat} (hyx : y ≠ x) (s t : NumTerm) (φ : SigmaB0Form) :
    (SigmaB0Form.bEx y t φ).substNumRaw x s = .bEx y (t.substNum x s) (φ.substNumRaw x s) := by
  dsimp only [SigmaB0Form.substNumRaw]; split <;> first | exact absurd ‹_› hyx | rfl

private theorem substNumRaw_bAll_ne {y x : Nat} (hyx : y ≠ x) (s t : NumTerm) (φ : SigmaB0Form) :
    (SigmaB0Form.bAll y t φ).substNumRaw x s = .bAll y (t.substNum x s) (φ.substNumRaw x s) := by
  dsimp only [SigmaB0Form.substNumRaw]; split <;> first | exact absurd ‹_› hyx | rfl

private theorem substNumRaw_mem (R : Nat) (t : NumTerm) (x : Nat) (s : NumTerm) :
    (SigmaB0Form.mem t R).substNumRaw x s = .mem (t.substNum x s) R := rfl

private theorem substNum_var_self (x : Nat) (s : NumTerm) : (NumTerm.var x).substNum x s = s := by
  dsimp only [NumTerm.substNum]; split <;> first | rfl | exact absurd rfl ‹_›

private theorem substNum_var_ne {y x : Nat} (s : NumTerm) (h : y ≠ x) :
    (NumTerm.var y).substNum x s = .var y := by
  dsimp only [NumTerm.substNum]; split <;> first | exact absurd ‹_› h | rfl

private theorem substNum_pktStride {x : Nat} (hx : 3 < x) (s : NumTerm) :
    pktStride.substNum x s = pktStride := by
  dsimp only [pktStride, NumTerm.substNum]
  split <;> first | (exfalso; dsimp only [vSm1] at *; omega) | rfl

private theorem substNumRaw_imp (x : Nat) (s : NumTerm) (a b : SigmaB0Form) :
    (a.imp b).substNumRaw x s = (a.substNumRaw x s).imp (b.substNumRaw x s) := rfl

private theorem substNumRaw_iff (x : Nat) (s : NumTerm) (a b : SigmaB0Form) :
    (a.iff b).substNumRaw x s = (a.substNumRaw x s).iff (b.substNumRaw x s) := rfl

private theorem substNumRaw_mem2D (x : Nat) (s : NumTerm) (R : Nat) (m a b : NumTerm) :
    (mem2D R m a b).substNumRaw x s = mem2D R (m.substNum x s) (a.substNum x s) (b.substNum x s) := rfl

private theorem substNumRaw_mem3D (x : Nat) (s : NumTerm) (R : Nat) (m p a b c : NumTerm) :
    (mem3D R m p a b c).substNumRaw x s =
      mem3D R (m.substNum x s) (p.substNum x s) (a.substNum x s) (b.substNum x s) (c.substNum x s) := rfl

private theorem substNumRaw_rSubSubset (X x : Nat) (hx : 14 < x ∨ x < 14) (hxF : vF ≠ x) (s src dst : NumTerm) :
    (rSubSubset X src dst).substNumRaw x s = rSubSubset X (src.substNum x s) (dst.substNum x s) := by
  dsimp only [rSubSubset]
  have hx14 : (14 = x) ↔ False := ⟨fun h => absurd h (by omega), False.elim⟩
  simp [SigmaB0Form.substNumRaw, substNumRaw_imp, substNumRaw_mem2D, NumTerm.substNum, hx14, hxF]

private theorem substNumRaw_rSubSubset1 (X x : Nat) (hx : 14 < x ∨ x < 14) (hxF : vF ≠ x)
    (s src dst e1 : NumTerm) :
    (rSubSubset1 X src dst e1).substNumRaw x s =
      rSubSubset1 X (src.substNum x s) (dst.substNum x s) (e1.substNum x s) := by
  dsimp only [rSubSubset1]
  have hx14 : (14 = x) ↔ False := ⟨fun h => absurd h (by omega), False.elim⟩
  simp [SigmaB0Form.substNumRaw, substNumRaw_imp, substNumRaw_mem2D, NumTerm.substNum, hx14, hxF]

private theorem substNumRaw_rSubSubset2 (X x : Nat) (hx : 14 < x ∨ x < 14) (hxF : vF ≠ x)
    (s src dst e1 e2 : NumTerm) :
    (rSubSubset2 X src dst e1 e2).substNumRaw x s =
      rSubSubset2 X (src.substNum x s) (dst.substNum x s) (e1.substNum x s) (e2.substNum x s) := by
  dsimp only [rSubSubset2]
  have hx14 : (14 = x) ↔ False := ⟨fun h => absurd h (by omega), False.elim⟩
  simp [SigmaB0Form.substNumRaw, substNumRaw_imp, substNumRaw_mem2D, NumTerm.substNum, hx14, hxF]

private abbrev rPktParLit (parNeg : Bool) (c16 : Nat) : SigmaB0Form :=
  match parNeg with
  | true => .mem (.var c16) sPar
  | false => .neg (.mem (.var c16) sPar)

private abbrev rPktAlphaLit (parNeg : Bool) (v : Nat) : SigmaB0Form :=
  match parNeg with
  | true => .neg (.mem (.var v) sAlpha)
  | false => .mem (.var v) sAlpha

private def rPktLitMatch (parNeg : Bool) (u v c12 c16 c15 : Nat) : SigmaB0Form :=
  .bEx c12 pktStride
    (.and (mem2D sChAct pktStride (.var u) (.var c12)) (.bEx c16 (.var vF) (.bEx c15 (.var vF)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var c12) (.var c16))
        (.and (rPktParLit parNeg c16)
          (.and (mem2D sBase (.var vF) (.var c16) (.var c15))
            (.and (.mem (.var c15) sKindVar) (mem2D sVarLit (.var vN) (.var c15) (.var v)))))))))

private theorem substNumRaw_rPktLitMatch (parNeg : Bool) (u v c12 c16 c15 x w : Nat)
    (hx : 10 ≤ x) (hc12_x : c12 ≠ x) (hc16_x : c16 ≠ x) (hc15_x : c15 ≠ x) :
    (rPktLitMatch parNeg u v c12 c16 c15).substNumRaw x (.var w) =
      rPktLitMatch parNeg (if u = x then w else u) (if v = x then w else v) c12 c16 c15 := by
  dsimp only [rPktLitMatch]
  have hS := substNum_pktStride (x := x) (by omega) (.var w)
  have hF : (NumTerm.var vF).substNum x (.var w) = .var vF :=
    substNum_var_ne (.var w) (by dsimp only [vF]; omega)
  have hN : (NumTerm.var vN).substNum x (.var w) = .var vN :=
    substNum_var_ne (.var w) (by dsimp only [vN]; omega)
  have hc12 : (NumTerm.var c12).substNum x (.var w) = .var c12 := substNum_var_ne (.var w) hc12_x
  have hc16 : (NumTerm.var c16).substNum x (.var w) = .var c16 := substNum_var_ne (.var w) hc16_x
  have hc15 : (NumTerm.var c15).substNum x (.var w) = .var c15 := substNum_var_ne (.var w) hc15_x
  have hu : (NumTerm.var u).substNum x (.var w) = .var (if u = x then w else u) := by
    dsimp only [NumTerm.substNum]; split <;> rfl
  have hv : (NumTerm.var v).substNum x (.var w) = .var (if v = x then w else v) := by
    dsimp only [NumTerm.substNum]; split <;> rfl
  rw [substNumRaw_bEx_ne hc12_x, hS, substNumRaw_and, substNumRaw_mem2D, hS, hu, hc12,
    substNumRaw_bEx_ne hc16_x, hF, substNumRaw_bEx_ne hc15_x, hF, substNumRaw_and,
    substNumRaw_mem3D, hS, hF, hu, hc12, hc16, substNumRaw_and]
  cases parNeg <;>
    simp only [rPktParLit, substNumRaw_and, substNumRaw_neg, substNumRaw_mem, hc16,
      substNumRaw_mem2D, hF, hc15, hN, hv]

private def v0_pkt_step1_match (parNeg : Bool) (d u v : Nat) (hu45 : 45 < u) (hv45 : 45 < v) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) (sCE d), semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt (.var u) (.var vF), .lt (.var v) (.var vN)
      , .neg (.mem (.var u) sKindNeg), .mem (.var u) sKindOr
      , .neg (nodeVal (sVal d) (.var u))
      , rPktAlphaLit parNeg v
      , rPktLitMatch parNeg u v 12 16 15 ]
      [] := by
  dsimp only [rPktLitMatch]
  refine v0BExElimMem 12 pktStride _ (by v0m) (fun k => .and (mem2D sChAct pktStride (.var u) (.var k))
      (.bEx 16 (.var vF) (.bEx 15 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
        (.and (rPktParLit parNeg 16)
          (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
            (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))))))
    (fun k hk => by
      have hk45 := fresh_gt45_of_lt_N hu45 (by v0m) hk
      have hm := sameShapeRaw_clean (x := 12) (s := .var k)
        (φ := .and (mem2D sChAct pktStride (.var u) (.var 12)) (.bEx 16 (.var vF) (.bEx 15 (.var vF)
          (.and (mem3D sChId pktStride (.var vF) (.var u) (.var 12) (.var 16))
            (.and (rPktParLit parNeg 16)
              (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))))))
        (by cases parNeg <;> simp [bindersAvoid, mem2D, mem3D])
        (by cases parNeg <;> simp [bindersIn10_30, bindersAvoid, mem2D, mem3D])
        (cleanTerm_of_gt45 hk45)
      have heq :
          (SigmaB0Form.and (mem2D sChAct pktStride (.var u) (.var 12)) (.bEx 16 (.var vF) (.bEx 15 (.var vF)
            (.and (mem3D sChId pktStride (.var vF) (.var u) (.var 12) (.var 16))
              (.and (rPktParLit parNeg 16)
                (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                  (.and (.mem (.var 15) sKindVar)
                    (mem2D sVarLit (.var vN) (.var 15) (.var v))))))))).substNumRaw 12 (.var k) =
          .and (mem2D sChAct pktStride (.var u) (.var k)) (.bEx 16 (.var vF) (.bEx 15 (.var vF)
            (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
              (.and (rPktParLit parNeg 16)
                (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                  (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))))) := by
        have hS := substNum_pktStride (x := 12) (by omega) (.var k)
        have hF : (NumTerm.var vF).substNum 12 (.var k) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
        have hN : (NumTerm.var vN).substNum 12 (.var k) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have hu : (NumTerm.var u).substNum 12 (.var k) = .var u := substNum_var_ne _ (by omega)
        have hv : (NumTerm.var v).substNum 12 (.var k) = .var v := substNum_var_ne _ (by omega)
        have h12 : (NumTerm.var 12).substNum 12 (.var k) = .var k := substNum_var_self _ _
        have h16 : (NumTerm.var 16).substNum 12 (.var k) = .var 16 := substNum_var_ne _ (by omega)
        have h15 : (NumTerm.var 15).substNum 12 (.var k) = .var 15 := substNum_var_ne _ (by omega)
        rw [substNumRaw_and, substNumRaw_mem2D, hS, hu, h12,
          substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_and, substNumRaw_mem3D, hS, hF, hu, h12, h16, substNumRaw_and]
        cases parNeg <;>
          simp only [rPktParLit, substNumRaw_and, substNumRaw_neg, substNumRaw_mem, h16,
            substNumRaw_mem2D, hF, h15, hN, hv]
      rw [← heq]; exact hm) ?_
  intro k hk
  have hk45 : 45 < k := fresh_gt45_of_lt_N hu45 (by v0m) hk
  refine v0AndLMem (mem2D sChAct pktStride (.var u) (.var k)) _ (by v0m) ?_
  refine v0BExElimMem 16 (.var vF) _ (by v0m) (fun b => .bEx 15 (.var vF)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
        (.and (rPktParLit parNeg b)
          (.and (mem2D sBase (.var vF) (.var b) (.var 15))
            (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))))
    (fun b hb => by
      have hb45 := fresh_gt45_of_lt_N hu45 (by v0m) hb
      have hm := sameShapeRaw_clean (x := 16) (s := .var b)
        (φ := .bEx 15 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
          (.and (rPktParLit parNeg 16)
            (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
              (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))))
        (by cases parNeg <;> simp [bindersAvoid, mem2D, mem3D])
        (by cases parNeg <;> simp [bindersIn10_30, bindersAvoid, mem2D, mem3D])
        (cleanTerm_of_gt45 hb45)
      have heq :
          (SigmaB0Form.bEx 15 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
            (.and (rPktParLit parNeg 16)
              (.and (mem2D sBase (.var vF) (.var 16) (.var 15))
                (.and (.mem (.var 15) sKindVar)
                  (mem2D sVarLit (.var vN) (.var 15) (.var v))))))).substNumRaw 16 (.var b) =
          .bEx 15 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
            (.and (rPktParLit parNeg b)
              (.and (mem2D sBase (.var vF) (.var b) (.var 15))
                (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v)))))) := by
        have hS := substNum_pktStride (x := 16) (by omega) (.var b)
        have hF : (NumTerm.var vF).substNum 16 (.var b) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
        have hN : (NumTerm.var vN).substNum 16 (.var b) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have hu : (NumTerm.var u).substNum 16 (.var b) = .var u := substNum_var_ne _ (by omega)
        have hk' : (NumTerm.var k).substNum 16 (.var b) = .var k := substNum_var_ne _ (by omega)
        have hv : (NumTerm.var v).substNum 16 (.var b) = .var v := substNum_var_ne _ (by omega)
        have h16 : (NumTerm.var 16).substNum 16 (.var b) = .var b := substNum_var_self _ _
        have h15 : (NumTerm.var 15).substNum 16 (.var b) = .var 15 := substNum_var_ne _ (by omega)
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_and, substNumRaw_mem3D, hS, hF, hu, hk', h16,
          substNumRaw_and]
        cases parNeg <;>
          simp only [rPktParLit, substNumRaw_and, substNumRaw_neg, substNumRaw_mem, h16,
            substNumRaw_mem2D, hF, h15, hN, hv]
      rw [← heq]; exact hm) ?_
  intro b hb
  have hb45 : 45 < b := fresh_gt45_of_lt_N hu45 (by v0m) hb
  refine v0BExElimMem 15 (.var vF) _ (by v0m) (fun q => .and
      (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
      (.and (rPktParLit parNeg b)
        (.and (mem2D sBase (.var vF) (.var b) (.var q))
          (.and (.mem (.var q) sKindVar) (mem2D sVarLit (.var vN) (.var q) (.var v))))))
    (fun q hq => by
      have hq45 := fresh_gt45_of_lt_N hu45 (by v0m) hq
      have hm := sameShapeRaw_clean (x := 15) (s := .var q)
        (φ := .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
          (.and (rPktParLit parNeg b)
            (.and (mem2D sBase (.var vF) (.var b) (.var 15))
              (.and (.mem (.var 15) sKindVar) (mem2D sVarLit (.var vN) (.var 15) (.var v))))))
        (by cases parNeg <;> simp [bindersAvoid, mem2D, mem3D])
        (by cases parNeg <;> simp [bindersIn10_30, bindersAvoid, mem2D, mem3D])
        (cleanTerm_of_gt45 hq45)
      have heq :
          (SigmaB0Form.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
            (.and (rPktParLit parNeg b)
              (.and (mem2D sBase (.var vF) (.var b) (.var 15))
                (.and (.mem (.var 15) sKindVar)
                  (mem2D sVarLit (.var vN) (.var 15) (.var v)))))).substNumRaw 15 (.var q) =
          .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b))
            (.and (rPktParLit parNeg b)
              (.and (mem2D sBase (.var vF) (.var b) (.var q))
                (.and (.mem (.var q) sKindVar) (mem2D sVarLit (.var vN) (.var q) (.var v))))) := by
        have hS := substNum_pktStride (x := 15) (by omega) (.var q)
        have hF : (NumTerm.var vF).substNum 15 (.var q) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
        have hN : (NumTerm.var vN).substNum 15 (.var q) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have hu : (NumTerm.var u).substNum 15 (.var q) = .var u := substNum_var_ne _ (by omega)
        have hk' : (NumTerm.var k).substNum 15 (.var q) = .var k := substNum_var_ne _ (by omega)
        have hb' : (NumTerm.var b).substNum 15 (.var q) = .var b := substNum_var_ne _ (by omega)
        have hv : (NumTerm.var v).substNum 15 (.var q) = .var v := substNum_var_ne _ (by omega)
        have h15 : (NumTerm.var 15).substNum 15 (.var q) = .var q := substNum_var_self _ _
        rw [substNumRaw_and, substNumRaw_mem3D, hS, hF, hu, hk', hb', substNumRaw_and]
        cases parNeg <;>
          simp only [rPktParLit, substNumRaw_and, substNumRaw_neg, substNumRaw_mem, hb',
            substNumRaw_mem2D, hF, h15, hN, hv]
      rw [← heq]; exact hm) ?_
  intro q hq
  have hq45 : 45 < q := fresh_gt45_of_lt_N hu45 (by v0m) hq
  refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var b)) _ (by v0m) ?_
  refine v0AndLMem (rPktParLit parNeg b) _ (by v0m) ?_
  refine v0AndLMem (mem2D sBase (.var vF) (.var b) (.var q)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var q) sKindVar) (mem2D sVarLit (.var vN) (.var q) (.var v)) (by v0m) ?_
  cases parNeg with
  | false =>
      refine v0Cut1 (nodeVal (sVal d) (.var b))
        (v0W (v0_pkt_base_var_nodeVal_pos d q b v hq45 hb45 hv45) (by v0r) (by v0r)) ?_
      refine v0Cut1 (nodeVal (sVal d) (.var u))
        (v0W (v0_pkt_or_nodeVal_of_ch d u k b hu45 hk45 hb45) (by v0r) (by v0r)) ?_
      exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)
  | true =>
      refine v0Cut1 (nodeVal (sVal d) (.var b))
        (v0W (v0_pkt_base_var_nodeVal_neg d q b v hq45 hb45 hv45) (by v0r) (by v0r)) ?_
      refine v0Cut1 (nodeVal (sVal d) (.var u))
        (v0W (v0_pkt_or_nodeVal_of_ch d u k b hu45 hk45 hb45) (by v0r) (by v0r)) ?_
      exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)

private def v0_pkt_step1 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep1 (.var tm)]) [] := by
  let cMatch (c u v : Nat) : SigmaB0Form :=
    .and (.imp (mem2D sCPos (.var vN) (.var c) (.var v)) (rPktLitMatch false u v 12 16 15))
      (.imp (mem2D sCNeg (.var vN) (.var c) (.var v)) (rPktLitMatch true u v 12 16 15))
  have hcMatch_sub : ∀ (c u v x w : Nat),
      10 ≤ x → 12 ≠ x → 16 ≠ x → 15 ≠ x →
      (cMatch c u v).substNumRaw x (.var w) =
        cMatch (if c = x then w else c) (if u = x then w else u) (if v = x then w else v) := by
    intro c u v x w hx h12 h16 h15
    dsimp only [cMatch]
    have hN : (NumTerm.var vN).substNum x (.var w) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
    have hc' : (NumTerm.var c).substNum x (.var w) = .var (if c = x then w else c) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    have hv' : (NumTerm.var v).substNum x (.var w) = .var (if v = x then w else v) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_imp, substNumRaw_imp, substNumRaw_mem2D, substNumRaw_mem2D,
      hN, hc', hv', substNumRaw_rPktLitMatch false u v 12 16 15 x w hx h12 h16 h15,
      substNumRaw_rPktLitMatch true u v 12 16 15 x w hx h12 h16 h15]
  dsimp only [rPktStep1]
  refine v0BExElimMem 11 (.var vC) _ (by v0m)
    (fun c => .bEx 20 (.var vF)
      (.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
        (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch c 20 19))))))
    (fun c hc => by
      have hc45 := fresh_gt45_of_lt_N htm (by v0m) hc
      have hm := sameShapeRaw_clean (x := 11) (s := .var c)
        (φ := .bEx 20 (.var vF)
          (.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch 11 20 19))))))
        (by simp [cMatch, rPktLitMatch, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [cMatch, rPktLitMatch, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hc45)
      have heq :
          (SigmaB0Form.bEx 20 (.var vF)
            (.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
              (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch 11 20 19)))))).substNumRaw 11 (.var c) =
          .bEx 20 (.var vF)
            (.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
              (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch c 20 19))))) := by
        have hF : (NumTerm.var vF).substNum 11 (.var c) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
        have hN : (NumTerm.var vN).substNum 11 (.var c) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have htm' : (NumTerm.var tm).substNum 11 (.var c) = .var tm := substNum_var_ne _ (by omega)
        have h20 : (NumTerm.var 20).substNum 11 (.var c) = .var 20 := substNum_var_ne _ (by omega)
        have hi11 : (if (11 : Nat) = 11 then c else 11) = c := rfl
        have hi20 : (if (20 : Nat) = 11 then c else 20) = 20 := rfl
        have hi19 : (if (19 : Nat) = 11 then c else 19) = 19 := rfl
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_and, substNumRaw_mem2D, hF, htm', h20,
          substNumRaw_and, substNumRaw_neg, substNumRaw_mem, h20, substNumRaw_and, substNumRaw_mem, h20,
          substNumRaw_bAll_ne (by omega), hN, hcMatch_sub 11 20 19 11 c (by omega) (by omega) (by omega) (by omega),
          hi11, hi20, hi19]
      rw [← heq]; exact hm) ?_
  intro c hc
  have hc45 : 45 < c := fresh_gt45_of_lt_N htm (by v0m) hc
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindOr) (.bAll 19 (.var vN) (cMatch c u 19)))))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
          (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch c 20 19)))))
        (by simp [cMatch, rPktLitMatch, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [cMatch, rPktLitMatch, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hu45)
      have heq :
          (SigmaB0Form.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindOr) (.bAll 19 (.var vN) (cMatch c 20 19))))).substNumRaw 20 (.var u) =
          .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
            (.and (.mem (.var u) sKindOr) (.bAll 19 (.var vN) (cMatch c u 19)))) := by
        have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
        have hN : (NumTerm.var vN).substNum 20 (.var u) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have htm' : (NumTerm.var tm).substNum 20 (.var u) = .var tm := substNum_var_ne _ (by omega)
        have h20 : (NumTerm.var 20).substNum 20 (.var u) = .var u := substNum_var_self _ _
        have hc20 : (if c = 20 then u else c) = c := by split <;> omega
        have hi20 : (if (20 : Nat) = 20 then u else 20) = u := rfl
        have hi19 : (if (19 : Nat) = 20 then u else 19) = 19 := rfl
        rw [substNumRaw_and, substNumRaw_mem2D, hF, htm', h20, substNumRaw_and, substNumRaw_neg,
          substNumRaw_mem, h20, substNumRaw_and, substNumRaw_mem, h20, substNumRaw_bAll_ne (by omega), hN,
          hcMatch_sub c 20 19 20 u (by omega) (by omega) (by omega) (by omega), hc20, hi20, hi19]
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindOr) _ (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bEx 19 (.var vN) (.or
      (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
      (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))
    (by
      refine v0BAllUseMem 11 (.var vC) (.var c)
        (.bEx 19 (.var vN) (.or
          (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))
        (.bEx 19 (.var vN) (.or
          (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))
        (by
          dsimp only [pktCoreInvs, List.cons_append, List.nil_append, pktSatCNF]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
        (by
          have hm := sameShapeRaw_clean (x := 11) (s := .var c)
            (φ := .bEx 19 (.var vN) (.or
              (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
              (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))
            (by simp [bindersAvoid, mem2D])
            (by simp [bindersIn10_30, bindersAvoid, mem2D])
            (cleanTerm_of_gt45 hc45)
          have heq :
              (SigmaB0Form.bEx 19 (.var vN) (.or
                (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
                (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19))
                  (.neg (.mem (.var 19) sAlpha))))).substNumRaw 11 (.var c) =
              .bEx 19 (.var vN) (.or
                (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
                (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha)))) := by
            have hN : (NumTerm.var vN).substNum 11 (.var c) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
            have h11 : (NumTerm.var 11).substNum 11 (.var c) = .var c := substNum_var_self _ _
            have h19 : (NumTerm.var 19).substNum 11 (.var c) = .var 19 := substNum_var_ne _ (by omega)
            rw [substNumRaw_bEx_ne (by omega), hN, substNumRaw_or, substNumRaw_and, substNumRaw_mem2D,
              hN, h11, h19, substNumRaw_mem, h19, substNumRaw_and, substNumRaw_mem2D, hN, h11, h19,
              substNumRaw_neg, substNumRaw_mem, h19]
          rw [← heq]; exact hm)
        (v0W (.ax (.lt (.var c) (.var vC))) (by v0r) (by v0r))
        (v0W (.ax (.bEx 19 (.var vN) (.or
          (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))) (by v0r) (by v0r))) ?_
  refine v0BExElimMem 19 (.var vN) _ (by v0m)
    (fun v => .or (.and (mem2D sCPos (.var vN) (.var c) (.var v)) (.mem (.var v) sAlpha))
      (.and (mem2D sCNeg (.var vN) (.var c) (.var v)) (.neg (.mem (.var v) sAlpha))))
    (fun v hv => by
      have hv45 := fresh_gt45_of_lt_N htm (by v0m) hv
      have hm := sameShapeRaw_clean (x := 19) (s := .var v)
        (φ := .or (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha))))
        (by simp [bindersAvoid, mem2D])
        (by simp [bindersIn10_30, bindersAvoid, mem2D])
        (cleanTerm_of_gt45 hv45)
      have heq :
          (SigmaB0Form.or (.and (mem2D sCPos (.var vN) (.var c) (.var 19)) (.mem (.var 19) sAlpha))
            (.and (mem2D sCNeg (.var vN) (.var c) (.var 19)) (.neg (.mem (.var 19) sAlpha)))).substNumRaw 19 (.var v) =
          .or (.and (mem2D sCPos (.var vN) (.var c) (.var v)) (.mem (.var v) sAlpha))
            (.and (mem2D sCNeg (.var vN) (.var c) (.var v)) (.neg (.mem (.var v) sAlpha))) := by
        have hN : (NumTerm.var vN).substNum 19 (.var v) = .var vN := substNum_var_ne _ (by dsimp only [vN]; omega)
        have hc' : (NumTerm.var c).substNum 19 (.var v) = .var c := substNum_var_ne _ (by omega)
        have h19 : (NumTerm.var 19).substNum 19 (.var v) = .var v := substNum_var_self _ _
        rw [substNumRaw_or, substNumRaw_and, substNumRaw_mem2D, hN, hc', h19, substNumRaw_mem, h19,
          substNumRaw_and, substNumRaw_mem2D, hN, hc', h19, substNumRaw_neg, substNumRaw_mem, h19]
      rw [← heq]; exact hm) ?_
  intro v hv
  have hv45 : 45 < v := fresh_gt45_of_lt_N htm (by v0m) hv
  refine v0Cut1 (cMatch c u v)
    (by
      refine v0BAllUseMem 19 (.var vN) (.var v) (cMatch c u 19) (cMatch c u v) (by v0m) ?_
        (v0W (.ax (.lt (.var v) (.var vN))) (by v0r) (by v0r))
        (v0W (.ax (cMatch c u v)) (by v0r) (by v0r))
      have hm := sameShapeRaw_clean (x := 19) (s := .var v) (φ := cMatch c u 19)
        (by simp [cMatch, rPktLitMatch, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [cMatch, rPktLitMatch, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hv45)
      have heq : (cMatch c u 19).substNumRaw 19 (.var v) = cMatch c u v := by
        have hc19 : (if c = 19 then v else c) = c := by split <;> omega
        have hu19 : (if u = 19 then v else u) = u := by split <;> omega
        have hi19 : (if (19 : Nat) = 19 then v else 19) = v := rfl
        rw [hcMatch_sub c u 19 19 v (by omega) (by omega) (by omega) (by omega), hc19, hu19, hi19]
      rw [← heq]; exact hm) ?_
  refine v0AndL (.imp (mem2D sCPos (.var vN) (.var c) (.var v)) (rPktLitMatch false u v 12 16 15))
    (.imp (mem2D sCNeg (.var vN) (.var c) (.var v)) (rPktLitMatch true u v 12 16 15)) ?_
  refine v0OrLMem (.and (mem2D sCPos (.var vN) (.var c) (.var v)) (.mem (.var v) sAlpha))
    (.and (mem2D sCNeg (.var vN) (.var c) (.var v)) (.neg (.mem (.var v) sAlpha))) (by v0m) ?_ ?_
  · refine v0AndLMem (mem2D sCPos (.var vN) (.var c) (.var v)) (.mem (.var v) sAlpha) (by v0m) ?_
    refine v0CutImp (mem2D sCPos (.var vN) (.var c) (.var v)) (rPktLitMatch false u v 12 16 15) (by v0m)
      (v0W (.ax (mem2D sCPos (.var vN) (.var c) (.var v))) (by v0r) (by v0r)) ?_
    exact v0W (v0_pkt_step1_match false d u v hu45 hv45) (by v0r) (by v0r)
  · refine v0AndLMem (mem2D sCNeg (.var vN) (.var c) (.var v)) (.neg (.mem (.var v) sAlpha)) (by v0m) ?_
    refine v0CutImp (mem2D sCNeg (.var vN) (.var c) (.var v)) (rPktLitMatch true u v 12 16 15) (by v0m)
      (v0W (.ax (mem2D sCNeg (.var vN) (.var c) (.var v))) (by v0r) (by v0r)) ?_
    exact v0W (v0_pkt_step1_match true d u v hu45 hv45) (by v0r) (by v0r)

private def v0_pkt_step4 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep4 (.var tm)]) [] := by
  dsimp only [rPktStep4]
  refine v0BExElimMem 11 (.var tm) (.and (rSubSubset sL (.var 11) (.var tm)) (rSubSubset sR (.var 11) (.var tm)))
    (by v0m) (fun s => .and (rSubSubset sL (.var s) (.var tm)) (rSubSubset sR (.var s) (.var tm)))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 11) (s := .var s)
        (φ := .and (rSubSubset sL (.var 11) (.var tm)) (rSubSubset sR (.var 11) (.var tm)))
        (by simp [rSubSubset, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [rSubSubset, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hs45)
      have heq :
          (SigmaB0Form.and (rSubSubset sL (.var 11) (.var tm))
            (rSubSubset sR (.var 11) (.var tm))).substNumRaw 11 (.var s) =
          .and (rSubSubset sL (.var s) (.var tm)) (rSubSubset sR (.var s) (.var tm)) := by
        have hvF : vF ≠ 11 := by dsimp only [vF]; omega
        rw [substNumRaw_and, substNumRaw_rSubSubset sL 11 (Or.inr (by omega)) hvF (.var s) (.var 11) (.var tm),
          substNumRaw_rSubSubset sR 11 (Or.inr (by omega)) hvF (.var s) (.var 11) (.var tm),
          substNum_var_self, substNum_var_ne _ (by omega)]
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0AndLMem (rSubSubset sL (.var s) (.var tm)) (rSubSubset sR (.var s) (.var tm)) (by v0m) ?_
  refine v0Cut1 (seqFalse d (.var s))
    (v0W (v0_pkt_seq_sub00 d (.var s) (.var tm) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step5 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep5 (.var tm)]) [] := by
  let body (s1 s2 q : Nat) : SigmaB0Form :=
    (.and (rSubSubset sL (.var s1) (.var tm)) (.and (rSubSubset1 sR (.var s1) (.var tm) (.var q))
      (.and (rSubSubset1 sL (.var s2) (.var tm) (.var q)) (rSubSubset sR (.var s2) (.var tm)))))
  have hbody_sub : ∀ (s1 s2 q x z : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 →
      (body s1 s2 q).substNumRaw x (.var z) =
        body (if s1 = x then z else s1) (if s2 = x then z else s2) (if q = x then z else q) := by
    intro s1 s2 q x z hx hx45 hx14
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF,
      substNumRaw_and, substNumRaw_rSubSubset1 sR x (by omega) hvF,
      substNumRaw_and, substNumRaw_rSubSubset1 sL x (by omega) hvF,
      substNumRaw_rSubSubset sR x (by omega) hvF, htm', subV s1, subV s2, subV q]
  dsimp only [rPktStep5]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s1 => .bEx 12 (.var tm) (.bEx 29 (.var vF) (body s1 12 29)))
    (fun s1 hs1 => by
      have hs1_45 := fresh_gt45_of_lt_N htm (by v0m) hs1
      have hm := sameShapeRaw_clean (x := 11) (s := .var s1)
        (φ := .bEx 12 (.var tm) (.bEx 29 (.var vF) (body 11 12 29)))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hs1_45)
      have hF : (NumTerm.var vF).substNum 11 (.var s1) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have htm' : (NumTerm.var tm).substNum 11 (.var s1) = .var tm := substNum_var_ne _ (by omega)
      have heq : (SigmaB0Form.bEx 12 (.var tm) (.bEx 29 (.var vF) (body 11 12 29))).substNumRaw 11 (.var s1) =
          .bEx 12 (.var tm) (.bEx 29 (.var vF) (body s1 12 29)) := by
        rw [substNumRaw_bEx_ne (by omega), htm', substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 11 s1 (by omega) (by omega) (by omega)]; rfl
      rw [← heq]; exact hm) ?_
  intro s1 hs1
  have hs1_45 : 45 < s1 := fresh_gt45_of_lt_N htm (by v0m) hs1
  refine v0BExElimMem 12 (.var tm) _ (by v0m) (fun s2 => .bEx 29 (.var vF) (body s1 s2 29))
    (fun s2 hs2 => by
      have hs2_45 := fresh_gt45_of_lt_N htm (by v0m) hs2
      have hm := sameShapeRaw_clean (x := 12) (s := .var s2) (φ := .bEx 29 (.var vF) (body s1 12 29))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hs2_45)
      have hF : (NumTerm.var vF).substNum 12 (.var s2) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs1' : (if s1 = 12 then s2 else s1) = s1 := by split <;> omega
      have heq : (SigmaB0Form.bEx 29 (.var vF) (body s1 12 29)).substNumRaw 12 (.var s2) =
          .bEx 29 (.var vF) (body s1 s2 29) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 12 s2 (by omega) (by omega) (by omega), hs1']; rfl
      rw [← heq]; exact hm) ?_
  intro s2 hs2
  have hs2_45 : 45 < s2 := fresh_gt45_of_lt_N htm (by v0m) hs2
  refine v0BExElimMem 29 (.var vF) _ (by v0m) (fun q => body s1 s2 q)
    (fun q hq => by
      have hq45 := fresh_gt45_of_lt_N htm (by v0m) hq
      have hm := sameShapeRaw_clean (x := 29) (s := .var q) (φ := body s1 s2 29)
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hq45)
      have hs1' : (if s1 = 29 then q else s1) = s1 := by split <;> omega
      have hs2' : (if s2 = 29 then q else s2) = s2 := by split <;> omega
      have hq' : (if (29 : Nat) = 29 then q else 29) = q := rfl
      have heq : (body s1 s2 29).substNumRaw 29 (.var q) = body s1 s2 q := by
        rw [hbody_sub _ _ _ 29 q (by omega) (by omega) (by omega), hs1', hs2', hq']
      rw [← heq]; exact hm) ?_
  intro q hq
  have hq45 : 45 < q := fresh_gt45_of_lt_N htm (by v0m) hq
  dsimp only [body]
  refine v0AndLMem (rSubSubset sL (.var s1) (.var tm)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sR (.var s1) (.var tm) (.var q)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sL (.var s2) (.var tm) (.var q)) (rSubSubset sR (.var s2) (.var tm)) (by v0m) ?_
  refine v0Cut1 (.or (nodeVal (sVal d) (.var q)) (.neg (nodeVal (sVal d) (.var q))))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var q)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
      (by v0r) (by v0r)) ?_
  refine .orL (nodeVal (sVal d) (.var q)) (.neg (nodeVal (sVal d) (.var q))) ?_ ?_
  · refine v0Cut1 (seqFalse d (.var s2))
      (v0W (v0_pkt_seq_sub1L d (.var s2) (.var tm) (.var q) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
    exact v0W (v0_pkt_contra_prevStep d s2 tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)
  · refine v0Cut1 (seqFalse d (.var s1))
      (v0W (v0_pkt_seq_sub1R d (.var s1) (.var tm) (.var q) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
    exact v0W (v0_pkt_contra_prevStep d s1 tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step6 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep6 (.var tm)]) [] := by
  let body (s u q : Nat) : SigmaB0Form :=
    (.and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.mem (.var u) sKindNeg)
      (.and (mem2D sNegCh (.var vF) (.var u) (.var q))
        (.and (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var q))))))
  have hbody_sub : ∀ (s u q x z : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 →
      (body s u q).substNumRaw x (.var z) =
        body (if s = x then z else s) (if u = x then z else u) (if q = x then z else q) := by
    intro s u q x z hx hx45 hx14
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_mem, substNumRaw_and,
      substNumRaw_mem2D, substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF,
      substNumRaw_rSubSubset1 sR x (by omega) hvF, hF, htm', subV s, subV u, subV q]
  dsimp only [rPktStep6]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s => .bEx 20 (.var vF) (.bEx 29 (.var vF) (body s 20 29)))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 11) (s := .var s)
        (φ := .bEx 20 (.var vF) (.bEx 29 (.var vF) (body 11 20 29)))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hs45)
      have hF : (NumTerm.var vF).substNum 11 (.var s) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq : (SigmaB0Form.bEx 20 (.var vF) (.bEx 29 (.var vF) (body 11 20 29))).substNumRaw 11 (.var s) =
          .bEx 20 (.var vF) (.bEx 29 (.var vF) (body s 20 29)) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 11 s (by omega) (by omega) (by omega)]; rfl
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0BExElimMem 20 (.var vF) _ (by v0m) (fun u => .bEx 29 (.var vF) (body s u 29))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u) (φ := .bEx 29 (.var vF) (body s 20 29))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hu45)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 20 then u else s) = s := by split <;> omega
      have heq : (SigmaB0Form.bEx 29 (.var vF) (body s 20 29)).substNumRaw 20 (.var u) =
          .bEx 29 (.var vF) (body s u 29) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 20 u (by omega) (by omega) (by omega), hs']; rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0BExElimMem 29 (.var vF) _ (by v0m) (fun q => body s u q)
    (fun q hq => by
      have hq45 := fresh_gt45_of_lt_N htm (by v0m) hq
      have hm := sameShapeRaw_clean (x := 29) (s := .var q) (φ := body s u 29)
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hq45)
      have hs' : (if s = 29 then q else s) = s := by split <;> omega
      have hu' : (if u = 29 then q else u) = u := by split <;> omega
      have hq' : (if (29 : Nat) = 29 then q else 29) = q := rfl
      have heq : (body s u 29).substNumRaw 29 (.var q) = body s u q := by
        rw [hbody_sub _ _ _ 29 q (by omega) (by omega) (by omega), hs', hu', hq']
      rw [← heq]; exact hm) ?_
  intro q hq
  have hq45 : 45 < q := fresh_gt45_of_lt_N htm (by v0m) hq
  dsimp only [body]
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindNeg) _ (by v0m) ?_
  refine v0AndLMem (mem2D sNegCh (.var vF) (.var u) (.var q)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var q)) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var u)) (.neg (nodeVal (sVal d) (.var q))))
    (v0W (v0_pkt_neg_nodeVal_iff d (sVal d) (.var u) (.var q)
      (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var q)))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var u), nodeVal (sVal d) (.var q)]) 2
      [.atom 0, .iff (.atom 0) (.neg (.atom 1))] [.neg (.atom 1)] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (seqFalse d (.var s))
    (v0W (v0_pkt_seq_sub1R d (.var s) (.var tm) (.var q) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step7 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep7 (.var tm)]) [] := by
  let body (s u q : Nat) : SigmaB0Form :=
    (.and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.mem (.var u) sKindNeg)
      (.and (mem2D sNegCh (.var vF) (.var u) (.var q))
        (.and (rSubSubset1 sL (.var s) (.var tm) (.var q)) (rSubSubset sR (.var s) (.var tm))))))
  have hbody_sub : ∀ (s u q x z : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 →
      (body s u q).substNumRaw x (.var z) =
        body (if s = x then z else s) (if u = x then z else u) (if q = x then z else q) := by
    intro s u q x z hx hx45 hx14
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_mem, substNumRaw_and,
      substNumRaw_mem2D, substNumRaw_and, substNumRaw_rSubSubset1 sL x (by omega) hvF,
      substNumRaw_rSubSubset sR x (by omega) hvF, hF, htm', subV s, subV u, subV q]
  dsimp only [rPktStep7]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s => .bEx 20 (.var vF) (.bEx 29 (.var vF) (body s 20 29)))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 11) (s := .var s)
        (φ := .bEx 20 (.var vF) (.bEx 29 (.var vF) (body 11 20 29)))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hs45)
      have hF : (NumTerm.var vF).substNum 11 (.var s) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq : (SigmaB0Form.bEx 20 (.var vF) (.bEx 29 (.var vF) (body 11 20 29))).substNumRaw 11 (.var s) =
          .bEx 20 (.var vF) (.bEx 29 (.var vF) (body s 20 29)) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 11 s (by omega) (by omega) (by omega)]; rfl
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0BExElimMem 20 (.var vF) _ (by v0m) (fun u => .bEx 29 (.var vF) (body s u 29))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u) (φ := .bEx 29 (.var vF) (body s 20 29))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hu45)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 20 then u else s) = s := by split <;> omega
      have heq : (SigmaB0Form.bEx 29 (.var vF) (body s 20 29)).substNumRaw 20 (.var u) =
          .bEx 29 (.var vF) (body s u 29) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ 20 u (by omega) (by omega) (by omega), hs']; rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0BExElimMem 29 (.var vF) _ (by v0m) (fun q => body s u q)
    (fun q hq => by
      have hq45 := fresh_gt45_of_lt_N htm (by v0m) hq
      have hm := sameShapeRaw_clean (x := 29) (s := .var q) (φ := body s u 29)
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hq45)
      have hs' : (if s = 29 then q else s) = s := by split <;> omega
      have hu' : (if u = 29 then q else u) = u := by split <;> omega
      have hq' : (if (29 : Nat) = 29 then q else 29) = q := rfl
      have heq : (body s u 29).substNumRaw 29 (.var q) = body s u q := by
        rw [hbody_sub _ _ _ 29 q (by omega) (by omega) (by omega), hs', hu', hq']
      rw [← heq]; exact hm) ?_
  intro q hq
  have hq45 : 45 < q := fresh_gt45_of_lt_N htm (by v0m) hq
  dsimp only [body]
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindNeg) _ (by v0m) ?_
  refine v0AndLMem (mem2D sNegCh (.var vF) (.var u) (.var q)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sL (.var s) (.var tm) (.var q)) (rSubSubset sR (.var s) (.var tm)) (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var u)) (.neg (nodeVal (sVal d) (.var q))))
    (v0W (v0_pkt_neg_nodeVal_iff d (sVal d) (.var u) (.var q)
      (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hq45)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var q))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var u), nodeVal (sVal d) (.var q)]) 2
      [.neg (.atom 0), .iff (.atom 0) (.neg (.atom 1))] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (seqFalse d (.var s))
    (v0W (v0_pkt_seq_sub1L d (.var s) (.var tm) (.var q) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step8 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep8 (.var tm)]) [] := by
  let body (s u k c : Nat) : SigmaB0Form :=
    (.and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindAnd) (.and (mem2D sChAct pktStride (.var u) (.var k))
        (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
          (.and (rSubSubset1 sL (.var s) (.var tm) (.var c)) (rSubSubset sR (.var s) (.var tm))))))))
  have hbody_sub : ∀ (s u k c x z : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 →
      (body s u k c).substNumRaw x (.var z) =
        body (if s = x then z else s) (if u = x then z else u)
          (if k = x then z else k) (if c = x then z else c) := by
    intro s u k c x z hx hx45 hx14
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hS := substNum_pktStride (x := x) (by omega) (.var z)
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_neg, substNumRaw_mem,
      substNumRaw_and, substNumRaw_mem, substNumRaw_and, substNumRaw_mem2D, substNumRaw_and,
      substNumRaw_mem3D, substNumRaw_and, substNumRaw_rSubSubset1 sL x (by omega) hvF,
      substNumRaw_rSubSubset sR x (by omega) hvF, hS, hF, htm', subV s, subV u, subV k, subV c]
  dsimp only [rPktStep8]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s => .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 11) (s := .var s)
        (φ := .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body 11 20 28 16))))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs45)
      have hS := substNum_pktStride (x := 11) (by omega) (.var s)
      have hF : (NumTerm.var vF).substNum 11 (.var s) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq : (SigmaB0Form.bEx 20 (.var vF) (.bEx 28 pktStride
            (.bEx 16 (.var vF) (body 11 20 28 16)))).substNumRaw 11 (.var s) =
          .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hS,
          substNumRaw_bEx_ne (by omega), hF, hbody_sub _ _ _ _ 11 s (by omega) (by omega) (by omega)]; rfl
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .bEx 28 pktStride (.bEx 16 (.var vF) (body s u 28 16)))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16)))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hu45)
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 20 then u else s) = s := by split <;> omega
      have heq : (SigmaB0Form.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))).substNumRaw 20 (.var u) =
          .bEx 28 pktStride (.bEx 16 (.var vF) (body s u 28 16)) := by
        rw [substNumRaw_bEx_ne (by omega), hS, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ 20 u (by omega) (by omega) (by omega), hs']; rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0BExElimMem 28 pktStride _ (by v0m) (fun k => .bEx 16 (.var vF) (body s u k 16))
    (fun k hk => by
      have hk45 := fresh_gt45_of_lt_N htm (by v0m) hk
      have hm := sameShapeRaw_clean (x := 28) (s := .var k) (φ := .bEx 16 (.var vF) (body s u 28 16))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hk45)
      have hF : (NumTerm.var vF).substNum 28 (.var k) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 28 then k else s) = s := by split <;> omega
      have hu' : (if u = 28 then k else u) = u := by split <;> omega
      have heq : (SigmaB0Form.bEx 16 (.var vF) (body s u 28 16)).substNumRaw 28 (.var k) =
          .bEx 16 (.var vF) (body s u k 16) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ 28 k (by omega) (by omega) (by omega), hs', hu']; rfl
      rw [← heq]; exact hm) ?_
  intro k hk
  have hk45 : 45 < k := fresh_gt45_of_lt_N htm (by v0m) hk
  refine v0BExElimMem 16 (.var vF) _ (by v0m) (fun c => body s u k c)
    (fun c hc => by
      have hc45 := fresh_gt45_of_lt_N htm (by v0m) hc
      have hm := sameShapeRaw_clean (x := 16) (s := .var c) (φ := body s u k 16)
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hc45)
      have hs' : (if s = 16 then c else s) = s := by split <;> omega
      have hu' : (if u = 16 then c else u) = u := by split <;> omega
      have hk' : (if k = 16 then c else k) = k := by split <;> omega
      have hc' : (if (16 : Nat) = 16 then c else 16) = c := rfl
      have heq : (body s u k 16).substNumRaw 16 (.var c) = body s u k c := by
        rw [hbody_sub _ _ _ _ 16 c (by omega) (by omega) (by omega), hs', hu', hk', hc']
      rw [← heq]; exact hm) ?_
  intro c hc
  have hc45 : 45 < c := fresh_gt45_of_lt_N htm (by v0m) hc
  dsimp only [body]
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindAnd) _ (by v0m) ?_
  refine v0AndLMem (mem2D sChAct pktStride (.var u) (.var k)) _ (by v0m) ?_
  refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sL (.var s) (.var tm) (.var c)) (rSubSubset sR (.var s) (.var tm)) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semAndBody (sVal d) (sCE d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 3 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let kv := max (NumTerm.var u).maxVar vSm1 + 1
  have hkv45 : 45 < kv := by dsimp only [kv, NumTerm.maxVar, vSm1]; omega
  refine v0Cut1 (.bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
      (mem2D (sCE d) pktStride (.var u) (.var kv))))
    (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindAnd, nodeVal (sVal d) (.var u),
        .bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
          (mem2D (sCE d) pktStride (.var u) (.var kv)))]) 4
      [.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)), .atom 0, .atom 1, .atom 2]
      [.atom 3] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (mem2D (sCE d) pktStride (.var u) (.var k))
    (by
      refine v0BAllUseMem kv pktStride (.var k)
        (.imp (mem2D sChAct pktStride (.var u) (.var kv)) (mem2D (sCE d) pktStride (.var u) (.var kv)))
        (.imp (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)))
        (by v0m) ?_
        (v0W (.ax (.lt (.var k) pktStride)) (by v0r) (by v0r))
        (v0_imp_elim_mem (mem2D sChAct pktStride (.var u) (.var k))
          (mem2D (sCE d) pktStride (.var u) (.var k)) List.mem_cons_self (by v0m))
      have hm := sameShapeRaw_clean (x := kv) (s := .var k)
        (φ := .imp (mem2D sChAct pktStride (.var u) (.var kv)) (mem2D (sCE d) pktStride (.var u) (.var kv)))
        (by simp [bindersAvoid, SigmaB0Form.imp, mem2D])
        (by simp [bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D])
        (cleanTerm_of_gt45 hk45)
      have hS := substNum_pktStride (x := kv) (by omega) (.var k)
      have hu' : (NumTerm.var u).substNum kv (.var k) = .var u :=
        substNum_var_ne _ (by dsimp only [kv, NumTerm.maxVar, vSm1]; omega)
      have hkv : (NumTerm.var kv).substNum kv (.var k) = .var k := substNum_var_self _ _
      have heq :
          (SigmaB0Form.imp (mem2D sChAct pktStride (.var u) (.var kv))
            (mem2D (sCE d) pktStride (.var u) (.var kv))).substNumRaw kv (.var k) =
          .imp (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)) := by
        rw [substNumRaw_imp, substNumRaw_mem2D, substNumRaw_mem2D, hS, hu', hkv]
      rw [← heq]; exact hm) ?_
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride (.var u) (.var k)) (nodeVal (sVal d) (.var c)))
    (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) (.var u) (.var k) (.var c)
      (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hk45) (cleanTerm_of_gt45 hc45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var c))
    (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride (.var u) (.var k), nodeVal (sVal d) (.var c)]) 2
      [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (seqFalse d (.var s))
    (v0W (v0_pkt_seq_sub1L d (.var s) (.var tm) (.var c) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step9 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep9 (.var tm)]) [] := by
  let br (u kv : Nat) : SigmaB0Form :=
    .imp (mem2D sChAct pktStride (.var u) (.var kv)) (.bEx 16 (.var vF) (.bEx 13 (.var tm)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var kv) (.var 16))
        (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var 16))))))
  have hbr_sub : ∀ (u kv x w : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 → 16 ≠ x → 13 ≠ x →
      (br u kv).substNumRaw x (.var w) = br (if u = x then w else u) (if kv = x then w else kv) := by
    intro u kv x w hx hx45 hx14 h16 h13
    dsimp only [br]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hS := substNum_pktStride (x := x) (by omega) (.var w)
    have hF : (NumTerm.var vF).substNum x (.var w) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var w) = .var tm := substNum_var_ne _ (by omega)
    have h16' : (NumTerm.var 16).substNum x (.var w) = .var 16 := substNum_var_ne _ h16
    have h13' : (NumTerm.var 13).substNum x (.var w) = .var 13 := substNum_var_ne _ h13
    have hu : (NumTerm.var u).substNum x (.var w) = .var (if u = x then w else u) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    have hkv : (NumTerm.var kv).substNum x (.var w) = .var (if kv = x then w else kv) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_imp, substNumRaw_mem2D, hS, hu, hkv, substNumRaw_bEx_ne h16, hF,
      substNumRaw_bEx_ne h13, htm', substNumRaw_and, substNumRaw_mem3D, hS, hF, hu, hkv, h16',
      substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF,
      substNumRaw_rSubSubset1 sR x (by omega) hvF, htm', h13', h16']
  dsimp only [rPktStep9]
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindAnd) (.bAll 12 pktStride (br u 12)))))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
          (.and (.mem (.var 20) sKindAnd) (.bAll 12 pktStride (br 20 12)))))
        (by simp [br, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [br, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hu45)
      have hvF : vF ≠ 20 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 20 (.var u) = .var tm := substNum_var_ne _ (by omega)
      have h20 : (NumTerm.var 20).substNum 20 (.var u) = .var u := substNum_var_self _ _
      have hi20 : (if (20 : Nat) = 20 then u else 20) = u := rfl
      have hi12 : (if (12 : Nat) = 20 then u else 12) = 12 := rfl
      have heq :
          (SigmaB0Form.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindAnd) (.bAll 12 pktStride (br 20 12))))).substNumRaw 20 (.var u) =
          .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
            (.and (.mem (.var u) sKindAnd) (.bAll 12 pktStride (br u 12)))) := by
        rw [substNumRaw_and, substNumRaw_mem2D, hF, htm', h20, substNumRaw_and, substNumRaw_neg,
          substNumRaw_mem, h20, substNumRaw_and, substNumRaw_mem, h20, substNumRaw_bAll_ne (by omega),
          hS, hbr_sub 20 12 20 u (by omega) (by omega) (by omega) (by omega) (by omega), hi20, hi12]
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindAnd) _ (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semAndBody (sVal d) (sCE d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 3 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let kv := max (NumTerm.var u).maxVar vSm1 + 1
  have hkvu : kv ≠ u := by dsimp only [kv, NumTerm.maxVar, vSm1]; omega
  refine v0Cut1 (.neg (.bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
      (mem2D (sCE d) pktStride (.var u) (.var kv)))))
    (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindAnd, nodeVal (sVal d) (.var u),
        .bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
          (mem2D (sCE d) pktStride (.var u) (.var kv)))]) 4
      [.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)), .atom 0, .atom 1, .neg (.atom 2)]
      [.neg (.atom 3)] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
      (mem2D (sCE d) pktStride (.var u) (.var kv))))
    (by
      refine v0BAllIntro kv pktStride _
        (fun k => .imp (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)))
        (fun k hk => ⟨mem2D_shape sChAct
            (fun ρ L _ => evalSub_updateEnv_unused kv (.var k) _ ρ L pktStride
              (numTermHasVar_lt kv pktStride (by dsimp only [kv, pktStride, NumTerm.maxVar, vSm1]; omega)))
            (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hkvu.symm]; rfl)
            (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl),
          mem2D_shape (sCE d)
            (fun ρ L _ => evalSub_updateEnv_unused kv (.var k) _ ρ L pktStride
              (numTermHasVar_lt kv pktStride (by dsimp only [kv, pktStride, NumTerm.maxVar, vSm1]; omega)))
            (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hkvu.symm]; rfl)
            (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl)⟩)
        (fun k hk => by
          have hk45 := fresh_gt45_of_lt_N htm (by v0m) hk
          refine v0ImpR (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)) ?_
          refine v0Cut1 (br u k)
            (by
              refine v0BAllUseMem 12 pktStride (.var k) (br u 12) (br u k) (by v0m) ?_
                (v0W (.ax (.lt (.var k) pktStride)) (by v0r) (by v0r))
                (v0W (.ax (br u k)) (by v0r) (by v0r))
              have hm := sameShapeRaw_clean (x := 12) (s := .var k) (φ := br u 12)
                (by simp [br, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (by simp [br, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (cleanTerm_of_gt45 hk45)
              have hu12 : (if u = 12 then k else u) = u := by split <;> omega
              have hk12 : (if (12 : Nat) = 12 then k else 12) = k := rfl
              have heq : (br u 12).substNumRaw 12 (.var k) = br u k := by
                rw [hbr_sub u 12 12 k (by omega) (by omega) (by omega) (by omega) (by omega), hu12, hk12]
              rw [← heq]; exact hm) ?_
          refine v0Cut1 (.bEx 16 (.var vF) (.bEx 13 (.var tm)
              (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
                (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var 16))))))
            (v0_imp_elim_mem (mem2D sChAct pktStride (.var u) (.var k))
              (.bEx 16 (.var vF) (.bEx 13 (.var tm)
                (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
                  (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var 16))))))
              (by v0m) (by v0m)) ?_
          refine v0BExElimMem 16 (.var vF) _ (by v0m)
            (fun c => .bEx 13 (.var tm)
              (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var c)))))
            (fun c hc => by
              have hc45 := fresh_gt45_of_lt_N htm (by v0m) hc
              have hm := sameShapeRaw_clean (x := 16) (s := .var c)
                (φ := .bEx 13 (.var tm)
                  (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
                    (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var 16)))))
                (by simp [rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (by simp [rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (cleanTerm_of_gt45 hc45)
              have hvF : vF ≠ 16 := by dsimp only [vF]; omega
              have hS := substNum_pktStride (x := 16) (by omega) (.var c)
              have hF : (NumTerm.var vF).substNum 16 (.var c) = .var vF := substNum_var_ne _ hvF
              have htm' : (NumTerm.var tm).substNum 16 (.var c) = .var tm := substNum_var_ne _ (by omega)
              have hu' : (NumTerm.var u).substNum 16 (.var c) = .var u := substNum_var_ne _ (by omega)
              have hk' : (NumTerm.var k).substNum 16 (.var c) = .var k := substNum_var_ne _ (by omega)
              have h16 : (NumTerm.var 16).substNum 16 (.var c) = .var c := substNum_var_self _ _
              have h13 : (NumTerm.var 13).substNum 16 (.var c) = .var 13 := substNum_var_ne _ (by omega)
              have heq :
                  (SigmaB0Form.bEx 13 (.var tm)
                    (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
                      (.and (rSubSubset sL (.var 13) (.var tm))
                        (rSubSubset1 sR (.var 13) (.var tm) (.var 16))))).substNumRaw 16 (.var c) =
                  .bEx 13 (.var tm)
                    (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                      (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var c)))) := by
                rw [substNumRaw_bEx_ne (by omega), htm', substNumRaw_and, substNumRaw_mem3D, substNumRaw_and,
                  substNumRaw_rSubSubset sL 16 (Or.inl (by omega)) hvF,
                  substNumRaw_rSubSubset1 sR 16 (Or.inl (by omega)) hvF, hS, hF, htm', hu', hk', h16, h13]
              rw [← heq]; exact hm) ?_
          intro c hc
          have hc45 : 45 < c := fresh_gt45_of_lt_N htm (by v0m) hc
          refine v0BExElimMem 13 (.var tm) _ (by v0m)
            (fun s => .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
              (.and (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var c))))
            (fun s hs => by
              have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
              have hm := sameShapeRaw_clean (x := 13) (s := .var s)
                (φ := .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                  (.and (rSubSubset sL (.var 13) (.var tm)) (rSubSubset1 sR (.var 13) (.var tm) (.var c))))
                (by simp [rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (by simp [rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
                (cleanTerm_of_gt45 hs45)
              have hvF : vF ≠ 13 := by dsimp only [vF]; omega
              have hS := substNum_pktStride (x := 13) (by omega) (.var s)
              have hF : (NumTerm.var vF).substNum 13 (.var s) = .var vF := substNum_var_ne _ hvF
              have htm' : (NumTerm.var tm).substNum 13 (.var s) = .var tm := substNum_var_ne _ (by omega)
              have hu' : (NumTerm.var u).substNum 13 (.var s) = .var u := substNum_var_ne _ (by omega)
              have hk' : (NumTerm.var k).substNum 13 (.var s) = .var k := substNum_var_ne _ (by omega)
              have hc' : (NumTerm.var c).substNum 13 (.var s) = .var c := substNum_var_ne _ (by omega)
              have h13 : (NumTerm.var 13).substNum 13 (.var s) = .var s := substNum_var_self _ _
              have heq :
                  (SigmaB0Form.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                    (.and (rSubSubset sL (.var 13) (.var tm))
                      (rSubSubset1 sR (.var 13) (.var tm) (.var c)))).substNumRaw 13 (.var s) =
                  .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                    (.and (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var c))) := by
                rw [substNumRaw_and, substNumRaw_mem3D, substNumRaw_and,
                  substNumRaw_rSubSubset sL 13 (Or.inr (by omega)) hvF,
                  substNumRaw_rSubSubset1 sR 13 (Or.inr (by omega)) hvF, hS, hF, htm', hu', hk', hc', h13]
              rw [← heq]; exact hm) ?_
          intro s hs
          have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
          refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) _ (by v0m) ?_
          refine v0AndLMem (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var c)) (by v0m) ?_
          refine v0Cut1 (.iff (mem2D (sCE d) pktStride (.var u) (.var k)) (nodeVal (sVal d) (.var c)))
            (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) (.var u) (.var k) (.var c)
              (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hk45) (cleanTerm_of_gt45 hc45)
              (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.or (nodeVal (sVal d) (.var c)) (.neg (nodeVal (sVal d) (.var c))))
            (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var c)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
              (by v0r) (by v0r)) ?_
          refine .orL (nodeVal (sVal d) (.var c)) (.neg (nodeVal (sVal d) (.var c))) ?_ ?_
          · exact v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride (.var u) (.var k), nodeVal (sVal d) (.var c)]) 2
              [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)
          · refine v0Cut1 (seqFalse d (.var s))
              (v0W (v0_pkt_seq_sub1R d (.var s) (.var tm) (.var c) (hasVar_var_of_ne (by omega))
                (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
                (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
            exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega))
              (by v0r) (by v0r))) ?_
  exact v0NegBot (.bAll kv pktStride (.imp (mem2D sChAct pktStride (.var u) (.var kv))
    (mem2D (sCE d) pktStride (.var u) (.var kv)))) (by v0r) (by v0r)

private def v0_pkt_step10 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep10 (.var tm)]) [] := by
  let br (u kv : Nat) : SigmaB0Form :=
    .imp (mem2D sChAct pktStride (.var u) (.var kv)) (.bEx 16 (.var vF) (.bEx 13 (.var tm)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var kv) (.var 16))
        (.and (rSubSubset1 sL (.var 13) (.var tm) (.var 16)) (rSubSubset sR (.var 13) (.var tm))))))
  have hbr_sub : ∀ (u kv x w : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 → 16 ≠ x → 13 ≠ x →
      (br u kv).substNumRaw x (.var w) = br (if u = x then w else u) (if kv = x then w else kv) := by
    intro u kv x w hx hx45 hx14 h16 h13
    dsimp only [br]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hS := substNum_pktStride (x := x) (by omega) (.var w)
    have hF : (NumTerm.var vF).substNum x (.var w) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var w) = .var tm := substNum_var_ne _ (by omega)
    have h16' : (NumTerm.var 16).substNum x (.var w) = .var 16 := substNum_var_ne _ h16
    have h13' : (NumTerm.var 13).substNum x (.var w) = .var 13 := substNum_var_ne _ h13
    have hu : (NumTerm.var u).substNum x (.var w) = .var (if u = x then w else u) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    have hkv : (NumTerm.var kv).substNum x (.var w) = .var (if kv = x then w else kv) := by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_imp, substNumRaw_mem2D, hS, hu, hkv, substNumRaw_bEx_ne h16, hF,
      substNumRaw_bEx_ne h13, htm', substNumRaw_and, substNumRaw_mem3D, hS, hF, hu, hkv, h16',
      substNumRaw_and, substNumRaw_rSubSubset1 sL x (by omega) hvF,
      substNumRaw_rSubSubset sR x (by omega) hvF, htm', h13', h16']
  dsimp only [rPktStep10]
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindOr) (.bAll 12 pktStride (br u 12)))))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .and (mem2D sL (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
          (.and (.mem (.var 20) sKindOr) (.bAll 12 pktStride (br 20 12)))))
        (by simp [br, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [br, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hu45)
      have hvF : vF ≠ 20 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 20 (.var u) = .var tm := substNum_var_ne _ (by omega)
      have h20 : (NumTerm.var 20).substNum 20 (.var u) = .var u := substNum_var_self _ _
      have hi20 : (if (20 : Nat) = 20 then u else 20) = u := rfl
      have hi12 : (if (12 : Nat) = 20 then u else 12) = 12 := rfl
      have heq :
          (SigmaB0Form.and (mem2D sL (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindOr) (.bAll 12 pktStride (br 20 12))))).substNumRaw 20 (.var u) =
          .and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
            (.and (.mem (.var u) sKindOr) (.bAll 12 pktStride (br u 12)))) := by
        rw [substNumRaw_and, substNumRaw_mem2D, hF, htm', h20, substNumRaw_and, substNumRaw_neg,
          substNumRaw_mem, h20, substNumRaw_and, substNumRaw_mem, h20, substNumRaw_bAll_ne (by omega),
          hS, hbr_sub 20 12 20 u (by omega) (by omega) (by omega) (by omega) (by omega), hi20, hi12]
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindOr) _ (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (semOrBody (sVal d) (sCE d) (.var u))
    (v0W (v0_pkt_nonNeg_semNode_at d (.var u) 4 (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  let kv := max (NumTerm.var u).maxVar vSm1 + 1
  have hkvu : kv ≠ u := by dsimp only [kv, NumTerm.maxVar, vSm1]; omega
  refine v0Cut1 (.bEx kv pktStride (.and (mem2D sChAct pktStride (.var u) (.var kv))
      (mem2D (sCE d) pktStride (.var u) (.var kv))))
    (v0W (buildV0ExtTT (v0EnvOf [.neg (.mem (.var u) sKindNeg), .mem (.var u) sKindOr, nodeVal (sVal d) (.var u),
        .bEx kv pktStride (.and (mem2D sChAct pktStride (.var u) (.var kv))
          (mem2D (sCE d) pktStride (.var u) (.var kv)))]) 4
      [.imp (.and (.atom 0) (.atom 1)) (.iff (.atom 2) (.atom 3)), .atom 0, .atom 1, .atom 2]
      [.atom 3] rfl) (by v0r) (by v0r)) ?_
  refine v0BExElimMem kv pktStride
    (.and (mem2D sChAct pktStride (.var u) (.var kv)) (mem2D (sCE d) pktStride (.var u) (.var kv))) (by v0m)
    (fun k => .and (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)))
    (fun k _ => ⟨mem2D_shape sChAct
        (fun ρ L _ => evalSub_updateEnv_unused kv (.var k) _ ρ L pktStride
          (numTermHasVar_lt kv pktStride (by dsimp only [kv, pktStride, NumTerm.maxVar, vSm1]; omega)))
        (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hkvu.symm]; rfl)
        (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl),
      mem2D_shape (sCE d)
        (fun ρ L _ => evalSub_updateEnv_unused kv (.var k) _ ρ L pktStride
          (numTermHasVar_lt kv pktStride (by dsimp only [kv, pktStride, NumTerm.maxVar, vSm1]; omega)))
        (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hkvu.symm]; rfl)
        (fun ρ L _ => by rw [evalSub_upd_self_len]; rfl)⟩) ?_
  intro k hk
  have hk45 : 45 < k := fresh_gt45_of_lt_N htm (by v0m) hk
  refine v0AndLMem (mem2D sChAct pktStride (.var u) (.var k)) (mem2D (sCE d) pktStride (.var u) (.var k)) (by v0m) ?_
  refine v0Cut1 (br u k)
    (by
      refine v0BAllUseMem 12 pktStride (.var k) (br u 12) (br u k) (by v0m) ?_
        (v0W (.ax (.lt (.var k) pktStride)) (by v0r) (by v0r))
        (v0W (.ax (br u k)) (by v0r) (by v0r))
      have hm := sameShapeRaw_clean (x := 12) (s := .var k) (φ := br u 12)
        (by simp [br, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [br, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hk45)
      have hu12 : (if u = 12 then k else u) = u := by split <;> omega
      have hk12 : (if (12 : Nat) = 12 then k else 12) = k := rfl
      have heq : (br u 12).substNumRaw 12 (.var k) = br u k := by
        rw [hbr_sub u 12 12 k (by omega) (by omega) (by omega) (by omega) (by omega), hu12, hk12]
      rw [← heq]; exact hm) ?_
  refine v0Cut1 (.bEx 16 (.var vF) (.bEx 13 (.var tm)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
        (.and (rSubSubset1 sL (.var 13) (.var tm) (.var 16)) (rSubSubset sR (.var 13) (.var tm))))))
    (v0_imp_elim_mem (mem2D sChAct pktStride (.var u) (.var k))
      (.bEx 16 (.var vF) (.bEx 13 (.var tm)
        (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
          (.and (rSubSubset1 sL (.var 13) (.var tm) (.var 16)) (rSubSubset sR (.var 13) (.var tm))))))
      (by v0m) (by v0m)) ?_
  refine v0BExElimMem 16 (.var vF) _ (by v0m)
    (fun c => .bEx 13 (.var tm)
      (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
        (.and (rSubSubset1 sL (.var 13) (.var tm) (.var c)) (rSubSubset sR (.var 13) (.var tm)))))
    (fun c hc => by
      have hc45 := fresh_gt45_of_lt_N htm (by v0m) hc
      have hm := sameShapeRaw_clean (x := 16) (s := .var c)
        (φ := .bEx 13 (.var tm)
          (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
            (.and (rSubSubset1 sL (.var 13) (.var tm) (.var 16)) (rSubSubset sR (.var 13) (.var tm)))))
        (by simp [rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hc45)
      have hvF : vF ≠ 16 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 16) (by omega) (.var c)
      have hF : (NumTerm.var vF).substNum 16 (.var c) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 16 (.var c) = .var tm := substNum_var_ne _ (by omega)
      have hu' : (NumTerm.var u).substNum 16 (.var c) = .var u := substNum_var_ne _ (by omega)
      have hk' : (NumTerm.var k).substNum 16 (.var c) = .var k := substNum_var_ne _ (by omega)
      have h16 : (NumTerm.var 16).substNum 16 (.var c) = .var c := substNum_var_self _ _
      have h13 : (NumTerm.var 13).substNum 16 (.var c) = .var 13 := substNum_var_ne _ (by omega)
      have heq :
          (SigmaB0Form.bEx 13 (.var tm)
            (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 16))
              (.and (rSubSubset1 sL (.var 13) (.var tm) (.var 16))
                        (rSubSubset sR (.var 13) (.var tm))))).substNumRaw 16 (.var c) =
          .bEx 13 (.var tm)
            (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
              (.and (rSubSubset1 sL (.var 13) (.var tm) (.var c)) (rSubSubset sR (.var 13) (.var tm)))) := by
        rw [substNumRaw_bEx_ne (by omega), htm', substNumRaw_and, substNumRaw_mem3D, substNumRaw_and,
          substNumRaw_rSubSubset1 sL 16 (Or.inl (by omega)) hvF,
          substNumRaw_rSubSubset sR 16 (Or.inl (by omega)) hvF, hS, hF, htm', hu', hk', h16, h13]
      rw [← heq]; exact hm) ?_
  intro c hc
  have hc45 : 45 < c := fresh_gt45_of_lt_N htm (by v0m) hc
  refine v0BExElimMem 13 (.var tm) _ (by v0m)
    (fun s => .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
      (.and (rSubSubset1 sL (.var s) (.var tm) (.var c)) (rSubSubset sR (.var s) (.var tm))))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 13) (s := .var s)
        (φ := .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
          (.and (rSubSubset1 sL (.var 13) (.var tm) (.var c)) (rSubSubset sR (.var 13) (.var tm))))
        (by simp [rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs45)
      have hvF : vF ≠ 13 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 13) (by omega) (.var s)
      have hF : (NumTerm.var vF).substNum 13 (.var s) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 13 (.var s) = .var tm := substNum_var_ne _ (by omega)
      have hu' : (NumTerm.var u).substNum 13 (.var s) = .var u := substNum_var_ne _ (by omega)
      have hk' : (NumTerm.var k).substNum 13 (.var s) = .var k := substNum_var_ne _ (by omega)
      have hc' : (NumTerm.var c).substNum 13 (.var s) = .var c := substNum_var_ne _ (by omega)
      have h13 : (NumTerm.var 13).substNum 13 (.var s) = .var s := substNum_var_self _ _
      have heq :
          (SigmaB0Form.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
            (.and (rSubSubset1 sL (.var 13) (.var tm) (.var c))
              (rSubSubset sR (.var 13) (.var tm)))).substNumRaw 13 (.var s) =
          .and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
            (.and (rSubSubset1 sL (.var s) (.var tm) (.var c)) (rSubSubset sR (.var s) (.var tm))) := by
        rw [substNumRaw_and, substNumRaw_mem3D, substNumRaw_and,
          substNumRaw_rSubSubset1 sL 13 (Or.inr (by omega)) hvF,
          substNumRaw_rSubSubset sR 13 (Or.inr (by omega)) hvF, hS, hF, htm', hu', hk', hc', h13]
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sL (.var s) (.var tm) (.var c)) (rSubSubset sR (.var s) (.var tm)) (by v0m) ?_
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride (.var u) (.var k)) (nodeVal (sVal d) (.var c)))
    (v0W (v0_pkt_ceGrid_iff_chId d (sVal d) (sCE d) (.var u) (.var k) (.var c)
      (cleanTerm_of_gt45 hu45) (cleanTerm_of_gt45 hk45) (cleanTerm_of_gt45 hc45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var c))
    (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride (.var u) (.var k), nodeVal (sVal d) (.var c)]) 2
      [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (seqFalse d (.var s))
    (v0W (v0_pkt_seq_sub1L d (.var s) (.var tm) (.var c) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
      (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step11 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep11 (.var tm)]) [] := by
  let body (s u k c : Nat) : SigmaB0Form :=
    (.and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindOr) (.and (mem2D sChAct pktStride (.var u) (.var k))
        (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
          (.and (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var c))))))))
  have hbody_sub : ∀ (s u k c x z : Nat), 10 ≤ x → x ≤ 45 → x ≠ 14 →
      (body s u k c).substNumRaw x (.var z) =
        body (if s = x then z else s) (if u = x then z else u)
          (if k = x then z else k) (if c = x then z else c) := by
    intro s u k c x z hx hx45 hx14
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hS := substNum_pktStride (x := x) (by omega) (.var z)
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_neg, substNumRaw_mem,
      substNumRaw_and, substNumRaw_mem, substNumRaw_and, substNumRaw_mem2D, substNumRaw_and,
      substNumRaw_mem3D, substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF,
      substNumRaw_rSubSubset1 sR x (by omega) hvF, hS, hF, htm', subV s, subV u, subV k, subV c]
  dsimp only [rPktStep11]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s => .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))))
    (fun s hs => by
      have hs45 := fresh_gt45_of_lt_N htm (by v0m) hs
      have hm := sameShapeRaw_clean (x := 11) (s := .var s)
        (φ := .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body 11 20 28 16))))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs45)
      have hS := substNum_pktStride (x := 11) (by omega) (.var s)
      have hF : (NumTerm.var vF).substNum 11 (.var s) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq : (SigmaB0Form.bEx 20 (.var vF) (.bEx 28 pktStride
            (.bEx 16 (.var vF) (body 11 20 28 16)))).substNumRaw 11 (.var s) =
          .bEx 20 (.var vF) (.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hS,
          substNumRaw_bEx_ne (by omega), hF, hbody_sub _ _ _ _ 11 s (by omega) (by omega) (by omega)]; rfl
      rw [← heq]; exact hm) ?_
  intro s hs
  have hs45 : 45 < s := fresh_gt45_of_lt_N htm (by v0m) hs
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .bEx 28 pktStride (.bEx 16 (.var vF) (body s u 28 16)))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16)))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hu45)
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 20 then u else s) = s := by split <;> omega
      have heq : (SigmaB0Form.bEx 28 pktStride (.bEx 16 (.var vF) (body s 20 28 16))).substNumRaw 20 (.var u) =
          .bEx 28 pktStride (.bEx 16 (.var vF) (body s u 28 16)) := by
        rw [substNumRaw_bEx_ne (by omega), hS, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ 20 u (by omega) (by omega) (by omega), hs']; rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0BExElimMem 28 pktStride _ (by v0m) (fun k => .bEx 16 (.var vF) (body s u k 16))
    (fun k hk => by
      have hk45 := fresh_gt45_of_lt_N htm (by v0m) hk
      have hm := sameShapeRaw_clean (x := 28) (s := .var k) (φ := .bEx 16 (.var vF) (body s u 28 16))
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hk45)
      have hF : (NumTerm.var vF).substNum 28 (.var k) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have hs' : (if s = 28 then k else s) = s := by split <;> omega
      have hu' : (if u = 28 then k else u) = u := by split <;> omega
      have heq : (SigmaB0Form.bEx 16 (.var vF) (body s u 28 16)).substNumRaw 28 (.var k) =
          .bEx 16 (.var vF) (body s u k 16) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ 28 k (by omega) (by omega) (by omega), hs', hu']; rfl
      rw [← heq]; exact hm) ?_
  intro k hk
  have hk45 : 45 < k := fresh_gt45_of_lt_N htm (by v0m) hk
  refine v0BExElimMem 16 (.var vF) _ (by v0m) (fun c => body s u k c)
    (fun c hc => by
      have hc45 := fresh_gt45_of_lt_N htm (by v0m) hc
      have hm := sameShapeRaw_clean (x := 16) (s := .var c) (φ := body s u k 16)
        (by simp [body, rSubSubset, rSubSubset1, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rSubSubset, rSubSubset1, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hc45)
      have hs' : (if s = 16 then c else s) = s := by split <;> omega
      have hu' : (if u = 16 then c else u) = u := by split <;> omega
      have hk' : (if k = 16 then c else k) = k := by split <;> omega
      have hc' : (if (16 : Nat) = 16 then c else 16) = c := rfl
      have heq : (body s u k 16).substNumRaw 16 (.var c) = body s u k c := by
        rw [hbody_sub _ _ _ _ 16 c (by omega) (by omega) (by omega), hs', hu', hk', hc']
      rw [← heq]; exact hm) ?_
  intro c hc
  have hc45 : 45 < c := fresh_gt45_of_lt_N htm (by v0m) hc
  dsimp only [body]
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindOr) _ (by v0m) ?_
  refine v0AndLMem (mem2D sChAct pktStride (.var u) (.var k)) _ (by v0m) ?_
  refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset sL (.var s) (.var tm)) (rSubSubset1 sR (.var s) (.var tm) (.var c)) (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.or (nodeVal (sVal d) (.var c)) (.neg (nodeVal (sVal d) (.var c))))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var c)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
      (by v0r) (by v0r)) ?_
  refine .orL (nodeVal (sVal d) (.var c)) (.neg (nodeVal (sVal d) (.var c))) ?_ ?_
  · refine v0Cut1 (nodeVal (sVal d) (.var u))
      (v0W (v0_pkt_or_nodeVal_of_ch d u k c hu45 hk45 hc45) (by v0r) (by v0r)) ?_
    exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)
  · refine v0Cut1 (seqFalse d (.var s))
      (v0W (v0_pkt_seq_sub1R d (.var s) (.var tm) (.var c) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
        (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
    exact v0W (v0_pkt_contra_prevStep d s tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)

private def v0_pkt_step12 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep12 (.var tm)]) [] := by
  dsimp only [rPktStep12]
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindTh) (.neg (mem2D sThK pktStride (.var u) .zero)))))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
          (.and (.mem (.var 20) sKindTh) (.neg (mem2D sThK pktStride (.var 20) .zero)))))
        (by simp [bindersAvoid, mem2D])
        (by simp [bindersIn10_30, bindersAvoid, mem2D])
        (cleanTerm_of_gt45 hu45)
      have hvF : vF ≠ 20 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 20 (.var u) = .var tm := substNum_var_ne _ (by omega)
      have h20 : (NumTerm.var 20).substNum 20 (.var u) = .var u := substNum_var_self _ _
      have heq :
          (SigmaB0Form.and (mem2D sR (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindTh) (.neg (mem2D sThK pktStride (.var 20) .zero))))).substNumRaw 20 (.var u) =
          .and (mem2D sR (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
            (.and (.mem (.var u) sKindTh) (.neg (mem2D sThK pktStride (.var u) .zero)))) := by
        rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_neg, substNumRaw_mem,
          substNumRaw_and, substNumRaw_mem, substNumRaw_neg, substNumRaw_mem2D, hS, hF, htm', h20]
        rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindTh) (.neg (mem2D sThK pktStride (.var u) .zero)) (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var u)))
    (v0W (v0_pkt_seqFalse_R d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var u)) (thGe (sCnt d) (.var u)))
    (v0W (v0_pkt_nodeVal_iff_thGe_of_th d (.var u) (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (thGe (sCnt d) (.var u))
    (v0W (v0_thGe_of_thK_zero d (sCE d) (sCnt d) (.var u) (cleanTerm_of_gt45 hu45)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var u), thGe (sCnt d) (.var u)]) 2
      [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0r) (by v0r)) ?_
  exact v0NegBot (nodeVal (sVal d) (.var u)) (by v0r) (by v0r)

private def v0_pkt_step13 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep13 (.var tm)]) [] := by
  dsimp only [rPktStep13]
  refine v0BExElimMem 20 (.var vF) _ (by v0m)
    (fun u => .and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
      (.and (.mem (.var u) sKindTh) (.and (.neg (mem2D sChAct pktStride (.var u) .zero))
        (mem2D sThK pktStride (.var u) .zero)))))
    (fun u hu => by
      have hu45 := fresh_gt45_of_lt_N htm (by v0m) hu
      have hm := sameShapeRaw_clean (x := 20) (s := .var u)
        (φ := .and (mem2D sL (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
          (.and (.mem (.var 20) sKindTh) (.and (.neg (mem2D sChAct pktStride (.var 20) .zero))
            (mem2D sThK pktStride (.var 20) .zero)))))
        (by simp [bindersAvoid, mem2D])
        (by simp [bindersIn10_30, bindersAvoid, mem2D])
        (cleanTerm_of_gt45 hu45)
      have hvF : vF ≠ 20 := by dsimp only [vF]; omega
      have hS := substNum_pktStride (x := 20) (by omega) (.var u)
      have hF : (NumTerm.var vF).substNum 20 (.var u) = .var vF := substNum_var_ne _ hvF
      have htm' : (NumTerm.var tm).substNum 20 (.var u) = .var tm := substNum_var_ne _ (by omega)
      have h20 : (NumTerm.var 20).substNum 20 (.var u) = .var u := substNum_var_self _ _
      have heq :
          (SigmaB0Form.and (mem2D sL (.var vF) (.var tm) (.var 20)) (.and (.neg (.mem (.var 20) sKindNeg))
            (.and (.mem (.var 20) sKindTh) (.and (.neg (mem2D sChAct pktStride (.var 20) .zero))
              (mem2D sThK pktStride (.var 20) .zero))))).substNumRaw 20 (.var u) =
          .and (mem2D sL (.var vF) (.var tm) (.var u)) (.and (.neg (.mem (.var u) sKindNeg))
            (.and (.mem (.var u) sKindTh) (.and (.neg (mem2D sChAct pktStride (.var u) .zero))
              (mem2D sThK pktStride (.var u) .zero)))) := by
        rw [substNumRaw_and, substNumRaw_mem2D, substNumRaw_and, substNumRaw_neg, substNumRaw_mem,
          substNumRaw_and, substNumRaw_mem, substNumRaw_and, substNumRaw_neg, substNumRaw_mem2D,
          substNumRaw_mem2D, hS, hF, htm', h20]
        rfl
      rw [← heq]; exact hm) ?_
  intro u hu
  have hu45 : 45 < u := fresh_gt45_of_lt_N htm (by v0m) hu
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var u)) _ (by v0m) ?_
  refine v0AndLMem (.neg (.mem (.var u) sKindNeg)) _ (by v0m) ?_
  refine v0AndLMem (.mem (.var u) sKindTh) _ (by v0m) ?_
  refine v0AndLMem (.neg (mem2D sChAct pktStride (.var u) .zero)) (mem2D sThK pktStride (.var u) .zero) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var u))
    (v0W (v0_pkt_seqFalse_L d tm (.var u) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal (sVal d) (.var u)) (thGe (sCnt d) (.var u)))
    (v0W (v0_pkt_nodeVal_iff_thGe_of_th d (.var u) (cleanTerm_of_gt45 hu45)
      (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (thGe (sCnt d) (.var u))
    (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var u), thGe (sCnt d) (.var u)]) 2
      [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero pktStride)
    (v0W (.basicArith (Γ := []) (Δ := [.lt .zero pktStride])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_thGe_of_neg_chAct_thK d (sCE d) (sCnt d) (.var u) .zero
    (cleanTerm_of_gt45 hu45) cleanTerm_zero (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)))
    (by v0r) (by v0r)

private theorem if_nat_ne {a b c : Nat} (h : a ≠ b) : (if a = b then c else a) = a := by
  split <;> omega

private theorem substNumRaw_rPktStepThBody (w1 w2 w3 w4 : NumTerm) (x : Nat) (s : NumTerm)
    (hx : 4 ≤ x) (hx16 : 16 ≠ x) (hx26 : 26 ≠ x) (hx27 : 27 ≠ x) :
    (rPktStepThBody w1 w2 w3 w4).substNumRaw x s =
      rPktStepThBody (w1.substNum x s) (w2.substNum x s) (w3.substNum x s) (w4.substNum x s) := by
  dsimp only [rPktStepThBody]
  have hx16' : (16 = x) ↔ False := ⟨fun h => absurd h hx16, False.elim⟩
  have hx26' : (26 = x) ↔ False := ⟨fun h => absurd h hx26, False.elim⟩
  have hx27' : (27 = x) ↔ False := ⟨fun h => absurd h hx27, False.elim⟩
  have hvF : vF ≠ x := by dsimp only [vF]; omega
  have hvSm1 : vSm1 ≠ x := by dsimp only [vSm1]; omega
  simp [SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D,
    NumTerm.substNum, pktStride, hx16', hx26', hx27', hvF, hvSm1]

private def v0_pkt_step14 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep14 (.var tm)]) [] := by
  let body (s1 s2 w1 w2 w3 w4 : Nat) : SigmaB0Form :=
    (.and (mem2D sL (.var vF) (.var tm) (.var w1)) (.and (rPktStepThBody (.var w1) (.var w2) (.var w3) (.var w4))
      (.and (rSubSubset2 sL (.var s1) (.var tm) (.var w4) (.var w2)) (.and (rSubSubset sR (.var s1) (.var tm))
        (.and (rSubSubset1 sL (.var s2) (.var tm) (.var w3)) (rSubSubset sR (.var s2) (.var tm)))))))
  have hbody_sub : ∀ (s1 s2 w1 w2 w3 w4 x z : Nat),
      10 ≤ x → x ≤ 45 → x ≠ 14 → x ≠ 16 → x ≠ 26 → x ≠ 27 →
      (body s1 s2 w1 w2 w3 w4).substNumRaw x (.var z) =
        body (if s1 = x then z else s1) (if s2 = x then z else s2) (if w1 = x then z else w1)
          (if w2 = x then z else w2) (if w3 = x then z else w3) (if w4 = x then z else w4) := by
    intro s1 s2 w1 w2 w3 w4 x z hx hx45 h14 h16 h26 h27
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, hF, htm', subV w1,
      substNumRaw_and, substNumRaw_rPktStepThBody _ _ _ _ x (.var z) (by omega) h16.symm h26.symm h27.symm,
      subV w1, subV w2, subV w3, subV w4,
      substNumRaw_and, substNumRaw_rSubSubset2 sL x (by omega) hvF, subV s1, htm', subV w4, subV w2,
      substNumRaw_and, substNumRaw_rSubSubset sR x (by omega) hvF, subV s1, htm',
      substNumRaw_and, substNumRaw_rSubSubset1 sL x (by omega) hvF, subV s2, htm', subV w3,
      substNumRaw_rSubSubset sR x (by omega) hvF, subV s2, htm']
  dsimp only [rPktStep14]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s1 => .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
      (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))))
    (fun s1 hs1 => by
      have hs1_45 := fresh_gt45_of_lt_N htm (by v0m) hs1
      have hm := sameShapeRaw_clean (x := 11) (s := .var s1)
        (φ := .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
          (.bEx 29 (.var vF) (body 11 12 21 22 23 29))))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs1_45)
      have hF : (NumTerm.var vF).substNum 11 (.var s1) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have htm' : (NumTerm.var tm).substNum 11 (.var s1) = .var tm := substNum_var_ne _ (by omega)
      have heq :
          (SigmaB0Form.bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body 11 12 21 22 23 29)))))).substNumRaw 11 (.var s1) =
          .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))) := by
        rw [substNumRaw_bEx_ne (by omega), htm', substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, hbody_sub _ _ _ _ _ _ 11 s1 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro s1 hs1
  have hs1_45 : 45 < s1 := fresh_gt45_of_lt_N htm (by v0m) hs1
  refine v0BExElimMem 12 (.var tm) _ (by v0m)
    (fun s2 => .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
      (.bEx 29 (.var vF) (body s1 s2 21 22 23 29)))))
    (fun s2 hs2 => by
      have hs2_45 := fresh_gt45_of_lt_N htm (by v0m) hs2
      have hm := sameShapeRaw_clean (x := 12) (s := .var s2)
        (φ := .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
          (.bEx 29 (.var vF) (body s1 12 21 22 23 29)))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs2_45)
      have hF : (NumTerm.var vF).substNum 12 (.var s2) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))).substNumRaw 12 (.var s2) =
          .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 s2 21 22 23 29)))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 12 s2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro s2 hs2
  have hs2_45 : 45 < s2 := fresh_gt45_of_lt_N htm (by v0m) hs2
  refine v0BExElimMem 21 (.var vF) _ (by v0m)
    (fun w1 => .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))))
    (fun w1 hw1 => by
      have hw1_45 := fresh_gt45_of_lt_N htm (by v0m) hw1
      have hm := sameShapeRaw_clean (x := 21) (s := .var w1)
        (φ := .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 21 22 23 29))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw1_45)
      have hF : (NumTerm.var vF).substNum 21 (.var w1) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
            (body s1 s2 21 22 23 29)))).substNumRaw 21 (.var w1) =
          .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 21 w1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w1 hw1
  have hw1_45 : 45 < w1 := fresh_gt45_of_lt_N htm (by v0m) hw1
  refine v0BExElimMem 22 (.var vF) _ (by v0m)
    (fun w2 => .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)))
    (fun w2 hw2 => by
      have hw2_45 := fresh_gt45_of_lt_N htm (by v0m) hw2
      have hm := sameShapeRaw_clean (x := 22) (s := .var w2)
        (φ := .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29)))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw2_45)
      have hF : (NumTerm.var vF).substNum 22 (.var w2) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))).substNumRaw 22 (.var w2) =
          .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 22 w2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w2 hw2
  have hw2_45 : 45 < w2 := fresh_gt45_of_lt_N htm (by v0m) hw2
  refine v0BExElimMem 23 (.var vF) _ (by v0m)
    (fun w3 => .bEx 29 (.var vF) (body s1 s2 w1 w2 w3 29))
    (fun w3 hw3 => by
      have hw3_45 := fresh_gt45_of_lt_N htm (by v0m) hw3
      have hm := sameShapeRaw_clean (x := 23) (s := .var w3)
        (φ := .bEx 29 (.var vF) (body s1 s2 w1 w2 23 29))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw3_45)
      have hF : (NumTerm.var vF).substNum 23 (.var w3) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)).substNumRaw 23 (.var w3) =
          .bEx 29 (.var vF) (body s1 s2 w1 w2 w3 29) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 23 w3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w3 hw3
  have hw3_45 : 45 < w3 := fresh_gt45_of_lt_N htm (by v0m) hw3
  refine v0BExElimMem 29 (.var vF) _ (by v0m)
    (fun w4 => body s1 s2 w1 w2 w3 w4)
    (fun w4 hw4 => by
      have hw4_45 := fresh_gt45_of_lt_N htm (by v0m) hw4
      have hm := sameShapeRaw_clean (x := 29) (s := .var w4)
        (φ := body s1 s2 w1 w2 w3 29)
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw4_45)
      have hw4' : (if (29 : Nat) = 29 then w4 else 29) = w4 := rfl
      have heq : (body s1 s2 w1 w2 w3 29).substNumRaw 29 (.var w4) = body s1 s2 w1 w2 w3 w4 := by
        rw [hbody_sub _ _ _ _ _ _ 29 w4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega),
          if_nat_ne (by omega), hw4']
      rw [← heq]; exact hm) ?_
  intro w4 hw4
  have hw4_45 : 45 < w4 := fresh_gt45_of_lt_N htm (by v0m) hw4
  dsimp only [body]
  refine v0AndLMem (mem2D sL (.var vF) (.var tm) (.var w1)) _ (by v0m) ?_
  refine v0AndLMem (rPktStepThBody (.var w1) (.var w2) (.var w3) (.var w4)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset2 sL (.var s1) (.var tm) (.var w4) (.var w2)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset sR (.var s1) (.var tm)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sL (.var s2) (.var tm) (.var w3)) (rSubSubset sR (.var s2) (.var tm)) (by v0m) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var w1))
    (v0W (v0_pkt_seqFalse_L d tm (.var w1) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var w3)))
    (by
      refine .negR (nodeVal (sVal d) (.var w3)) ?_
      refine v0Cut1 (seqFalse d (.var s2))
        (v0W (v0_pkt_seq_sub1L d (.var s2) (.var tm) (.var w3) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
      exact v0W (v0_pkt_contra_prevStep d s2 tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.or (.neg (nodeVal (sVal d) (.var w4))) (.neg (nodeVal (sVal d) (.var w2))))
    (by
      refine v0Cut1 (.or (nodeVal (sVal d) (.var w4)) (.neg (nodeVal (sVal d) (.var w4))))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0r) (by v0r)) ?_
      refine .orL (nodeVal (sVal d) (.var w4)) (.neg (nodeVal (sVal d) (.var w4))) ?_ ?_
      · refine v0Cut1 (.or (nodeVal (sVal d) (.var w2)) (.neg (nodeVal (sVal d) (.var w2))))
          (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w2)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
            (by v0r) (by v0r)) ?_
        refine .orL (nodeVal (sVal d) (.var w2)) (.neg (nodeVal (sVal d) (.var w2))) ?_ ?_
        · refine v0Cut1 (seqFalse d (.var s1))
            (v0W (v0_pkt_seq_sub2L d (.var s1) (.var tm) (.var w4) (.var w2)
              (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
              (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
              (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))
              (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
          exact v0W (v0_pkt_contra_prevStep d s1 tm (by omega) (by omega) (by dsimp only [vF]; omega))
            (by v0r) (by v0r)
        · exact v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4), nodeVal (sVal d) (.var w2)]) 2
            [.neg (.atom 1)] [.or (.neg (.atom 0)) (.neg (.atom 1))] rfl) (by v0r) (by v0r)
      · exact v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4), nodeVal (sVal d) (.var w2)]) 2
          [.neg (.atom 0)] [.or (.neg (.atom 0)) (.neg (.atom 1))] rfl) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_thConsL_eval d (.var w1) (.var w2) (.var w3) (.var w4)
    (cleanTerm_of_gt45 hw1_45) (cleanTerm_of_gt45 hw2_45) (cleanTerm_of_gt45 hw3_45) (cleanTerm_of_gt45 hw4_45)
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)

private def v0_pkt_step15 (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm), rPktStep15 (.var tm)]) [] := by
  let body (s1 s2 w1 w2 w3 w4 : Nat) : SigmaB0Form :=
    (.and (mem2D sR (.var vF) (.var tm) (.var w1)) (.and (rPktStepThBody (.var w1) (.var w2) (.var w3) (.var w4))
      (.and (rSubSubset sL (.var s1) (.var tm)) (.and (rSubSubset1 sR (.var s1) (.var tm) (.var w2))
        (.and (rSubSubset sL (.var s2) (.var tm)) (rSubSubset2 sR (.var s2) (.var tm) (.var w4) (.var w3)))))))
  have hbody_sub : ∀ (s1 s2 w1 w2 w3 w4 x z : Nat),
      10 ≤ x → x ≤ 45 → x ≠ 14 → x ≠ 16 → x ≠ 26 → x ≠ 27 →
      (body s1 s2 w1 w2 w3 w4).substNumRaw x (.var z) =
        body (if s1 = x then z else s1) (if s2 = x then z else s2) (if w1 = x then z else w1)
          (if w2 = x then z else w2) (if w3 = x then z else w3) (if w4 = x then z else w4) := by
    intro s1 s2 w1 w2 w3 w4 x z hx hx45 h14 h16 h26 h27
    dsimp only [body]
    have hvF : vF ≠ x := by dsimp only [vF]; omega
    have hF : (NumTerm.var vF).substNum x (.var z) = .var vF := substNum_var_ne _ hvF
    have htm' : (NumTerm.var tm).substNum x (.var z) = .var tm := substNum_var_ne _ (by omega)
    have subV : ∀ a : Nat, (NumTerm.var a).substNum x (.var z) = .var (if a = x then z else a) := fun a => by
      dsimp only [NumTerm.substNum]; split <;> rfl
    rw [substNumRaw_and, substNumRaw_mem2D, hF, htm', subV w1,
      substNumRaw_and, substNumRaw_rPktStepThBody _ _ _ _ x (.var z) (by omega) h16.symm h26.symm h27.symm,
      subV w1, subV w2, subV w3, subV w4,
      substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF, subV s1, htm',
      substNumRaw_and, substNumRaw_rSubSubset1 sR x (by omega) hvF, subV s1, htm', subV w2,
      substNumRaw_and, substNumRaw_rSubSubset sL x (by omega) hvF, subV s2, htm',
      substNumRaw_rSubSubset2 sR x (by omega) hvF, subV s2, htm', subV w4, subV w3]
  dsimp only [rPktStep15]
  refine v0BExElimMem 11 (.var tm) _ (by v0m)
    (fun s1 => .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
      (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))))
    (fun s1 hs1 => by
      have hs1_45 := fresh_gt45_of_lt_N htm (by v0m) hs1
      have hm := sameShapeRaw_clean (x := 11) (s := .var s1)
        (φ := .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
          (.bEx 29 (.var vF) (body 11 12 21 22 23 29))))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs1_45)
      have hF : (NumTerm.var vF).substNum 11 (.var s1) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have htm' : (NumTerm.var tm).substNum 11 (.var s1) = .var tm := substNum_var_ne _ (by omega)
      have heq :
          (SigmaB0Form.bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body 11 12 21 22 23 29)))))).substNumRaw 11 (.var s1) =
          .bEx 12 (.var tm) (.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))) := by
        rw [substNumRaw_bEx_ne (by omega), htm', substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, hbody_sub _ _ _ _ _ _ 11 s1 (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro s1 hs1
  have hs1_45 : 45 < s1 := fresh_gt45_of_lt_N htm (by v0m) hs1
  refine v0BExElimMem 12 (.var tm) _ (by v0m)
    (fun s2 => .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
      (.bEx 29 (.var vF) (body s1 s2 21 22 23 29)))))
    (fun s2 hs2 => by
      have hs2_45 := fresh_gt45_of_lt_N htm (by v0m) hs2
      have hm := sameShapeRaw_clean (x := 12) (s := .var s2)
        (φ := .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
          (.bEx 29 (.var vF) (body s1 12 21 22 23 29)))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hs2_45)
      have hF : (NumTerm.var vF).substNum 12 (.var s2) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 12 21 22 23 29))))).substNumRaw 12 (.var s2) =
          .bEx 21 (.var vF) (.bEx 22 (.var vF) (.bEx 23 (.var vF)
            (.bEx 29 (.var vF) (body s1 s2 21 22 23 29)))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 12 s2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro s2 hs2
  have hs2_45 : 45 < s2 := fresh_gt45_of_lt_N htm (by v0m) hs2
  refine v0BExElimMem 21 (.var vF) _ (by v0m)
    (fun w1 => .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))))
    (fun w1 hw1 => by
      have hw1_45 := fresh_gt45_of_lt_N htm (by v0m) hw1
      have hm := sameShapeRaw_clean (x := 21) (s := .var w1)
        (φ := .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 21 22 23 29))))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw1_45)
      have hF : (NumTerm.var vF).substNum 21 (.var w1) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF)
            (body s1 s2 21 22 23 29)))).substNumRaw 21 (.var w1) =
          .bEx 22 (.var vF) (.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 21 w1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w1 hw1
  have hw1_45 : 45 < w1 := fresh_gt45_of_lt_N htm (by v0m) hw1
  refine v0BExElimMem 22 (.var vF) _ (by v0m)
    (fun w2 => .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)))
    (fun w2 hw2 => by
      have hw2_45 := fresh_gt45_of_lt_N htm (by v0m) hw2
      have hm := sameShapeRaw_clean (x := 22) (s := .var w2)
        (φ := .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29)))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw2_45)
      have hF : (NumTerm.var vF).substNum 22 (.var w2) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 22 23 29))).substNumRaw 22 (.var w2) =
          .bEx 23 (.var vF) (.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)) := by
        rw [substNumRaw_bEx_ne (by omega), hF, substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 22 w2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w2 hw2
  have hw2_45 : 45 < w2 := fresh_gt45_of_lt_N htm (by v0m) hw2
  refine v0BExElimMem 23 (.var vF) _ (by v0m)
    (fun w3 => .bEx 29 (.var vF) (body s1 s2 w1 w2 w3 29))
    (fun w3 hw3 => by
      have hw3_45 := fresh_gt45_of_lt_N htm (by v0m) hw3
      have hm := sameShapeRaw_clean (x := 23) (s := .var w3)
        (φ := .bEx 29 (.var vF) (body s1 s2 w1 w2 23 29))
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw3_45)
      have hF : (NumTerm.var vF).substNum 23 (.var w3) = .var vF := substNum_var_ne _ (by dsimp only [vF]; omega)
      have heq :
          (SigmaB0Form.bEx 29 (.var vF) (body s1 s2 w1 w2 23 29)).substNumRaw 23 (.var w3) =
          .bEx 29 (.var vF) (body s1 s2 w1 w2 w3 29) := by
        rw [substNumRaw_bEx_ne (by omega), hF,
          hbody_sub _ _ _ _ _ _ 23 w3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega)]
        rfl
      rw [← heq]; exact hm) ?_
  intro w3 hw3
  have hw3_45 : 45 < w3 := fresh_gt45_of_lt_N htm (by v0m) hw3
  refine v0BExElimMem 29 (.var vF) _ (by v0m)
    (fun w4 => body s1 s2 w1 w2 w3 w4)
    (fun w4 hw4 => by
      have hw4_45 := fresh_gt45_of_lt_N htm (by v0m) hw4
      have hm := sameShapeRaw_clean (x := 29) (s := .var w4)
        (φ := body s1 s2 w1 w2 w3 29)
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (by simp [body, rPktStepThBody, rSubSubset, rSubSubset1, rSubSubset2, bindersIn10_30, bindersAvoid,
          SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D])
        (cleanTerm_of_gt45 hw4_45)
      have hw4' : (if (29 : Nat) = 29 then w4 else 29) = w4 := rfl
      have heq : (body s1 s2 w1 w2 w3 29).substNumRaw 29 (.var w4) = body s1 s2 w1 w2 w3 w4 := by
        rw [hbody_sub _ _ _ _ _ _ 29 w4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega), if_nat_ne (by omega),
          if_nat_ne (by omega), hw4']
      rw [← heq]; exact hm) ?_
  intro w4 hw4
  have hw4_45 : 45 < w4 := fresh_gt45_of_lt_N htm (by v0m) hw4
  dsimp only [body]
  refine v0AndLMem (mem2D sR (.var vF) (.var tm) (.var w1)) _ (by v0m) ?_
  refine v0AndLMem (rPktStepThBody (.var w1) (.var w2) (.var w3) (.var w4)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset sL (.var s1) (.var tm)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset1 sR (.var s1) (.var tm) (.var w2)) _ (by v0m) ?_
  refine v0AndLMem (rSubSubset sL (.var s2) (.var tm)) (rSubSubset2 sR (.var s2) (.var tm) (.var w4) (.var w3))
    (by v0m) ?_
  refine v0Cut1 (.neg (nodeVal (sVal d) (.var w1)))
    (v0W (v0_pkt_seqFalse_R d tm (.var w1) htm (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nodeVal (sVal d) (.var w2))
    (by
      refine v0Cut1 (.or (nodeVal (sVal d) (.var w2)) (.neg (nodeVal (sVal d) (.var w2))))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w2)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0r) (by v0r)) ?_
      refine .orL (nodeVal (sVal d) (.var w2)) (.neg (nodeVal (sVal d) (.var w2)))
        (v0W (.ax (nodeVal (sVal d) (.var w2))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (seqFalse d (.var s1))
        (v0W (v0_pkt_seq_sub1R d (.var s1) (.var tm) (.var w2) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
      exact v0W (v0_pkt_contra_prevStep d s1 tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.or (nodeVal (sVal d) (.var w4)) (nodeVal (sVal d) (.var w3)))
    (by
      refine v0Cut1 (.or (nodeVal (sVal d) (.var w4)) (.neg (nodeVal (sVal d) (.var w4))))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0r) (by v0r)) ?_
      refine .orL (nodeVal (sVal d) (.var w4)) (.neg (nodeVal (sVal d) (.var w4)))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4), nodeVal (sVal d) (.var w3)]) 2
          [.atom 0] [.or (.atom 0) (.atom 1)] rfl) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.or (nodeVal (sVal d) (.var w3)) (.neg (nodeVal (sVal d) (.var w3))))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w3)]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)
          (by v0r) (by v0r)) ?_
      refine .orL (nodeVal (sVal d) (.var w3)) (.neg (nodeVal (sVal d) (.var w3)))
        (v0W (buildV0ExtTT (v0EnvOf [nodeVal (sVal d) (.var w4), nodeVal (sVal d) (.var w3)]) 2
          [.atom 1] [.or (.atom 0) (.atom 1)] rfl) (by v0r) (by v0r)) ?_
      refine v0Cut1 (seqFalse d (.var s2))
        (v0W (v0_pkt_seq_sub2R d (.var s2) (.var tm) (.var w4) (.var w3)
          (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
          (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))
          (hasVar_var_of_ne (by dsimp only [NumTerm.maxVar, vF]; omega))) (by v0r) (by v0r)) ?_
      exact v0W (v0_pkt_contra_prevStep d s2 tm (by omega) (by omega) (by dsimp only [vF]; omega)) (by v0r) (by v0r)) ?_
  exact v0W (v0_pkt_thConsR_eval d (.var w1) (.var w2) (.var w3) (.var w4)
    (cleanTerm_of_gt45 hw1_45) (cleanTerm_of_gt45 hw2_45) (cleanTerm_of_gt45 hw3_45) (cleanTerm_of_gt45 hw4_45)
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))
    (hasVar_var_of_ne (by omega)) (hasVar_var_of_ne (by omega))) (by v0r) (by v0r)

private def v0_pkt_step_sound (d tm : Nat) (htm : 45 < tm) :
    V0ExtProof (pktCoreInvs d ++ [.lt (.var tm) (.var vM), .bAll 30 (.var tm) (.neg (seqFalse d (.var 30))),
      seqFalse d (.var tm)]) [] := by
  refine v0Cut1 (pktStepValidAt (.var tm))
    (v0W (v0_pkt_stepValidAt d (.var tm) (cleanTerm_of_gt45 htm)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (orListForm
      [ rPktStep0 (.var tm), rPktStep1 (.var tm), rPktStep2 (.var tm), rPktStep3 (.var tm)
      , rPktStep4 (.var tm), rPktStep5 (.var tm), rPktStep6 (.var tm), rPktStep7 (.var tm)
      , rPktStep8 (.var tm), rPktStep9 (.var tm), rPktStep10 (.var tm), rPktStep11 (.var tm)
      , rPktStep12 (.var tm), rPktStep13 (.var tm), rPktStep14 (.var tm), rPktStep15 (.var tm) ])
    (v0W (v0_pkt_stepValidAt_cast (.var tm)) (by v0r) (by v0r)) ?_
  refine v0OrListElim _ fun idx hidx => ?_
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
  · exact v0W (v0_pkt_step0 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step1 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step2 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step3 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step4 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step5 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step6 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step7 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step8 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step9 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step10 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step11 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step12 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step13 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step14 d tm htm) (by v0r) (by v0r)
  · exact v0W (v0_pkt_step15 d tm htm) (by v0r) (by v0r)
  · exact absurd hidx (by simp)

private theorem sameShape_pktInd (d : Nat) (s : NumTerm) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 45 s) NumTerm.var
      (.imp (.le (.var 45) (.var vM)) (.bAll 30 (.var 45) (.neg (seqFalse d (.var 30)))))
      (.imp (.le s (.var vM)) (.bAll 30 s (.neg (seqFalse d (.var 30))))) := by
  have hM : ∀ ρ L, satArithList [] ρ L →
      evalSub (updateEnv NumTerm.var 45 s) ρ L (.var vM) = evalSub NumTerm.var ρ L (.var vM) :=
    fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [vM]; omega)]; rfl
  have hs' : ∀ ρ L, satArithList [] ρ L →
      evalSub (updateEnv NumTerm.var 45 s) ρ L (.var 45) = evalSub NumTerm.var ρ L s :=
    fun ρ L _ => by rw [evalSub_upd_self_len]; rfl
  have h30 : ∀ z, SameArithShapeEnv [] (updateEnv (updateEnv NumTerm.var 45 s) 30 z)
      (updateEnv NumTerm.var 30 z) (seqFalse d (.var 30)) (seqFalse d (.var 30)) := fun z =>
    ⟨⟨fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
          updateEnv_ne _ _ (by dsimp only [vF]; omega)],
      fun w => ⟨mem2D_shape sL
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega)])
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same])
          (fun ρ L _ => by rw [evalSub_upd_self_len, evalSub_upd_self_len]),
        sameShape_nodeVal (sVal d)
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega)])
          (fun ρ L _ => by rw [evalSub_upd_self_len, evalSub_upd_self_len])
          (by decide) (by decide)⟩⟩,
    ⟨fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
          updateEnv_ne _ _ (by dsimp only [vF]; omega)],
      fun w => ⟨mem2D_shape sR
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega)])
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same])
          (fun ρ L _ => by rw [evalSub_upd_self_len, evalSub_upd_self_len]),
        sameShape_nodeVal (sVal d)
          (fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega), updateEnv_ne _ _ (by dsimp only [vF]; omega),
              updateEnv_ne _ _ (by dsimp only [vF]; omega)])
          (fun ρ L _ => by rw [evalSub_upd_self_len, evalSub_upd_self_len])
          (by decide) (by decide)⟩⟩⟩
  refine ⟨fun ρ L h => ?_, ⟨hs', fun z => h30 z⟩⟩
  rw [hs' ρ L h, hM ρ L h]

private theorem lt_of_eq45_mem {b : NumTerm} {φ : SigmaB0Form} {Γ Δ : List SigmaB0Form} {tm : Nat}
    (hmem : .eq (.var 45) (.var 45) ∈ Γ)
    (htm : max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < tm) : 45 < tm := by
  have hm := listMaxVar_mem Γ _ hmem
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
  omega

private def v0_pkt_contra_core (d : Nat) : V0ExtProof (pktCoreInvs d) [] := by
  let mkPhi (t : NumTerm) : SigmaB0Form :=
    .imp (.le t (.var vM)) (.bAll 30 t (.neg (seqFalse d (.var 30))))
  have hind : V0ExtProof (pktCoreInvs d) [mkPhi (.var vM)] := by
    refine v0IndClean 45 mkPhi (.var vM) (sameShape_pktInd d) ?_ ?_
    · refine v0ImpR (.le .zero (.var vM)) (.bAll 30 .zero (.neg (seqFalse d (.var 30)))) ?_
      refine v0BAllIntro 30 .zero (.neg (seqFalse d (.var 30))) (fun s => .neg (seqFalse d (.var s)))
        (fun s hs => by
          have hs43 : 43 < s := by
            have hce := listMaxVar_mem (.le .zero (.var vM) :: pktCoreInvs d) (ceGridAx (sVal d) (sCE d)) (by v0m)
            have h43 := ceGridAx_maxVar_ge_43 (sVal d) (sCE d)
            omega
          exact sameShape_seqFalse_var d s 0 (by omega) (by omega) (by dsimp only [vF]; omega))
        (fun s _ => v0W (v0ArithFalse (.lt (.var s) .zero) rfl fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_false (by omega)) (by v0r) (by v0r))
    · intro z hz
      have hz45 : 45 < z := by
        have h45 : 45 ≤ (mkPhi (.var 45)).maxVar := by
          dsimp only [mkPhi, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
          omega
        exact lt_of_le_of_lt h45 (lt_of_le_of_lt (le_max_left _ _) hz)
      refine v0ImpR (.le (.add (.var z) .one) (.var vM))
        (.bAll 30 (.add (.var z) .one) (.neg (seqFalse d (.var 30)))) ?_
      refine v0Cut1 (.le (.var z) (.var vM))
        (v0Arith1 (.le (.add (.var z) .one) (.var vM)) (.le (.var z) (.var vM)) rfl rfl (fun ρ L h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0m) List.mem_cons_self) ?_
      refine v0Cut1 (.lt (.var z) (.var vM))
        (v0Arith1 (.le (.add (.var z) .one) (.var vM)) (.lt (.var z) (.var vM)) rfl rfl (fun ρ L h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0m) List.mem_cons_self) ?_
      refine v0Cut1 (.bAll 30 (.var z) (.neg (seqFalse d (.var 30))))
        (v0_imp_elim_mem (.le (.var z) (.var vM))
          (.bAll 30 (.var z) (.neg (seqFalse d (.var 30)))) (by v0m) (by v0m)) ?_
      refine v0BAllIntro 30 (.add (.var z) .one) (.neg (seqFalse d (.var 30))) (fun s => .neg (seqFalse d (.var s)))
        (fun s hs => by
          have hs45 : 45 < s := fresh_gt45_of_lt_N hz45 (by v0m) hs
          exact sameShape_seqFalse_var d s z (by omega) (by omega) (by dsimp only [vF]; omega))
        (fun s hs => by
          have hs45 : 45 < s := fresh_gt45_of_lt_N hz45 (by v0m) hs
          refine v0ArithOr (.lt (.var s) (.var z)) (.le (.var z) (.var s)) rfl rfl (fun ρ L => by
              dsimp only [satArithAtom, NumTerm.evalLen]
              by_cases hlt : ρ s < ρ z
              · exact Or.inl (decide_eq_true hlt)
              · exact Or.inr (decide_eq_true (by omega))) ?_ ?_
          · refine .negR (seqFalse d (.var s)) ?_
            exact v0W (v0_pkt_contra_prevStep d s z (by omega) (by omega) (by dsimp only [vF]; omega))
              (by v0r) (by v0r)
          · refine v0Cut1 (.eq (.var s) (.var z))
              (v0Arith2 (.le (.var z) (.var s)) (.lt (.var s) (.add (.var z) .one))
                (.eq (.var s) (.var z)) rfl rfl rfl (fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (by v0m) (by v0m) List.mem_cons_self) ?_
            refine .negR (seqFalse d (.var s)) ?_
            refine v0Cut1 (seqFalse d (.var z))
              (v0W ((v0ShapeEqCond [.eq (.var s) (.var z)]
                  (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                  (seqFalse d (.var s)) (seqFalse d (.var z))
                  (sameShape_seqFalse_eq d s z (by omega) (by omega) (by dsimp only [vF]; omega)
                    (by omega) (by omega) (by dsimp only [vF]; omega))).1)
                (by v0r) (by v0r)) ?_
            exact v0W (v0_pkt_step_sound d z hz45) (by v0r) (by v0r))
  refine v0Cut1 (mkPhi (.var vM)) hind ?_
  refine v0Cut1 (.le (.var vM) (.var vM))
    (v0W (v0ArithTrue (.le (.var vM) (.var vM)) rfl fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.le_refl _)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bAll 30 (.var vM) (.neg (seqFalse d (.var 30))))
    (v0_imp_elim_mem (.le (.var vM) (.var vM))
      (.bAll 30 (.var vM) (.neg (seqFalse d (.var 30)))) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (.var vM)) (v0W (v0_pkt_pos_vM d) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq (.var 45) (.var 45))
    (v0W (v0ArithTrue (.eq (.var 45) (.var 45)) rfl fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true rfl) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bEx 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM)))
    (v0W v0_pkt_pred_exists (by v0r) (by v0r)) ?_
  refine v0BExElimMem 10 (.var vM) (.eq ((NumTerm.var 10).add .one) (.var vM)) (by v0m)
    (fun tm => .eq ((NumTerm.var tm).add .one) (.var vM))
    (fun tm htm => by
      have hm := sameShapeRaw_clean (x := 10) (s := .var tm)
        (φ := .eq ((NumTerm.var 10).add .one) (.var vM))
        (by simp [bindersAvoid]) (by simp [bindersIn10_30, bindersAvoid])
        (cleanTerm_of_gt45 (lt_of_eq45_mem (by v0m) htm))
      have heq : (SigmaB0Form.eq ((NumTerm.var 10).add .one) (.var vM)).substNumRaw 10 (.var tm) =
          .eq ((NumTerm.var tm).add .one) (.var vM) := by
        dsimp only [SigmaB0Form.substNumRaw, NumTerm.substNum, vM]
        rfl
      rw [← heq]; exact hm) ?_
  intro tm htm
  have htm45 : 45 < tm := lt_of_eq45_mem (by v0m) htm
  refine v0Cut1 (.neg (seqFalse d (.var tm)))
    (by
      refine v0BAllUseMem 30 (.var vM) (.var tm) (.neg (seqFalse d (.var 30))) (.neg (seqFalse d (.var tm)))
        (by v0m) (sameShape_seqFalse_var d tm vM (by omega) (by omega) (by dsimp only [vF]; omega))
        (v0W (.ax (.lt (.var tm) (.var vM))) (by v0r) (by v0r))
        (v0W (.ax (.neg (seqFalse d (.var tm)))) (by v0r) (by v0r))) ?_
  refine v0Cut1 (seqFalse d (.var tm))
    (by
      have hbody : V0ExtProof
          [ pktValidCode d, .lt (.var tm) (.var vM), .eq (.add (.var tm) .one) (.var vM) ]
          [ .bAll 14 (.var vF) (.imp (mem2D sL (.var vF) (.var tm) (.var 14)) (nodeVal (sVal d) (.var 14)))
          ] := by
        refine v0BAllIntro 14 (.var vF)
          (.imp (mem2D sL (.var vF) (.var tm) (.var 14)) (nodeVal (sVal d) (.var 14)))
          (fun u => .imp (mem2D sL (.var vF) (.var tm) (.var u)) (nodeVal (sVal d) (.var u)))
          (fun u hu => by
            have hm14 : 14 ≤ (SigmaB0Form.imp (mem2D sL (.var vF) (.var tm) (.var 14))
                (nodeVal (sVal d) (.var 14))).maxVar := by
              simp [SigmaB0Form.imp, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]
            have hu14 : 14 < u :=
              lt_of_le_of_lt hm14 (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hu))
            exact ⟨sameShape_mem2D_vF sL (.var tm) (.var u) (hasVar_var_of_ne (by omega))
                (hasVar_var_of_ne (by omega)),
              sameShape_nodeVal_14 (sVal d) (.var u) (hasVar_var_of_ne (by omega))⟩)
          (fun u hu => by
            have hu45 : 45 < u := fresh_gt45_of_lt_N htm45 (by v0m) hu
            refine v0ImpR (mem2D sL (.var vF) (.var tm) (.var u)) (nodeVal (sVal d) (.var u)) ?_
            refine v0Cut1 (.and (.neg (mem2D sL (.var vF) (.var tm) (.var u)))
                (.neg (mem2D sR (.var vF) (.var tm) (.var u))))
              (v0W (v0_pkt_final_empty d (.var tm) (.var u)
                (cleanTerm_of_gt45 htm45) (cleanTerm_of_gt45 hu45)) (by v0r) (by v0r)) ?_
            refine v0AndL (.neg (mem2D sL (.var vF) (.var tm) (.var u)))
              (.neg (mem2D sR (.var vF) (.var tm) (.var u))) ?_
            exact v0NegBot (mem2D sL (.var vF) (.var tm) (.var u)) (by v0r) (by v0r))
      have hbodyR : V0ExtProof
          [ pktValidCode d, .lt (.var tm) (.var vM), .eq (.add (.var tm) .one) (.var vM) ]
          [ .bAll 14 (.var vF) (.imp (mem2D sR (.var vF) (.var tm) (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
          ] := by
        refine v0BAllIntro 14 (.var vF)
          (.imp (mem2D sR (.var vF) (.var tm) (.var 14)) (.neg (nodeVal (sVal d) (.var 14))))
          (fun u => .imp (mem2D sR (.var vF) (.var tm) (.var u)) (.neg (nodeVal (sVal d) (.var u))))
          (fun u hu => by
            have hm14 : 14 ≤ (SigmaB0Form.imp (mem2D sR (.var vF) (.var tm) (.var 14))
                (.neg (nodeVal (sVal d) (.var 14)))).maxVar := by
              simp [SigmaB0Form.imp, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]
            have hu14 : 14 < u :=
              lt_of_le_of_lt hm14 (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) hu))
            exact ⟨sameShape_mem2D_vF sR (.var tm) (.var u) (hasVar_var_of_ne (by omega))
                (hasVar_var_of_ne (by omega)),
              sameShape_nodeVal_14 (sVal d) (.var u) (hasVar_var_of_ne (by omega))⟩)
          (fun u hu => by
            have hu45 : 45 < u := fresh_gt45_of_lt_N htm45 (by v0m) hu
            refine v0ImpR (mem2D sR (.var vF) (.var tm) (.var u)) (.neg (nodeVal (sVal d) (.var u))) ?_
            refine v0Cut1 (.and (.neg (mem2D sL (.var vF) (.var tm) (.var u)))
                (.neg (mem2D sR (.var vF) (.var tm) (.var u))))
              (v0W (v0_pkt_final_empty d (.var tm) (.var u)
                (cleanTerm_of_gt45 htm45) (cleanTerm_of_gt45 hu45)) (by v0r) (by v0r)) ?_
            refine v0AndL (.neg (mem2D sL (.var vF) (.var tm) (.var u)))
              (.neg (mem2D sR (.var vF) (.var tm) (.var u))) ?_
            exact v0NegBot (mem2D sR (.var vF) (.var tm) (.var u)) (by v0r) (by v0r))
      exact .andR _ _ (v0W hbody (by v0r) (by v0r)) (v0W hbodyR (by v0r) (by v0r))) ?_
  exact v0NegBot (seqFalse d (.var tm)) (by v0r) (by v0r)

/-- **`VTC⁰ ⊢ RFN_d(PKT)` (Cook–Nguyen Theorem X.3):** for every fixed alternation depth
`d : Nat`, `VTC⁰` proves the two-sorted reflection principle for depth-`≤ d` `PKT` refutations:
from `pktLenCtx d` and `[pktValidCode d, pktSatCNF]`, `VTC⁰` derives the empty sequent `[]`. -/
def vtc0_proves_pkt_reflection (d : Nat) :
    VTC0Proof (pktLenCtx d) [pktValidCode d, pktSatCNF] [] :=
  vtc0_with_semAtLevel_d d fun L Γ h1 h2 h3 h4 h5 h6 =>
    .ofV0Ext (v0W (v0_pkt_contra_core d)
      (Δ' := ([] : List SigmaB0Form))
      (fun φ hφ => by
        simp only [pktCoreInvs, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6)
      (fun _ h => by cases h))

/-- Implicational form of `VTC⁰ ⊢ RFN_d(PKT)`: `[pktValidCode d] ⇒ [.s0 (.neg pktSatCNF)]`. -/
def vtc0_proves_pkt_reflection_imp (d : Nat) :
    VTC0Proof (pktLenCtx d) [pktValidCode d] [.s0 (.neg pktSatCNF)] :=
  .cutSigmaB0 pktSatCNF
    (.exchR (L := pktLenCtx d) (Γ := [pktValidCode d]) (Δ₁ := []) (Δ₂ := [])
      (.s0 (.neg pktSatCNF)) (.s0 pktSatCNF)
      (.ofV0Ext (v0W (.negR pktSatCNF (.ax pktSatCNF))
        (Δ' := [.neg pktSatCNF, pktSatCNF])
        (fun _ h => by cases h) (by v0r))))
    (.weakR (.s0 (.neg pktSatCNF))
      (.exchL (L := pktLenCtx d) (Γ₁ := []) (Γ₂ := []) (pktValidCode d) pktSatCNF
        (vtc0_proves_pkt_reflection d)))

end PNP.VTC0PKTReflection
