/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore
import PNP.Qadri16AsyncObjectModelCore
import PNP.Qadri16TraceExtractionCore
import PNP.Qadri16CompositionalCore
import PNP.Qadri16ConsensusReductionCore

/-!
# Q_r Tournament Lower Bound and Algorithm 1 Consensus (Qadri 2016, Section 2)

Formalization of Qadri's Algorithm 1 (`(r + 2)`-consensus from `Q_r` and `r + 2` registers,
Observation 1) and Lemma 2 (`Q_r` has consensus number at least `r + 2`, covering both the
`r = 0` base impossibility against registers and `0`-consensus objects via
`not_waitFreeConsensus_cons0_or_reg`, and the `r ≥ 1` reduction from `(r + 1)`-consensus
impossibility). Companion modules formalize `cappedFAIImpl`, Algorithm 2 (`qrImplCore`/`qrImpl`,
Theorem 13), and the `O_{m,k}` hierarchy (Section 6, Theorem 20):
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Algorithm 1: `(r + 2)`-Consensus from `Q_r` + Registers (`Section 1`):**
   - `alg1Obj`, `alg1AnnounceIdx`, `alg1QrIdx`, `Alg1Phase`, `Alg1State`, `alg1Consensus`,
     `obs1_alg1_solvesBoundedWaitFreeConsensus`, `not_waitFreeConsensus_cons0_or_reg`,
     `validQrOp`, `lem2_q0_not_from_cons0_or_reg`, and `lem2_qr_consensus_number_ge`.
-/

set_option autoImplicit false

namespace PNP.Qadri16QrTournamentTheorem

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16CompositionalCore
open PNP.Qadri16ConsensusReductionCore

/-! ## Section 1: Algorithm 1 — `(r + 2)`-Consensus from `Q_r` and Registers -/

section Alg1Consensus

/-- Object array for Algorithm 1 solving `(r + 2)`-consensus over value type `Val`:
indices `0 .. r + 1` are SWMR registers (`registerObjSpec Val`) holding `Option Val`,
and index `r + 2` is the `qrObjSpec r (r + 2)` object. -/
def alg1Obj (r : ℕ) (Val : Type) (o : Fin ((r + 2) + 1)) : ObjSpec :=
  if _ : o.val < r + 2 then registerObjSpec Val else qrObjSpec r (r + 2)

/-- Object index of process `j`'s announce register in `alg1Obj r Val`. -/
def alg1AnnounceIdx {r : ℕ} (j : Fin (r + 2)) : Fin ((r + 2) + 1) :=
  Fin.castSucc j

/-- Object index of the shared `Q_r` object in `alg1Obj r Val`. -/
def alg1QrIdx (r : ℕ) : Fin ((r + 2) + 1) :=
  Fin.last (r + 2)

/-- Execution phase of a process in Algorithm 1 (`alg1Consensus`). -/
inductive Alg1Phase (r : ℕ) (Val : Type) where
  | writeVal
  | compete
  | clearAnnounce
  | query
  | readWinner (w : Fin (r + 2))
  | scan (j : Fin (r + 2))
  | decided (v : Val)
  deriving DecidableEq, Repr

/-- Local state of a process in Algorithm 1 (`alg1Consensus`), storing its initial
input value and current control phase. -/
structure Alg1State (r : ℕ) (Val : Type) where
  -- Initial proposal input of the process.
  myVal : Val
  -- Current execution phase.
  phase : Alg1Phase r Val
  deriving DecidableEq, Repr

private theorem alg1Obj_eq_of_lt (r : ℕ) (Val : Type) {o : Fin ((r + 2) + 1)}
    (h : o.val < r + 2) : alg1Obj r Val o = registerObjSpec Val := by
  dsimp only [alg1Obj]
  exact dite_eq_left_of_eq_true (eq_true h)

private theorem alg1Obj_eq_of_ge (r : ℕ) (Val : Type) {o : Fin ((r + 2) + 1)}
    (h : ¬ o.val < r + 2) : alg1Obj r Val o = qrObjSpec r (r + 2) := by
  dsimp only [alg1Obj]
  exact dite_eq_right_of_eq_false (eq_false h)

private theorem alg1Obj_ann_eq (r : ℕ) (Val : Type) (j : Fin (r + 2)) :
    alg1Obj r Val (alg1AnnounceIdx j) = registerObjSpec Val :=
  alg1Obj_eq_of_lt r Val j.isLt

private theorem alg1Obj_qr_eq (r : ℕ) (Val : Type) :
    alg1Obj r Val (alg1QrIdx r) = qrObjSpec r (r + 2) :=
  alg1Obj_eq_of_ge r Val (by simp [alg1QrIdx])

private theorem cast_cast_cancel {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : β) :
    cast h₁ (cast h₂ x) = x := by
  subst h₁; rfl

private theorem cast_eq_of_eq {α β : Type} (h₁ h₂ : α = β) (x : α) :
    cast h₁ x = cast h₂ x := rfl

private theorem cast_eq_init {A B : ObjSpec} (h : A = B) (hDom : A.Dom = B.Dom) :
    cast hDom A.init = B.init := by
  subst h; rfl

private def alg1ReadAnn {r : ℕ} {Val : Type} {o : Fin ((r + 2) + 1)}
    (resp : (alg1Obj r Val o).Resp) : Option Val :=
  if h : o.val < r + 2 then
    cast (congrArg ObjSpec.Resp (alg1Obj_eq_of_lt r Val h)) resp
  else
    none

private def alg1ReadQr {r : ℕ} {Val : Type} {o : Fin ((r + 2) + 1)}
    (resp : (alg1Obj r Val o).Resp) : QrResp (r + 2) :=
  if h : o.val < r + 2 then
    .compete false
  else
    cast (congrArg ObjSpec.Resp (alg1Obj_eq_of_ge r Val h)) resp

/-- Algorithm 1 (`(r + 2)`-consensus from a `Q_r` object and `r + 2` registers over
arbitrary proposal type `Val`, using `Option Val` `none` as `⊥`). -/
def alg1Consensus (r : ℕ) (Val : Type) :
    DetAlgo (r + 2) ((r + 2) + 1) (alg1Obj r Val) Val Val where
  State := Alg1State r Val
  initState := fun _ v => ⟨v, .writeVal⟩
  decided := fun st =>
    match st.phase with
    | .decided v => some v
    | _ => none
  nextAct := fun p st =>
    match st.phase with
    | .writeVal =>
      let idx := alg1AnnounceIdx p
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val p).symm)
        (RegOp.write (some st.myVal))⟩
    | .compete =>
      let idx := alg1QrIdx r
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm)
        (QrOp.compete p)⟩
    | .clearAnnounce =>
      let idx := alg1AnnounceIdx p
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val p).symm)
        (RegOp.write none)⟩
    | .query =>
      let idx := alg1QrIdx r
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm)
        QrOp.query⟩
    | .readWinner w =>
      let idx := alg1AnnounceIdx w
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val w).symm)
        RegOp.read⟩
    | .scan j =>
      let idx := alg1AnnounceIdx j
      some ⟨idx, cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm)
        RegOp.read⟩
    | .decided _ => none
  stepLocal := fun _ st => st
  stepObj := fun _ st o resp =>
    match st.phase with
    | .writeVal => ⟨st.myVal, .compete⟩
    | .compete =>
      match alg1ReadQr resp with
      | .compete true => ⟨st.myVal, .decided st.myVal⟩
      | .compete false => ⟨st.myVal, .clearAnnounce⟩
      | .query _ => ⟨st.myVal, .clearAnnounce⟩
    | .clearAnnounce => ⟨st.myVal, .query⟩
    | .query =>
      match alg1ReadQr resp with
      | .query (some w) => ⟨st.myVal, .readWinner w⟩
      | .query none => ⟨st.myVal, .scan ⟨0, Nat.zero_lt_succ _⟩⟩
      | .compete _ => ⟨st.myVal, .decided st.myVal⟩
    | .readWinner _ =>
      match alg1ReadAnn resp with
      | some v => ⟨st.myVal, .decided v⟩
      | none => ⟨st.myVal, .decided st.myVal⟩
    | .scan j =>
      match alg1ReadAnn resp with
      | some v => ⟨st.myVal, .decided v⟩
      | none =>
        if hj : j.val + 1 < r + 2 then
          ⟨st.myVal, .scan ⟨j.val + 1, hj⟩⟩
        else
          ⟨st.myVal, .decided st.myVal⟩
    | .decided v => ⟨st.myVal, .decided v⟩
  stepLocal_decided_mono := fun _ st v h => by
    cases hph : st.phase <;> simp [hph] at h ⊢
    exact h
  stepObj_decided_mono := fun _ st o resp v h => by
    cases hph : st.phase <;> simp [hph] at h ⊢
    exact h

private def alg1AnnVal {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) (j : Fin (r + 2)) : Option Val :=
  cast (congrArg ObjSpec.Dom (alg1Obj_ann_eq r Val j))
    (C.objVal (alg1AnnounceIdx j))

private def alg1QrVal {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) : QrState (r + 2) :=
  cast (congrArg ObjSpec.Dom (alg1Obj_qr_eq r Val))
    (C.objVal (alg1QrIdx r))

private theorem alg1ReadAnn_eq {r : ℕ} {Val : Type} (j : Fin (r + 2)) (x : Option Val)
    (hcast : (registerObjSpec Val).Resp = (alg1Obj r Val (alg1AnnounceIdx j)).Resp) :
    alg1ReadAnn (r := r) (Val := Val) (o := alg1AnnounceIdx j) (cast hcast x) = x := by
  have hj : (alg1AnnounceIdx j).val < r + 2 := j.isLt
  dsimp only [alg1ReadAnn]
  rw [dite_eq_left_of_eq_true (eq_true hj)]
  exact cast_cast_cancel _ hcast x

private theorem alg1ReadQr_eq {r : ℕ} {Val : Type} (x : QrResp (r + 2))
    (hcast : (qrObjSpec r (r + 2)).Resp = (alg1Obj r Val (alg1QrIdx r)).Resp) :
    alg1ReadQr (r := r) (Val := Val) (o := alg1QrIdx r) (cast hcast x) = x := by
  have hlt : ¬ (alg1QrIdx r).val < r + 2 := by simp [alg1QrIdx]
  dsimp only [alg1ReadQr]
  rw [dite_eq_right_of_eq_false (eq_false hlt)]
  exact cast_cast_cancel _ hcast x

private theorem alg1_ann_spec_eq {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) (j : Fin (r + 2)) (op : RegOp Val) :
    let h := alg1Obj_ann_eq r Val j
    let resB := (alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
      (cast (congrArg ObjSpec.Op h.symm) op)
    let resA := (registerObjSpec Val).spec (alg1AnnVal C j) op
    cast (congrArg ObjSpec.Dom h) resB.1 = resA.1 ∧
    alg1ReadAnn (r := r) (Val := Val) (o := alg1AnnounceIdx j) resB.2 = resA.2 := by
  intro h resB resA
  have hcast := objSpec_cast_eq h.symm (C.objVal (alg1AnnounceIdx j)) (alg1AnnVal C j) rfl op
  rcases hcast with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have h1' : resB.1 = cast (congrArg ObjSpec.Dom h.symm) resA.1 := h1
    rw [h1']; exact cast_cast_cancel _ _ resA.1
  · have h2' : resB.2 = cast (congrArg ObjSpec.Resp h.symm) resA.2 := h2
    rw [h2']; exact alg1ReadAnn_eq j resA.2 _

private theorem alg1_qr_spec_eq {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) (op : QrOp (r + 2)) :
    let h := alg1Obj_qr_eq r Val
    let resB := (alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
      (cast (congrArg ObjSpec.Op h.symm) op)
    let resA := (qrObjSpec r (r + 2)).spec (alg1QrVal C) op
    cast (congrArg ObjSpec.Dom h) resB.1 = resA.1 ∧
    alg1ReadQr (r := r) (Val := Val) (o := alg1QrIdx r) resB.2 = resA.2 := by
  intro h resB resA
  have hcast := objSpec_cast_eq h.symm (C.objVal (alg1QrIdx r)) (alg1QrVal C) rfl op
  rcases hcast with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · have h1' : resB.1 = cast (congrArg ObjSpec.Dom h.symm) resA.1 := h1
    rw [h1']; exact cast_cast_cancel _ _ resA.1
  · have h2' : resB.2 = cast (congrArg ObjSpec.Resp h.symm) resA.2 := h2
    rw [h2']; exact alg1ReadQr_eq resA.2 _

private structure Alg1Inv {r : ℕ} {Val : Type} (inp : Fin (r + 2) → Val)
    (C : DetConfig (alg1Consensus r Val)) : Prop where
  myVal_eq : ∀ p, (C.procState p).myVal = inp p
  ann_dom : ∀ p, alg1AnnVal C p = none ∨ alg1AnnVal C p = some (inp p)
  ann_compete : ∀ p, (C.procState p).phase = .compete → alg1AnnVal C p = some (inp p)
  ann_cleared : ∀ p, (match (C.procState p).phase with
    | .query | .readWinner _ | .scan _ => True | _ => False) → alg1AnnVal C p = none
  winner_none : (alg1QrVal C).winner = none →
    (alg1QrVal C).queriesUsed = 0 ∧
    ∀ p, match (C.procState p).phase with
      | .writeVal | .compete => True
      | _ => False
  winner_some : ∀ w, (alg1QrVal C).winner = some w →
    (C.procState w).phase = .decided (inp w) ∧
    alg1AnnVal C w = some (inp w) ∧
    (alg1QrVal C).queriesUsed ≤ r ∧
    (∀ p v, (C.procState p).phase = .decided v → v = inp w) ∧
    (∀ p w', (C.procState p).phase = .readWinner w' → w' = w) ∧
    (∀ p j, (C.procState p).phase = .scan j →
      (alg1QrVal C).queriesUsed = r ∧
      j.val ≤ w.val ∧
      ∀ q, q ≠ w → alg1AnnVal C q = none ∧
        match (C.procState q).phase with
        | .writeVal | .compete | .clearAnnounce => False
        | _ => True) ∧
    (∃ queriers : Finset (Fin (r + 2)),
      queriers.card = (alg1QrVal C).queriesUsed ∧
      w ∉ queriers ∧
      ∀ q ∈ queriers,
        alg1AnnVal C q = none ∧
        match (C.procState q).phase with
        | .readWinner _ | .decided _ => True
        | _ => False)

private theorem alg1Inv_init {r : ℕ} {Val : Type} (inp : Fin (r + 2) → Val) :
    Alg1Inv inp ((alg1Consensus r Val).initConfig inp) where
  myVal_eq := fun _ => rfl
  ann_dom := fun p => Or.inl (by
    dsimp [alg1AnnVal, DetAlgo.initConfig, alg1Consensus]
    exact cast_eq_init (alg1Obj_ann_eq r Val p) _)
  ann_compete := fun _ h => by cases h
  ann_cleared := fun _ h => by cases h
  winner_none := fun _ => ⟨by
    have hi : alg1QrVal ((alg1Consensus r Val).initConfig inp) = (qrObjSpec r (r + 2)).init := by
      dsimp [alg1QrVal, DetAlgo.initConfig, alg1Consensus]
      exact cast_eq_init (alg1Obj_qr_eq r Val) _
    rw [hi]; rfl, fun _ => trivial⟩
  winner_some := fun w hw => by
    have hi : alg1QrVal ((alg1Consensus r Val).initConfig inp) = (qrObjSpec r (r + 2)).init :=
      cast_eq_init (alg1Obj_qr_eq r Val) _
    rw [hi] at hw; cases hw

private theorem alg1_update_ann_eq {r : ℕ} {Val : Type} (C : DetConfig (alg1Consensus r Val))
    (ps : Fin (r + 2) → Alg1State r Val) (j q : Fin (r + 2))
    (dNew : (alg1Obj r Val (alg1AnnounceIdx j)).Dom) :
    alg1AnnVal
      { objVal := fun o' => if h : o' = alg1AnnounceIdx j then h ▸ dNew else C.objVal o'
        procState := ps } q =
      if q = j then cast (congrArg ObjSpec.Dom (alg1Obj_ann_eq r Val j)) dNew
      else alg1AnnVal C q := by
  dsimp only [alg1AnnVal]
  by_cases hqj : q = j
  · rcases hqj with rfl
    simp only [↓reduceIte, ↓reduceDIte]; rfl
  · have hne : alg1AnnounceIdx q ≠ alg1AnnounceIdx j := fun h => hqj (Fin.castSucc_inj.1 h)
    simp only [eq_false hqj, eq_false hne, ↓reduceIte, ↓reduceDIte]

private theorem alg1_update_ann_qr_eq {r : ℕ} {Val : Type} (C : DetConfig (alg1Consensus r Val))
    (ps : Fin (r + 2) → Alg1State r Val) (j : Fin (r + 2))
    (dNew : (alg1Obj r Val (alg1AnnounceIdx j)).Dom) :
    alg1QrVal
      { objVal := fun o' => if h : o' = alg1AnnounceIdx j then h ▸ dNew else C.objVal o'
        procState := ps } = alg1QrVal C := by
  have hne : alg1QrIdx r ≠ alg1AnnounceIdx j := by
    intro h; have h1 := congrArg Fin.val h
    simp [alg1QrIdx, alg1AnnounceIdx] at h1; exact Nat.ne_of_gt j.isLt h1
  dsimp only [alg1QrVal]
  rw [dite_eq_right_of_eq_false (eq_false hne)]

private theorem alg1_update_qr_ann_eq {r : ℕ} {Val : Type} (C : DetConfig (alg1Consensus r Val))
    (ps : Fin (r + 2) → Alg1State r Val) (q : Fin (r + 2))
    (dNew : (alg1Obj r Val (alg1QrIdx r)).Dom) :
    alg1AnnVal
      { objVal := fun o' => if h : o' = alg1QrIdx r then h ▸ dNew else C.objVal o'
        procState := ps } q = alg1AnnVal C q := by
  have hne : alg1AnnounceIdx q ≠ alg1QrIdx r := by
    intro h; have h1 := congrArg Fin.val h
    simp [alg1QrIdx, alg1AnnounceIdx] at h1; exact Nat.ne_of_lt q.isLt h1
  dsimp only [alg1AnnVal]
  rw [dite_eq_right_of_eq_false (eq_false hne)]

private theorem alg1_update_qr_eq {r : ℕ} {Val : Type} (C : DetConfig (alg1Consensus r Val))
    (ps : Fin (r + 2) → Alg1State r Val) (dNew : (alg1Obj r Val (alg1QrIdx r)).Dom) :
    alg1QrVal
      { objVal := fun o' => if h : o' = alg1QrIdx r then h ▸ dNew else C.objVal o'
        procState := ps } =
      cast (congrArg ObjSpec.Dom (alg1Obj_qr_eq r Val)) dNew := by
  dsimp only [alg1QrVal]
  rw [dite_eq_left_of_eq_true (eq_true (rfl : alg1QrIdx r = alg1QrIdx r))]
  rfl

private theorem alg1_step_preserves_inv {r : ℕ} {Val : Type} (inp : Fin (r + 2) → Val)
    {C : DetConfig (alg1Consensus r Val)} (hinv : Alg1Inv inp C) (p : Fin (r + 2)) :
    Alg1Inv inp ((alg1Consensus r Val).step C p) := by
  have hmv := hinv.myVal_eq p
  cases hph : (C.procState p).phase with
  | decided v =>
    have hstep : (alg1Consensus r Val).step C p = C := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
    rw [hstep]; exact hinv
  | writeVal =>
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1AnnounceIdx p then
        h ▸ ((alg1Obj r Val (alg1AnnounceIdx p)).spec (C.objVal (alg1AnnounceIdx p))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val p).symm)
            (RegOp.write (some (C.procState p).myVal)))).1
      else C.objVal o'
    let ps := Function.update C.procState p ⟨(C.procState p).myVal, .compete⟩
    have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := ps } := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; rfl
    rw [hstep]
    have hsp := (alg1_ann_spec_eq C p (RegOp.write (some (C.procState p).myVal))).1
    have hann_new : ∀ q, alg1AnnVal { objVal := ov, procState := ps } q =
        if q = p then some (inp p) else alg1AnnVal C q := by
      intro q; dsimp only [ov]; rw [alg1_update_ann_eq C ps p q _]
      by_cases hqp : q = p
      · rcases hqp with rfl; simp only [↓reduceIte]; rw [hsp]; simp [registerObjSpec, hmv]
      · simp [hqp]
    have hqr_eq : alg1QrVal { objVal := ov, procState := ps } = alg1QrVal C :=
      alg1_update_ann_qr_eq C ps p _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; by_cases hqp : q = p <;> simp [ps, Function.update, hqp, hmv, hinv.myVal_eq]
    · intro q; rw [hann_new q]; by_cases hqp : q = p
      · rcases hqp with rfl; simp
      · simp [hqp, hinv.ann_dom q]
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; rw [hann_new q]; simp
      · simp [ps, Function.update, hqp] at hq
        rw [hann_new q, ite_eq_right (fun h => absurd h hqp)]; exact hinv.ann_compete q hq
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; simp [ps, Function.update] at hq
      · simp [ps, Function.update, hqp] at hq
        rw [hann_new q, ite_eq_right (fun h => absurd h hqp)]; exact hinv.ann_cleared q hq
    · intro hwn; rw [hqr_eq] at hwn ⊢
      obtain ⟨hqz, hphall⟩ := hinv.winner_none hwn
      refine ⟨hqz, fun q => ?_⟩
      by_cases hqp : q = p
      · rcases hqp with rfl; simp [ps, Function.update]
      · simp [ps, Function.update, hqp]; exact hphall q
    · intro w hw; rw [hqr_eq] at hw ⊢
      obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
        hinv.winner_some w hw
      have hp_ne_w : p ≠ w := by rintro rfl; rw [hph] at hwph; cases hwph
      have hp_not_q : p ∉ queriers := fun hmem => by
        have := (hqmem p hmem).2; rw [hph] at this; exact this
      refine ⟨?_, ?_, hqu, ?_, ?_, ?_, queriers, hcard, hwnot, ?_⟩
      · simp [ps, Function.update, Ne.symm hp_ne_w]; exact hwph
      · rw [hann_new w, ite_eq_right (fun h => absurd h (Ne.symm hp_ne_w))]; exact hwann
      · intro q v hqv; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqv
        · simp [ps, Function.update, hqp] at hqv; exact hdec q v hqv
      · intro q w' hqw; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqw
        · simp [ps, Function.update, hqp] at hqw; exact hrw q w' hqw
      · intro q j hqj; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqj
        · simp [ps, Function.update, hqp] at hqj
          have hfalse := ((hsc q j hqj).2.2 p hp_ne_w).2
          rw [hph] at hfalse; exact False.elim hfalse
      · intro q hq
        have hqn : q ≠ p := fun h => hp_not_q (h ▸ hq)
        obtain ⟨haq, hphq⟩ := hqmem q hq
        refine ⟨by rw [hann_new q, ite_eq_right (fun h => absurd h hqn)]; exact haq, ?_⟩
        simp [ps, Function.update, hqn]; exact hphq
  | compete =>
    have hres := alg1_qr_spec_eq C (QrOp.compete p)
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1QrIdx r then
        h ▸ ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) (QrOp.compete p))).1
      else C.objVal o'
    let psWin := Function.update C.procState p ⟨(C.procState p).myVal, .decided (C.procState p).myVal⟩
    let psLose := Function.update C.procState p ⟨(C.procState p).myVal, .clearAnnounce⟩
    have hann_new : ∀ (ps' : Fin (r + 2) → Alg1State r Val) (q : Fin (r + 2)),
        alg1AnnVal { objVal := ov, procState := ps' } q = alg1AnnVal C q :=
      fun ps' q => alg1_update_qr_ann_eq C ps' q _
    have hqr_new : ∀ (ps' : Fin (r + 2) → Alg1State r Val),
        alg1QrVal { objVal := ov, procState := ps' } =
          ((qrObjSpec r (r + 2)).spec (alg1QrVal C) (QrOp.compete p)).1 :=
      fun ps' => by dsimp only [ov]; rw [alg1_update_qr_eq C ps' _]; exact hres.1
    cases hwin : (alg1QrVal C).winner with
    | none =>
      obtain ⟨hqz, hphall⟩ := hinv.winner_none hwin
      have hspec1 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) (QrOp.compete p)).1 =
          ⟨some p, 0⟩ := by simp [qrObjSpec, hwin, hqz]
      have hspec2 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) (QrOp.compete p)).2 =
          .compete true := by simp [qrObjSpec, hwin]
      have hr2 : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm)
            (QrOp.compete p))).2 = .compete true := by rw [hres.2, hspec2]
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := psWin } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
      rw [hstep]
      have hqr_eq : alg1QrVal { objVal := ov, procState := psWin } = ⟨some p, 0⟩ :=
        (hqr_new psWin).trans hspec1
      have hp_ann := hinv.ann_compete p hph
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [psWin, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new psWin q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psWin, Function.update] at hq
        · simp [psWin, Function.update, hqp] at hq
          rw [hann_new psWin q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psWin, Function.update] at hq
        · simp [psWin, Function.update, hqp] at hq
          have hpq := hphall q
          cases hqph : (C.procState q).phase <;> rw [hqph] at hpq hq <;> cases hpq <;> cases hq
      · intro hwn; rw [hqr_eq] at hwn; cases hwn
      · intro w hw; rw [hqr_eq] at hw
        have hwp : w = p := (Option.some.inj hw).symm
        rw [hwp]
        refine ⟨by simp [psWin, Function.update, hmv], by rw [hann_new psWin p]; exact hp_ann,
          by rw [hqr_eq]; simp, ?_, ?_, ?_, ∅, by rw [hqr_eq]; simp, by simp,
          fun q hq => by cases hq⟩
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psWin, Function.update] at hqv; rw [← hqv, hmv]
          · simp [psWin, Function.update, hqp] at hqv
            have hpq := hphall q; rw [hqv] at hpq; cases hpq
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psWin, Function.update] at hqw
          · simp [psWin, Function.update, hqp] at hqw
            have hpq := hphall q; rw [hqw] at hpq; cases hpq
        · intro q j hqj; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psWin, Function.update] at hqj
          · simp [psWin, Function.update, hqp] at hqj
            have hpq := hphall q; rw [hqj] at hpq; cases hpq
    | some w0 =>
      have hspec1 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) (QrOp.compete p)).1 =
          alg1QrVal C := by simp [qrObjSpec, hwin]
      have hspec2 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) (QrOp.compete p)).2 =
          .compete false := by simp [qrObjSpec, hwin]
      have hr2 : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm)
            (QrOp.compete p))).2 = .compete false := by rw [hres.2, hspec2]
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := psLose } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
      rw [hstep]
      have hqr_eq : alg1QrVal { objVal := ov, procState := psLose } = alg1QrVal C :=
        (hqr_new psLose).trans hspec1
      obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
        hinv.winner_some w0 hwin
      have hp_ne_w0 : p ≠ w0 := by rintro rfl; rw [hph] at hwph; cases hwph
      have hp_not_q : p ∉ queriers := fun hmem => by
        have := (hqmem p hmem).2; rw [hph] at this; exact this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [psLose, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new psLose q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psLose, Function.update] at hq
        · simp [psLose, Function.update, hqp] at hq
          rw [hann_new psLose q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psLose, Function.update] at hq
        · simp [psLose, Function.update, hqp] at hq
          rw [hann_new psLose q]; exact hinv.ann_cleared q hq
      · intro hwn; rw [hqr_eq, hwin] at hwn; cases hwn
      · intro w hw; rw [hqr_eq, hwin] at hw
        have hww0 : w = w0 := (Option.some.inj hw).symm
        rw [hww0]
        refine ⟨?_, ?_, by rw [hqr_eq]; exact hqu, ?_, ?_, ?_, queriers,
          by rw [hqr_eq]; exact hcard, hwnot, ?_⟩
        · simp [psLose, Function.update, Ne.symm hp_ne_w0]; exact hwph
        · rw [hann_new psLose w0]; exact hwann
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psLose, Function.update] at hqv
          · simp [psLose, Function.update, hqp] at hqv; exact hdec q v hqv
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psLose, Function.update] at hqw
          · simp [psLose, Function.update, hqp] at hqw; exact hrw q w' hqw
        · intro q j hqj; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psLose, Function.update] at hqj
          · simp [psLose, Function.update, hqp] at hqj
            have hfalse := ((hsc q j hqj).2.2 p hp_ne_w0).2
            rw [hph] at hfalse; exact False.elim hfalse
        · intro q hq
          have hqn : q ≠ p := fun h => hp_not_q (h ▸ hq)
          obtain ⟨haq, hphq⟩ := hqmem q hq
          refine ⟨by rw [hann_new psLose q]; exact haq, ?_⟩
          simp [psLose, Function.update, hqn]; exact hphq
  | clearAnnounce =>
    have hwin : ∃ w0, (alg1QrVal C).winner = some w0 := by
      cases hw : (alg1QrVal C).winner with
      | none =>
        have hpq := (hinv.winner_none hw).2 p; rw [hph] at hpq; exact False.elim hpq
      | some w0 => exact ⟨w0, rfl⟩
    rcases hwin with ⟨w0, hw0⟩
    obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
      hinv.winner_some w0 hw0
    have hp_ne_w0 : p ≠ w0 := by rintro rfl; rw [hph] at hwph; cases hwph
    have hp_not_q : p ∉ queriers := fun hmem => by
      have := (hqmem p hmem).2; rw [hph] at this; exact this
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1AnnounceIdx p then
        h ▸ ((alg1Obj r Val (alg1AnnounceIdx p)).spec (C.objVal (alg1AnnounceIdx p))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val p).symm) (RegOp.write none))).1
      else C.objVal o'
    let ps := Function.update C.procState p ⟨(C.procState p).myVal, .query⟩
    have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := ps } := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; rfl
    rw [hstep]
    have hsp := (alg1_ann_spec_eq C p (RegOp.write none)).1
    have hann_new : ∀ q, alg1AnnVal { objVal := ov, procState := ps } q =
        if q = p then none else alg1AnnVal C q := by
      intro q; dsimp only [ov]; rw [alg1_update_ann_eq C ps p q _]
      by_cases hqp : q = p
      · rcases hqp with rfl; simp only [↓reduceIte]; rw [hsp]; simp [registerObjSpec]
      · simp [hqp]
    have hqr_eq : alg1QrVal { objVal := ov, procState := ps } = alg1QrVal C :=
      alg1_update_ann_qr_eq C ps p _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; by_cases hqp : q = p <;> simp [ps, Function.update, hqp, hmv, hinv.myVal_eq]
    · intro q; rw [hann_new q]; by_cases hqp : q = p
      · rcases hqp with rfl; simp
      · simp [hqp, hinv.ann_dom q]
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; simp [ps, Function.update] at hq
      · simp [ps, Function.update, hqp] at hq
        rw [hann_new q, ite_eq_right (fun h => absurd h hqp)]; exact hinv.ann_compete q hq
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; rw [hann_new q]; simp
      · simp [ps, Function.update, hqp] at hq
        rw [hann_new q, ite_eq_right (fun h => absurd h hqp)]; exact hinv.ann_cleared q hq
    · intro hwn; rw [hqr_eq, hw0] at hwn; cases hwn
    · intro w hw; rw [hqr_eq, hw0] at hw
      have hww0 : w = w0 := (Option.some.inj hw).symm
      rw [hww0]
      refine ⟨?_, ?_, by rw [hqr_eq]; exact hqu, ?_, ?_, ?_, queriers,
        by rw [hqr_eq]; exact hcard, hwnot, ?_⟩
      · simp [ps, Function.update, Ne.symm hp_ne_w0]; exact hwph
      · rw [hann_new w0, ite_eq_right (fun h => absurd h (Ne.symm hp_ne_w0))]; exact hwann
      · intro q v hqv; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqv
        · simp [ps, Function.update, hqp] at hqv; exact hdec q v hqv
      · intro q w' hqw; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqw
        · simp [ps, Function.update, hqp] at hqw; exact hrw q w' hqw
      · intro q j hqj; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqj
        · simp [ps, Function.update, hqp] at hqj
          have hfalse := ((hsc q j hqj).2.2 p hp_ne_w0).2
          rw [hph] at hfalse; exact False.elim hfalse
      · intro q hq
        have hqn : q ≠ p := fun h => hp_not_q (h ▸ hq)
        obtain ⟨haq, hphq⟩ := hqmem q hq
        refine ⟨by rw [hann_new q, ite_eq_right (fun h => absurd h hqn)]; exact haq, ?_⟩
        simp [ps, Function.update, hqn]; exact hphq
  | query =>
    have hwin : ∃ w0, (alg1QrVal C).winner = some w0 := by
      cases hw : (alg1QrVal C).winner with
      | none =>
        have hpq := (hinv.winner_none hw).2 p; rw [hph] at hpq; exact False.elim hpq
      | some w0 => exact ⟨w0, rfl⟩
    rcases hwin with ⟨w0, hw0⟩
    obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
      hinv.winner_some w0 hw0
    have hp_ne_w0 : p ≠ w0 := by rintro rfl; rw [hph] at hwph; cases hwph
    have hp_not_q : p ∉ queriers := fun hmem => by
      have := (hqmem p hmem).2; rw [hph] at this; exact this
    have hp_ann : alg1AnnVal C p = none := hinv.ann_cleared p (by rw [hph]; trivial)
    have hres := alg1_qr_spec_eq C QrOp.query
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1QrIdx r then
        h ▸ ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) QrOp.query)).1
      else C.objVal o'
    let psSome := Function.update C.procState p ⟨(C.procState p).myVal, .readWinner w0⟩
    let psNone := Function.update C.procState p
      ⟨(C.procState p).myVal, .scan ⟨0, Nat.zero_lt_succ _⟩⟩
    have hann_new : ∀ (ps' : Fin (r + 2) → Alg1State r Val) (q : Fin (r + 2)),
        alg1AnnVal { objVal := ov, procState := ps' } q = alg1AnnVal C q :=
      fun ps' q => alg1_update_qr_ann_eq C ps' q _
    have hqr_new : ∀ (ps' : Fin (r + 2) → Alg1State r Val),
        alg1QrVal { objVal := ov, procState := ps' } =
          ((qrObjSpec r (r + 2)).spec (alg1QrVal C) QrOp.query).1 :=
      fun ps' => by dsimp only [ov]; rw [alg1_update_qr_eq C ps' _]; exact hres.1
    by_cases hlt : (alg1QrVal C).queriesUsed < r
    · have hspec1 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) QrOp.query).1 =
          ⟨some w0, (alg1QrVal C).queriesUsed + 1⟩ := by simp [qrObjSpec, hw0, hlt]
      have hspec2 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) QrOp.query).2 =
          .query (some w0) := by simp [qrObjSpec, hw0, hlt]
      have hr2 : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) QrOp.query)).2 =
          .query (some w0) := by rw [hres.2, hspec2]
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := psSome } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
      rw [hstep]
      have hqr_eq : alg1QrVal { objVal := ov, procState := psSome } =
          ⟨some w0, (alg1QrVal C).queriesUsed + 1⟩ := (hqr_new psSome).trans hspec1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [psSome, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new psSome q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psSome, Function.update] at hq
        · simp [psSome, Function.update, hqp] at hq
          rw [hann_new psSome q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; rw [hann_new psSome q]; exact hp_ann
        · simp [psSome, Function.update, hqp] at hq
          rw [hann_new psSome q]; exact hinv.ann_cleared q hq
      · intro hwn; rw [hqr_eq] at hwn; cases hwn
      · intro w hw; rw [hqr_eq] at hw
        have hww0 : w = w0 := (Option.some.inj hw).symm
        rw [hww0]
        refine ⟨?_, ?_, by rw [hqr_eq]; dsimp only; omega, ?_, ?_, ?_, insert p queriers,
          ?_, ?_, ?_⟩
        · simp [psSome, Function.update, Ne.symm hp_ne_w0]; exact hwph
        · rw [hann_new psSome w0]; exact hwann
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psSome, Function.update] at hqv
          · simp [psSome, Function.update, hqp] at hqv; exact hdec q v hqv
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psSome, Function.update] at hqw; exact hqw.symm
          · simp [psSome, Function.update, hqp] at hqw; exact hrw q w' hqw
        · intro q j hqj; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psSome, Function.update] at hqj
          · simp [psSome, Function.update, hqp] at hqj
            have heqr := (hsc q j hqj).1; rw [hqr_eq]; dsimp only; omega
        · rw [hqr_eq, Finset.card_insert_of_notMem hp_not_q, hcard]
        · simp [Ne.symm hp_ne_w0, hwnot]
        · intro q hq; rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨by rw [hann_new psSome q]; exact hp_ann, by simp [psSome, Function.update]⟩
          · have hqn : q ≠ p := fun h => hp_not_q (h ▸ hq)
            obtain ⟨haq, hphq⟩ := hqmem q hq
            refine ⟨by rw [hann_new psSome q]; exact haq, ?_⟩
            simp [psSome, Function.update, hqn]; exact hphq
    · have hqr_r : (alg1QrVal C).queriesUsed = r := by omega
      have hspec1 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) QrOp.query).1 =
          alg1QrVal C := by simp [qrObjSpec, hw0, hlt]
      have hspec2 : ((qrObjSpec r (r + 2)).spec (alg1QrVal C) QrOp.query).2 =
          .query none := by simp [qrObjSpec, hw0, hlt]
      have hr2 : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) QrOp.query)).2 =
          .query none := by rw [hres.2, hspec2]
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := psNone } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
      rw [hstep]
      have hqr_eq : alg1QrVal { objVal := ov, procState := psNone } = alg1QrVal C :=
        (hqr_new psNone).trans hspec1
      have hall_cov : ∀ q : Fin (r + 2), q ≠ w0 →
          alg1AnnVal { objVal := ov, procState := psNone } q = none ∧
          match (psNone q).phase with
          | .writeVal | .compete | .clearAnnounce => False
          | _ => True := by
        let S : Finset (Fin (r + 2)) := insert w0 (insert p queriers)
        have hw_notin : w0 ∉ insert p queriers := by simp [Ne.symm hp_ne_w0, hwnot]
        have hScard : S.card = (Finset.univ : Finset (Fin (r + 2))).card := by
          rw [Finset.card_insert_of_notMem hw_notin, Finset.card_insert_of_notMem hp_not_q,
            hcard, hqr_r, Finset.card_univ, Fintype.card_fin]
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
        intro q hqw
        have hqmem_S : q ∈ S := by rw [hSuniv]; exact Finset.mem_univ q
        rcases Finset.mem_insert.1 hqmem_S with rfl | hqmem_pq
        · exact False.elim (hqw rfl)
        · rcases Finset.mem_insert.1 hqmem_pq with rfl | hqmem_qr
          · exact ⟨by rw [hann_new psNone q]; exact hp_ann, by simp [psNone, Function.update]⟩
          · have hqn : q ≠ p := fun h => hp_not_q (h ▸ hqmem_qr)
            obtain ⟨haq, hphq⟩ := hqmem q hqmem_qr
            refine ⟨by rw [hann_new psNone q]; exact haq, ?_⟩
            dsimp only [psNone]; erw [Function.update_of_ne hqn]
            revert hphq; cases (C.procState q).phase <;> intro hphq <;>
              first | exact hphq | cases hphq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [psNone, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new psNone q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [psNone, Function.update] at hq
        · simp [psNone, Function.update, hqp] at hq
          rw [hann_new psNone q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; rw [hann_new psNone q]; exact hp_ann
        · simp [psNone, Function.update, hqp] at hq
          rw [hann_new psNone q]; exact hinv.ann_cleared q hq
      · intro hwn; rw [hqr_eq, hw0] at hwn; cases hwn
      · intro w hw; rw [hqr_eq, hw0] at hw
        have hww0 : w = w0 := (Option.some.inj hw).symm
        rw [hww0]
        refine ⟨?_, ?_, by rw [hqr_eq]; exact hqu, ?_, ?_, ?_, queriers,
          by rw [hqr_eq]; exact hcard, hwnot, ?_⟩
        · simp [psNone, Function.update, Ne.symm hp_ne_w0]; exact hwph
        · rw [hann_new psNone w0]; exact hwann
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psNone, Function.update] at hqv
          · simp [psNone, Function.update, hqp] at hqv; exact hdec q v hqv
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psNone, Function.update] at hqw
          · simp [psNone, Function.update, hqp] at hqw; exact hrw q w' hqw
        · intro q j hqj; by_cases hqp : q = p
          · rcases hqp with rfl; simp [psNone, Function.update] at hqj; cases hqj
            exact ⟨by rw [hqr_eq]; exact hqr_r, Nat.zero_le _, hall_cov⟩
          · simp [psNone, Function.update, hqp] at hqj
            exact ⟨by rw [hqr_eq]; exact (hsc q j hqj).1, (hsc q j hqj).2.1, hall_cov⟩
        · intro q hq
          have hqn : q ≠ p := fun h => hp_not_q (h ▸ hq)
          obtain ⟨haq, hphq⟩ := hqmem q hq
          refine ⟨by rw [hann_new psNone q]; exact haq, ?_⟩
          simp [psNone, Function.update, hqn]; exact hphq
  | readWinner w' =>
    have hwin : ∃ w0, (alg1QrVal C).winner = some w0 := by
      cases hw : (alg1QrVal C).winner with
      | none =>
        have hpq := (hinv.winner_none hw).2 p; rw [hph] at hpq; exact False.elim hpq
      | some w0 => exact ⟨w0, rfl⟩
    rcases hwin with ⟨w0, hw0⟩
    obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
      hinv.winner_some w0 hw0
    have hw'eq : w' = w0 := hrw p w' hph
    rcases hw'eq with rfl
    have hp_ne_w0 : p ≠ w' := by rintro rfl; rw [hph] at hwph; cases hwph
    have hres := alg1_ann_spec_eq C w' RegOp.read
    have hspec1 : ((registerObjSpec Val).spec (alg1AnnVal C w') RegOp.read).1 =
        alg1AnnVal C w' := rfl
    have hspec2 : ((registerObjSpec Val).spec (alg1AnnVal C w') RegOp.read).2 =
        some (inp w') := by simp [registerObjSpec, hwann]
    have hr2 : alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx w')).spec (C.objVal (alg1AnnounceIdx w'))
        (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val w').symm) RegOp.read)).2 =
        some (inp w') := by rw [hres.2, hspec2]
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1AnnounceIdx w' then
        h ▸ ((alg1Obj r Val (alg1AnnounceIdx w')).spec (C.objVal (alg1AnnounceIdx w'))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val w').symm) RegOp.read)).1
      else C.objVal o'
    let ps := Function.update C.procState p ⟨(C.procState p).myVal, .decided (inp w')⟩
    have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := ps } := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
    rw [hstep]
    have hann_new : ∀ q, alg1AnnVal { objVal := ov, procState := ps } q = alg1AnnVal C q := by
      intro q; dsimp only [ov]; rw [alg1_update_ann_eq C ps w' q _]
      by_cases hqw : q = w'
      · rcases hqw with rfl; simp only [↓reduceIte]; rw [hres.1, hspec1]
      · simp [hqw]
    have hqr_eq : alg1QrVal { objVal := ov, procState := ps } = alg1QrVal C :=
      alg1_update_ann_qr_eq C ps w' _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q; by_cases hqp : q = p <;> simp [ps, Function.update, hqp, hmv, hinv.myVal_eq]
    · intro q; rw [hann_new q]; exact hinv.ann_dom q
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; simp [ps, Function.update] at hq
      · simp [ps, Function.update, hqp] at hq; rw [hann_new q]; exact hinv.ann_compete q hq
    · intro q hq; by_cases hqp : q = p
      · rcases hqp with rfl; simp [ps, Function.update] at hq
      · simp [ps, Function.update, hqp] at hq; rw [hann_new q]; exact hinv.ann_cleared q hq
    · intro hwn; rw [hqr_eq, hw0] at hwn; cases hwn
    · intro w hw; rw [hqr_eq, hw0] at hw
      have hww0 : w = w' := (Option.some.inj hw).symm
      rw [hww0]
      refine ⟨?_, ?_, by rw [hqr_eq]; exact hqu, ?_, ?_, ?_, queriers,
        by rw [hqr_eq]; exact hcard, hwnot, ?_⟩
      · simp [ps, Function.update, Ne.symm hp_ne_w0]; exact hwph
      · rw [hann_new w']; exact hwann
      · intro q v hqv; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqv; exact hqv.symm
        · simp [ps, Function.update, hqp] at hqv; exact hdec q v hqv
      · intro q w1 hqw; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqw
        · simp [ps, Function.update, hqp] at hqw; exact hrw q w1 hqw
      · intro q j hqj; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hqj
        · simp [ps, Function.update, hqp] at hqj
          obtain ⟨hqr, hjw, hallq⟩ := hsc q j hqj
          refine ⟨by rw [hqr_eq]; exact hqr, hjw, fun u hu => ?_⟩
          by_cases hup : u = p
          · rcases hup with rfl
            exact ⟨by rw [hann_new u]; exact (hallq u hu).1, by simp [ps, Function.update]⟩
          · dsimp only [ps]; erw [Function.update_of_ne hup]
            exact ⟨by rw [hann_new u]; exact (hallq u hu).1, (hallq u hu).2⟩
      · intro q hq
        obtain ⟨haq, hphq⟩ := hqmem q hq
        refine ⟨by rw [hann_new q]; exact haq, ?_⟩
        by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update]
        · simp [ps, Function.update, hqp]; exact hphq
  | scan j =>
    have hwin : ∃ w0, (alg1QrVal C).winner = some w0 := by
      cases hw : (alg1QrVal C).winner with
      | none =>
        have hpq := (hinv.winner_none hw).2 p; rw [hph] at hpq; exact False.elim hpq
      | some w0 => exact ⟨w0, rfl⟩
    rcases hwin with ⟨w0, hw0⟩
    obtain ⟨hwph, hwann, hqu, hdec, hrw, hsc, queriers, hcard, hwnot, hqmem⟩ :=
      hinv.winner_some w0 hw0
    obtain ⟨hqr_r, hjw, hallq⟩ := hsc p j hph
    have hp_ne_w0 : p ≠ w0 := by rintro rfl; rw [hph] at hwph; cases hwph
    have hres := alg1_ann_spec_eq C j RegOp.read
    have hspec1 : ((registerObjSpec Val).spec (alg1AnnVal C j) RegOp.read).1 =
        alg1AnnVal C j := rfl
    let ov : (o' : Fin ((r + 2) + 1)) → (alg1Obj r Val o').Dom := fun o' =>
      if h : o' = alg1AnnounceIdx j then
        h ▸ ((alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm) RegOp.read)).1
      else C.objVal o'
    have hann_new : ∀ (ps' : Fin (r + 2) → Alg1State r Val) (q : Fin (r + 2)),
        alg1AnnVal { objVal := ov, procState := ps' } q = alg1AnnVal C q := by
      intro ps' q; dsimp only [ov]; rw [alg1_update_ann_eq C ps' j q _]
      by_cases hqj : q = j
      · rcases hqj with rfl; simp only [↓reduceIte]; rw [hres.1, hspec1]
      · simp [hqj]
    have hqr_eq : ∀ (ps' : Fin (r + 2) → Alg1State r Val),
        alg1QrVal { objVal := ov, procState := ps' } = alg1QrVal C :=
      fun ps' => alg1_update_ann_qr_eq C ps' j _
    by_cases hjw0 : j = w0
    · rcases hjw0 with rfl
      have hspec2 : ((registerObjSpec Val).spec (alg1AnnVal C j) RegOp.read).2 =
          some (inp j) := by simp [registerObjSpec, hwann]
      have hr2 : alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm) RegOp.read)).2 =
          some (inp j) := by rw [hres.2, hspec2]
      let ps := Function.update C.procState p ⟨(C.procState p).myVal, .decided (inp j)⟩
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := ps } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp only [hr2]; rfl
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [ps, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new ps q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hq
        · simp [ps, Function.update, hqp] at hq; rw [hann_new ps q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hq
        · simp [ps, Function.update, hqp] at hq; rw [hann_new ps q]; exact hinv.ann_cleared q hq
      · intro hwn; rw [hqr_eq ps, hw0] at hwn; cases hwn
      · intro w hw; rw [hqr_eq ps, hw0] at hw
        have hww0 : w = j := (Option.some.inj hw).symm
        rw [hww0]
        refine ⟨?_, ?_, by rw [hqr_eq ps]; exact hqu, ?_, ?_, ?_, queriers,
          by rw [hqr_eq ps]; exact hcard, hwnot, ?_⟩
        · simp [ps, Function.update, Ne.symm hp_ne_w0]; exact hwph
        · rw [hann_new ps j]; exact hwann
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqv; exact hqv.symm
          · simp [ps, Function.update, hqp] at hqv; exact hdec q v hqv
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqw
          · simp [ps, Function.update, hqp] at hqw; exact hrw q w' hqw
        · intro q j' hqj; by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqj
          · simp [ps, Function.update, hqp] at hqj
            obtain ⟨hqr', hjw', hallq'⟩ := hsc q j' hqj
            refine ⟨by rw [hqr_eq ps]; exact hqr', hjw', fun u hu => ?_⟩
            by_cases hup : u = p
            · rcases hup with rfl
              exact ⟨by rw [hann_new ps u]; exact (hallq' u hu).1, by simp [ps, Function.update]⟩
            · dsimp only [ps]; erw [Function.update_of_ne hup]
              exact ⟨by rw [hann_new ps u]; exact (hallq' u hu).1, (hallq' u hu).2⟩
        · intro q hq
          obtain ⟨haq, hphq⟩ := hqmem q hq
          refine ⟨by rw [hann_new ps q]; exact haq, ?_⟩
          by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update]
          · simp [ps, Function.update, hqp]; exact hphq
    · have hj_lt_w0 : j.val < w0.val := by
        have hne : j.val ≠ w0.val := fun h => hjw0 (Fin.ext h)
        omega
      have hj1 : j.val + 1 < r + 2 := Nat.lt_of_le_of_lt hj_lt_w0 w0.isLt
      have hspec2 : ((registerObjSpec Val).spec (alg1AnnVal C j) RegOp.read).2 = none := by
        simp [registerObjSpec, (hallq j hjw0).1]
      have hr2 : alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm) RegOp.read)).2 = none := by
        rw [hres.2, hspec2]
      let ps := Function.update C.procState p
        ⟨(C.procState p).myVal, .scan ⟨j.val + 1, hj1⟩⟩
      have hstep : (alg1Consensus r Val).step C p = { objVal := ov, procState := ps } := by
        unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
        simp only [hr2, hj1, ↓reduceDIte]; rfl
      rw [hstep]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q; by_cases hqp : q = p <;> simp [ps, Function.update, hqp, hmv, hinv.myVal_eq]
      · intro q; rw [hann_new ps q]; exact hinv.ann_dom q
      · intro q hq; by_cases hqp : q = p
        · rcases hqp with rfl; simp [ps, Function.update] at hq
        · simp [ps, Function.update, hqp] at hq; rw [hann_new ps q]; exact hinv.ann_compete q hq
      · intro q hq; by_cases hqp : q = p
        · rw [hqp, hann_new ps p]; exact (hallq p hp_ne_w0).1
        · simp [ps, Function.update, hqp] at hq; rw [hann_new ps q]; exact hinv.ann_cleared q hq
      · intro hwn; rw [hqr_eq ps, hw0] at hwn; cases hwn
      · intro w hw; rw [hqr_eq ps, hw0] at hw
        have hww0 : w = w0 := (Option.some.inj hw).symm
        rw [hww0]
        refine ⟨?_, ?_, by rw [hqr_eq ps]; exact hqu, ?_, ?_, ?_, queriers,
          by rw [hqr_eq ps]; exact hcard, hwnot, ?_⟩
        · simp [ps, Function.update, Ne.symm hp_ne_w0]; exact hwph
        · rw [hann_new ps w0]; exact hwann
        · intro q v hqv; by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqv
          · simp [ps, Function.update, hqp] at hqv; exact hdec q v hqv
        · intro q w' hqw; by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqw
          · simp [ps, Function.update, hqp] at hqw; exact hrw q w' hqw
        · intro q j' hqj
          have hall_new : ∀ u, u ≠ w0 → alg1AnnVal { objVal := ov, procState := ps } u = none ∧
              match (ps u).phase with
              | .writeVal | .compete | .clearAnnounce => False
              | _ => True := by
            intro u hu; by_cases hup : u = p
            · rcases hup with rfl
              exact ⟨by rw [hann_new ps u]; exact (hallq u hu).1, by simp [ps, Function.update]⟩
            · dsimp only [ps]; erw [Function.update_of_ne hup]
              exact ⟨by rw [hann_new ps u]; exact (hallq u hu).1, (hallq u hu).2⟩
          by_cases hqp : q = p
          · rcases hqp with rfl; simp [ps, Function.update] at hqj; subst hqj
            exact ⟨by rw [hqr_eq ps]; exact hqr_r, hj_lt_w0, hall_new⟩
          · simp [ps, Function.update, hqp] at hqj
            exact ⟨by rw [hqr_eq ps]; exact (hsc q j' hqj).1, (hsc q j' hqj).2.1, hall_new⟩
        · intro q hq
          have hqn : q ≠ p := fun h => by
            have := (hqmem q hq).2; rw [h, hph] at this; exact this
          obtain ⟨haq, hphq⟩ := hqmem q hq
          refine ⟨by rw [hann_new ps q]; exact haq, ?_⟩
          simp [ps, Function.update, hqn]; exact hphq

private theorem alg1_exec_preserves_inv {r : ℕ} {Val : Type} (inp : Fin (r + 2) → Val)
    (α : List (Fin (r + 2))) :
    Alg1Inv inp ((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α) := by
  suffices ∀ (C : DetConfig (alg1Consensus r Val)) (β : List (Fin (r + 2))),
      Alg1Inv inp C → Alg1Inv inp ((alg1Consensus r Val).exec C β) by
    exact this _ α (alg1Inv_init inp)
  intro C β
  induction β generalizing C with
  | nil => intro h; exact h
  | cons p β ih => intro h; exact ih ((alg1Consensus r Val).step C p) (alg1_step_preserves_inv inp h p)

private def alg1Rank {r : ℕ} {Val : Type} : Alg1Phase r Val → ℕ
  | .writeVal => 0
  | .compete => 1
  | .clearAnnounce => 2
  | .query => 3
  | .readWinner _ => 4
  | .scan j => 4 + j.val
  | .decided _ => r + 6

private theorem alg1_decided_eq {r : ℕ} {Val : Type} (s : Alg1State r Val) :
    (alg1Consensus r Val).decided s =
      match s.phase with | .decided v => some v | _ => none := rfl

private theorem alg1_step_rank_lt {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) (p : Fin (r + 2))
    (hnd : (alg1Consensus r Val).decided (((alg1Consensus r Val).step C p).procState p) = none) :
    alg1Rank (C.procState p).phase < alg1Rank (((alg1Consensus r Val).step C p).procState p).phase ∧
    alg1Rank (((alg1Consensus r Val).step C p).procState p).phase ≤ r + 5 := by
  erw [alg1_decided_eq] at hnd
  cases hph : (C.procState p).phase with
  | decided v =>
    have h1 : (alg1Consensus r Val).decided (C.procState p) = some v := by
      erw [alg1_decided_eq]; rw [hph]
    have h2 := (alg1Consensus r Val).step_decided_mono C p h1
    erw [alg1_decided_eq] at h2
    rw [h2] at hnd; cases hnd
  | writeVal =>
    have hst : ((alg1Consensus r Val).step C p).procState p =
        ⟨(C.procState p).myVal, .compete⟩ := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp
    rw [hst]; dsimp [alg1Rank]; omega
  | compete =>
    have hst : (((alg1Consensus r Val).step C p).procState p).phase =
        match alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) (QrOp.compete p))).2 with
        | .compete true => .decided (C.procState p).myVal
        | .compete false => .clearAnnounce
        | .query _ => .clearAnnounce := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
      simp only [Function.update_self]
      cases alg1ReadQr _ with
      | compete b => cases b <;> rfl
      | query _ => rfl
    cases hr : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
        (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) (QrOp.compete p))).2 with
    | compete b =>
      cases b
      · rw [hst, hr]; dsimp [alg1Rank]; omega
      · rw [hst, hr] at hnd; cases hnd
    | query _ => rw [hst, hr]; dsimp [alg1Rank]; omega
  | clearAnnounce =>
    have hst : ((alg1Consensus r Val).step C p).procState p =
        ⟨(C.procState p).myVal, .query⟩ := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]; simp
    rw [hst]; dsimp [alg1Rank]; omega
  | query =>
    have hst : (((alg1Consensus r Val).step C p).procState p).phase =
        match alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
          (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) QrOp.query)).2 with
        | .query (some w) => .readWinner w
        | .query none => .scan ⟨0, Nat.zero_lt_succ _⟩
        | .compete _ => .decided (C.procState p).myVal := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
      simp only [Function.update_self]
      cases alg1ReadQr _ with
      | compete _ => rfl
      | query ow => cases ow <;> rfl
    cases hr : alg1ReadQr ((alg1Obj r Val (alg1QrIdx r)).spec (C.objVal (alg1QrIdx r))
        (cast (congrArg ObjSpec.Op (alg1Obj_qr_eq r Val).symm) QrOp.query)).2 with
    | compete _ => rw [hst, hr] at hnd; cases hnd
    | query ow =>
      cases ow
      · rw [hst, hr]; dsimp [alg1Rank]; omega
      · rw [hst, hr]; dsimp [alg1Rank]; omega
  | readWinner w =>
    have hst : (((alg1Consensus r Val).step C p).procState p).phase =
        match alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx w)).spec (C.objVal (alg1AnnounceIdx w))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val w).symm) RegOp.read)).2 with
        | some v => .decided v
        | none => .decided (C.procState p).myVal := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
      simp only [Function.update_self]
      cases alg1ReadAnn _ <;> rfl
    cases hr : alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx w)).spec (C.objVal (alg1AnnounceIdx w))
        (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val w).symm) RegOp.read)).2 with
    | some _ => rw [hst, hr] at hnd; cases hnd
    | none => rw [hst, hr] at hnd; cases hnd
  | scan j =>
    have hst : (((alg1Consensus r Val).step C p).procState p).phase =
        match alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
          (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm) RegOp.read)).2 with
        | some v => .decided v
        | none =>
          if hj : j.val + 1 < r + 2 then .scan ⟨j.val + 1, hj⟩
          else .decided (C.procState p).myVal := by
      unfold DetAlgo.step; dsimp [alg1Consensus]; rw [hph]
      simp only [Function.update_self]
      cases alg1ReadAnn _ with
      | some v => rfl
      | none => split_ifs <;> rfl
    cases hr : alg1ReadAnn ((alg1Obj r Val (alg1AnnounceIdx j)).spec (C.objVal (alg1AnnounceIdx j))
        (cast (congrArg ObjSpec.Op (alg1Obj_ann_eq r Val j).symm) RegOp.read)).2 with
    | some v => rw [hst, hr] at hnd; cases hnd
    | none =>
      by_cases hj : j.val + 1 < r + 2
      · have hst' : (((alg1Consensus r Val).step C p).procState p).phase = .scan ⟨j.val + 1, hj⟩ := by
          rw [hst, hr]; dsimp only; exact dite_eq_left_of_eq_true (eq_true hj)
        rw [hst']; dsimp [alg1Rank]; omega
      · rw [hst, hr] at hnd; dsimp only at hnd
        rw [dite_eq_right_of_eq_false (eq_false hj)] at hnd; cases hnd

private theorem alg1_count_bound {r : ℕ} {Val : Type}
    (C : DetConfig (alg1Consensus r Val)) (α : List (Fin (r + 2))) (p : Fin (r + 2))
    (hnd : (alg1Consensus r Val).decided (((alg1Consensus r Val).exec C α).procState p) = none) :
    α.count p + alg1Rank (C.procState p).phase ≤ r + 5 := by
  induction α generalizing C with
  | nil =>
    simp only [List.count_nil, Nat.zero_add, DetAlgo.exec_nil] at hnd ⊢
    erw [alg1_decided_eq] at hnd
    cases hph : (C.procState p).phase with
    | decided v => rw [hph] at hnd; cases hnd
    | writeVal => dsimp [alg1Rank]; omega
    | compete => dsimp [alg1Rank]; omega
    | clearAnnounce => dsimp [alg1Rank]; omega
    | query => dsimp [alg1Rank]; omega
    | readWinner _ => dsimp [alg1Rank]; omega
    | scan j => dsimp [alg1Rank]; have := j.isLt; omega
  | cons q α ih =>
    rw [DetAlgo.exec_cons] at hnd
    have hih := ih ((alg1Consensus r Val).step C q) hnd
    by_cases hqp : q = p
    · rcases hqp with rfl
      have hnd1 : (alg1Consensus r Val).decided (((alg1Consensus r Val).step C q).procState q) = none := by
        cases hd : (alg1Consensus r Val).decided (((alg1Consensus r Val).step C q).procState q) with
        | none => rfl
        | some v =>
          have hmono := (alg1Consensus r Val).exec_decided_mono ((alg1Consensus r Val).step C q) α hd
          rw [hmono] at hnd; cases hnd
      rw [List.count_cons_self]
      have hlt := (alg1_step_rank_lt C q hnd1).1
      omega
    · rw [List.count_cons_of_ne hqp]
      rw [(alg1Consensus r Val).step_procState_ne C q (Ne.symm hqp)] at hih
      exact hih

/-- **Observation 1 (Qadri 2016):** Algorithm 1 (`alg1Consensus r Val`) solves bounded
wait-free consensus among `r + 2` processes using a `Q_r` object and `r + 2` registers. -/
theorem obs1_alg1_solvesBoundedWaitFreeConsensus (r : ℕ) (Val : Type) :
    SolvesBoundedWaitFreeConsensus (alg1Consensus r Val) where
  agreement := by
    intro C hC p q u v hpu hqv
    rcases hC with ⟨inp, α, rfl⟩
    have hinv := alg1_exec_preserves_inv inp α
    erw [alg1_decided_eq] at hpu hqv
    cases hwin : (alg1QrVal ((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α)).winner with
    | none =>
      have hp := (hinv.winner_none hwin).2 p
      cases hph : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase <;>
        rw [hph] at hp hpu <;> [cases hpu; cases hpu; cases hp; cases hp; cases hp; cases hp; cases hp]
    | some w =>
      obtain ⟨_, _, _, hdec, _, _, _⟩ := hinv.winner_some w hwin
      have hpu' : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase =
          .decided u := by
        cases hph : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase <;>
          rw [hph] at hpu <;> cases hpu; rfl
      have hqv' : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState q).phase =
          .decided v := by
        cases hph : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState q).phase <;>
          rw [hph] at hqv <;> cases hqv; rfl
      exact (hdec p u hpu').trans (hdec q v hqv').symm
  validity := by
    intro inp α p v hpv
    have hinv := alg1_exec_preserves_inv inp α
    erw [alg1_decided_eq] at hpv
    cases hwin : (alg1QrVal ((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α)).winner with
    | none =>
      have hp := (hinv.winner_none hwin).2 p
      cases hph : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase <;>
        rw [hph] at hp hpv <;> [cases hpv; cases hpv; cases hp; cases hp; cases hp; cases hp; cases hp]
    | some w =>
      obtain ⟨_, _, _, hdec, _, _, _⟩ := hinv.winner_some w hwin
      have hpv' : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase =
          .decided v := by
        cases hph : (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p).phase <;>
          rw [hph] at hpv <;> cases hpv; rfl
      exact ⟨w, (hdec p v hpv').symm⟩
  boundedWaitFree := by
    intro inp p
    refine ⟨r + 6, fun α hcnt => ?_⟩
    cases hd : (alg1Consensus r Val).decided
        (((alg1Consensus r Val).exec ((alg1Consensus r Val).initConfig inp) α).procState p) with
    | some _ => rfl
    | none =>
      have hb := alg1_count_bound ((alg1Consensus r Val).initConfig inp) α p hd
      omega

private theorem canDecide_of_indist_local {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool) {C₁ C₂ : DetConfig A} {p : Fin n}
    (hp : C₁.procState p = C₂.procState p) (hO : C₁.objVal = C₂.objVal)
    {t : ℕ} {v : Bool} (hdec : A.decided ((A.exec C₁ (List.replicate t p)).procState p) = some v) :
    CanDecide A C₂ v := by
  have hrep := A.exec_indist_all_obj C₁ C₂ (List.replicate t p) (P := fun q => q = p)
    (fun q hq => hq ▸ hp) hO (fun q hq => List.eq_of_mem_replicate hq)
  exact ⟨List.replicate t p, p, by rw [← hrep.1 p rfl]; exact hdec⟩

private theorem not_bivalent_of_decided_local {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) {p : Fin n} {v : Bool}
    (hdec : A.decided (C.procState p) = some v) : ¬ Bivalent A C := by
  rintro ⟨hf, ht⟩
  have hneg : CanDecide A C (!v) := by cases v <;> assumption
  rcases hneg with ⟨α, q, hq⟩
  have hp := A.exec_decided_mono C α hdec
  have heq := hsol.agreement (A.exec C α) (A.reachable_exec hC α) p q v (!v) hp hq
  cases v <;> simp at heq

private theorem exists_canDecide_reachable_local {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (hn : 0 < n) (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) : ∃ v : Bool, CanDecide A C v := by
  let p0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree C hC p0
  cases hd : A.decided ((A.exec C (List.replicate t p0)).procState p0) with
  | none => simp [hd] at ht
  | some v => exact ⟨v, List.replicate t p0, p0, hd⟩

private theorem exists_bivalent_init_local {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (hn : 2 ≤ n) (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A) :
    ∃ inp : Fin n → Bool, Bivalent A (A.initConfig inp) := by
  let inpK : ℕ → Fin n → Bool := fun k p => if p.val < k then true else false
  have hnot0 : ¬ CanDecide A (A.initConfig (inpK 0)) true := by
    rintro ⟨α, p, hp⟩
    obtain ⟨q, hq⟩ := hsol.validity (inpK 0) α p true hp
    simp [inpK] at hq
  have hnotN : ¬ CanDecide A (A.initConfig (inpK n)) false := by
    rintro ⟨α, p, hp⟩
    obtain ⟨q, hq⟩ := hsol.validity (inpK n) α p false hp
    simp [inpK, q.isLt] at hq
  by_contra hnone
  have huni : ∀ k : ℕ, ∃ v : Bool, Univalent A (A.initConfig (inpK k)) v := by
    intro k
    obtain ⟨v, hv⟩ := exists_canDecide_reachable_local (by omega) A hsol (A.reachable_init (inpK k))
    refine ⟨v, hv, fun hneg => hnone ⟨inpK k, ?_⟩⟩
    cases v
    · exact ⟨hv, hneg⟩
    · exact ⟨hneg, hv⟩
  let valK : ℕ → Bool := fun k => Classical.choose (huni k)
  have hval0 : valK 0 = false := by
    have hv := (Classical.choose_spec (huni 0)).1
    change CanDecide A (A.initConfig (inpK 0)) (valK 0) at hv
    cases hcv : valK 0
    · rfl
    · rw [hcv] at hv; exact False.elim (hnot0 hv)
  have hvalN : valK n = true := by
    have hv := (Classical.choose_spec (huni n)).1
    change CanDecide A (A.initConfig (inpK n)) (valK n) at hv
    cases hcv : valK n
    · rw [hcv] at hv; exact False.elim (hnotN hv)
    · rfl
  have hex : ∃ k : ℕ, k < n ∧ valK k = false ∧ valK (k + 1) = true := by
    clear hnone hnot0 hnotN
    suffices ∀ m : ℕ, valK m = true → valK 0 = false →
        ∃ k : ℕ, k < m ∧ valK k = false ∧ valK (k + 1) = true by
      exact this n hvalN hval0
    intro m hm h0
    induction m with
    | zero => rw [h0] at hm; cases hm
    | succ m' ih =>
      cases hvm : valK m' with
      | false => exact ⟨m', Nat.lt_succ_self m', hvm, hm⟩
      | true =>
        obtain ⟨k, hkm, hk1, hk2⟩ := ih hvm
        exact ⟨k, Nat.lt_trans hkm (Nat.lt_succ_self m'), hk1, hk2⟩
  rcases hex with ⟨k, hkn, hk0, hk1⟩
  let pstar : Fin n := ⟨k, hkn⟩
  let qother : Fin n := if h : k = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hne : qother ≠ pstar := by
    by_cases hk : k = 0
    · simp [qother, pstar, hk, Fin.ext_iff]
    · simp [qother, pstar, hk, Fin.ext_iff]; omega
  have hinit_eq : (A.initConfig (inpK k)).procState qother =
      (A.initConfig (inpK (k + 1))).procState qother := by
    simp only [DetAlgo.initConfig]
    congr 1; simp only [inpK]
    have hqne : qother.val ≠ k := fun h => hne (Fin.ext h)
    have hiff : (qother.val < k) ↔ (qother.val < k + 1) := by omega
    by_cases hlt : qother.val < k
    · have hlt1 : qother.val < k + 1 := hiff.1 hlt
      simp [hlt, hlt1]
    · have hlt1 : ¬ qother.val < k + 1 := fun h => hlt (hiff.2 h)
      simp [hlt, hlt1]
  obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
    (A.initConfig (inpK k)) (A.reachable_init _) qother
  cases hdec : A.decided ((A.exec (A.initConfig (inpK k)) (List.replicate t qother)).procState qother) with
  | none => simp [hdec] at ht
  | some v =>
    have hcan1 : CanDecide A (A.initConfig (inpK k)) v := ⟨List.replicate t qother, qother, hdec⟩
    have hcan2 : CanDecide A (A.initConfig (inpK (k + 1))) v :=
      canDecide_of_indist_local A hinit_eq rfl hdec
    have hspec0 := Classical.choose_spec (huni k)
    have hspec1 := Classical.choose_spec (huni (k + 1))
    change Univalent A (A.initConfig (inpK k)) (valK k) at hspec0
    change Univalent A (A.initConfig (inpK (k + 1))) (valK (k + 1)) at hspec1
    rw [hk0] at hspec0; rw [hk1] at hspec1
    cases v
    · exact hspec1.2 hcan2
    · exact hspec0.2 hcan1

private theorem pigeonhole_infOften_local {n : ℕ} (f : ℕ → Fin n) :
    ∃ p : Fin n, InfOften f p := by
  by_contra hnone
  have hbound : ∀ p : Fin n, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k ≠ p := by
    intro p; by_contra hinf; apply hnone
    exact ⟨p, fun N => by by_contra hno; apply hinf; exact ⟨N, fun k hk heq => hno ⟨k, hk, heq⟩⟩⟩
  choose N hN using hbound
  let M : ℕ := (List.finRange n).foldl (fun acc p => max acc (N p)) 0
  have hle : ∀ p : Fin n, N p ≤ M := by
    intro p
    have hfold : ∀ (acc : ℕ) (xs : List (Fin n)),
        (∀ q ∈ xs, N q ≤ xs.foldl (fun a x => max a (N x)) acc) ∧
        acc ≤ xs.foldl (fun a x => max a (N x)) acc := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact ⟨(fun _ h => by cases h), Nat.le_refl _⟩
      | cons x xs ih =>
        obtain ⟨ih1, ih2⟩ := ih (max acc (N x))
        refine ⟨fun q hq => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Nat.le_trans (Nat.le_max_right _ _) ih2
        · exact ih1 q hq
    exact (hfold 0 (List.finRange n)).1 p (List.mem_finRange p)
  exact hN (f M) M (hle (f M)) rfl

private theorem exists_critical_bivalent_local {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C₀ : DetConfig A} (hC₀ : A.Reachable C₀) (hbiv₀ : Bivalent A C₀) :
    ∃ C : DetConfig A, A.Reachable C ∧ Bivalent A C ∧ ∀ p : Fin n, ¬ Bivalent A (A.step C p) := by
  by_contra hnocrit
  have hstep : ∀ C : DetConfig A, A.Reachable C → Bivalent A C →
      ∃ p : Fin n, Bivalent A (A.step C p) := by
    intro C hC hbiv; by_contra hnone; apply hnocrit
    exact ⟨C, hC, hbiv, fun p hp => hnone ⟨p, hp⟩⟩
  let nextCfg : (C : {C : DetConfig A // A.Reachable C ∧ Bivalent A C}) →
      {p : Fin n // ∃ C' : DetConfig A, C' = A.step C.1 p ∧ A.Reachable C' ∧ Bivalent A C'} :=
    fun C =>
      let p := Classical.choose (hstep C.1 C.2.1 C.2.2)
      ⟨p, A.step C.1 p, rfl, A.reachable_exec C.2.1 [p], Classical.choose_spec (hstep C.1 C.2.1 C.2.2)⟩
  let seq : ℕ → {C : DetConfig A // A.Reachable C ∧ Bivalent A C} :=
    Nat.rec ⟨C₀, hC₀, hbiv₀⟩ (fun _ cur =>
      let nxt := nextCfg cur
      ⟨A.step cur.1 nxt.1, A.reachable_exec cur.2.1 [nxt.1], by
        rcases nxt.2 with ⟨C', hC', _, hb'⟩; rw [← hC']; exact hb'⟩)
  let stepP : ℕ → Fin n := fun t => (nextCfg (seq t)).1
  obtain ⟨pstar, hpinf⟩ := pigeonhole_infOften_local stepP
  have hC0_copy := hC₀
  rcases hC0_copy with ⟨inp, α, hα⟩
  let f : ℕ → Fin n := fun t => if h : t < α.length then α[t] else stepP (t - α.length)
  have hf_inf : InfOften f pstar := by
    intro N; obtain ⟨k, hkN, hfk⟩ := hpinf N
    refine ⟨α.length + k, by omega, ?_⟩
    have hge : ¬ α.length + k < α.length := by omega
    simp [f, hge, hfk]
  obtain ⟨K, hK⟩ := hsol.waitFree inp pstar f hf_inf
  have hexec_seq : ∀ m : ℕ, A.exec C₀ (List.ofFn (fun i : Fin m => stepP i)) = (seq m).1 := by
    intro m; induction m with
    | zero => simp [seq]
    | succ m ih => rw [ofFn_succ_eq_append stepP m, A.exec_append, ih]; rfl
  by_cases hKa : K ≤ α.length
  · have hpref : List.ofFn (fun i : Fin K => f i) ++ α.drop K = α := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn, List.length_drop]; omega
      · intro i hi1 hi2
        by_cases hik : i < K
        · rw [List.getElem_append_left (by simp [List.length_ofFn]; exact hik)]
          simp [f, Nat.lt_of_lt_of_le hik hKa]
        · rw [List.getElem_append_right (by simp [List.length_ofFn]; omega)]
          simp [List.length_ofFn, List.getElem_drop]; congr 1; omega
    cases hdv : A.decided ((A.exec (A.initConfig inp) (List.ofFn (fun i : Fin K => f i))).procState pstar) with
    | none => simp [hdv] at hK
    | some v =>
      have hC0dec : A.decided (C₀.procState pstar) = some v := by
        rw [← hα, ← hpref, A.exec_append]; exact A.exec_decided_mono _ _ hdv
      exact not_bivalent_of_decided_local A hsol hC₀ hC0dec hbiv₀
  · have hsplit : List.ofFn (fun i : Fin K => f i) =
        α ++ List.ofFn (fun i : Fin (K - α.length) => stepP i) := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn]; omega
      · intro i hi1 hi2
        by_cases hia : i < α.length
        · rw [List.getElem_append_left hia]; simp [f, hia]
        · rw [List.getElem_append_right (by omega)]; simp [f, hia]
    rw [hsplit, A.exec_append, hα, hexec_seq] at hK
    cases hdv : A.decided ((seq (K - α.length)).1.procState pstar) with
    | none => simp [hdv] at hK
    | some v =>
      exact not_bivalent_of_decided_local A hsol (seq (K - α.length)).2.1 hdv (seq (K - α.length)).2.2

private theorem cast_dom_inj_local {S₁ S₂ : ObjSpec} (h : S₁ = S₂) {d₁ d₂ : S₁.Dom}
    (heq : cast (congrArg ObjSpec.Dom h) d₁ = cast (congrArg ObjSpec.Dom h) d₂) : d₁ = d₂ := by
  cases h; exact heq

private theorem reg_spec_snd_read_local {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (hOp : S.Op = RegOp V) (d : S.Dom) (opa opb : S.Op) (hr : cast hOp opa = RegOp.read) :
    (S.spec (S.spec d opa).1 opb).2 = (S.spec d opb).2 := by
  subst h; cases hr; rfl

private theorem reg_spec_snd_write_local {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (hOp : S.Op = RegOp V) (d : S.Dom) (opa opb : S.Op) {w : Option V}
    (hw : cast hOp opb = RegOp.write w) :
    (S.spec (S.spec d opa).1 opb).2 = (S.spec d opb).2 := by
  subst h; cases hw; rfl

private theorem reg_spec_fst_eq_local {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (hDom : S.Dom = Option V) (hOp : S.Op = RegOp V) (d : S.Dom) (op : S.Op) :
    cast hDom (S.spec d op).1 = ((registerObjSpec V).spec (cast hDom d) (cast hOp op)).1 := by
  subst h; rfl

private theorem reg_spec_fst2_eq_local {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (hDom : S.Dom = Option V) (hOp : S.Op = RegOp V) (d : S.Dom) (opa opb : S.Op) :
    cast hDom (S.spec (S.spec d opa).1 opb).1 =
      ((registerObjSpec V).spec ((registerObjSpec V).spec (cast hDom d) (cast hOp opa)).1
        (cast hOp opb)).1 := by
  subst h; rfl

private theorem mcons0_spec_exhausted {V : Type} (S : ObjSpec) (h : S = mConsensusObjSpec 0 V)
    (hDom : S.Dom = MConsDom V) (d : S.Dom) (hd : cast hDom d = .exhausted) (op : S.Op) :
    (S.spec d op).1 = d ∧
    ∀ opa : S.Op, (S.spec (S.spec d opa).1 op).2 = (S.spec d op).2 := by
  subst h; revert d hd op; dsimp [mConsensusObjSpec]
  intro d hd op; erw [cast_eq] at hd; rw [hd]; exact ⟨rfl, fun _ => rfl⟩

/-- **Two-Process Register & `0`-Consensus Impossibility:**
No deterministic algorithm using only read/write registers and `0`-consensus objects
(`IsConsOrReg 0`) can solve wait-free binary consensus among `n ≥ 2` processes. -/
theorem not_waitFreeConsensus_cons0_or_reg (n numObj : ℕ) (hn : 2 ≤ n)
    (obj : Fin numObj → ObjSpec) (hobj : ∀ o : Fin numObj, IsConsOrReg 0 (obj o))
    (A : DetAlgo n numObj obj Bool Bool) : ¬ SolvesWaitFreeConsensus A := by
  intro hsol
  obtain ⟨inp, hbiv₀⟩ := exists_bivalent_init_local hn A hsol
  obtain ⟨C, hC, hbiv, hcrit⟩ := exists_critical_bivalent_local A hsol (A.reachable_init inp) hbiv₀
  have hnotdec : ∀ p : Fin n, A.decided (C.procState p) = none := fun p => by
    cases hd : A.decided (C.procState p) with
    | none => rfl
    | some v => exact False.elim (not_bivalent_of_decided_local A hsol hC hd hbiv)
  have huniStep : ∀ p : Fin n, ∃ v : Bool, Univalent A (A.step C p) v := fun p => by
    obtain ⟨v, hv⟩ := exists_canDecide_reachable_local (by omega) A hsol (A.reachable_exec hC [p])
    refine ⟨v, hv, fun hneg => hcrit p ?_⟩
    cases v
    · exact ⟨hv, hneg⟩
    · exact ⟨hneg, hv⟩
  let valOf : Fin n → Bool := fun p => Classical.choose (huniStep p)
  have hvalOf : ∀ p : Fin n, Univalent A (A.step C p) (valOf p) :=
    fun p => Classical.choose_spec (huniStep p)
  have hex0 : ∃ p0 : Fin n, valOf p0 = false := by
    by_contra hnone; rcases hbiv.1 with ⟨α, q, hq⟩
    cases α with
    | nil => simp [hnotdec q] at hq
    | cons p α' =>
      have htrue : valOf p = true := by
        cases hv : valOf p <;> [exact False.elim (hnone ⟨p, hv⟩); rfl]
      have hspec := hvalOf p; rw [htrue] at hspec; exact hspec.2 ⟨α', q, hq⟩
  have hex1 : ∃ p1 : Fin n, valOf p1 = true := by
    by_contra hnone; rcases hbiv.2 with ⟨α, q, hq⟩
    cases α with
    | nil => simp [hnotdec q] at hq
    | cons p α' =>
      have hfalse : valOf p = false := by
        cases hv : valOf p <;> [rfl; exact False.elim (hnone ⟨p, hv⟩)]
      have hspec := hvalOf p; rw [hfalse] at hspec; exact hspec.2 ⟨α', q, hq⟩
  rcases hex0 with ⟨p0, hp0⟩; rcases hex1 with ⟨p1, hp1⟩
  have hp01 : p0 ≠ p1 := fun h => by rw [h, hp1] at hp0; cases hp0
  have hsolo_agree : ∀ (a b : Fin n), valOf a ≠ valOf b → a ≠ b →
      (A.exec C [a, b]).objVal = (A.step C b).objVal →
      (A.exec C [a, b]).procState b = (A.step C b).procState b → False := by
    intro a b hvab hab hOab hstab
    obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
      (A.step C b) (A.reachable_exec hC [b]) b
    cases hd : A.decided ((A.exec (A.step C b) (List.replicate t b)).procState b) with
    | none => simp [hd] at ht
    | some v =>
      have hcan_b : CanDecide A (A.step C b) v := ⟨List.replicate t b, b, hd⟩
      have hcan2 : CanDecide A (A.exec C [a, b]) v :=
        canDecide_of_indist_local A hstab.symm hOab.symm hd
      have hcan_a : CanDecide A (A.step C a) v := by
        rcases hcan2 with ⟨α, w, hw⟩; exact ⟨b :: α, w, hw⟩
      have hsa := hvalOf a; have hsb := hvalOf b
      cases hva : valOf a <;> cases hvb : valOf b
      · exact hvab (hva.trans hvb.symm)
      · cases v <;> [exact hsb.2 (hvb ▸ hcan_b); exact hsa.2 (hva ▸ hcan_a)]
      · cases v <;> [exact hsa.2 (hva ▸ hcan_a); exact hsb.2 (hvb ▸ hcan_b)]
      · exact hvab (hva.trans hvb.symm)
  have hcomm_solo : ∀ (a b : Fin n), valOf a ≠ valOf b → a ≠ b →
      (A.exec C [a, b]).objVal = (A.exec C [b, a]).objVal →
      (A.exec C [a, b]).procState b = (A.exec C [b, a]).procState b → False := by
    intro a b hvab hab hO hst
    obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
      (A.exec C [a, b]) (A.reachable_exec hC [a, b]) b
    cases hd : A.decided ((A.exec (A.exec C [a, b]) (List.replicate t b)).procState b) with
    | none => simp only [DetAlgo.exec_cons, DetAlgo.exec_nil] at ht hd; rw [hd] at ht; simp at ht
    | some v =>
      have hcan1 : CanDecide A (A.exec C [a, b]) v := ⟨List.replicate t b, b, hd⟩
      have hcan2 : CanDecide A (A.exec C [b, a]) v := canDecide_of_indist_local A hst hO hd
      have hcan_a : CanDecide A (A.step C a) v := by
        rcases hcan1 with ⟨α, w, hw⟩; exact ⟨b :: α, w, hw⟩
      have hcan_b : CanDecide A (A.step C b) v := by
        rcases hcan2 with ⟨α, w, hw⟩; exact ⟨a :: α, w, hw⟩
      have hsa := hvalOf a; have hsb := hvalOf b
      cases hva : valOf a <;> cases hvb : valOf b
      · exact hvab (hva.trans hvb.symm)
      · cases v <;> [exact hsb.2 (hvb ▸ hcan_b); exact hsa.2 (hva ▸ hcan_a)]
      · cases v <;> [exact hsa.2 (hva ▸ hcan_a); exact hsb.2 (hvb ▸ hcan_b)]
      · exact hvab (hva.trans hvb.symm)
  cases hact0 : A.nextAct p0 (C.procState p0) with
  | none =>
    apply hsolo_agree p0 p1 (by rw [hp0, hp1]; decide) hp01
    · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step; rw [hnotdec p0, hact0]; dsimp only
      have h10 : Function.update C.procState p0 (A.stepLocal p0 (C.procState p0)) p1 =
          C.procState p1 := by simp [Function.update, hp01.symm]
      rw [h10, hnotdec p1]; dsimp only
      cases A.nextAct p1 (C.procState p1) with
      | none => rfl
      | some act => rfl
    · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step; rw [hnotdec p0, hact0]; dsimp only
      have h10 : Function.update C.procState p0 (A.stepLocal p0 (C.procState p0)) p1 =
          C.procState p1 := by simp [Function.update, hp01.symm]
      rw [h10, hnotdec p1]; dsimp only
      cases A.nextAct p1 (C.procState p1) with
      | none => simp [Function.update]
      | some act => rcases act with ⟨o, op⟩; simp [Function.update]
  | some act0 =>
    rcases act0 with ⟨o0, op0⟩
    cases hact1 : A.nextAct p1 (C.procState p1) with
    | none =>
      apply hsolo_agree p1 p0 (by rw [hp0, hp1]; decide) hp01.symm
      · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
        unfold DetAlgo.step; rw [hnotdec p1, hact1]; dsimp only
        have h01 : Function.update C.procState p1 (A.stepLocal p1 (C.procState p1)) p0 =
            C.procState p0 := by simp [Function.update, hp01]
        rw [h01, hnotdec p0, hact0]
      · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
        unfold DetAlgo.step; rw [hnotdec p1, hact1]; dsimp only
        have h01 : Function.update C.procState p1 (A.stepLocal p1 (C.procState p1)) p0 =
            C.procState p0 := by simp [Function.update, hp01]
        rw [h01, hnotdec p0, hact0]; dsimp only; simp [Function.update]
    | some act1 =>
      rcases act1 with ⟨o1, op1⟩
      by_cases ho01 : o0 = o1
      · subst ho01
        rcases hobj o0 with ⟨V, hreg⟩ | ⟨V, hmcons⟩
        · have hreg_step_obj : ∀ (a b : Fin n) (opa opb : (obj o0).Op),
              a ≠ b → A.nextAct a (C.procState a) = some ⟨o0, opa⟩ →
              A.nextAct b (C.procState b) = some ⟨o0, opb⟩ →
              (cast (congrArg ObjSpec.Dom hreg) ((A.exec C [a, b]).objVal o0) =
                cast (congrArg ObjSpec.Dom hreg) ((A.step C b).objVal o0) →
                (A.exec C [a, b]).objVal = (A.step C b).objVal) ∧
              cast (congrArg ObjSpec.Dom hreg) ((A.exec C [a, b]).objVal o0) =
                ((registerObjSpec V).spec ((registerObjSpec V).spec
                  (cast (congrArg ObjSpec.Dom hreg) (C.objVal o0))
                  (cast (congrArg ObjSpec.Op hreg) opa)).1
                  (cast (congrArg ObjSpec.Op hreg) opb)).1 ∧
              cast (congrArg ObjSpec.Dom hreg) ((A.step C b).objVal o0) =
                ((registerObjSpec V).spec
                  (cast (congrArg ObjSpec.Dom hreg) (C.objVal o0))
                  (cast (congrArg ObjSpec.Op hreg) opb)).1 ∧
              (cast (congrArg ObjSpec.Op hreg) opa = RegOp.read →
                (A.exec C [a, b]).procState b = (A.step C b).procState b) ∧
              ((∃ w, cast (congrArg ObjSpec.Op hreg) opb = RegOp.write w) →
                (A.exec C [a, b]).procState b = (A.step C b).procState b) := by
            intro a b opa opb hab haa hbb
            have hstep_ab : (A.exec C [a, b]).objVal o0 =
                ((obj o0).spec ((obj o0).spec (C.objVal o0) opa).1 opb).1 ∧
                (A.step C b).objVal o0 = ((obj o0).spec (C.objVal o0) opb).1 ∧
                (∀ o' ≠ o0, (A.exec C [a, b]).objVal o' = (A.step C b).objVal o') ∧
                (A.exec C [a, b]).procState b = A.stepObj b (C.procState b) o0
                  ((obj o0).spec ((obj o0).spec (C.objVal o0) opa).1 opb).2 ∧
                (A.step C b).procState b = A.stepObj b (C.procState b) o0
                  ((obj o0).spec (C.objVal o0) opb).2 := by
              simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
              unfold DetAlgo.step; rw [hnotdec a, haa]; dsimp only
              have hba : Function.update C.procState a
                  (A.stepObj a (C.procState a) o0 ((obj o0).spec (C.objVal o0) opa).2) b =
                  C.procState b := by simp [Function.update, hab.symm]
              rw [hba, hnotdec b, hbb]; dsimp only
              refine ⟨by simp, by simp, ?_, by simp [Function.update], by simp [Function.update]⟩
              intro o' ho'; simp [ho']
            refine ⟨fun hO0 => ?_, ?_, ?_, ?_, ?_⟩
            · funext o'; by_cases ho' : o' = o0
              · subst ho'; exact cast_dom_inj_local hreg hO0
              · exact hstep_ab.2.2.1 o' ho'
            · rw [hstep_ab.1]
              exact reg_spec_fst2_eq_local hreg (congrArg ObjSpec.Dom hreg)
                (congrArg ObjSpec.Op hreg) (C.objVal o0) opa opb
            · rw [hstep_ab.2.1]
              exact reg_spec_fst_eq_local hreg (congrArg ObjSpec.Dom hreg)
                (congrArg ObjSpec.Op hreg) (C.objVal o0) opb
            · intro hread; rw [hstep_ab.2.2.2.1, hstep_ab.2.2.2.2]
              congr 1; exact reg_spec_snd_read_local hreg (congrArg ObjSpec.Op hreg) _ opa opb hread
            · rintro ⟨w, hw⟩; rw [hstep_ab.2.2.2.1, hstep_ab.2.2.2.2]
              congr 1; exact reg_spec_snd_write_local hreg (congrArg ObjSpec.Op hreg) _ opa opb hw
          cases h0c : cast (congrArg ObjSpec.Op hreg) op0 with
          | read =>
            obtain ⟨hOe, h1, h2, h3, _⟩ := hreg_step_obj p0 p1 op0 op1 hp01 hact0 hact1
            exact hsolo_agree p0 p1 (by rw [hp0, hp1]; decide) hp01
              (hOe (by rw [h1, h2, h0c]; cases cast (congrArg ObjSpec.Op hreg) op1 <;> rfl))
              (h3 h0c)
          | write w0 =>
            cases h1c : cast (congrArg ObjSpec.Op hreg) op1 with
            | read =>
              obtain ⟨hOe, h1, h2, h3, _⟩ := hreg_step_obj p1 p0 op1 op0 hp01.symm hact1 hact0
              exact hsolo_agree p1 p0 (by rw [hp0, hp1]; decide) hp01.symm
                (hOe (by rw [h1, h2, h1c]; rfl)) (h3 h1c)
            | write w1 =>
              obtain ⟨hOe, h1, h2, _, h4⟩ := hreg_step_obj p0 p1 op0 op1 hp01 hact0 hact1
              exact hsolo_agree p0 p1 (by rw [hp0, hp1]; decide) hp01
                (hOe (by rw [h1, h2, h0c, h1c]; rfl)) (h4 ⟨w1, h1c⟩)
        · have hexh : ∀ (C' : DetConfig A), A.Reachable C' →
              cast (congrArg ObjSpec.Dom hmcons) (C'.objVal o0) = .exhausted := by
            intro C' hC'
            rcases hC' with ⟨inp', α', rfl⟩
            suffices ∀ (sc : List (Fin n)),
                cast (congrArg ObjSpec.Dom hmcons) ((A.exec (A.initConfig inp') sc).objVal o0) =
                  .exhausted from this α'
            intro sc
            induction sc using List.reverseRecOn with
            | nil =>
              simp only [DetAlgo.exec_nil, DetAlgo.initConfig]
              exact cast_eq_init hmcons _
            | append_singleton sc q ih =>
              rw [A.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
              unfold DetAlgo.step
              cases A.decided ((A.exec (A.initConfig inp') sc).procState q) with
              | some _ => exact ih
              | none =>
                cases hqa : A.nextAct q ((A.exec (A.initConfig inp') sc).procState q) with
                | none => exact ih
                | some act =>
                  rcases act with ⟨oq, opq⟩
                  by_cases hoq : oq = o0
                  · subst hoq; simp only [↓reduceDIte]
                    rw [(mcons0_spec_exhausted (obj oq) hmcons _ _ ih opq).1]; exact ih
                  · simp [Ne.symm hoq]; exact ih
          have hexhC := hexh C hC
          obtain ⟨hsp_id, hsp_r2⟩ := mcons0_spec_exhausted (obj o0) hmcons _ (C.objVal o0) hexhC op1
          apply hsolo_agree p0 p1 (by rw [hp0, hp1]; decide) hp01
          · funext o'
            simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
            unfold DetAlgo.step; rw [hnotdec p0, hact0]; dsimp only
            have hba : Function.update C.procState p0
                (A.stepObj p0 (C.procState p0) o0 ((obj o0).spec (C.objVal o0) op0).2) p1 =
                C.procState p1 := by simp [Function.update, hp01.symm]
            rw [hba, hnotdec p1, hact1]; dsimp only
            have hsp0 := (mcons0_spec_exhausted (obj o0) hmcons _ (C.objVal o0) hexhC op0).1
            by_cases ho' : o' = o0
            · subst ho'; simp [hsp0, hsp_id]
            · simp [ho']
          · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
            unfold DetAlgo.step; rw [hnotdec p0, hact0]; dsimp only
            have hba : Function.update C.procState p0
                (A.stepObj p0 (C.procState p0) o0 ((obj o0).spec (C.objVal o0) op0).2) p1 =
                C.procState p1 := by simp [Function.update, hp01.symm]
            rw [hba, hnotdec p1, hact1]; dsimp only
            simp only [Function.update_self, ↓reduceDIte, hsp_r2 op0]
      · apply hcomm_solo p0 p1 (by rw [hp0, hp1]; decide) hp01
        · funext o'
          simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
          unfold DetAlgo.step; rw [hnotdec p0, hnotdec p1, hact0, hact1]; dsimp only
          have h10 : Function.update C.procState p0
              (A.stepObj p0 (C.procState p0) o0 ((obj o0).spec (C.objVal o0) op0).2) p1 =
              C.procState p1 := by simp [Function.update, hp01.symm]
          have h01 : Function.update C.procState p1
              (A.stepObj p1 (C.procState p1) o1 ((obj o1).spec (C.objVal o1) op1).2) p0 =
              C.procState p0 := by simp [Function.update, hp01]
          rw [h10, h01, hnotdec p1, hnotdec p0, hact1, hact0]; dsimp only
          by_cases h1 : o' = o1 <;> by_cases h2 : o' = o0
          · exact False.elim (ho01 (h2.symm.trans h1))
          · subst h1; simp [Ne.symm ho01]
          · subst h2; simp [ho01]
          · simp [h1, h2]
        · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
          unfold DetAlgo.step; rw [hnotdec p0, hnotdec p1, hact0, hact1]; dsimp only
          have h10 : Function.update C.procState p0
              (A.stepObj p0 (C.procState p0) o0 ((obj o0).spec (C.objVal o0) op0).2) p1 =
              C.procState p1 := by simp [Function.update, hp01.symm]
          have h01 : Function.update C.procState p1
              (A.stepObj p1 (C.procState p1) o1 ((obj o1).spec (C.objVal o1) op1).2) p0 =
              C.procState p0 := by simp [Function.update, hp01]
          rw [h10, h01, hnotdec p1, hnotdec p0, hact1, hact0]; dsimp only
          simp [Function.update, hp01.symm, Ne.symm ho01]

/-- Valid-operation predicate for `qrObjSpec r n`: a process `p` may only pass its own
process identifier `p` to `compete`, while any process may invoke `query`. -/
def validQrOp {n : ℕ} (p : Fin n) : QrOp n → Prop
  | .compete pid => pid = p
  | .query => True

private def objImplTransport {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂)
    (I : ObjImpl n num₁ b₁ T₁) : ObjImpl n num₂ b₂ T₂ := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq; exact I

private theorem objImplTransport_lin {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂)
    (I : ObjImpl n num₁ b₁ T₁)
    (v₁ : Fin n → T₁.Op → Prop) (v₂ : Fin n → T₂.Op → Prop)
    (hv : ∀ p op, v₂ p op → v₁ p (cast (congrArg ObjSpec.Op ht.symm) op))
    (hlin : LinearizableImpl I v₁) :
    LinearizableImpl (objImplTransport hn hb ht I) v₂ := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq
  intro sched hsched
  exact hlin sched (validScheduleFrom_mono I hv hsched)

private theorem objImplTransport_bwf {n num₁ num₂ : ℕ}
    {b₁ : Fin num₁ → ObjSpec} {b₂ : Fin num₂ → ObjSpec} {T₁ T₂ : ObjSpec}
    (hn : num₁ = num₂) (hb : ∀ j : Fin num₂, b₂ j = b₁ ⟨j.val, hn ▸ j.isLt⟩) (ht : T₁ = T₂)
    (I : ObjImpl n num₁ b₁ T₁)
    (v₁ : Fin n → T₁.Op → Prop) (v₂ : Fin n → T₂.Op → Prop)
    (hv : ∀ p op, v₂ p op → v₁ p (cast (congrArg ObjSpec.Op ht.symm) op))
    (hbwf : BoundedWaitFreeImpl I v₁) :
    BoundedWaitFreeImpl (objImplTransport hn hb ht I) v₂ := by
  subst hn; subst ht
  have hbeq : b₁ = b₂ := funext fun j => (hb j).symm
  subst hbeq
  rcases hbwf with ⟨B, hB⟩
  exact ⟨B, fun sched hsched p hp => hB sched (validScheduleFrom_mono I hv hsched) p hp⟩

private def alg1SubNum (r numBase : ℕ) (b : Fin ((r + 2) + 1)) : ℕ :=
  if b.val < r + 2 then 1 else numBase

private def alg1SubBase (r numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
    (b : Fin ((r + 2) + 1)) (j : Fin (alg1SubNum r numBase b)) : ObjSpec :=
  if h : b.val < r + 2 then registerObjSpec Bool
  else baseObj ⟨j.val, by simpa [alg1SubNum, h] using j.isLt⟩

private def alg1Sub (r numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
    (SubQ : ObjImpl (r + 2) numBase baseObj (qrObjSpec r (r + 2)))
    (b : Fin ((r + 2) + 1)) :
    ObjImpl (r + 2) (alg1SubNum r numBase b) (alg1SubBase r numBase baseObj b) (alg1Obj r Bool b) :=
  if h : b.val < r + 2 then
    objImplTransport (by simp [alg1SubNum, h])
      (fun j => by dsimp only [alg1SubBase]; exact dite_eq_left_of_eq_true (eq_true h))
      (alg1Obj_eq_of_lt r Bool h).symm (idObjImpl (r + 2) (registerObjSpec Bool))
  else
    objImplTransport (by simp [alg1SubNum, h])
      (fun j => by dsimp only [alg1SubBase]; exact dite_eq_right_of_eq_false (eq_false h))
      (alg1Obj_eq_of_ge r Bool h).symm SubQ

private def alg1SubValid (r : ℕ) (b : Fin ((r + 2) + 1))
    (p : Fin (r + 2)) (op : (alg1Obj r Bool b).Op) : Prop :=
  if h : b.val < r + 2 then True
  else validQrOp p (cast (congrArg ObjSpec.Op (alg1Obj_eq_of_ge r Bool h)) op)

private theorem alg1Sub_props (r numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
    (SubQ : ObjImpl (r + 2) numBase baseObj (qrObjSpec r (r + 2)))
    (hlin : LinearizableImpl SubQ validQrOp)
    (hbwf : BoundedWaitFreeImpl SubQ validQrOp)
    (M : ℕ) (hbase : ∀ j, IsConsOrReg M (baseObj j)) :
    (∀ b j, IsConsOrReg M (alg1SubBase r numBase baseObj b j)) ∧
    (∀ b, LinearizableImpl (alg1Sub r numBase baseObj SubQ b) (alg1SubValid r b)) ∧
    (∀ b, BoundedWaitFreeImpl (alg1Sub r numBase baseObj SubQ b) (alg1SubValid r b)) := by
  refine ⟨fun b j => ?_, fun b => ?_, fun b => ?_⟩
  · by_cases h : b.val < r + 2
    · exact Or.inl ⟨Bool, by simp [alg1SubBase, h]⟩
    · simpa [alg1SubBase, h] using hbase _
  · dsimp only [alg1Sub]
    split_ifs with h
    · exact objImplTransport_lin _ _ _ _ (fun _ _ => True) (alg1SubValid r b)
        (fun _ _ _ => trivial) (idObjImpl_boundedWaitFreeLinImpl (r + 2) _ _).linearizable
    · exact objImplTransport_lin _ _ _ _ validQrOp (alg1SubValid r b)
        (fun p op hop => by
          dsimp only [alg1SubValid] at hop
          rw [dite_eq_right_of_eq_false (eq_false h)] at hop
          rwa [cast_eq_of_eq _ (congrArg ObjSpec.Op (alg1Obj_eq_of_ge r Bool h))]) hlin
  · dsimp only [alg1Sub]
    split_ifs with h
    · exact objImplTransport_bwf _ _ _ _ (fun _ _ => True) (alg1SubValid r b)
        (fun _ _ _ => trivial) (idObjImpl_boundedWaitFreeLinImpl (r + 2) _ _).boundedWaitFree
    · exact objImplTransport_bwf _ _ _ _ validQrOp (alg1SubValid r b)
        (fun p op hop => by
          dsimp only [alg1SubValid] at hop
          rw [dite_eq_right_of_eq_false (eq_false h)] at hop
          rwa [cast_eq_of_eq _ (congrArg ObjSpec.Op (alg1Obj_eq_of_ge r Bool h))]) hbwf

private theorem alg1_nextAct_valid (r : ℕ) (p : Fin (r + 2)) (s : Alg1State r Bool)
    (b : Fin ((r + 2) + 1)) (mop : (alg1Obj r Bool b).Op)
    (hna : (alg1Consensus r Bool).nextAct p s = some ⟨b, mop⟩) :
    alg1SubValid r b p mop := by
  cases hph : s.phase with
  | decided _ => dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
  | writeVal =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    simp [alg1SubValid, alg1AnnounceIdx, p.isLt]
  | clearAnnounce =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    simp [alg1SubValid, alg1AnnounceIdx, p.isLt]
  | readWinner w =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    simp [alg1SubValid, alg1AnnounceIdx, w.isLt]
  | scan j =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    simp [alg1SubValid, alg1AnnounceIdx, j.isLt]
  | compete =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    have hlt : ¬ (alg1QrIdx r).val < r + 2 := by simp [alg1QrIdx]
    dsimp only [alg1SubValid]
    erw [dite_eq_right_of_eq_false (eq_false hlt), cast_cast_cancel]; rfl
  | query =>
    dsimp [alg1Consensus] at hna; rw [hph] at hna; cases hna
    have hlt : ¬ (alg1QrIdx r).val < r + 2 := by simp [alg1QrIdx]
    dsimp only [alg1SubValid]
    erw [dite_eq_right_of_eq_false (eq_false hlt), cast_cast_cancel]; trivial

/-- **Lemma 2 Base Case (`r = 0`, Qadri 2016):** No linearizable, bounded wait-free
implementation of `Q_0` exists from read/write registers and `0`-consensus objects
(`IsConsOrReg 0`) among `2` processes. -/
theorem lem2_q0_not_from_cons0_or_reg (numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
    (SubQ : ObjImpl 2 numBase baseObj (qrObjSpec 0 2))
    (hbase : ∀ j, IsConsOrReg 0 (baseObj j))
    (hlin : LinearizableImpl SubQ validQrOp)
    (hbwf : BoundedWaitFreeImpl SubQ validQrOp) : False := by
  obtain ⟨hsub_base, hsub_lin, hsub_bwf⟩ :=
    alg1Sub_props 0 numBase baseObj SubQ hlin hbwf 0 hbase
  have hsol := composeDetAlgoWithImpl_solvesWaitFreeConsensus
    (alg1Consensus 0 Bool) (alg1SubNum 0 numBase) (alg1SubBase 0 numBase baseObj)
    (alg1Sub 0 numBase baseObj SubQ) (alg1SubValid 0) (fun _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun p s b mop _ _ hna => alg1_nextAct_valid 0 p s b mop hna)
    hsub_lin hsub_bwf (solvesWaitFreeConsensus_of_bounded (obs1_alg1_solvesBoundedWaitFreeConsensus 0 Bool))
  exact not_waitFreeConsensus_cons0_or_reg 2 (flatSum (alg1SubNum 0 numBase)) (Nat.le_refl 2)
    (flatBaseObj (alg1SubNum 0 numBase) (alg1SubBase 0 numBase baseObj))
    (composeImpl_isConsOrReg hsub_base) _ hsol

/-- **Lemma 2 (Qadri 2016):** For `r ≥ 1`, `Q_r` has consensus number at least `r + 2`:
no linearizable, bounded wait-free implementation of `Q_r` exists from `(r + 1)`-consensus
objects and registers among `r + 2` processes. -/
theorem lem2_qr_consensus_number_ge (r : ℕ) (hr : 1 ≤ r)
    (numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
    (SubQ : ObjImpl (r + 2) numBase baseObj (qrObjSpec r (r + 2)))
    (hbase : ∀ j, IsConsOrReg (r + 1) (baseObj j))
    (hlin : LinearizableImpl SubQ validQrOp)
    (hbwf : BoundedWaitFreeImpl SubQ validQrOp) : False := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hbase' : ∀ j, IsConsOrReg (r' + 2) (baseObj j) := by simpa [Nat.add_assoc] using hbase
  obtain ⟨hsub_base, hsub_lin, hsub_bwf⟩ :=
    alg1Sub_props (r' + 1) numBase baseObj SubQ hlin hbwf (r' + 2) hbase'
  have hnotsol := not_waitFreeConsensus_via_impl r' (r' + 3) ((r' + 3) + 1) (Nat.le_refl _)
    (alg1Obj (r' + 1) Bool) (alg1SubNum (r' + 1) numBase) (alg1SubBase (r' + 1) numBase baseObj)
    (alg1Sub (r' + 1) numBase baseObj SubQ) (alg1SubValid (r' + 1)) hsub_base hsub_lin hsub_bwf
    (alg1Consensus (r' + 1) Bool) (fun _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun p s b mop _ _ hna => alg1_nextAct_valid (r' + 1) p s b mop hna)
  exact hnotsol (solvesWaitFreeConsensus_of_bounded
    (obs1_alg1_solvesBoundedWaitFreeConsensus (r' + 1) Bool))

end Alg1Consensus

end PNP.Qadri16QrTournamentTheorem
