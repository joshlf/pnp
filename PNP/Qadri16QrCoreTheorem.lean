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
import PNP.Qadri16QrTournamentTheorem
import PNP.Qadri16CappedFAITheorem

/-!
# Q_r Core Implementation and Invariants (Qadri 2016, Section 3.1)

Core wait-free linearizable implementation `qrImplCore` of `Q_r` on `n` processes from
`M`-consensus objects (`r + 2 ≤ M`), a shared register `gate`, and a capped fetch-and-increment
counter `count`, together with the full inductive execution invariant `QrCoreInv`:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Core `Q_r` Implementation (`Section 3`):**
   - `qrBaseObj`, `QrCoreState`, `qrImplCore`.
2. **Trace Log Extractors and Inductive Execution Invariant:**
   - `isQrC2Step`, `isQrC5Step`, `isQrC7Step`, `isQrQ2Step`, `isQrQ6Step`, `isQrQ11Step`,
     `isQrConsStep`, `consDecision`, `q6PassedSteps`, `QrCoreInv`, `qr_c7_length_le_two`,
     `qr_q11_length_le_r`, and `qrCoreInv_exec`.
-/

set_option autoImplicit false

namespace PNP.Qadri16QrCoreTheorem

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore
open PNP.Qadri16CompositionalCore
open PNP.Qadri16ConsensusReductionCore
open PNP.Qadri16QrTournamentTheorem
open PNP.Qadri16CappedFAITheorem

/-! ## Section 1: Core `Q_r` Implementation (`qrImplCore`) -/

section QrCoreImplementation

/-- Base object array for `qrImplCore r M n`:
- indices `0 .. n - 1`: `M`-consensus objects `cons[j]` over `Fin n`;
- index `n`: shared announce register `gate` holding `Option (Fin n)`;
- index `n + 1`: capped fetch-and-increment object `count` (`cappedFAIObjSpec r`). -/
def qrBaseObj (r M n : ℕ) (o : Fin (n + 2)) : ObjSpec :=
  if o.val < n then mConsensusObjSpec M (Fin n)
  else if o.val = n then registerObjSpec (Fin n)
  else cappedFAIObjSpec r

/-- Base object index of the `j`-th `M`-consensus object `cons[j]` in `qrBaseObj r M n`. -/
def qrConsIdx {n : ℕ} (j : Fin n) : Fin (n + 2) := ⟨j.val, by omega⟩

/-- Base object index of the shared register `gate` in `qrBaseObj r M n`. -/
def qrGateIdx (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- Base object index of the capped fetch-and-increment counter `count` in `qrBaseObj r M n`. -/
def qrCountIdx (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- Base object `qrConsIdx j` equals `mConsensusObjSpec M (Fin n)`. -/
theorem qrBase_cons_eq (r M n : ℕ) (j : Fin n) :
    qrBaseObj r M n (qrConsIdx j) = mConsensusObjSpec M (Fin n) := by
  dsimp only [qrBaseObj, qrConsIdx]
  simp [j.isLt]

/-- Base object `qrGateIdx n` equals `registerObjSpec (Fin n)`. -/
theorem qrBase_gate_eq (r M n : ℕ) :
    qrBaseObj r M n (qrGateIdx n) = registerObjSpec (Fin n) := by
  dsimp only [qrBaseObj, qrGateIdx]
  simp

/-- Base object `qrCountIdx n` equals `cappedFAIObjSpec r`. -/
theorem qrBase_count_eq (r M n : ℕ) :
    qrBaseObj r M n (qrCountIdx n) = cappedFAIObjSpec r := by
  dsimp only [qrBaseObj, qrCountIdx]
  have h1 : ¬ n + 1 < n := by omega
  have h2 : n + 1 ≠ n := by omega
  simp only [h1, h2, ↓reduceIte]

private theorem cast_cast_cancel {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : β) :
    cast h₁ (cast h₂ x) = x := by
  subst h₁; rfl

private theorem cast_eq_init {A B : ObjSpec} (h : A = B) (hDom : A.Dom = B.Dom) :
    cast hDom A.init = B.init := by
  subst h; rfl

/-- Decodes a consensus base-object response into `Option (Fin n)`. -/
def qrReadCons {r M n : ℕ} {o : Fin (n + 2)}
    (resp : (qrBaseObj r M n o).Resp) : Option (Fin n) :=
  if h : o.val < n then
    cast (congrArg ObjSpec.Resp (qrBase_cons_eq r M n ⟨o.val, h⟩)) resp
  else none

/-- Decodes a gate register response into `Option (Fin n)`. -/
def qrReadGate {r M n : ℕ} {o : Fin (n + 2)}
    (resp : (qrBaseObj r M n o).Resp) : Option (Fin n) :=
  if h : o = qrGateIdx n then
    cast (congrArg ObjSpec.Resp (h ▸ qrBase_gate_eq r M n)) resp
  else none

/-- Decodes a capped fetch-and-increment counter response into `ℕ`. -/
def qrReadCount {r M n : ℕ} {o : Fin (n + 2)}
    (resp : (qrBaseObj r M n o).Resp) : ℕ :=
  if h : o = qrCountIdx n then
    cast (congrArg ObjSpec.Resp (h ▸ qrBase_count_eq r M n)) resp
  else 0

/-- Per-invocation local control state for Qadri's Algorithm 2 (`qrImplCore`). -/
inductive QrCoreState (n : ℕ) where
  | cReadGate : QrCoreState n
  | cWriteGate : QrCoreState n
  | cLoop (j : Fin n) : QrCoreState n
  | qReadGate : QrCoreState n
  | qFai (i0 : Fin n) : QrCoreState n
  | qLoop (cur : Fin n) (j : Fin n) : QrCoreState n
  | done (resp : QrResp n) : QrCoreState n
  deriving DecidableEq, Repr

/-- Core wait-free linearizable implementation of `qrObjSpec r n` on `n` processes from
`cons[0..n-1] : mConsensusObjSpec M (Fin n)` (`r + 2 ≤ M`), `gate : registerObjSpec (Fin n)`, and
`count : cappedFAIObjSpec r`. -/
def qrImplCore (r M n : ℕ) : ObjImpl n (n + 2) (qrBaseObj r M n) (qrObjSpec r n) where
  State := QrCoreState n
  startOp := fun _ op =>
    match op with
    | .compete _ => .cReadGate
    | .query => .qReadGate
  result := fun st =>
    match st with
    | .done resp => some resp
    | _ => none
  nextAct := fun p st =>
    match st with
    | .cReadGate =>
      some ⟨qrGateIdx n, cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm) RegOp.read⟩
    | .cWriteGate =>
      some ⟨qrGateIdx n,
        cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm) (RegOp.write (some p))⟩
    | .cLoop j =>
      some ⟨qrConsIdx j, cast (congrArg ObjSpec.Op (qrBase_cons_eq r M n j).symm) p⟩
    | .qReadGate =>
      some ⟨qrGateIdx n, cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm) RegOp.read⟩
    | .qFai _ =>
      some ⟨qrCountIdx n, cast (congrArg ObjSpec.Op (qrBase_count_eq r M n).symm) ()⟩
    | .qLoop cur j =>
      some ⟨qrConsIdx j, cast (congrArg ObjSpec.Op (qrBase_cons_eq r M n j).symm) cur⟩
    | .done _ => none
  stepLocal := fun _ st => st
  stepObj := fun p st _ resp =>
    match st with
    | .cReadGate =>
      match qrReadGate resp with
      | none => .cWriteGate
      | some _ => .done (.compete false)
    | .cWriteGate => .cLoop p
    | .cLoop j =>
      if qrReadCons resp = some p then
        if hj : j.val + 1 < n then .cLoop ⟨j.val + 1, hj⟩ else .done (.compete true)
      else .done (.compete false)
    | .qReadGate =>
      match qrReadGate resp with
      | none => .done (.query none)
      | some i0 => .qFai i0
    | .qFai i0 =>
      if qrReadCount resp ≤ r then .qLoop i0 i0 else .done (.query none)
    | .qLoop _ j =>
      match qrReadCons resp with
      | none => .done (.query none)
      | some nextVal =>
        if hj : j.val + 1 < n then .qLoop nextVal ⟨j.val + 1, hj⟩
        else .done (.query (some nextVal))
    | .done resp => .done resp
  startOp_pending := fun _ op => by cases op <;> rfl

/-- Current state of consensus base object `cons[j]` in `st`. -/
def qrConsVal {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (j : Fin n) : MConsDom (Fin n) :=
  cast (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j)) (st.baseVal (qrConsIdx j))

/-- Current state of the shared announce register `gate` in `st`. -/
def qrGateVal {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n)) : Option (Fin n) :=
  cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n)) (st.baseVal (qrGateIdx n))

/-- Current counter value of `count` in `st`. -/
def qrCountVal {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n)) : ℕ :=
  cast (congrArg ObjSpec.Dom (qrBase_count_eq r M n)) (st.baseVal (qrCountIdx n))

private theorem qrReadCons_eq {r M n : ℕ} (j : Fin n) (x : Option (Fin n))
    (hcast : (mConsensusObjSpec M (Fin n)).Resp = (qrBaseObj r M n (qrConsIdx j)).Resp) :
    qrReadCons (r := r) (M := M) (n := n) (o := qrConsIdx j) (cast hcast x) = x := by
  dsimp only [qrReadCons, qrConsIdx]
  rw [dite_eq_left_of_eq_true (eq_true j.isLt)]
  exact cast_cast_cancel _ hcast x

private theorem qrReadGate_eq {r M n : ℕ} (x : Option (Fin n))
    (hcast : (registerObjSpec (Fin n)).Resp = (qrBaseObj r M n (qrGateIdx n)).Resp) :
    qrReadGate (r := r) (M := M) (n := n) (o := qrGateIdx n) (cast hcast x) = x := by
  dsimp only [qrReadGate]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_cast_cancel _ hcast x

private theorem qrReadCount_eq {r M n : ℕ} (x : ℕ)
    (hcast : (cappedFAIObjSpec r).Resp = (qrBaseObj r M n (qrCountIdx n)).Resp) :
    qrReadCount (r := r) (M := M) (n := n) (o := qrCountIdx n) (cast hcast x) = x := by
  dsimp only [qrReadCount]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  exact cast_cast_cancel _ hcast x

private theorem qr_cons_spec_eq {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (j : Fin n) (op : Fin n) :
    let h := qrBase_cons_eq r M n j
    let resB := (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j))
      (cast (congrArg ObjSpec.Op h.symm) op)
    let resA := (mConsensusObjSpec M (Fin n)).spec (qrConsVal st j) op
    cast (congrArg ObjSpec.Dom h) resB.1 = resA.1 ∧
    qrReadCons (r := r) (M := M) (n := n) (o := qrConsIdx j) resB.2 = resA.2 := by
  intro h resB resA
  obtain ⟨h1, h2⟩ := objSpec_cast_eq h.symm (st.baseVal (qrConsIdx j)) (qrConsVal st j) rfl op
  refine ⟨?_, ?_⟩
  · have h1' : resB.1 = cast (congrArg ObjSpec.Dom h.symm) resA.1 := h1
    rw [h1']; exact cast_cast_cancel _ _ resA.1
  · have h2' : resB.2 = cast (congrArg ObjSpec.Resp h.symm) resA.2 := h2
    rw [h2']; exact qrReadCons_eq j resA.2 _

private theorem qr_gate_spec_eq {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (op : RegOp (Fin n)) :
    let h := qrBase_gate_eq r M n
    let resB := (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n))
      (cast (congrArg ObjSpec.Op h.symm) op)
    let resA := (registerObjSpec (Fin n)).spec (qrGateVal st) op
    cast (congrArg ObjSpec.Dom h) resB.1 = resA.1 ∧
    qrReadGate (r := r) (M := M) (n := n) (o := qrGateIdx n) resB.2 = resA.2 := by
  intro h resB resA
  obtain ⟨h1, h2⟩ := objSpec_cast_eq h.symm (st.baseVal (qrGateIdx n)) (qrGateVal st) rfl op
  refine ⟨?_, ?_⟩
  · have h1' : resB.1 = cast (congrArg ObjSpec.Dom h.symm) resA.1 := h1
    rw [h1']; exact cast_cast_cancel _ _ resA.1
  · have h2' : resB.2 = cast (congrArg ObjSpec.Resp h.symm) resA.2 := h2
    rw [h2']; exact qrReadGate_eq resA.2 _

private theorem qr_count_spec_eq {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n)) :
    let h := qrBase_count_eq r M n
    let resB := (qrBaseObj r M n (qrCountIdx n)).spec (st.baseVal (qrCountIdx n))
      (cast (congrArg ObjSpec.Op h.symm) ())
    let resA := (cappedFAIObjSpec r).spec (qrCountVal st) ()
    cast (congrArg ObjSpec.Dom h) resB.1 = resA.1 ∧
    qrReadCount (r := r) (M := M) (n := n) (o := qrCountIdx n) resB.2 = resA.2 := by
  intro h resB resA
  obtain ⟨h1, h2⟩ := objSpec_cast_eq h.symm (st.baseVal (qrCountIdx n)) (qrCountVal st) rfl ()
  refine ⟨?_, ?_⟩
  · have h1' : resB.1 = cast (congrArg ObjSpec.Dom h.symm) resA.1 := h1
    rw [h1']; exact cast_cast_cancel _ _ resA.1
  · have h2' : resB.2 = cast (congrArg ObjSpec.Resp h.symm) resA.2 := h2
    rw [h2']; exact qrReadCount_eq resA.2 _

/-- Extracts `(stepIdx, opId, proc, gateResp)` from a `compete` gate-read (`C2`) log step. -/
def isQrC2Step {r M n : ℕ} :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × Option (Fin n))
  | .objStep t opId p _ _ bresp .cReadGate _ _ => some (t, opId, p, qrReadGate bresp)
  | _ => none

/-- Extracts `(stepIdx, opId, proc)` from a `compete` gate-write (`C5`) log step. -/
def isQrC5Step {r M n : ℕ} :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n)
  | .objStep t opId p _ _ _ .cWriteGate _ _ => some (t, opId, p)
  | _ => none

/-- Extracts `(stepIdx, opId, proc, consResp)` from a `compete` loop step on `cons[j]`. -/
def isQrC7Step {r M n : ℕ} (j : Fin n) :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × Option (Fin n))
  | .objStep t opId p _ _ bresp (.cLoop j0) _ _ =>
    if j0 = j then some (t, opId, p, qrReadCons bresp) else none
  | _ => none

/-- Extracts `(stepIdx, opId, proc, gateResp)` from a `query` gate-read (`Q2`) log step. -/
def isQrQ2Step {r M n : ℕ} :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × Option (Fin n))
  | .objStep t opId p _ _ bresp .qReadGate _ _ => some (t, opId, p, qrReadGate bresp)
  | _ => none

/-- Extracts `(stepIdx, opId, proc, countResp)` from a `query` FAI (`Q6`) log step. -/
def isQrQ6Step {r M n : ℕ} :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × ℕ)
  | .objStep t opId p _ _ bresp (.qFai _) _ _ => some (t, opId, p, qrReadCount bresp)
  | _ => none

/-- Extracts `(stepIdx, opId, proc, proposed, consResp)` from a `query` loop step on `cons[j]`. -/
def isQrQ11Step {r M n : ℕ} (j : Fin n) :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × Fin n × Option (Fin n))
  | .objStep t opId p _ _ bresp (.qLoop cur j0) _ _ =>
    if j0 = j then some (t, opId, p, cur, qrReadCons bresp) else none
  | _ => none

/-- Extracts `(stepIdx, opId, proc, proposed, consResp)` from any `cons[j]` access step. -/
def isQrConsStep {r M n : ℕ} (j : Fin n) :
    StepLog (qrImplCore r M n) → Option (ℕ × ℕ × Fin n × Fin n × Option (Fin n))
  | .objStep t opId p _ _ bresp (.cLoop j0) _ _ =>
    if j0 = j then some (t, opId, p, p, qrReadCons bresp) else none
  | .objStep t opId p _ _ bresp (.qLoop cur j0) _ _ =>
    if j0 = j then some (t, opId, p, cur, qrReadCons bresp) else none
  | _ => none

/-- First value proposed to `cons[j]` (hence its agreed decision once accessed). -/
def consDecision {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (j : Fin n) : Option (Fin n) :=
  ((st.log.filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx2 : x ∈ l₂ := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun (heq : y = x) => hnd.1 (heq ▸ hy))).2
        (hsub y (List.mem_cons_of_mem x hy))
    have ih := nodup_length_le_of_subset xs (l₂.erase x) hnd.2 hsub'
    have hlen : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx2
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx2
    simp only [List.length_cons]
    omega

private theorem qr_cons_steps_length {r M n : ℕ} (j : Fin n) :
    ∀ l : List (StepLog (qrImplCore r M n)),
      (l.filterMap (isQrConsStep j)).length =
      (l.filterMap (isQrC7Step j)).length + (l.filterMap (isQrQ11Step j)).length
  | [] => rfl
  | e :: es => by
    have ih := qr_cons_steps_length j es
    rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_cons]
    cases e with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ =>
      dsimp only [isQrConsStep, isQrC7Step, isQrQ11Step]; exact ih
    | objStep _ _ _ _ _ _ sB _ _ =>
      cases sB with
      | cLoop j0 =>
        dsimp only [isQrConsStep, isQrC7Step, isQrQ11Step]
        by_cases hj : j0 = j
        · simp only [hj, ↓reduceIte]
          change _ + 1 = (_ + 1) + _
          omega
        · simp only [hj, ↓reduceIte]
          exact ih
      | qLoop cur j0 =>
        dsimp only [isQrConsStep, isQrC7Step, isQrQ11Step]
        by_cases hj : j0 = j
        · simp only [hj, ↓reduceIte]
          change _ + 1 = _ + (_ + 1)
          omega
        · simp only [hj, ↓reduceIte]
          exact ih
      | cReadGate | cWriteGate | qReadGate | qFai _ | done _ =>
        dsimp only [isQrConsStep, isQrC7Step, isQrQ11Step]; exact ih

private theorem filterMap_append_none {α β : Type} (f : α → Option β)
    (l : List α) {e : α} (he : f e = none) :
    (l ++ [e]).filterMap f = l.filterMap f := by
  rw [List.filterMap_append]
  simp [he]

private theorem filterMap_append_some {α β : Type} (f : α → Option β)
    (l : List α) {e : α} {b : β} (he : f e = some b) :
    (l ++ [e]).filterMap f = l.filterMap f ++ [b] := by
  rw [List.filterMap_append]
  simp [he]

private theorem consDecision_append_none {r M n : ℕ}
    (log : List (StepLog (qrImplCore r M n))) {e : StepLog (qrImplCore r M n)} (j : Fin n)
    (he : isQrConsStep j e = none) :
    (((log ++ [e]).filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) =
    ((log.filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) := by
  rw [filterMap_append_none _ _ he]

private theorem consDecision_append_some_of_some {r M n : ℕ}
    (log : List (StepLog (qrImplCore r M n))) (e : StepLog (qrImplCore r M n)) (j : Fin n)
    {d : Fin n} (hd : ((log.filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) = some d) :
    (((log ++ [e]).filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) = some d := by
  cases hce : isQrConsStep j e with
  | none => rw [filterMap_append_none _ _ hce]; exact hd
  | some b =>
    rw [filterMap_append_some _ _ hce]
    cases hfm : log.filterMap (isQrConsStep j) with
    | nil => simp [hfm] at hd
    | cons x xs =>
      rw [hfm] at hd
      simpa using hd

private theorem consDecision_mono {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)} (e : StepLog (qrImplCore r M n))
    (hlog : st'.log = st.log ++ [e]) (j : Fin n) {d : Fin n}
    (hd : consDecision st j = some d) : consDecision st' j = some d := by
  dsimp only [consDecision] at hd ⊢
  rw [hlog]
  exact consDecision_append_some_of_some st.log e j hd

private def qrBaseUpdate {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (o : Fin (n + 2)) (val : (qrBaseObj r M n o).Dom) :
    (o' : Fin (n + 2)) → (qrBaseObj r M n o').Dom :=
  fun o' => if h : o' = o then h ▸ val else st.baseVal o'

private theorem qrConsIdx_ne_gate {n : ℕ} (j : Fin n) : qrConsIdx j ≠ qrGateIdx n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [qrConsIdx, qrGateIdx] at hv
  omega

private theorem qrConsIdx_ne_count {n : ℕ} (j : Fin n) : qrConsIdx j ≠ qrCountIdx n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [qrConsIdx, qrCountIdx] at hv
  omega

private theorem qrGateIdx_ne_count (n : ℕ) : qrGateIdx n ≠ qrCountIdx n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [qrGateIdx, qrCountIdx] at hv
  omega

private theorem qrConsIdx_inj {n : ℕ} {j₁ j₂ : Fin n} (h : qrConsIdx j₁ = qrConsIdx j₂) :
    j₁ = j₂ := by
  have hv := congrArg Fin.val h
  exact Fin.ext hv

private theorem qrConsVal_update_self {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n)) (j : Fin n)
    (val : (qrBaseObj r M n (qrConsIdx j)).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j))
      (qrBaseUpdate st (qrConsIdx j) val (qrConsIdx j)) =
    cast (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j)) val := by
  dsimp only [qrBaseUpdate]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private theorem qrConsVal_update_ne {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n)) {o : Fin (n + 2)} {j : Fin n}
    (hne : qrConsIdx j ≠ o) (val : (qrBaseObj r M n o).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j))
      (qrBaseUpdate st o val (qrConsIdx j)) = qrConsVal st j := by
  dsimp only [qrBaseUpdate, qrConsVal]
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  rfl

private theorem qrGateVal_update_self {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n))
    (val : (qrBaseObj r M n (qrGateIdx n)).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
      (qrBaseUpdate st (qrGateIdx n) val (qrGateIdx n)) =
    cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n)) val := by
  dsimp only [qrBaseUpdate]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private theorem qrGateVal_update_ne {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n)) {o : Fin (n + 2)}
    (hne : qrGateIdx n ≠ o) (val : (qrBaseObj r M n o).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
      (qrBaseUpdate st o val (qrGateIdx n)) = qrGateVal st := by
  dsimp only [qrBaseUpdate, qrGateVal]
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  rfl

private theorem qrCountVal_update_self {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n))
    (val : (qrBaseObj r M n (qrCountIdx n)).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_count_eq r M n))
      (qrBaseUpdate st (qrCountIdx n) val (qrCountIdx n)) =
    cast (congrArg ObjSpec.Dom (qrBase_count_eq r M n)) val := by
  dsimp only [qrBaseUpdate]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private theorem qrCountVal_update_ne {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n)) {o : Fin (n + 2)}
    (hne : qrCountIdx n ≠ o) (val : (qrBaseObj r M n o).Dom) :
    cast (congrArg ObjSpec.Dom (qrBase_count_eq r M n))
      (qrBaseUpdate st o val (qrCountIdx n)) = qrCountVal st := by
  dsimp only [qrBaseUpdate, qrCountVal]
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  rfl

private theorem qrConsVal_baseUpdate_self {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)} (j : Fin n)
    (val : (qrBaseObj r M n (qrConsIdx j)).Dom)
    (hb : st'.baseVal = qrBaseUpdate st (qrConsIdx j) val) :
    qrConsVal st' j = cast (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j)) val := by
  dsimp only [qrConsVal]; rw [hb]; exact qrConsVal_update_self st j val

private theorem qrConsVal_baseUpdate_ne {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)} {o : Fin (n + 2)} (j : Fin n)
    (val : (qrBaseObj r M n o).Dom)
    (hb : st'.baseVal = qrBaseUpdate st o val) (hne : qrConsIdx j ≠ o) :
    qrConsVal st' j = qrConsVal st j := by
  dsimp only [qrConsVal]; rw [hb]; exact qrConsVal_update_ne st hne val

private theorem qrGateVal_baseUpdate_self {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)}
    (val : (qrBaseObj r M n (qrGateIdx n)).Dom)
    (hb : st'.baseVal = qrBaseUpdate st (qrGateIdx n) val) :
    qrGateVal st' = cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n)) val := by
  dsimp only [qrGateVal]; rw [hb]; exact qrGateVal_update_self st val

private theorem qrGateVal_baseUpdate_ne {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)} {o : Fin (n + 2)}
    (val : (qrBaseObj r M n o).Dom)
    (hb : st'.baseVal = qrBaseUpdate st o val) (hne : qrGateIdx n ≠ o) :
    qrGateVal st' = qrGateVal st := by
  dsimp only [qrGateVal]; rw [hb]; exact qrGateVal_update_ne st hne val

private theorem qrCountVal_baseUpdate_self {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)}
    (val : (qrBaseObj r M n (qrCountIdx n)).Dom)
    (hb : st'.baseVal = qrBaseUpdate st (qrCountIdx n) val) :
    qrCountVal st' = cast (congrArg ObjSpec.Dom (qrBase_count_eq r M n)) val := by
  dsimp only [qrCountVal]; rw [hb]; exact qrCountVal_update_self st val

private theorem qrCountVal_baseUpdate_ne {r M n : ℕ}
    {st st' : ImplTraceState (qrImplCore r M n)} {o : Fin (n + 2)}
    (val : (qrBaseObj r M n o).Dom)
    (hb : st'.baseVal = qrBaseUpdate st o val) (hne : qrCountIdx n ≠ o) :
    qrCountVal st' = qrCountVal st := by
  dsimp only [qrCountVal]; rw [hb]; exact qrCountVal_update_ne st hne val

/-- Log of `Q6` fetch-and-increment steps that obtained a value `≤ r`. -/
def q6PassedSteps {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n)) :
    List (ℕ × ℕ × Fin n × ℕ) :=
  (st.log.filterMap isQrQ6Step).filter (fun x => x.2.2.2 ≤ r)

/-- Consistency predicate matching `M`-consensus object state `dom` against decision `d`
and access count `len`. -/
def ConsDomMatches {n : ℕ} (M : ℕ) (d : Option (Fin n)) (len : ℕ)
    (dom : MConsDom (Fin n)) : Prop :=
  if len = 0 then dom = .fresh
  else ∃ dec, d = some dec ∧
    if len < M then dom = .active dec (M - 1 - len) else dom = .exhausted

/-- Local-state invariant for an active invocation on process `p` in `qrImplCore`. -/
def QrActiveInv {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (p : Fin n) (inv : ActiveInv (qrImplCore r M n)) : Prop :=
  match inv.localSt with
  | .cReadGate =>
    inv.op = .compete p ∧
    (∀ x ∈ st.log.filterMap isQrC2Step, x.2.1 ≠ inv.opId) ∧
    (∀ x ∈ st.log.filterMap isQrC5Step, x.2.1 ≠ inv.opId)
  | .cWriteGate =>
    inv.op = .compete p ∧
    (∀ x ∈ st.log.filterMap isQrC5Step, x.2.2 ≠ p) ∧
    ∃ c2 ∈ st.log.filterMap isQrC2Step,
      c2.1 < st.stepIdx ∧ c2.2.1 = inv.opId ∧ c2.2.2.1 = p ∧ c2.2.2.2 = none
  | .cLoop j =>
    inv.op = .compete p ∧ p.val ≤ j.val ∧
    (∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.1 = inv.opId ∧ c5.2.2 = p) ∧
    (∀ k : Fin n, j.val ≤ k.val → ∀ x ∈ st.log.filterMap (isQrC7Step k), x.2.2.1 ≠ p) ∧
    (0 < j.val → p.val < j.val → consDecision st ⟨j.val - 1, by omega⟩ = some p) ∧
    (∀ k : Fin n, p.val ≤ k.val → k.val < j.val →
      ∃ x ∈ st.log.filterMap (isQrC7Step k),
        x.2.1 = inv.opId ∧ x.2.2.1 = p ∧ x.2.2.2 = some p)
  | .qReadGate =>
    inv.op = .query ∧
    (∀ x ∈ st.log.filterMap isQrQ2Step, x.2.1 ≠ inv.opId) ∧
    (∀ x ∈ st.log.filterMap isQrQ6Step, x.2.1 ≠ inv.opId)
  | .qFai i0 =>
    inv.op = .query ∧
    (∀ x ∈ st.log.filterMap isQrQ6Step, x.2.1 ≠ inv.opId) ∧
    ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = i0 ∧
    ∃ q2 ∈ st.log.filterMap isQrQ2Step,
      q2.2.1 = inv.opId ∧ q2.2.2.2 = some i0 ∧ c5.1 < q2.1
  | .qLoop cur j =>
    inv.op = .query ∧
    (∃ q6 ∈ st.log.filterMap isQrQ6Step, q6.2.1 = inv.opId ∧ q6.2.2.2 ≤ r) ∧
    (∀ k : Fin n, j.val ≤ k.val → ∀ x ∈ st.log.filterMap (isQrQ11Step k), x.2.1 ≠ inv.opId) ∧
    cur.val ≤ j.val ∧
    (∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = cur) ∧
    (cur = j ∨ ∃ h0 : 0 < j.val, consDecision st ⟨j.val - 1, by omega⟩ = some cur)
  | .done _ => False

/-- Inductive global trace invariant for `qrImplCore` establishing gate ordering, counter
bounds, `cons[j]` access caps (`≤ r + 2 ≤ M`), prefix agreement, and return-value conditions. -/
structure QrCoreInv {r M n : ℕ} (hrM : r + 2 ≤ M)
    (st : ImplTraceState (qrImplCore r M n)) : Prop where
  trace : TraceInv (I := qrImplCore r M n) (validQrOp (n := n)) st
  proc_inv : ∀ p inv, st.proc p = some inv → QrActiveInv st p inv
  -- Gate and C2/C5/Q2 invariants
  gate_none_iff : qrGateVal st = none ↔ st.log.filterMap isQrC5Step = []
  gate_some_mem : ∀ g, qrGateVal st = some g →
    ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = g
  c5_nodup_proc : ((st.log.filterMap isQrC5Step).map (fun x => x.2.2)).Nodup
  c5_nodup_id : ((st.log.filterMap isQrC5Step).map (fun x => x.2.1)).Nodup
  c2_nodup_id : ((st.log.filterMap isQrC2Step).map (fun x => x.2.1)).Nodup
  c2_time_none : ∀ c2 ∈ st.log.filterMap isQrC2Step, c2.2.2.2 = none →
    ∀ c5 ∈ st.log.filterMap isQrC5Step, c2.1 < c5.1
  c2_time_some : ∀ c2 ∈ st.log.filterMap isQrC2Step, c2.2.2.2.isSome →
    ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.1 < c2.1
  q2_nodup_id : ((st.log.filterMap isQrQ2Step).map (fun x => x.2.1)).Nodup
  q2_time_none : ∀ q2 ∈ st.log.filterMap isQrQ2Step, q2.2.2.2 = none →
    ∀ c5 ∈ st.log.filterMap isQrC5Step, q2.1 < c5.1
  q2_time_some : ∀ q2 ∈ st.log.filterMap isQrQ2Step, ∀ g, q2.2.2.2 = some g →
    ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = g ∧ c5.1 < q2.1
  c5_has_c2 : ∀ c5 ∈ st.log.filterMap isQrC5Step,
    ∃ c2 ∈ st.log.filterMap isQrC2Step,
      c2.2.1 = c5.2.1 ∧ c2.2.2.1 = c5.2.2 ∧ c2.2.2.2 = none ∧ c2.1 < c5.1
  -- Count and Q6 invariants
  q6_nodup_id : ((st.log.filterMap isQrQ6Step).map (fun x => x.2.1)).Nodup
  count_val : qrCountVal st = (q6PassedSteps st).length + 1
  q6_passed_le : (q6PassedSteps st).length ≤ r
  q6_failed_full : ∀ x ∈ st.log.filterMap isQrQ6Step, r < x.2.2.2 →
    (q6PassedSteps st).length = r ∧ ∀ y ∈ q6PassedSteps st, y.1 < x.1
  q6_has_q2_some : ∀ q6 ∈ st.log.filterMap isQrQ6Step, ∃ i0,
    ∃ q2 ∈ st.log.filterMap isQrQ2Step,
      q2.2.1 = q6.2.1 ∧ q2.2.2.2 = some i0 ∧ q2.1 < q6.1
  -- M-consensus and C7/Q11 invariants
  q11_nodup_id : ∀ j : Fin n, ((st.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1)).Nodup
  q11_in_q6 : ∀ j : Fin n, ∀ x ∈ st.log.filterMap (isQrQ11Step j),
    x.2.1 ∈ (q6PassedSteps st).map (fun y => y.2.1)
  c7_nodup_proc : ∀ j : Fin n, ((st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1)).Nodup
  c7_in_c5 : ∀ j : Fin n, ∀ x ∈ st.log.filterMap (isQrC7Step j),
    ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.1 = x.2.1 ∧ c5.2.2 = x.2.2.1 ∧ c5.1 < x.1
  c7_eligible : ∀ j : Fin n, ∀ x ∈ st.log.filterMap (isQrC7Step j),
    x.2.2.1.val ≤ j.val ∧
    (x.2.2.1 = j ∨ ∃ h0 : 0 < j.val, consDecision st ⟨j.val - 1, by omega⟩ = some x.2.2.1)
  cons_steps_le : ∀ j : Fin n, (st.log.filterMap (isQrConsStep j)).length ≤ r + 2
  cons_val_eq : ∀ j : Fin n,
    ConsDomMatches M (consDecision st j) (st.log.filterMap (isQrConsStep j)).length
      (qrConsVal st j)
  cons_steps_resp : ∀ j : Fin n, ∀ x ∈ st.log.filterMap (isQrConsStep j),
    x.2.2.2.2 = consDecision st j ∧ x.2.2.2.2.isSome
  cons_prefix_agree : ∀ j : Fin n, ∀ w : Fin n, consDecision st j = some w →
    w.val ≤ j.val ∧ (∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.2 = w) ∧
    ∀ k : Fin n, w.val ≤ k.val → k.val ≤ j.val → consDecision st k = some w
  -- Record invariants
  rec_compete_ret : ∀ rec ∈ st.records, ∀ p tEnd r',
    rec.op = .compete p → rec.retInfo = some (tEnd, r') →
    p = rec.proc ∧
    ((r' = .compete true ∧
        (∃ nPos : 0 < n, consDecision st ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some p) ∧
        ∃ c5 ∈ st.log.filterMap isQrC5Step, c5.2.1 = rec.opId ∧ c5.2.2 = p ∧ c5.1 < tEnd) ∨
      (r' = .compete false ∧ (∃ c5 ∈ st.log.filterMap isQrC5Step, c5.1 < tEnd) ∧
        ((∃ c2 ∈ st.log.filterMap isQrC2Step,
            c2.1 = tEnd ∧ c2.2.1 = rec.opId ∧ c2.2.2.2.isSome) ∨
          (∃ j : Fin n, ∃ c7 ∈ st.log.filterMap (isQrC7Step j),
            c7.1 = tEnd ∧ c7.2.1 = rec.opId ∧ c7.2.2.2 ≠ some p))))
  rec_query_ret : ∀ rec ∈ st.records, ∀ tEnd r',
    rec.op = .query → rec.retInfo = some (tEnd, r') →
    ((∃ w, r' = .query (some w) ∧
        (∃ nPos : 0 < n, consDecision st ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some w) ∧
        ∃ q6 ∈ st.log.filterMap isQrQ6Step, q6.2.1 = rec.opId ∧ q6.2.2.2 ≤ r ∧ q6.1 < tEnd) ∨
      (r' = .query none ∧
        ((∃ q2 ∈ st.log.filterMap isQrQ2Step,
            q2.1 = tEnd ∧ q2.2.1 = rec.opId ∧ q2.2.2.2 = none) ∨
          (∃ q6 ∈ st.log.filterMap isQrQ6Step,
            q6.1 = tEnd ∧ q6.2.1 = rec.opId ∧ r < q6.2.2.2))))

private theorem qrCoreInv_init (r M n : ℕ) (hrM : r + 2 ≤ M) :
    QrCoreInv hrM (initTraceState (qrImplCore r M n)) := by
  refine ⟨traceInv_init _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p inv h; simp [initTraceState] at h
  · constructor
    · intro _; rfl
    · intro _
      dsimp only [qrGateVal, initTraceState]
      exact cast_eq_init (qrBase_gate_eq r M n) (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
  · intro g hg
    have hnone : qrGateVal (initTraceState (qrImplCore r M n)) = none := by
      dsimp only [qrGateVal, initTraceState]
      exact cast_eq_init (qrBase_gate_eq r M n) (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
    rw [hnone] at hg; cases hg
  · simp [initTraceState]
  · simp [initTraceState]
  · simp [initTraceState]
  · intro c2 hc2; simp [initTraceState] at hc2
  · intro c2 hc2; simp [initTraceState] at hc2
  · simp [initTraceState]
  · intro q2 hq2; simp [initTraceState] at hq2
  · intro q2 hq2; simp [initTraceState] at hq2
  · intro c5 hc5; simp [initTraceState] at hc5
  · simp [initTraceState]
  · change qrCountVal (initTraceState (qrImplCore r M n)) = 1
    dsimp only [qrCountVal, initTraceState]
    exact cast_eq_init (qrBase_count_eq r M n) (congrArg ObjSpec.Dom (qrBase_count_eq r M n))
  · simp [q6PassedSteps, initTraceState]
  · intro x hx; simp [initTraceState] at hx
  · intro q6 hq6; simp [initTraceState] at hq6
  · intro j; simp [initTraceState]
  · intro j x hx; simp [initTraceState] at hx
  · intro j; simp [initTraceState]
  · intro j x hx; simp [initTraceState] at hx
  · intro j x hx; simp [initTraceState] at hx
  · intro j; simp [initTraceState]
  · intro j
    change ConsDomMatches M none 0 (qrConsVal (initTraceState (qrImplCore r M n)) j)
    dsimp only [ConsDomMatches]
    simp only [↓reduceIte]
    dsimp only [qrConsVal, initTraceState]
    have hinit := cast_eq_init (qrBase_cons_eq r M n j)
      (congrArg ObjSpec.Dom (qrBase_cons_eq r M n j))
    have hne : M ≠ 0 := by omega
    simpa [mConsensusObjSpec, hne] using hinit
  · intro j x hx; simp [initTraceState] at hx
  · intro j w hw; simp [consDecision, initTraceState] at hw
  · intro rec hrec; simp [initTraceState] at hrec
  · intro rec hrec; simp [initTraceState] at hrec

private theorem proc_opId_ne_of_ne {r M n : ℕ}
    {st : ImplTraceState (qrImplCore r M n)}
    (htr : TraceInv (I := qrImplCore r M n) (validQrOp (n := n)) st)
    {p q : Fin n} {invp invq : ActiveInv (qrImplCore r M n)}
    (hp : st.proc p = some invp) (hq : st.proc q = some invq) (hqp : q ≠ p) :
    invq.opId ≠ invp.opId := by
  intro heq
  obtain ⟨_, rp, hrp, hrp_id, hrp_p, _, _⟩ := htr.proc_active p invp hp
  obtain ⟨_, rq, hrq, hrq_id, hrq_p, _, _⟩ := htr.proc_active q invq hq
  have hreq : rq = rp :=
    opRecord_eq_of_opId_eq htr.records_nodup hrq hrp (hrq_id.trans (heq.trans hrp_id.symm))
  have hpeq : q = p := by rw [← hrq_p, ← hrp_p, hreq]
  exact hqp hpeq

private def eligibleC7Procs {r M n : ℕ} (st : ImplTraceState (qrImplCore r M n))
    (j : Fin n) : List (Fin n) :=
  if h0 : 0 < j.val then
    match consDecision st ⟨j.val - 1, by omega⟩ with
    | some u => [j, u]
    | none => [j]
  else [j]

private theorem eligibleC7Procs_length_le {r M n : ℕ}
    (st : ImplTraceState (qrImplCore r M n)) (j : Fin n) :
    (eligibleC7Procs st j).length ≤ 2 := by
  dsimp only [eligibleC7Procs]
  split
  · cases consDecision st _ <;> simp
  · simp

/-- At most two `compete` (`C7`) accesses can target each consensus object `cons[j]`. -/
theorem qr_c7_length_le_two {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st) (j : Fin n) :
    (st.log.filterMap (isQrC7Step j)).length ≤ 2 := by
  have hsub : ∀ p ∈ (st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1),
      p ∈ eligibleC7Procs st j := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩
    obtain ⟨_, helig⟩ := hinv.c7_eligible j x hx
    dsimp only [eligibleC7Procs]
    rcases helig with rfl | ⟨h0, hd⟩
    · split
      · cases consDecision st _ <;> simp
      · simp
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      rw [hd]; simp
  have hlen := nodup_length_le_of_subset _ _ (hinv.c7_nodup_proc j) hsub
  rw [List.length_map] at hlen
  exact le_trans hlen (eligibleC7Procs_length_le st j)

private theorem qr_c7_lt_two_of_proc {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    {j : Fin n} (hloc : inv.localSt = .cLoop j) :
    (st.log.filterMap (isQrC7Step j)).length < 2 := by
  have hact := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hact
  rw [hloc] at hact
  rcases hact with ⟨_, hple, _, hnot, hprev, _⟩
  have hpnot : p ∉ (st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1) := by
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨x, hx, hxp⟩
    exact hnot j (Nat.le_refl _) x hx hxp
  have hnd : (p :: (st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1)).Nodup :=
    List.nodup_cons.2 ⟨hpnot, hinv.c7_nodup_proc j⟩
  have hsub : ∀ r0 ∈ p :: (st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1),
      r0 ∈ eligibleC7Procs st j := by
    intro r0 hr
    rcases List.mem_cons.1 hr with hrp | hqm
    · rw [hrp]
      dsimp only [eligibleC7Procs]
      by_cases hpj : p = j
      · subst hpj
        split
        · cases consDecision st _ <;> simp
        · simp
      · have hp_lt : p.val < j.val := Nat.lt_of_le_of_ne hple (fun h => hpj (Fin.ext h))
        have hj0 : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hp_lt
        rw [dite_eq_left_of_eq_true (eq_true hj0)]
        rw [hprev hj0 hp_lt]; simp
    · rw [List.mem_map] at hqm
      rcases hqm with ⟨x, hx, rfl⟩
      obtain ⟨_, helig⟩ := hinv.c7_eligible j x hx
      dsimp only [eligibleC7Procs]
      rcases helig with rfl | ⟨h0, hd⟩
      · split
        · cases consDecision st _ <;> simp
        · simp
      · rw [dite_eq_left_of_eq_true (eq_true h0)]
        rw [hd]; simp
  have hlen := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons, List.length_map] at hlen
  have hle2 := eligibleC7Procs_length_le st j
  omega

/-- At most `r` `query` (`Q11`) accesses can target each consensus object `cons[j]`. -/
theorem qr_q11_length_le_r {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st) (j : Fin n) :
    (st.log.filterMap (isQrQ11Step j)).length ≤ r := by
  have hlen := nodup_length_le_of_subset _ _ (hinv.q11_nodup_id j) (fun id hid => by
    rw [List.mem_map] at hid
    rcases hid with ⟨x, hx, rfl⟩
    exact hinv.q11_in_q6 j x hx)
  rw [List.length_map, List.length_map] at hlen
  exact le_trans hlen hinv.q6_passed_le

private theorem qr_q11_lt_r_of_proc {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    {cur j : Fin n} (hloc : inv.localSt = .qLoop cur j) :
    (st.log.filterMap (isQrQ11Step j)).length < r := by
  have hact := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hact
  rw [hloc] at hact
  rcases hact with ⟨_, ⟨q6, hq6m, hq6id, hq6le⟩, hnot, _, _, _⟩
  have hidnot : inv.opId ∉ (st.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1) := by
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨x, hx, hxi⟩
    exact hnot j (Nat.le_refl _) x hx hxi
  have hnd : (inv.opId :: (st.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1)).Nodup :=
    List.nodup_cons.2 ⟨hidnot, hinv.q11_nodup_id j⟩
  have hsub : ∀ id ∈ inv.opId :: (st.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1),
      id ∈ (q6PassedSteps st).map (fun y => y.2.1) := by
    intro id hid
    rcases List.mem_cons.1 hid with rfl | hqm
    · refine List.mem_map.2 ⟨q6, ?_, hq6id⟩
      exact List.mem_filter.2 ⟨hq6m, by simpa using hq6le⟩
    · rw [List.mem_map] at hqm
      rcases hqm with ⟨x, hx, rfl⟩
      exact hinv.q11_in_q6 j x hx
  have hlen := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons, List.length_map] at hlen
  have hle := hinv.q6_passed_le
  omega

private theorem isQrC2Step_obj_opId {r M n : ℕ} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrC2Step (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.2.1 = opId := by
  cases s0 <;> simp [isQrC2Step] at h
  rcases h with rfl; rfl

private theorem isQrC5Step_obj_eq {r M n : ℕ} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrC5Step (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.1 = t ∧ x.2.1 = opId ∧ x.2.2 = p := by
  cases s0 <;> simp [isQrC5Step] at h
  rcases h with rfl; exact ⟨rfl, rfl, rfl⟩

private theorem isQrC7Step_obj_proc {r M n : ℕ} {k : Fin n} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrC7Step k (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.2.2.1 = p := by
  cases s0 <;> simp [isQrC7Step] at h
  rcases h with ⟨_, rfl⟩; rfl

private theorem isQrQ2Step_obj_opId {r M n : ℕ} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrQ2Step (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.2.1 = opId := by
  cases s0 <;> simp [isQrQ2Step] at h
  rcases h with rfl; rfl

private theorem isQrQ6Step_obj_opId {r M n : ℕ} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrQ6Step (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.2.1 = opId := by
  cases s0 <;> simp [isQrQ6Step] at h
  rcases h with rfl; rfl

private theorem isQrQ11Step_obj_opId {r M n : ℕ} {k : Fin n} {t opId : ℕ} {p : Fin n}
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {s0 s1 : QrCoreState n} {ret : Option (QrResp n)} {x}
    (h : isQrQ11Step k (StepLog.objStep t opId p o bop bresp s0 s1 ret) = some x) :
    x.2.1 = opId := by
  cases s0 <;> simp [isQrQ11Step] at h
  rcases h with ⟨_, rfl⟩; rfl

private theorem qrActiveInv_preserved_objStep {r M n : ℕ}
    (st st' : ImplTraceState (qrImplCore r M n))
    (htr : TraceInv (I := qrImplCore r M n) (validQrOp (n := n)) st)
    (p : Fin n) (inv : ActiveInv (qrImplCore r M n)) (hp : st.proc p = some inv)
    (q : Fin n) (invq : ActiveInv (qrImplCore r M n)) (hq : st.proc q = some invq)
    (hqp : q ≠ p) (hidx : st'.stepIdx = st.stepIdx + 1)
    {o : Fin (n + 2)} {bop : (qrBaseObj r M n o).Op} {bresp : (qrBaseObj r M n o).Resp}
    {sAfter : QrCoreState n} {ret : Option (QrResp n)}
    (hlog : st'.log =
      st.log ++ [.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret])
    (hact : QrActiveInv st q invq) :
    QrActiveInv st' q invq := by
  have hidne := proc_opId_ne_of_ne htr hp hq hqp
  dsimp only [QrActiveInv] at hact ⊢
  cases hs : invq.localSt with
  | done _ => rw [hs] at hact; exact hact
  | cReadGate =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, hc2, hc5⟩
    refine ⟨hop, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hc2 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrC2Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrC2Step_obj_opId hfe]; exact hidne.symm
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hc5 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrC5Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [(isQrC5Step_obj_eq hfe).2.1]; exact hidne.symm
  | cWriteGate =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, hc5, c2, hc2m, hc2t, hc2id, hc2p, hc2r⟩
    refine ⟨hop, fun x hx => ?_, c2, ?_, ?_, hc2id, hc2p, hc2r⟩
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hc5 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrC5Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [(isQrC5Step_obj_eq hfe).2.2]; exact hqp.symm
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc2m
    · omega
  | cLoop k =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, hqle, ⟨c5, hc5m, hc5id, hc5p⟩, hnot, hprev, hwin⟩
    refine ⟨hop, hqle, ⟨c5, ?_, hc5id, hc5p⟩, fun m hkm x hx => ?_, fun hk0 hqk => ?_,
      fun m hqm hmk => ?_⟩
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hnot m hkm x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrC7Step m
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrC7Step_obj_proc hfe]; exact hqp.symm
    · exact consDecision_mono _ hlog _ (hprev hk0 hqk)
    · obtain ⟨x, hxm, hxid, hxp, hxr⟩ := hwin m hqm hmk
      exact ⟨x, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hxm,
        hxid, hxp, hxr⟩
  | qReadGate =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, hq2, hq6⟩
    refine ⟨hop, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hq2 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrQ2Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrQ2Step_obj_opId hfe]; exact hidne.symm
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hq6 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrQ6Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrQ6Step_obj_opId hfe]; exact hidne.symm
  | qFai i0 =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, hq6, c5, hc5m, hc5p, q2, hq2m, hq2id, hq2r, hc5q2⟩
    refine ⟨hop, fun x hx => ?_, c5, ?_, hc5p, q2, ?_, hq2id, hq2r, hc5q2⟩
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hq6 x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrQ6Step
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrQ6Step_obj_opId hfe]; exact hidne.symm
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq2m
  | qLoop cur k =>
    rw [hs] at hact; dsimp only at hact ⊢
    rcases hact with ⟨hop, ⟨q6, hq6m, hq6id, hq6le⟩, hnot, hcurle, ⟨c5, hc5m, hc5p⟩, hcur⟩
    refine ⟨hop, ⟨q6, ?_, hq6id, hq6le⟩, fun m hkm x hx => ?_, hcurle, ⟨c5, ?_, hc5p⟩, ?_⟩
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq6m
    · rw [hlog, List.filterMap_append] at hx
      rcases List.mem_append.1 hx with hx1 | hx2
      · exact hnot m hkm x hx1
      · simp only [List.filterMap_cons, List.filterMap_nil] at hx2
        cases hfe : isQrQ11Step m
            (.objStep st.stepIdx inv.opId p o bop bresp inv.localSt sAfter ret) with
        | none => simp [hfe] at hx2
        | some y =>
          rw [hfe] at hx2; simp only [List.mem_singleton] at hx2
          subst hx2; rw [isQrQ11Step_obj_opId hfe]; exact hidne.symm
    · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m
    · rcases hcur with rfl | ⟨h0, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h0, consDecision_mono _ hlog _ hd⟩

private theorem qrRecordsInv_preserve {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st st' : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (hrec_eq : st'.records = st.records) (e : StepLog (qrImplCore r M n))
    (hlog : st'.log = st.log ++ [e]) :
    (∀ rec ∈ st'.records, ∀ p tEnd r',
      rec.op = .compete p → rec.retInfo = some (tEnd, r') →
      p = rec.proc ∧
      ((r' = .compete true ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some p) ∧
          ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.1 = rec.opId ∧ c5.2.2 = p ∧ c5.1 < tEnd) ∨
        (r' = .compete false ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.1 < tEnd) ∧
          ((∃ c2 ∈ st'.log.filterMap isQrC2Step,
              c2.1 = tEnd ∧ c2.2.1 = rec.opId ∧ c2.2.2.2.isSome) ∨
            (∃ j : Fin n, ∃ c7 ∈ st'.log.filterMap (isQrC7Step j),
              c7.1 = tEnd ∧ c7.2.1 = rec.opId ∧ c7.2.2.2 ≠ some p))))) ∧
    (∀ rec ∈ st'.records, ∀ tEnd r',
      rec.op = .query → rec.retInfo = some (tEnd, r') →
      ((∃ w, r' = .query (some w) ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some w) ∧
          ∃ q6 ∈ st'.log.filterMap isQrQ6Step, q6.2.1 = rec.opId ∧ q6.2.2.2 ≤ r ∧ q6.1 < tEnd) ∨
        (r' = .query none ∧
          ((∃ q2 ∈ st'.log.filterMap isQrQ2Step,
              q2.1 = tEnd ∧ q2.2.1 = rec.opId ∧ q2.2.2.2 = none) ∨
            (∃ q6 ∈ st'.log.filterMap isQrQ6Step,
              q6.1 = tEnd ∧ q6.2.1 = rec.opId ∧ r < q6.2.2.2))))) := by
  rw [hrec_eq]
  refine ⟨fun rec hrec p tEnd r' hop hri => ?_, fun rec hrec tEnd r' hop hri => ?_⟩
  · obtain ⟨hp, hbr⟩ := hinv.rec_compete_ret rec hrec p tEnd r' hop hri
    refine ⟨hp, ?_⟩
    rcases hbr with ⟨hr1, ⟨nPos, hdec⟩, c5, hc5m, hc5id, hc5p, hc5t⟩ |
        ⟨hr1, ⟨c5, hc5m, hc5t⟩, hfail⟩
    · refine Or.inl ⟨hr1, ⟨nPos, consDecision_mono _ hlog _ hdec⟩,
        c5, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m, hc5id, hc5p, hc5t⟩
    · refine Or.inr ⟨hr1, ⟨c5, ?_, hc5t⟩, ?_⟩
      · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m
      · rcases hfail with ⟨c2, hc2m, h1, h2, h3⟩ | ⟨j, c7, hc7m, h1, h2, h3⟩
        · exact Or.inl ⟨c2, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc2m,
            h1, h2, h3⟩
        · exact Or.inr ⟨j, c7, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc7m,
            h1, h2, h3⟩
  · obtain hbr := hinv.rec_query_ret rec hrec tEnd r' hop hri
    rcases hbr with ⟨w, hr1, ⟨nPos, hdec⟩, q6, hq6m, h1, h2, h3⟩ | ⟨hr1, hnone⟩
    · refine Or.inl ⟨w, hr1, ⟨nPos, consDecision_mono _ hlog _ hdec⟩, q6, ?_, h1, h2, h3⟩
      · rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq6m
    · refine Or.inr ⟨hr1, ?_⟩
      rcases hnone with ⟨q2, hq2m, h1, h2, h3⟩ | ⟨q6, hq6m, h1, h2, h3⟩
      · exact Or.inl ⟨q2, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq2m,
          h1, h2, h3⟩
      · exact Or.inr ⟨q6, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq6m,
          h1, h2, h3⟩

private theorem qrRecordsInv_complete {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st st' : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (p : Fin n) (inv : ActiveInv (qrImplCore r M n)) (hp : st.proc p = some inv)
    (resp : QrResp n)
    (hrec_eq : st'.records = st.records.map (completeRec inv.opId st.stepIdx resp))
    (e : StepLog (qrImplCore r M n)) (hlog : st'.log = st.log ++ [e])
    (hnew_comp : ∀ q, inv.op = .compete q →
      q = p ∧
      ((resp = .compete true ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some q) ∧
          ∃ c5 ∈ st'.log.filterMap isQrC5Step,
            c5.2.1 = inv.opId ∧ c5.2.2 = q ∧ c5.1 < st.stepIdx) ∨
        (resp = .compete false ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.1 < st.stepIdx) ∧
          ((∃ c2 ∈ st'.log.filterMap isQrC2Step,
              c2.1 = st.stepIdx ∧ c2.2.1 = inv.opId ∧ c2.2.2.2.isSome) ∨
            (∃ j : Fin n, ∃ c7 ∈ st'.log.filterMap (isQrC7Step j),
              c7.1 = st.stepIdx ∧ c7.2.1 = inv.opId ∧ c7.2.2.2 ≠ some q)))))
    (hnew_query : inv.op = .query →
      ((∃ w, resp = .query (some w) ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some w) ∧
          ∃ q6 ∈ st'.log.filterMap isQrQ6Step,
            q6.2.1 = inv.opId ∧ q6.2.2.2 ≤ r ∧ q6.1 < st.stepIdx) ∨
        (resp = .query none ∧
          ((∃ q2 ∈ st'.log.filterMap isQrQ2Step,
              q2.1 = st.stepIdx ∧ q2.2.1 = inv.opId ∧ q2.2.2.2 = none) ∨
            (∃ q6 ∈ st'.log.filterMap isQrQ6Step,
              q6.1 = st.stepIdx ∧ q6.2.1 = inv.opId ∧ r < q6.2.2.2))))) :
    (∀ rec ∈ st'.records, ∀ q tEnd r',
      rec.op = .compete q → rec.retInfo = some (tEnd, r') →
      q = rec.proc ∧
      ((r' = .compete true ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some q) ∧
          ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.1 = rec.opId ∧ c5.2.2 = q ∧ c5.1 < tEnd) ∨
        (r' = .compete false ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.1 < tEnd) ∧
          ((∃ c2 ∈ st'.log.filterMap isQrC2Step,
              c2.1 = tEnd ∧ c2.2.1 = rec.opId ∧ c2.2.2.2.isSome) ∨
            (∃ j : Fin n, ∃ c7 ∈ st'.log.filterMap (isQrC7Step j),
              c7.1 = tEnd ∧ c7.2.1 = rec.opId ∧ c7.2.2.2 ≠ some q))))) ∧
    (∀ rec ∈ st'.records, ∀ tEnd r',
      rec.op = .query → rec.retInfo = some (tEnd, r') →
      ((∃ w, r' = .query (some w) ∧
          (∃ nPos : 0 < n, consDecision st' ⟨n - 1, Nat.sub_lt nPos Nat.one_pos⟩ = some w) ∧
          ∃ q6 ∈ st'.log.filterMap isQrQ6Step, q6.2.1 = rec.opId ∧ q6.2.2.2 ≤ r ∧ q6.1 < tEnd) ∨
        (r' = .query none ∧
          ((∃ q2 ∈ st'.log.filterMap isQrQ2Step,
              q2.1 = tEnd ∧ q2.2.1 = rec.opId ∧ q2.2.2.2 = none) ∨
            (∃ q6 ∈ st'.log.filterMap isQrQ6Step,
              q6.1 = tEnd ∧ q6.2.1 = rec.opId ∧ r < q6.2.2.2))))) := by
  obtain ⟨_, rec0, hrec0, hrec0_id, hrec0_p, hrec0_op, _⟩ := hinv.trace.proc_active p inv hp
  rw [hrec_eq]
  refine ⟨fun rec hrec q tEnd r' hop hri => ?_, fun rec hrec tEnd r' hop hri => ?_⟩
  · rw [List.mem_map] at hrec
    rcases hrec with ⟨recOld, hrecOld, rfl⟩
    by_cases hid : recOld.opId = inv.opId
    · have hreq :=
        opRecord_eq_of_opId_eq hinv.trace.records_nodup hrecOld hrec0 (hid.trans hrec0_id.symm)
      simp only [completeRec, hid, ↓reduceIte] at hop
      have hrec_id : (completeRec inv.opId st.stepIdx resp recOld).opId = inv.opId := by
        simp [completeRec, hid]
      have hrec_proc : (completeRec inv.opId st.stepIdx resp recOld).proc = p := by
        simp [completeRec, hid]; rw [hreq, hrec0_p]
      have hrec_ret : (completeRec inv.opId st.stepIdx resp recOld).retInfo =
          some (st.stepIdx, (resp : (qrObjSpec r n).Resp)) := by
        simp [completeRec, hid]; rfl
      rw [hrec_ret] at hri
      have ht : tEnd = st.stepIdx := (Prod.ext_iff.1 (Option.some.inj hri)).1.symm
      have hr : r' = resp := (Prod.ext_iff.1 (Option.some.inj hri)).2.symm
      subst ht; subst hr
      rw [hreq, hrec0_op] at hop
      obtain ⟨hqp, hbr⟩ := hnew_comp q hop
      rw [hrec_proc, hrec_id]
      exact ⟨hqp, hbr⟩
    · simp only [completeRec, hid, ↓reduceIte] at hop hri ⊢
      obtain ⟨hq, hbr⟩ := hinv.rec_compete_ret recOld hrecOld q tEnd r' hop hri
      refine ⟨hq, ?_⟩
      rcases hbr with ⟨hr1, ⟨nPos, hdec⟩, c5, hc5m, hc5id, hc5p, hc5t⟩ |
          ⟨hr1, ⟨c5, hc5m, hc5t⟩, hfail⟩
      · exact Or.inl ⟨hr1, ⟨nPos, consDecision_mono _ hlog _ hdec⟩,
          c5, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m,
          hc5id, hc5p, hc5t⟩
      · refine Or.inr ⟨hr1,
          ⟨c5, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc5m, hc5t⟩, ?_⟩
        rcases hfail with ⟨c2, hc2m, h1, h2, h3⟩ | ⟨j, c7, hc7m, h1, h2, h3⟩
        · exact Or.inl
            ⟨c2, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc2m, h1, h2, h3⟩
        · exact Or.inr
            ⟨j, c7, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hc7m,
              h1, h2, h3⟩
  · rw [List.mem_map] at hrec
    rcases hrec with ⟨recOld, hrecOld, rfl⟩
    by_cases hid : recOld.opId = inv.opId
    · have hreq :=
        opRecord_eq_of_opId_eq hinv.trace.records_nodup hrecOld hrec0 (hid.trans hrec0_id.symm)
      have hrec_id : (completeRec inv.opId st.stepIdx resp recOld).opId = inv.opId := by
        simp [completeRec, hid]
      have hrec_ret : (completeRec inv.opId st.stepIdx resp recOld).retInfo =
          some (st.stepIdx, (resp : (qrObjSpec r n).Resp)) := by
        simp [completeRec, hid]; rfl
      simp only [completeRec, hid, ↓reduceIte] at hop
      rw [hrec_ret] at hri
      have ht : tEnd = st.stepIdx := (Prod.ext_iff.1 (Option.some.inj hri)).1.symm
      have hr : r' = resp := (Prod.ext_iff.1 (Option.some.inj hri)).2.symm
      subst ht; subst hr
      rw [hreq, hrec0_op] at hop
      rw [hrec_id]; exact hnew_query hop
    · simp only [completeRec, hid, ↓reduceIte] at hop hri ⊢
      rcases hinv.rec_query_ret recOld hrecOld tEnd r' hop hri with
        ⟨w, hr1, ⟨nPos, hdec⟩, q6, hq6m, h1, h2, h3⟩ | ⟨hr1, hnone⟩
      · exact Or.inl ⟨w, hr1, ⟨nPos, consDecision_mono _ hlog _ hdec⟩,
          q6, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq6m, h1, h2, h3⟩
      · refine Or.inr ⟨hr1, ?_⟩
        rcases hnone with ⟨q2, hq2m, h1, h2, h3⟩ | ⟨q6, hq6m, h1, h2, h3⟩
        · exact Or.inl
            ⟨q2, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq2m, h1, h2, h3⟩
        · exact Or.inr
            ⟨q6, by rw [hlog, List.filterMap_append]; exact List.mem_append_left _ hq6m, h1, h2, h3⟩

private theorem qrCoreInv_invoke {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (p : Fin n) (op : QrOp n) (ha : ValidAction (validQrOp (n := n)) st (.invoke p op)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.invoke p op)) := by
  have htr' := traceInv_step hinv.trace ha
  rcases ha with ⟨hp_none, hop_valid⟩
  have hstep_eq := stepTrace_invoke_none (qrImplCore r M n) st p op hp_none
  have hinv_id_lt : ∀ {α : Type} (f : StepLog (qrImplCore r M n) → Option α)
      (x : α) (hx : x ∈ st.log.filterMap f),
      ∃ e ∈ st.log, f e = some x := fun f x hx => List.mem_filterMap.1 hx
  have hc2_no : ∀ x ∈ st.log.filterMap isQrC2Step, x.2.1 ≠ st.stepIdx := by
    intro x hx heq
    obtain ⟨e, he, hfx⟩ := hinv_id_lt isQrC2Step x hx
    cases e with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC2Step] at hfx
    | objStep t opId q _ _ bresp s0 _ _ =>
      have hid := isQrC2Step_obj_opId hfx
      have ht_lt := (hinv.trace.log_records _ he).1
      obtain ⟨rec, hrec, hrec_id, _, hst, _⟩ := (hinv.trace.log_records _ he).2
      have hrb := (hinv.trace.records_bounds rec hrec).1
      rw [hid, ← hrec_id, hrb] at heq; omega
  have hc5_no : ∀ x ∈ st.log.filterMap isQrC5Step, x.2.1 ≠ st.stepIdx := by
    intro x hx heq
    obtain ⟨e, he, hfx⟩ := hinv_id_lt isQrC5Step x hx
    cases e with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfx
    | objStep t opId q _ _ bresp s0 _ _ =>
      have hid := (isQrC5Step_obj_eq hfx).2.1
      have ht_lt := (hinv.trace.log_records _ he).1
      obtain ⟨rec, hrec, hrec_id, _, hst, _⟩ := (hinv.trace.log_records _ he).2
      have hrb := (hinv.trace.records_bounds rec hrec).1
      rw [hid, ← hrec_id, hrb] at heq; omega
  have hq2_no : ∀ x ∈ st.log.filterMap isQrQ2Step, x.2.1 ≠ st.stepIdx := by
    intro x hx heq
    obtain ⟨e, he, hfx⟩ := hinv_id_lt isQrQ2Step x hx
    cases e with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfx
    | objStep t opId q _ _ bresp s0 _ _ =>
      have hid := isQrQ2Step_obj_opId hfx
      have ht_lt := (hinv.trace.log_records _ he).1
      obtain ⟨rec, hrec, hrec_id, _, hst, _⟩ := (hinv.trace.log_records _ he).2
      have hrb := (hinv.trace.records_bounds rec hrec).1
      rw [hid, ← hrec_id, hrb] at heq; omega
  have hq6_no : ∀ x ∈ st.log.filterMap isQrQ6Step, x.2.1 ≠ st.stepIdx := by
    intro x hx heq
    obtain ⟨e, he, hfx⟩ := hinv_id_lt isQrQ6Step x hx
    cases e with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfx
    | objStep t opId q _ _ bresp s0 _ _ =>
      have hid := isQrQ6Step_obj_opId hfx
      have ht_lt := (hinv.trace.log_records _ he).1
      obtain ⟨rec, hrec, hrec_id, _, hst, _⟩ := (hinv.trace.log_records _ he).2
      have hrb := (hinv.trace.records_bounds rec hrec).1
      rw [hid, ← hrec_id, hrb] at heq; omega
  have hfm_c2 :
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap isQrC2Step =
      st.log.filterMap isQrC2Step :=
    filterMap_append_none isQrC2Step st.log rfl
  have hfm_c5 :
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap isQrC5Step =
      st.log.filterMap isQrC5Step :=
    filterMap_append_none isQrC5Step st.log rfl
  have hfm_q2 :
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap isQrQ2Step =
      st.log.filterMap isQrQ2Step :=
    filterMap_append_none isQrQ2Step st.log rfl
  have hfm_q6 :
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap isQrQ6Step =
      st.log.filterMap isQrQ6Step :=
    filterMap_append_none isQrQ6Step st.log rfl
  have hfm_c7 : ∀ j : Fin n,
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap (isQrC7Step j) =
      st.log.filterMap (isQrC7Step j) :=
    fun j => filterMap_append_none (isQrC7Step j) st.log rfl
  have hfm_q11 : ∀ j : Fin n,
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap (isQrQ11Step j) =
      st.log.filterMap (isQrQ11Step j) :=
    fun j => filterMap_append_none (isQrQ11Step j) st.log rfl
  have hfm_cons : ∀ j : Fin n,
      (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap (isQrConsStep j) =
      st.log.filterMap (isQrConsStep j) :=
    fun j => filterMap_append_none (isQrConsStep j) st.log rfl
  rw [hstep_eq]
  refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q invq hq
    dsimp only at hq
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      cases op with
      | compete pid =>
        have hpid : pid = q := by simpa [validQrOp] using hop_valid
        subst hpid
        dsimp only [QrActiveInv, qrImplCore]
        refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_filterMap.1 hx with ⟨y, hy, hfy⟩
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact hc2_no x (List.mem_filterMap.2 ⟨y, hy1, hfy⟩)
          · rcases List.mem_singleton.1 hy2 with rfl; simp [isQrC2Step] at hfy
        · rcases List.mem_filterMap.1 hx with ⟨y, hy, hfy⟩
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact hc5_no x (List.mem_filterMap.2 ⟨y, hy1, hfy⟩)
          · rcases List.mem_singleton.1 hy2 with rfl; simp [isQrC5Step] at hfy
      | query =>
        dsimp only [QrActiveInv, qrImplCore]
        refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_filterMap.1 hx with ⟨y, hy, hfy⟩
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact hq2_no x (List.mem_filterMap.2 ⟨y, hy1, hfy⟩)
          · rcases List.mem_singleton.1 hy2 with rfl; simp [isQrQ2Step] at hfy
        · rcases List.mem_filterMap.1 hx with ⟨y, hy, hfy⟩
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact hq6_no x (List.mem_filterMap.2 ⟨y, hy1, hfy⟩)
          · rcases List.mem_singleton.1 hy2 with rfl; simp [isQrQ6Step] at hfy
    · have hqu :
          Function.update st.proc p
            (some ⟨st.stepIdx, (op : (qrObjSpec r n).Op),
              (qrImplCore r M n).startOp p op⟩) q =
          st.proc q := by simp [Function.update, hqp]
      rw [hqu] at hq
      have hact := hinv.proc_inv q invq hq
      dsimp only [QrActiveInv] at hact ⊢
      cases hs : invq.localSt with
      | done _ => rw [hs] at hact; exact hact
      | cReadGate =>
        rw [hs] at hact; dsimp only at hact ⊢
        rw [hfm_c2, hfm_c5]; exact hact
      | cWriteGate =>
        rw [hs] at hact; dsimp only at hact ⊢
        rcases hact with ⟨h1, h2, c2, h3, h4, h5⟩
        refine ⟨h1, by rw [hfm_c5]; exact h2, c2,
          by rw [hfm_c2]; exact h3, Nat.lt_succ_of_lt h4, h5⟩
      | cLoop j =>
        rw [hs] at hact; dsimp only at hact ⊢
        rcases hact with ⟨h1, h2, ⟨c5, hc5m, hc5id, hc5p⟩, hnot, hprev, hwin⟩
        refine ⟨h1, h2, ⟨c5, by rw [hfm_c5]; exact hc5m, hc5id, hc5p⟩,
          fun k hk => by rw [hfm_c7 k]; exact hnot k hk,
          fun hj0 hqk => consDecision_mono _ rfl _ (hprev hj0 hqk),
          fun k h1k h2k => by
            obtain ⟨x, hxm, hrest⟩ := hwin k h1k h2k
            exact ⟨x, by rw [hfm_c7 k]; exact hxm, hrest⟩⟩
      | qReadGate =>
        rw [hs] at hact; dsimp only at hact ⊢
        rw [hfm_q2, hfm_q6]; exact hact
      | qFai i0 =>
        rw [hs] at hact; dsimp only at hact ⊢
        rcases hact with ⟨h1, h2, c5, hc5m, hc5p, q2, hq2m, hrest⟩
        refine ⟨h1, by rw [hfm_q6]; exact h2, c5, by rw [hfm_c5]; exact hc5m, hc5p,
          q2, by rw [hfm_q2]; exact hq2m, hrest⟩
      | qLoop cur j =>
        rw [hs] at hact; dsimp only at hact ⊢
        rcases hact with ⟨h1, ⟨q6, hq6m, hq6rest⟩, hnot, hcurle, ⟨c5, hc5m, hc5p⟩, hcur⟩
        refine ⟨h1, ⟨q6, by rw [hfm_q6]; exact hq6m, hq6rest⟩,
          fun k hk => by rw [hfm_q11 k]; exact hnot k hk, hcurle,
          ⟨c5, by rw [hfm_c5]; exact hc5m, hc5p⟩, ?_⟩
        rcases hcur with rfl | ⟨h0, hd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h0, consDecision_mono _ rfl _ hd⟩
  · change qrGateVal st = none ↔ _
    rw [hfm_c5]; exact hinv.gate_none_iff
  · intro g hg; rw [hfm_c5]; exact hinv.gate_some_mem g hg
  · rw [hfm_c5]; exact hinv.c5_nodup_proc
  · rw [hfm_c5]; exact hinv.c5_nodup_id
  · rw [hfm_c2]; exact hinv.c2_nodup_id
  · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_none
  · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_some
  · rw [hfm_q2]; exact hinv.q2_nodup_id
  · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_none
  · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_some
  · rw [hfm_c5, hfm_c2]; exact hinv.c5_has_c2
  · rw [hfm_q6]; exact hinv.q6_nodup_id
  · change qrCountVal st = (q6PassedSteps { st with
        stepIdx := st.stepIdx + 1
        proc := Function.update st.proc p
          (some ⟨st.stepIdx, op, (qrImplCore r M n).startOp p op⟩)
        records := st.records ++ [⟨st.stepIdx, p, op, st.stepIdx, none⟩]
        log := st.log ++ [StepLog.invoke st.stepIdx p op] }).length + 1
    dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.count_val
  · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_passed_le
  · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_failed_full
  · rw [hfm_q6, hfm_q2]; exact hinv.q6_has_q2_some
  · intro j; rw [hfm_q11 j]; exact hinv.q11_nodup_id j
  · intro j; dsimp only [q6PassedSteps]; rw [hfm_q11 j, hfm_q6]; exact hinv.q11_in_q6 j
  · intro j; rw [hfm_c7 j]; exact hinv.c7_nodup_proc j
  · intro j; rw [hfm_c7 j, hfm_c5]; exact hinv.c7_in_c5 j
  · intro j x hx
    rw [hfm_c7 j] at hx
    obtain ⟨hle, hel⟩ := hinv.c7_eligible j x hx
    refine ⟨hle, ?_⟩
    rcases hel with rfl | ⟨h0, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h0, consDecision_mono _ rfl _ hd⟩
  · intro j; rw [hfm_cons j]; exact hinv.cons_steps_le j
  · intro j; change ConsDomMatches M _ _ (qrConsVal st j)
    dsimp only [consDecision]; rw [hfm_cons j]; exact hinv.cons_val_eq j
  · intro j; dsimp only [consDecision]; rw [hfm_cons j]; exact hinv.cons_steps_resp j
  · intro j; dsimp only [consDecision]; rw [hfm_cons j]
    intro w hw; obtain ⟨h1, h2, h3⟩ := hinv.cons_prefix_agree j w hw
    refine ⟨h1, by rw [hfm_c5]; exact h2, fun k h1k h2k => ?_⟩
    rw [hfm_cons k]; exact h3 k h1k h2k
  · intro rec hrec q tEnd r' hop hri
    rw [List.mem_append, List.mem_singleton] at hrec
    rcases hrec with hmem | rfl
    · obtain ⟨hq, hbr⟩ := hinv.rec_compete_ret rec hmem q tEnd r' hop hri
      refine ⟨hq, ?_⟩
      rcases hbr with ⟨h1, ⟨nPos, hd⟩, h3⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl ⟨h1, ⟨nPos, consDecision_mono _ rfl _ hd⟩, ?_⟩
        rw [hfm_c5]; exact h3
      · refine Or.inr ⟨h1, by rw [hfm_c5]; exact h2, ?_⟩
        rcases h3 with hc2 | ⟨j, hc7⟩
        · exact Or.inl (by rw [hfm_c2]; exact hc2)
        · exact Or.inr ⟨j, by rw [hfm_c7 j]; exact hc7⟩
    · simp at hri
  · intro rec hrec tEnd r' hop hri
    rw [List.mem_append, List.mem_singleton] at hrec
    rcases hrec with hmem | rfl
    · rcases hinv.rec_query_ret rec hmem tEnd r' hop hri with ⟨w, h1, ⟨nPos, hd⟩, h3⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨w, h1, ⟨nPos, consDecision_mono _ rfl _ hd⟩, ?_⟩
        rw [hfm_q6]; exact h3
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with hq2 | hq6
        · exact Or.inl (by rw [hfm_q2]; exact hq2)
        · exact Or.inr (by rw [hfm_q6]; exact hq6)
    · simp at hri

private theorem nodup_snoc_of_not_mem {α : Type} {l : List α} {a : α}
    (hl : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup :=
  List.nodup_append.2 ⟨hl, List.nodup_singleton a,
    fun _ h1 _ h2 hxy => by subst hxy; rcases List.mem_singleton.1 h2 with rfl; exact ha h1⟩

private theorem qrCoreInv_cReadGate {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    (hloc : inv.localSt = .cReadGate)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, hc2_no, hc5_no⟩
  let bop : (qrBaseObj r M n (qrGateIdx n)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm)
      (RegOp.read : (registerObjSpec (Fin n)).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrGateIdx n, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_gate_spec_eq st RegOp.read
  have hspec_gate : (registerObjSpec (Fin n)).spec (qrGateVal st) RegOp.read =
      (qrGateVal st, qrGateVal st) := rfl
  rw [hspec_gate] at hdom_eq hresp_eq
  let resB := (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop
  have hid_mem_c2_no : inv.opId ∉ (st.log.filterMap isQrC2Step).map (fun x => x.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxi⟩; exact hc2_no x hx hxi
  cases hgv : qrGateVal st with
  | none =>
    have hsAfter :
        (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 = .cWriteGate := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq, hgv]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2) = none := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrGateIdx n) bop resB.2
        inv.localSt .cWriteGate (none : Option (QrResp n))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrGateIdx n) resB.1
        proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .cWriteGate⟩)
        activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
        records := st.records
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
          (.cWriteGate : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]
      dsimp only [st', qrBaseUpdate, e]
      rw [hresB_def, hret, hsAfter']
      rfl
    have hc2_e : isQrC2Step e = some (st.stepIdx, inv.opId, p, none) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrC2Step]; rw [hresp_eq, hgv]
    have hfm_c2 : (st.log ++ [e]).filterMap isQrC2Step =
        st.log.filterMap isQrC2Step ++ [(st.stepIdx, inv.opId, p, none)] :=
      filterMap_append_some isQrC2Step st.log hc2_e
    have hfm_c5 : (st.log ++ [e]).filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q2 : (st.log ++ [e]).filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q6 : (st.log ++ [e]).filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j,
        (st.log ++ [e]).filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j,
        (st.log ++ [e]).filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j,
        (st.log ++ [e]).filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hc5_nil : st.log.filterMap isQrC5Step = [] := hinv.gate_none_iff.1 hgv
    have hgate' : qrGateVal st' = none := by
      change cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
        (qrBaseUpdate st (qrGateIdx n) resB.1 (qrGateIdx n)) = none
      rw [qrGateVal_update_self, hdom_eq, hgv]
    have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrec_pr.1, hrec_pr.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        dsimp only [QrActiveInv]
        refine ⟨hopp, fun x hx => ?_, (st.stepIdx, inv.opId, q, none), ?_,
          Nat.lt_succ_self _, rfl, rfl, rfl⟩
        · rw [hfm_c5, hc5_nil] at hx; cases hx
        · rw [hfm_c2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · have hqu :
            Function.update st.proc p (some ⟨inv.opId, inv.op, .cWriteGate⟩) q = st.proc q := by
          simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hgate', hfm_c5, hc5_nil]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro g hg; rw [hgate'] at hg; cases hg
    · rw [hfm_c5]; exact hinv.c5_nodup_proc
    · rw [hfm_c5]; exact hinv.c5_nodup_id
    · rw [hfm_c2, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.c2_nodup_id hid_mem_c2_no
    · intro c2 hc2 hnone c5 hc5
      rw [hfm_c5, hc5_nil] at hc5; cases hc5
    · intro c2 hc2 hsome
      rw [hfm_c2, List.mem_append, List.mem_singleton] at hc2
      rcases hc2 with hc2m | rfl
      · rw [hfm_c5]; exact hinv.c2_time_some c2 hc2m hsome
      · simp at hsome
    · rw [hfm_q2]; exact hinv.q2_nodup_id
    · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_none
    · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_some
    · intro c5 hc5; rw [hfm_c5, hc5_nil] at hc5; cases hc5
    · rw [hfm_q6]; exact hinv.q6_nodup_id
    · rw [qrCountVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n).symm]
      dsimp only [q6PassedSteps, st']; rw [hfm_q6]; exact hinv.count_val
    · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_passed_le
    · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_failed_full
    · rw [hfm_q6, hfm_q2]; exact hinv.q6_has_q2_some
    · intro j; rw [hfm_q11 j]; exact hinv.q11_nodup_id j
    · intro j; dsimp only [q6PassedSteps]; rw [hfm_q11 j, hfm_q6]; exact hinv.q11_in_q6 j
    · intro j; rw [hfm_c7 j]; exact hinv.c7_nodup_proc j
    · intro j; rw [hfm_c7 j, hfm_c5]; exact hinv.c7_in_c5 j
    · intro j x hx
      rw [hfm_c7 j] at hx
      obtain ⟨hle, hel⟩ := hinv.c7_eligible j x hx
      refine ⟨hle, ?_⟩
      rcases hel with rfl | ⟨h0, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h0, consDecision_mono _ rfl _ hd⟩
    · intro j; rw [hfm_cons j]; exact hinv.cons_steps_le j
    · intro j
      rw [qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_gate j)]
      dsimp only [consDecision, st']; rw [hfm_cons j]; exact hinv.cons_val_eq j
    · intro j; dsimp only [consDecision]; rw [hfm_cons j]; exact hinv.cons_steps_resp j
    · intro j; dsimp only [consDecision]; rw [hfm_cons j]
      intro w hw; obtain ⟨h1, h2, h3⟩ := hinv.cons_prefix_agree j w hw
      refine ⟨h1, by rw [hfm_c5]; exact h2, fun k h1k h2k => ?_⟩
      rw [hfm_cons k]; exact h3 k h1k h2k
  | some g =>
    have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
        .done (.compete false) := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq, hgv]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2) =
        some (.compete false) := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrGateIdx n) bop resB.2
        inv.localSt (.done (.compete false)) (some (.compete false))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrGateIdx n) resB.1
        proc := Function.update st.proc p none
        activeSteps := Function.update st.activeSteps p 0
        records := st.records.map (completeRec inv.opId st.stepIdx (.compete false))
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
          (.done (.compete false) : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]
      dsimp only [st', qrBaseUpdate, e]
      rw [hresB_def, hret, hsAfter']
      rfl
    have hc2_e : isQrC2Step e = some (st.stepIdx, inv.opId, p, some g) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrC2Step]; rw [hresp_eq, hgv]
    have hfm_c2 : (st.log ++ [e]).filterMap isQrC2Step =
        st.log.filterMap isQrC2Step ++ [(st.stepIdx, inv.opId, p, some g)] :=
      filterMap_append_some isQrC2Step st.log hc2_e
    have hfm_c5 : (st.log ++ [e]).filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q2 : (st.log ++ [e]).filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q6 : (st.log ++ [e]).filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j,
        (st.log ++ [e]).filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j,
        (st.log ++ [e]).filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j,
        (st.log ++ [e]).filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    obtain ⟨c5g, hc5gm, hc5gp⟩ := hinv.gate_some_mem g hgv
    have hc5_lt : c5g.1 < st.stepIdx := by
      obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc5gm
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
      | objStep _ _ _ _ _ _ s0 _ _ =>
        have hc5t := (isQrC5Step_obj_eq hfel).1
        rw [hc5t]; exact (hinv.trace.log_records _ hel).1
    have hgate' : qrGateVal st' = some g := by
      change cast (congrArg ObjSpec.Dom (qrBase_gate_eq r M n))
        (qrBaseUpdate st (qrGateIdx n) resB.1 (qrGateIdx n)) = some g
      rw [qrGateVal_update_self, hdom_eq, hgv]
    have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.compete false) rfl e rfl
      (fun q hq => by
        rw [hopp] at hq
        have hqp : q = p := by cases hq; rfl
        subst hqp
        refine ⟨rfl, Or.inr ⟨rfl, ⟨c5g, ?_, hc5_lt⟩,
          Or.inl ⟨(st.stepIdx, inv.opId, q, some g), ?_, rfl, rfl, rfl⟩⟩⟩
        · change c5g ∈ (st.log ++ [e]).filterMap isQrC5Step
          rw [hfm_c5]; exact hc5gm
        · change (st.stepIdx, inv.opId, q, some g) ∈ (st.log ++ [e]).filterMap isQrC2Step
          rw [hfm_c2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl))
      (fun hq => by rw [hopp] at hq; cases hq)
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrec_cm.1, hrec_cm.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hgate', hfm_c5]
      refine ⟨fun h => False.elim (by cases h), fun h => ?_⟩
      exfalso
      have hnone : qrGateVal st = none := hinv.gate_none_iff.2 h
      rw [hgv] at hnone; cases hnone
    · intro g' hg'; rw [hgate'] at hg'; cases hg'; rw [hfm_c5]; exact ⟨c5g, hc5gm, hc5gp⟩
    · rw [hfm_c5]; exact hinv.c5_nodup_proc
    · rw [hfm_c5]; exact hinv.c5_nodup_id
    · rw [hfm_c2, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.c2_nodup_id hid_mem_c2_no
    · intro c2 hc2 hnone c5 hc5
      rw [hfm_c2, List.mem_append, List.mem_singleton] at hc2
      rcases hc2 with hc2m | rfl
      · rw [hfm_c5] at hc5; exact hinv.c2_time_none c2 hc2m hnone c5 hc5
      · simp at hnone
    · intro c2 hc2 hsome
      rw [hfm_c2, List.mem_append, List.mem_singleton] at hc2
      rcases hc2 with hc2m | rfl
      · rw [hfm_c5]; exact hinv.c2_time_some c2 hc2m hsome
      · rw [hfm_c5]; exact ⟨c5g, hc5gm, hc5_lt⟩
    · rw [hfm_q2]; exact hinv.q2_nodup_id
    · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_none
    · rw [hfm_q2, hfm_c5]; exact hinv.q2_time_some
    · rw [hfm_c5, hfm_c2]
      intro c5 hc5
      obtain ⟨c2, hc2m, hrest⟩ := hinv.c5_has_c2 c5 hc5
      exact ⟨c2, List.mem_append_left _ hc2m, hrest⟩
    · rw [hfm_q6]; exact hinv.q6_nodup_id
    · rw [qrCountVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n).symm]
      dsimp only [q6PassedSteps, st']; rw [hfm_q6]; exact hinv.count_val
    · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_passed_le
    · dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hinv.q6_failed_full
    · rw [hfm_q6, hfm_q2]; exact hinv.q6_has_q2_some
    · intro j; rw [hfm_q11 j]; exact hinv.q11_nodup_id j
    · intro j; dsimp only [q6PassedSteps]; rw [hfm_q11 j, hfm_q6]; exact hinv.q11_in_q6 j
    · intro j; rw [hfm_c7 j]; exact hinv.c7_nodup_proc j
    · intro j; rw [hfm_c7 j, hfm_c5]; exact hinv.c7_in_c5 j
    · intro j x hx
      rw [hfm_c7 j] at hx
      obtain ⟨hle, hel⟩ := hinv.c7_eligible j x hx
      refine ⟨hle, ?_⟩
      rcases hel with rfl | ⟨h0, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h0, consDecision_mono _ rfl _ hd⟩
    · intro j; rw [hfm_cons j]; exact hinv.cons_steps_le j
    · intro j
      rw [qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_gate j)]
      dsimp only [consDecision, st']; rw [hfm_cons j]; exact hinv.cons_val_eq j
    · intro j; dsimp only [consDecision]; rw [hfm_cons j]; exact hinv.cons_steps_resp j
    · intro j; dsimp only [consDecision]; rw [hfm_cons j]
      intro w hw; obtain ⟨h1, h2, h3⟩ := hinv.cons_prefix_agree j w hw
      refine ⟨h1, by rw [hfm_c5]; exact h2, fun k h1k h2k => ?_⟩
      rw [hfm_cons k]; exact h3 k h1k h2k

private theorem qrGateInv_of_unchanged {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st st' : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (hgate : qrGateVal st' = qrGateVal st)
    (hc2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step)
    (hc5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step)
    (hq2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step) :
    (qrGateVal st' = none ↔ st'.log.filterMap isQrC5Step = []) ∧
    (∀ g, qrGateVal st' = some g → ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.2 = g) ∧
    ((st'.log.filterMap isQrC5Step).map (fun x => x.2.2)).Nodup ∧
    ((st'.log.filterMap isQrC5Step).map (fun x => x.2.1)).Nodup ∧
    ((st'.log.filterMap isQrC2Step).map (fun x => x.2.1)).Nodup ∧
    (∀ c2 ∈ st'.log.filterMap isQrC2Step, c2.2.2.2 = none →
      ∀ c5 ∈ st'.log.filterMap isQrC5Step, c2.1 < c5.1) ∧
    (∀ c2 ∈ st'.log.filterMap isQrC2Step, c2.2.2.2.isSome →
      ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.1 < c2.1) ∧
    ((st'.log.filterMap isQrQ2Step).map (fun x => x.2.1)).Nodup ∧
    (∀ q2 ∈ st'.log.filterMap isQrQ2Step, q2.2.2.2 = none →
      ∀ c5 ∈ st'.log.filterMap isQrC5Step, q2.1 < c5.1) ∧
    (∀ q2 ∈ st'.log.filterMap isQrQ2Step, ∀ g, q2.2.2.2 = some g →
      ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.2 = g ∧ c5.1 < q2.1) ∧
    (∀ c5 ∈ st'.log.filterMap isQrC5Step,
      ∃ c2 ∈ st'.log.filterMap isQrC2Step,
        c2.2.1 = c5.2.1 ∧ c2.2.2.1 = c5.2.2 ∧ c2.2.2.2 = none ∧ c2.1 < c5.1) := by
  rw [hgate, hc2, hc5, hq2]
  exact ⟨hinv.gate_none_iff, hinv.gate_some_mem, hinv.c5_nodup_proc, hinv.c5_nodup_id,
    hinv.c2_nodup_id, hinv.c2_time_none, hinv.c2_time_some, hinv.q2_nodup_id,
    hinv.q2_time_none, hinv.q2_time_some, hinv.c5_has_c2⟩

private theorem qrCountInv_of_unchanged {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st st' : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (hcnt : qrCountVal st' = qrCountVal st)
    (hq6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step)
    (hq2_mono : ∀ x ∈ st.log.filterMap isQrQ2Step, x ∈ st'.log.filterMap isQrQ2Step) :
    ((st'.log.filterMap isQrQ6Step).map (fun x => x.2.1)).Nodup ∧
    (qrCountVal st' = (q6PassedSteps st').length + 1) ∧
    ((q6PassedSteps st').length ≤ r) ∧
    (∀ x ∈ st'.log.filterMap isQrQ6Step, r < x.2.2.2 →
      (q6PassedSteps st').length = r ∧ ∀ y ∈ q6PassedSteps st', y.1 < x.1) ∧
    (∀ q6 ∈ st'.log.filterMap isQrQ6Step, ∃ i0,
      ∃ q2 ∈ st'.log.filterMap isQrQ2Step,
        q2.2.1 = q6.2.1 ∧ q2.2.2.2 = some i0 ∧ q2.1 < q6.1) := by
  have hqp : q6PassedSteps st' = q6PassedSteps st := by
    dsimp only [q6PassedSteps]; rw [hq6]
  rw [hcnt, hqp, hq6]
  refine ⟨hinv.q6_nodup_id, hinv.count_val, hinv.q6_passed_le, hinv.q6_failed_full, fun q6 hq => ?_⟩
  obtain ⟨i0, q2, hq2m, hrest⟩ := hinv.q6_has_q2_some q6 hq
  exact ⟨i0, q2, hq2_mono q2 hq2m, hrest⟩

private theorem qrConsInv_of_unchanged {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st st' : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    (hcons_val : ∀ j : Fin n, qrConsVal st' j = qrConsVal st j)
    (hc7 : ∀ j : Fin n, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j))
    (hq11 : ∀ j : Fin n, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j))
    (hcons : ∀ j : Fin n, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j))
    (hc5_mono : ∀ x ∈ st.log.filterMap isQrC5Step, x ∈ st'.log.filterMap isQrC5Step)
    (hq6_mono : ∀ x ∈ q6PassedSteps st, x ∈ q6PassedSteps st') :
    (∀ j : Fin n, ((st'.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1)).Nodup) ∧
    (∀ j : Fin n, ∀ x ∈ st'.log.filterMap (isQrQ11Step j),
      x.2.1 ∈ (q6PassedSteps st').map (fun y => y.2.1)) ∧
    (∀ j : Fin n, ((st'.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1)).Nodup) ∧
    (∀ j : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step j),
      ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.1 = x.2.1 ∧ c5.2.2 = x.2.2.1 ∧ c5.1 < x.1) ∧
    (∀ j : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step j),
      x.2.2.1.val ≤ j.val ∧
      (x.2.2.1 = j ∨ ∃ h0 : 0 < j.val, consDecision st' ⟨j.val - 1, by omega⟩ = some x.2.2.1)) ∧
    (∀ j : Fin n, (st'.log.filterMap (isQrConsStep j)).length ≤ r + 2) ∧
    (∀ j : Fin n,
      ConsDomMatches M (consDecision st' j) (st'.log.filterMap (isQrConsStep j)).length
        (qrConsVal st' j)) ∧
    (∀ j : Fin n, ∀ x ∈ st'.log.filterMap (isQrConsStep j),
      x.2.2.2.2 = consDecision st' j ∧ x.2.2.2.2.isSome) ∧
    (∀ j : Fin n, ∀ w : Fin n, consDecision st' j = some w →
      w.val ≤ j.val ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.2 = w) ∧
      ∀ k : Fin n, w.val ≤ k.val → k.val ≤ j.val → consDecision st' k = some w) := by
  have hdec : ∀ j : Fin n, consDecision st' j = consDecision st j := by
    intro j; dsimp only [consDecision]; rw [hcons j]
  refine ⟨fun j => by rw [hq11 j]; exact hinv.q11_nodup_id j,
    fun j x hx => ?_,
    fun j => by rw [hc7 j]; exact hinv.c7_nodup_proc j,
    fun j x hx => ?_,
    fun j x hx => ?_,
    fun j => by rw [hcons j]; exact hinv.cons_steps_le j,
    fun j => by rw [hcons j, hdec j, hcons_val j]; exact hinv.cons_val_eq j,
    fun j x hx => by rw [hcons j] at hx; rw [hdec j]; exact hinv.cons_steps_resp j x hx,
    fun j w hw => ?_⟩
  · rw [hq11 j] at hx
    obtain ⟨y, hy, hyid⟩ := List.mem_map.1 (hinv.q11_in_q6 j x hx)
    exact List.mem_map.2 ⟨y, hq6_mono y hy, hyid⟩
  · rw [hc7 j] at hx
    obtain ⟨c5, hc5m, hrest⟩ := hinv.c7_in_c5 j x hx
    exact ⟨c5, hc5_mono c5 hc5m, hrest⟩
  · rw [hc7 j] at hx
    obtain ⟨hle, hel⟩ := hinv.c7_eligible j x hx
    refine ⟨hle, ?_⟩
    rcases hel with rfl | ⟨h0, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h0, by rw [hdec ⟨j.val - 1, _⟩]; exact hd⟩
  · rw [hdec j] at hw
    obtain ⟨h1, ⟨c5, hc5m, hc5p⟩, h3⟩ := hinv.cons_prefix_agree j w hw
    exact ⟨h1, ⟨c5, hc5_mono c5 hc5m, hc5p⟩,
      fun k hk1 hk2 => by rw [hdec k]; exact h3 k hk1 hk2⟩

private theorem qrCoreInv_cWriteGate {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    (hloc : inv.localSt = .cWriteGate)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, hc5_no_p, c2p, hc2pm, hc2t, hc2id, hc2p, hc2r⟩
  let bop : (qrBaseObj r M n (qrGateIdx n)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm)
      (RegOp.write (some p) : (registerObjSpec (Fin n)).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrGateIdx n, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_gate_spec_eq st (RegOp.write (some p))
  have hspec_gate : (registerObjSpec (Fin n)).spec (qrGateVal st) (RegOp.write (some p)) =
      (some p, none) := by
    simp [registerObjSpec]
  rw [hspec_gate] at hdom_eq hresp_eq
  let resB := (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop
  have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 = .cLoop p := by
    rw [hloc]; rfl
  have hret : (qrImplCore r M n).result
      ((qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2) = none := by
    rw [hsAfter]; rfl
  let e : StepLog (qrImplCore r M n) :=
    StepLog.objStep st.stepIdx inv.opId p (qrGateIdx n) bop resB.2
      inv.localSt (.cLoop p) (none : Option (QrResp n))
  let st' : ImplTraceState (qrImplCore r M n) :=
    { stepIdx := st.stepIdx + 1
      baseVal := qrBaseUpdate st (qrGateIdx n) resB.1
      proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .cLoop p⟩)
      activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
      records := st.records
      log := st.log ++ [e] }
  have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
    have hresB_def : (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop = resB :=
      rfl
    have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
        (.cLoop p : (qrImplCore r M n).State) := hsAfter
    rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
  have hc5_e : isQrC5Step e = some (st.stepIdx, inv.opId, p) := by
    dsimp only [e]; rw [hloc]; rfl
  have hfm_c5 : st'.log.filterMap isQrC5Step =
      st.log.filterMap isQrC5Step ++ [(st.stepIdx, inv.opId, p)] :=
    filterMap_append_some isQrC5Step st.log hc5_e
  have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
    filterMap_append_none isQrC2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
    filterMap_append_none isQrQ2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
    filterMap_append_none isQrQ6Step st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hfm_c7 : ∀ j, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
    fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hfm_q11 : ∀ j, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
    fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hfm_cons : ∀ j, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
    fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
  have hgate' : qrGateVal st' = some p := by
    rw [qrGateVal_baseUpdate_self resB.1 rfl, hdom_eq]
  have hp_not_mem : p ∉ (st.log.filterMap isQrC5Step).map (fun x => x.2.2) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxp⟩; exact hc5_no_p x hx hxp
  have hid_not_mem : inv.opId ∉ (st.log.filterMap isQrC5Step).map (fun x => x.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxi⟩
    obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hx
    cases el with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
    | objStep _ _ _ _ _ _ s0 _ _ =>
      obtain ⟨_, heid, hep⟩ := isQrC5Step_obj_eq hfel
      obtain ⟨recx, hrecx, hrx_id, hrx_p, _⟩ := (hinv.trace.log_records _ hel).2
      obtain ⟨_, recp, hrecp, hrp_id, hrp_p, _⟩ := hinv.trace.proc_active p inv hp
      have hreq := opRecord_eq_of_opId_eq hinv.trace.records_nodup hrecx hrecp
        (hrx_id.trans (heid ▸ (hxi.trans hrp_id.symm)))
      have hpeq : x.2.2 = p := by rw [hep, ← hrx_p, hreq, hrp_p]
      exact hc5_no_p x hx hpeq
  have hct := qrCountInv_of_unchanged hinv
    (qrCountVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n).symm) hfm_q6
    (fun x hx => by rw [hfm_q2]; exact hx)
  have hcs := qrConsInv_of_unchanged hinv
    (fun j => qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_gate j))
    hfm_c7 hfm_q11 hfm_cons
    (fun x hx => by rw [hfm_c5]; exact List.mem_append_left _ hx)
    (fun x hx => by dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hx)
  have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
  rw [hstep_eq]
  refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
    hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_pr.1, hrec_pr.2⟩
  · intro q invq hq
    dsimp only [st'] at hq
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      dsimp only [QrActiveInv]
      refine ⟨hopp, Nat.le_refl _,
        ⟨(st.stepIdx, inv.opId, q), by rw [hfm_c5]; exact List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl⟩,
        fun k hk x hx => ?_, fun _ hlt => by omega, fun k h1k h2k => by omega⟩
      rw [hfm_c7 k] at hx
      obtain ⟨c5, hc5m, _, hc5p, _⟩ := hinv.c7_in_c5 k x hx
      intro hxq; rw [hxq] at hc5p; exact hc5_no_p c5 hc5m hc5p
    · have hqu : Function.update st.proc p (some ⟨inv.opId, inv.op, .cLoop p⟩) q = st.proc q := by
        simp [Function.update, hqp]
      rw [hqu] at hq
      exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
        (hinv.proc_inv q invq hq)
  · rw [hgate', hfm_c5]
    exact ⟨fun h => False.elim (by cases h), fun h => by simp at h⟩
  · intro g hg; rw [hgate'] at hg; cases hg
    rw [hfm_c5]; exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩
  · rw [hfm_c5, List.map_append, List.map_singleton]
    exact nodup_snoc_of_not_mem hinv.c5_nodup_proc hp_not_mem
  · rw [hfm_c5, List.map_append, List.map_singleton]
    exact nodup_snoc_of_not_mem hinv.c5_nodup_id hid_not_mem
  · rw [hfm_c2]; exact hinv.c2_nodup_id
  · intro c2 hc2 hnone c5 hc5
    rw [hfm_c2] at hc2
    rw [hfm_c5, List.mem_append, List.mem_singleton] at hc5
    rcases hc5 with hc5m | rfl
    · exact hinv.c2_time_none c2 hc2 hnone c5 hc5m
    · obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc2
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC2Step] at hfel
      | objStep _ _ _ _ _ _ s0 _ _ =>
        cases s0 <;> simp [isQrC2Step] at hfel
        rcases hfel with rfl; exact (hinv.trace.log_records _ hel).1
  · intro c2 hc2 hsome
    rw [hfm_c2] at hc2; rw [hfm_c5]
    obtain ⟨c5, hc5m, hc5t⟩ := hinv.c2_time_some c2 hc2 hsome
    exact ⟨c5, List.mem_append_left _ hc5m, hc5t⟩
  · rw [hfm_q2]; exact hinv.q2_nodup_id
  · intro q2 hq2 hnone c5 hc5
    rw [hfm_q2] at hq2
    rw [hfm_c5, List.mem_append, List.mem_singleton] at hc5
    rcases hc5 with hc5m | rfl
    · exact hinv.q2_time_none q2 hq2 hnone c5 hc5m
    · obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq2
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfel
      | objStep _ _ _ _ _ _ s0 _ _ =>
        cases s0 <;> simp [isQrQ2Step] at hfel
        rcases hfel with rfl; exact (hinv.trace.log_records _ hel).1
  · intro q2 hq2 g hg
    rw [hfm_q2] at hq2; rw [hfm_c5]
    obtain ⟨c5, hc5m, hc5g, hc5t⟩ := hinv.q2_time_some q2 hq2 g hg
    exact ⟨c5, List.mem_append_left _ hc5m, hc5g, hc5t⟩
  · intro c5 hc5
    rw [hfm_c5, List.mem_append, List.mem_singleton] at hc5; rw [hfm_c2]
    rcases hc5 with hc5m | rfl
    · exact hinv.c5_has_c2 c5 hc5m
    · exact ⟨c2p, hc2pm, hc2id, hc2p, hc2r, hc2t⟩

private theorem qrCoreInv_qReadGate {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    (hloc : inv.localSt = .qReadGate)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, hq2_no, hq6_no⟩
  let bop : (qrBaseObj r M n (qrGateIdx n)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_gate_eq r M n).symm)
      (RegOp.read : (registerObjSpec (Fin n)).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrGateIdx n, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_gate_spec_eq st RegOp.read
  have hspec_gate : (registerObjSpec (Fin n)).spec (qrGateVal st) RegOp.read =
      (qrGateVal st, qrGateVal st) := rfl
  rw [hspec_gate] at hdom_eq hresp_eq
  let resB := (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop
  have hid_mem_q2_no : inv.opId ∉ (st.log.filterMap isQrQ2Step).map (fun x => x.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxi⟩; exact hq2_no x hx hxi
  cases hgv : qrGateVal st with
  | none =>
    have hsAfter :
        (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 = .done (.query none) := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq, hgv]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2) = some (.query none) := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrGateIdx n) bop resB.2
        inv.localSt (.done (.query none)) (some (.query none))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrGateIdx n) resB.1
        proc := Function.update st.proc p none
        activeSteps := Function.update st.activeSteps p 0
        records := st.records.map (completeRec inv.opId st.stepIdx (.query none))
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
          (.done (.query none) : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have hq2_e : isQrQ2Step e = some (st.stepIdx, inv.opId, p, none) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrQ2Step]; rw [hresp_eq, hgv]
    have hfm_q2 : st'.log.filterMap isQrQ2Step =
        st.log.filterMap isQrQ2Step ++ [(st.stepIdx, inv.opId, p, none)] :=
      filterMap_append_some isQrQ2Step st.log hq2_e
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hc5_nil : st.log.filterMap isQrC5Step = [] := hinv.gate_none_iff.1 hgv
    have hgate' : qrGateVal st' = qrGateVal st := by
      rw [qrGateVal_baseUpdate_self resB.1 rfl, hdom_eq]
    have hct := qrCountInv_of_unchanged hinv
      (qrCountVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n).symm) hfm_q6
      (fun x hx => by rw [hfm_q2]; exact List.mem_append_left _ hx)
    have hcs := qrConsInv_of_unchanged hinv
      (fun j => qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_gate j))
      hfm_c7 hfm_q11 hfm_cons
      (fun x hx => by rw [hfm_c5]; exact hx)
      (fun x hx => by dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hx)
    have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.query none) rfl e rfl
      (fun q hq => by rw [hopp] at hq; cases hq)
      (fun _ => Or.inr ⟨rfl, Or.inl ⟨(st.stepIdx, inv.opId, p, none),
        by rw [hfm_q2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl),
        rfl, rfl, rfl⟩⟩)
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_cm.1, hrec_cm.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hgate', hfm_c5]; exact hinv.gate_none_iff
    · rw [hgate', hfm_c5]; exact hinv.gate_some_mem
    · rw [hfm_c5]; exact hinv.c5_nodup_proc
    · rw [hfm_c5]; exact hinv.c5_nodup_id
    · rw [hfm_c2]; exact hinv.c2_nodup_id
    · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_none
    · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_some
    · rw [hfm_q2, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.q2_nodup_id hid_mem_q2_no
    · intro q2 hq2 hnone c5 hc5
      rw [hfm_c5, hc5_nil] at hc5; cases hc5
    · intro q2 hq2 g hg
      rw [hfm_q2, List.mem_append, List.mem_singleton] at hq2
      rcases hq2 with hq2m | rfl
      · rw [hfm_c5]; exact hinv.q2_time_some q2 hq2m g hg
      · cases hg
    · rw [hfm_c5, hfm_c2]; exact hinv.c5_has_c2
  | some i0 =>
    have hsAfter :
        (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 = .qFai i0 := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq, hgv]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2) = none := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrGateIdx n) bop resB.2
        inv.localSt (.qFai i0) (none : Option (QrResp n))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrGateIdx n) resB.1
        proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .qFai i0⟩)
        activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
        records := st.records
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrGateIdx n)).spec (st.baseVal (qrGateIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrGateIdx n) resB.2 =
          (.qFai i0 : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have hq2_e : isQrQ2Step e = some (st.stepIdx, inv.opId, p, some i0) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrQ2Step]; rw [hresp_eq, hgv]
    have hfm_q2 : st'.log.filterMap isQrQ2Step =
        st.log.filterMap isQrQ2Step ++ [(st.stepIdx, inv.opId, p, some i0)] :=
      filterMap_append_some isQrQ2Step st.log hq2_e
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    obtain ⟨c5i, hc5im, hc5ip⟩ := hinv.gate_some_mem i0 hgv
    have hc5_lt : c5i.1 < st.stepIdx := by
      obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc5im
      cases el with
      | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
      | objStep _ _ _ _ _ _ s0 _ _ =>
        rw [(isQrC5Step_obj_eq hfel).1]; exact (hinv.trace.log_records _ hel).1
    have hgate' : qrGateVal st' = qrGateVal st := by
      rw [qrGateVal_baseUpdate_self resB.1 rfl, hdom_eq]
    have hct := qrCountInv_of_unchanged hinv
      (qrCountVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n).symm) hfm_q6
      (fun x hx => by rw [hfm_q2]; exact List.mem_append_left _ hx)
    have hcs := qrConsInv_of_unchanged hinv
      (fun j => qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_gate j))
      hfm_c7 hfm_q11 hfm_cons
      (fun x hx => by rw [hfm_c5]; exact hx)
      (fun x hx => by dsimp only [q6PassedSteps]; rw [hfm_q6]; exact hx)
    have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_pr.1, hrec_pr.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        dsimp only [QrActiveInv]
        refine ⟨hopp, by rw [hfm_q6]; exact hq6_no,
          c5i, by rw [hfm_c5]; exact hc5im, hc5ip,
          (st.stepIdx, inv.opId, q, some i0),
          by rw [hfm_q2]; exact List.mem_append_right _ (List.mem_singleton.2 rfl),
          rfl, rfl, hc5_lt⟩
      · have hqu : Function.update st.proc p (some ⟨inv.opId, inv.op, .qFai i0⟩) q = st.proc q := by
          simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hgate', hfm_c5]; exact hinv.gate_none_iff
    · rw [hgate', hfm_c5]; exact hinv.gate_some_mem
    · rw [hfm_c5]; exact hinv.c5_nodup_proc
    · rw [hfm_c5]; exact hinv.c5_nodup_id
    · rw [hfm_c2]; exact hinv.c2_nodup_id
    · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_none
    · rw [hfm_c2, hfm_c5]; exact hinv.c2_time_some
    · rw [hfm_q2, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.q2_nodup_id hid_mem_q2_no
    · intro q2 hq2 hnone c5 hc5
      rw [hfm_q2, List.mem_append, List.mem_singleton] at hq2
      rcases hq2 with hq2m | rfl
      · rw [hfm_c5] at hc5; exact hinv.q2_time_none q2 hq2m hnone c5 hc5
      · simp at hnone
    · intro q2 hq2 g hg
      rw [hfm_q2, List.mem_append, List.mem_singleton] at hq2
      rcases hq2 with hq2m | rfl
      · rw [hfm_c5]; exact hinv.q2_time_some q2 hq2m g hg
      · cases hg; rw [hfm_c5]; exact ⟨c5i, hc5im, hc5ip, hc5_lt⟩
    · rw [hfm_c5, hfm_c2]; exact hinv.c5_has_c2

private theorem qrCoreInv_qFai {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    {i0 : Fin n} (hloc : inv.localSt = .qFai i0)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, hq6_no, c5i, hc5im, hc5ip, q2p, hq2pm, hq2id, hq2r, hc5q2⟩
  let bop : (qrBaseObj r M n (qrCountIdx n)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_count_eq r M n).symm)
      (() : (cappedFAIObjSpec r).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrCountIdx n, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_count_spec_eq st
  let resB := (qrBaseObj r M n (qrCountIdx n)).spec (st.baseVal (qrCountIdx n)) bop
  have hq2_lt : q2p.1 < st.stepIdx := by
    obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq2pm
    cases el with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ2Step] at hfel
    | objStep _ _ _ _ _ _ s0 _ _ =>
      cases s0 <;> simp [isQrQ2Step] at hfel
      rcases hfel with rfl; exact (hinv.trace.log_records _ hel).1
  have hid_mem_q6_no : inv.opId ∉ (st.log.filterMap isQrQ6Step).map (fun x => x.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxi⟩; exact hq6_no x hx hxi
  set len := (q6PassedSteps st).length
  have hcnt : qrCountVal st = len + 1 := hinv.count_val
  have hlen_le : len ≤ r := hinv.q6_passed_le
  by_cases hlt : len < r
  · have hle_len : len + 1 ≤ r := by omega
    have hspec_cnt' : (cappedFAIObjSpec r).spec (qrCountVal st) () = (len + 2, len + 1) := by
      dsimp [cappedFAIObjSpec]; rw [hcnt]; simp [hle_len]
    rw [hspec_cnt'] at hdom_eq hresp_eq
    have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2 =
        .qLoop i0 i0 := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp [hle_len]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2) = none := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrCountIdx n) bop resB.2
        inv.localSt (.qLoop i0 i0) (none : Option (QrResp n))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrCountIdx n) resB.1
        proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .qLoop i0 i0⟩)
        activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
        records := st.records
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrCountIdx n)).spec (st.baseVal (qrCountIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2 =
          (.qLoop i0 i0 : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have hq6_e : isQrQ6Step e = some (st.stepIdx, inv.opId, p, len + 1) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrQ6Step]; rw [hresp_eq]
    have hfm_q6 : st'.log.filterMap isQrQ6Step =
        st.log.filterMap isQrQ6Step ++ [(st.stepIdx, inv.opId, p, len + 1)] :=
      filterMap_append_some isQrQ6Step st.log hq6_e
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hq6p' : q6PassedSteps st' = q6PassedSteps st ++ [(st.stepIdx, inv.opId, p, len + 1)] := by
      have hle1 : len + 1 ≤ r := by omega
      dsimp only [q6PassedSteps]; rw [hfm_q6, List.filter_append]; simp [hle1]
    have hg := qrGateInv_of_unchanged hinv
      (qrGateVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n)) hfm_c2 hfm_c5 hfm_q2
    have hcs := qrConsInv_of_unchanged hinv
      (fun j => qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_count j))
      hfm_c7 hfm_q11 hfm_cons (fun x hx => by rw [hfm_c5]; exact hx)
      (fun x hx => by rw [hq6p']; exact List.mem_append_left _ hx)
    have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
      ?_, ?_, ?_, ?_, ?_,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_pr.1, hrec_pr.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        dsimp only [QrActiveInv]
        refine ⟨hopp, ⟨(st.stepIdx, inv.opId, q, len + 1),
            by rw [hfm_q6]; exact List.mem_append_right _ (List.mem_singleton.2 rfl),
            rfl, by omega⟩,
          fun k hk x hx => ?_, Nat.le_refl _,
          ⟨c5i, by rw [hfm_c5]; exact hc5im, hc5ip⟩, Or.inl rfl⟩
        rw [hfm_q11 k] at hx
        obtain ⟨y, hym, hyid⟩ := List.mem_map.1 (hinv.q11_in_q6 k x hx)
        have ym : y ∈ st.log.filterMap isQrQ6Step := (List.mem_filter.1 hym).1
        intro hxi; rw [hxi] at hyid; exact hq6_no y ym hyid
      · have hqu : Function.update st.proc p (some ⟨inv.opId, inv.op, .qLoop i0 i0⟩) q = st.proc q := by
          simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hfm_q6, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.q6_nodup_id hid_mem_q6_no
    · rw [qrCountVal_baseUpdate_self resB.1 rfl, hdom_eq, hq6p', List.length_append, List.length_singleton]
    · rw [hq6p', List.length_append, List.length_singleton]; omega
    · intro x hx hgt
      rw [hfm_q6, List.mem_append, List.mem_singleton] at hx
      rcases hx with hxm | rfl
      · exfalso; have hfeq := (hinv.q6_failed_full x hxm hgt).1; omega
      · exfalso; dsimp only at hgt; omega
    · intro q6 hq6
      rw [hfm_q6, List.mem_append, List.mem_singleton] at hq6
      rcases hq6 with hqm | rfl
      · rw [hfm_q2]; exact hinv.q6_has_q2_some q6 hqm
      · exact ⟨i0, q2p, by rw [hfm_q2]; exact hq2pm, hq2id, hq2r, hq2_lt⟩
  · have hlen_eq : len = r := by omega
    have hspec_cnt' : (cappedFAIObjSpec r).spec (qrCountVal st) () = (r + 1, r + 1) := by
      dsimp [cappedFAIObjSpec]; rw [hcnt, hlen_eq]; simp
    rw [hspec_cnt'] at hdom_eq hresp_eq
    have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2 =
        .done (.query none) := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2) = some (.query none) := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrCountIdx n) bop resB.2
        inv.localSt (.done (.query none)) (some (.query none))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrCountIdx n) resB.1
        proc := Function.update st.proc p none
        activeSteps := Function.update st.activeSteps p 0
        records := st.records.map (completeRec inv.opId st.stepIdx (.query none))
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def : (qrBaseObj r M n (qrCountIdx n)).spec (st.baseVal (qrCountIdx n)) bop = resB :=
        rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrCountIdx n) resB.2 =
          (.done (.query none) : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have hq6_e : isQrQ6Step e = some (st.stepIdx, inv.opId, p, r + 1) := by
      dsimp only [e]; rw [hloc]; dsimp only [isQrQ6Step]; rw [hresp_eq]
    have hfm_q6 : st'.log.filterMap isQrQ6Step =
        st.log.filterMap isQrQ6Step ++ [(st.stepIdx, inv.opId, p, r + 1)] :=
      filterMap_append_some isQrQ6Step st.log hq6_e
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_c7 : ∀ j, st'.log.filterMap (isQrC7Step j) = st.log.filterMap (isQrC7Step j) :=
      fun j => filterMap_append_none (isQrC7Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_q11 : ∀ j, st'.log.filterMap (isQrQ11Step j) = st.log.filterMap (isQrQ11Step j) :=
      fun j => filterMap_append_none (isQrQ11Step j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hfm_cons : ∀ j, st'.log.filterMap (isQrConsStep j) = st.log.filterMap (isQrConsStep j) :=
      fun j => filterMap_append_none (isQrConsStep j) st.log (by dsimp only [e]; rw [hloc]; rfl)
    have hq6p' : q6PassedSteps st' = q6PassedSteps st := by
      dsimp only [q6PassedSteps]; rw [hfm_q6, List.filter_append]
      have hflt : List.filter (fun x => decide (x.2.2.2 ≤ r)) [(st.stepIdx, inv.opId, p, r + 1)] =
          [] := by simp
      rw [hflt, List.append_nil]
    have hg := qrGateInv_of_unchanged hinv
      (qrGateVal_baseUpdate_ne resB.1 rfl (qrGateIdx_ne_count n)) hfm_c2 hfm_c5 hfm_q2
    have hcs := qrConsInv_of_unchanged hinv
      (fun j => qrConsVal_baseUpdate_ne j resB.1 rfl (qrConsIdx_ne_count j))
      hfm_c7 hfm_q11 hfm_cons (fun x hx => by rw [hfm_c5]; exact hx)
      (fun x hx => by rw [hq6p']; exact hx)
    have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.query none) rfl e rfl
      (fun q hq => by rw [hopp] at hq; cases hq)
      (fun _ => Or.inr ⟨rfl, Or.inr ⟨(st.stepIdx, inv.opId, p, r + 1),
        by rw [hfm_q6]; exact List.mem_append_right _ (List.mem_singleton.2 rfl),
        rfl, rfl, Nat.lt_succ_self r⟩⟩)
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
      ?_, ?_, ?_, ?_, ?_,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_cm.1, hrec_cm.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
    · rw [hfm_q6, List.map_append, List.map_singleton]
      exact nodup_snoc_of_not_mem hinv.q6_nodup_id hid_mem_q6_no
    · rw [qrCountVal_baseUpdate_self resB.1 rfl, hdom_eq, hq6p']
      exact congrArg (· + 1) hlen_eq.symm
    · rw [hq6p']; exact hinv.q6_passed_le
    · intro x hx hgt
      rw [hfm_q6, List.mem_append, List.mem_singleton] at hx; rw [hq6p']
      rcases hx with hxm | rfl
      · exact hinv.q6_failed_full x hxm hgt
      · refine ⟨hlen_eq, fun y hy => ?_⟩
        have ym : y ∈ st.log.filterMap isQrQ6Step := (List.mem_filter.1 hy).1
        obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 ym
        cases el with
        | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfel
        | objStep _ _ _ _ _ _ s0 _ _ =>
          cases s0 <;> simp [isQrQ6Step] at hfel
          rcases hfel with rfl; exact (hinv.trace.log_records _ hel).1
    · intro q6 hq6
      rw [hfm_q6, List.mem_append, List.mem_singleton] at hq6
      rcases hq6 with hqm | rfl
      · rw [hfm_q2]; exact hinv.q6_has_q2_some q6 hqm
      · exact ⟨i0, q2p, by rw [hfm_q2]; exact hq2pm, hq2id, hq2r, hq2_lt⟩

private theorem mConsensus_step_of_matches {n : ℕ} {M : ℕ} (hM : 2 ≤ M)
    (d : Option (Fin n)) (len : ℕ) (hlen : len < M) (dom : MConsDom (Fin n))
    (hm : ConsDomMatches M d len dom) (prop : Fin n) :
    let res := (mConsensusObjSpec M (Fin n)).spec dom prop
    ∃ w : Fin n, res.2 = some w ∧ (len = 0 → w = prop) ∧
      (0 < len → d = some w) ∧
      ConsDomMatches M (if len = 0 then some w else d) (len + 1) res.1 := by
  dsimp only [mConsensusObjSpec] at *
  by_cases hz : len = 0
  · subst hz
    dsimp only [ConsDomMatches] at hm
    simp only [↓reduceIte] at hm
    rw [hm]
    obtain ⟨kM, rfl⟩ : ∃ kM, M = kM + 2 := ⟨M - 2, by omega⟩
    refine ⟨prop, rfl, fun _ => rfl, fun h => False.elim (by omega), ?_⟩
    dsimp only [ConsDomMatches]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine ⟨prop, rfl, ?_⟩
    have hlt1 : 1 < kM + 2 := by omega
    simp only [hlt1, ↓reduceIte]
    exact congrArg (MConsDom.active prop) (by omega)
  · have hpos : 0 < len := Nat.pos_of_ne_zero hz
    dsimp only [ConsDomMatches] at hm
    simp only [hz, ↓reduceIte] at hm
    rcases hm with ⟨dec, hd, hdom⟩
    simp only [hlen, ↓reduceIte] at hdom
    rw [hdom]
    cases hrem : M - 1 - len with
    | zero =>
      refine ⟨dec, rfl, fun h => False.elim (hz h), fun _ => hd, ?_⟩
      dsimp only [ConsDomMatches]
      simp only [Nat.succ_ne_zero len, hz, ↓reduceIte]
      refine ⟨dec, hd, ?_⟩
      have hnot : ¬ (len + 1 < M) := by omega
      simp only [hnot, ↓reduceIte]
    | succ k' =>
      refine ⟨dec, rfl, fun h => False.elim (hz h), fun _ => hd, ?_⟩
      dsimp only [ConsDomMatches]
      simp only [Nat.succ_ne_zero len, hz, ↓reduceIte]
      refine ⟨dec, hd, ?_⟩
      have hlt' : len + 1 < M := by omega
      simp only [hlt', ↓reduceIte]
      exact congrArg (MConsDom.active dec) (by omega)

private theorem qrCoreInv_cLoop {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    {j : Fin n} (hloc : inv.localSt = .cLoop j)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, hple, ⟨c5p, hc5pm, hc5id, hc5p⟩, hnot, hprev, hwin⟩
  let bop : (qrBaseObj r M n (qrConsIdx j)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_cons_eq r M n j).symm)
      (p : (mConsensusObjSpec M (Fin n)).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrConsIdx j, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_cons_spec_eq st j p
  let resB := (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop
  have hc7_lt : (st.log.filterMap (isQrC7Step j)).length < 2 :=
    qr_c7_lt_two_of_proc hinv hp hloc
  have hq11_le : (st.log.filterMap (isQrQ11Step j)).length ≤ r :=
    qr_q11_length_le_r hinv j
  have hcons_len_lt : (st.log.filterMap (isQrConsStep j)).length < r + 2 := by
    rw [qr_cons_steps_length j st.log]; omega
  have hcons_lt_M : (st.log.filterMap (isQrConsStep j)).length < M := by omega
  obtain ⟨w, hspec_resp, hw_zero, hw_pos, hmatches'⟩ :=
    mConsensus_step_of_matches (by omega : 2 ≤ M) (consDecision st j)
      (st.log.filterMap (isQrConsStep j)).length hcons_lt_M (qrConsVal st j)
      (hinv.cons_val_eq j) p
  rw [hspec_resp] at hresp_eq
  have hc5_lt : c5p.1 < st.stepIdx := by
    obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hc5pm
    cases el with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC5Step] at hfel
    | objStep _ _ _ _ _ _ s0 _ _ =>
      rw [(isQrC5Step_obj_eq hfel).1]; exact (hinv.trace.log_records _ hel).1
  have hp_not_c7 : p ∉ (st.log.filterMap (isQrC7Step j)).map (fun x => x.2.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxp⟩
    exact hnot j (Nat.le_refl _) x hx hxp
  have hdec'_eq : ∀ (e : StepLog (qrImplCore r M n)),
      isQrConsStep j e = some (st.stepIdx, inv.opId, p, p, some w) →
      (((st.log ++ [e]).filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) =
      some w := by
    intro e he
    rw [filterMap_append_some (isQrConsStep j) st.log he]
    cases hfm : st.log.filterMap (isQrConsStep j) with
    | nil => simp [hw_zero (by rw [hfm]; rfl)]
    | cons x xs =>
      have hlen_pos : 0 < (st.log.filterMap (isQrConsStep j)).length := by
        rw [hfm]; exact Nat.zero_lt_succ _
      have hd := hw_pos hlen_pos
      dsimp only [consDecision] at hd
      rw [hfm] at hd
      simpa [List.cons_append] using hd
  have hcons_tail_helper : ∀ (st' : ImplTraceState (qrImplCore r M n))
      (e : StepLog (qrImplCore r M n))
      (hb : st'.baseVal = qrBaseUpdate st (qrConsIdx j) resB.1)
      (hlog : st'.log = st.log ++ [e])
      (he_c2 : isQrC2Step e = none) (he_c5 : isQrC5Step e = none)
      (he_q2 : isQrQ2Step e = none) (he_q6 : isQrQ6Step e = none)
      (he_c7 : ∀ k, isQrC7Step k e = if k = j then some (st.stepIdx, inv.opId, p, some w) else none)
      (he_q11 : ∀ k, isQrQ11Step k e = none)
      (he_cons : ∀ k, isQrConsStep k e =
        if k = j then some (st.stepIdx, inv.opId, p, p, some w) else none),
      (∀ k : Fin n, ((st'.log.filterMap (isQrQ11Step k)).map (fun x => x.2.1)).Nodup) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrQ11Step k),
        x.2.1 ∈ (q6PassedSteps st').map (fun y => y.2.1)) ∧
      (∀ k : Fin n, ((st'.log.filterMap (isQrC7Step k)).map (fun x => x.2.2.1)).Nodup) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step k),
        ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.1 = x.2.1 ∧ c5.2.2 = x.2.2.1 ∧ c5.1 < x.1) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step k),
        x.2.2.1.val ≤ k.val ∧
        (x.2.2.1 = k ∨ ∃ h0 : 0 < k.val, consDecision st' ⟨k.val - 1, by omega⟩ = some x.2.2.1)) ∧
      (∀ k : Fin n, (st'.log.filterMap (isQrConsStep k)).length ≤ r + 2) ∧
      (∀ k : Fin n,
        ConsDomMatches M (consDecision st' k) (st'.log.filterMap (isQrConsStep k)).length
          (qrConsVal st' k)) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrConsStep k),
        x.2.2.2.2 = consDecision st' k ∧ x.2.2.2.2.isSome) ∧
      (∀ k : Fin n, ∀ u : Fin n, consDecision st' k = some u →
        u.val ≤ k.val ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.2 = u) ∧
        ∀ m : Fin n, u.val ≤ m.val → m.val ≤ k.val → consDecision st' m = some u) := by
    intro st' e hb hlog he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step := by
      rw [hlog]; exact filterMap_append_none isQrC5Step st.log he_c5
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step := by
      rw [hlog]; exact filterMap_append_none isQrQ6Step st.log he_q6
    have hqp' : q6PassedSteps st' = q6PassedSteps st := by
      dsimp only [q6PassedSteps]; rw [hfm_q6]
    have hfm_q11 : ∀ k, st'.log.filterMap (isQrQ11Step k) = st.log.filterMap (isQrQ11Step k) :=
      fun k => by rw [hlog]; exact filterMap_append_none (isQrQ11Step k) st.log (he_q11 k)
    have hfm_c7_j : st'.log.filterMap (isQrC7Step j) =
        st.log.filterMap (isQrC7Step j) ++ [(st.stepIdx, inv.opId, p, some w)] := by
      rw [hlog]; exact filterMap_append_some (isQrC7Step j) st.log (by simp [he_c7 j])
    have hfm_c7_ne : ∀ {k}, k ≠ j →
        st'.log.filterMap (isQrC7Step k) = st.log.filterMap (isQrC7Step k) := by
      intro k hkj; rw [hlog]
      exact filterMap_append_none (isQrC7Step k) st.log (by simp [he_c7 k, hkj])
    have hfm_cons_j : st'.log.filterMap (isQrConsStep j) =
        st.log.filterMap (isQrConsStep j) ++ [(st.stepIdx, inv.opId, p, p, some w)] := by
      rw [hlog]; exact filterMap_append_some (isQrConsStep j) st.log (by simp [he_cons j])
    have hfm_cons_ne : ∀ {k}, k ≠ j →
        st'.log.filterMap (isQrConsStep k) = st.log.filterMap (isQrConsStep k) := by
      intro k hkj; rw [hlog]
      exact filterMap_append_none (isQrConsStep k) st.log (by simp [he_cons k, hkj])
    have hdec_j : consDecision st' j = some w := by
      dsimp only [consDecision]; rw [hlog]
      exact hdec'_eq e (by simp [he_cons j])
    have hdec_ne : ∀ {k}, k ≠ j → consDecision st' k = consDecision st k := by
      intro k hkj; dsimp only [consDecision]; rw [hfm_cons_ne hkj]
    refine ⟨fun k => by rw [hfm_q11 k]; exact hinv.q11_nodup_id k,
      fun k x hx => by rw [hfm_q11 k] at hx; rw [hqp']; exact hinv.q11_in_q6 k x hx,
      fun k => ?_, fun k x hx => ?_, fun k x hx => ?_, fun k => ?_, fun k => ?_,
      fun k x hx => ?_, fun k u hu => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_c7_j, List.map_append, List.map_singleton]
        exact nodup_snoc_of_not_mem (hinv.c7_nodup_proc k) hp_not_c7
      · rw [hfm_c7_ne hkj]; exact hinv.c7_nodup_proc k
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_c7_j, List.mem_append, List.mem_singleton] at hx
        rw [hfm_c5]
        rcases hx with hxm | rfl
        · exact hinv.c7_in_c5 k x hxm
        · exact ⟨c5p, hc5pm, hc5id, hc5p, hc5_lt⟩
      · rw [hfm_c7_ne hkj] at hx; rw [hfm_c5]; exact hinv.c7_in_c5 k x hx
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_c7_j, List.mem_append, List.mem_singleton] at hx
        rcases hx with hxm | rfl
        · obtain ⟨hle, hel⟩ := hinv.c7_eligible k x hxm
          refine ⟨hle, ?_⟩
          rcases hel with rfl | ⟨h0, hd⟩
          · exact Or.inl rfl
          · have hne : (⟨k.val - 1, by omega⟩ : Fin n) ≠ k :=
              Fin.ne_of_val_ne (show k.val - 1 ≠ k.val by omega)
            exact Or.inr ⟨h0, by rw [hdec_ne hne]; exact hd⟩
        · refine ⟨hple, ?_⟩
          by_cases hpk : p = k
          · exact Or.inl hpk
          · have hlt_pk : p.val < k.val := Nat.lt_of_le_of_ne hple (fun h => hpk (Fin.ext h))
            have hk0 : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_pk
            have hne : (⟨k.val - 1, by omega⟩ : Fin n) ≠ k :=
              Fin.ne_of_val_ne (show k.val - 1 ≠ k.val by omega)
            exact Or.inr ⟨hk0, by rw [hdec_ne hne]; exact hprev hk0 hlt_pk⟩
      · rw [hfm_c7_ne hkj] at hx
        obtain ⟨hle, hel⟩ := hinv.c7_eligible k x hx
        refine ⟨hle, ?_⟩
        rcases hel with rfl | ⟨h0, hd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h0, consDecision_mono e hlog _ hd⟩
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_cons_j, List.length_append, List.length_singleton]; omega
      · rw [hfm_cons_ne hkj]; exact hinv.cons_steps_le k
    · by_cases hkj : k = j
      · subst hkj
        rw [qrConsVal_baseUpdate_self k resB.1 hb, hdom_eq, hdec_j,
          hfm_cons_j, List.length_append, List.length_singleton]
        by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
        · simpa [hz, hw_zero hz] using hmatches'
        · have hpos : 0 < (st.log.filterMap (isQrConsStep k)).length := Nat.pos_of_ne_zero hz
          have hd := hw_pos hpos
          simpa [hz, hd] using hmatches'
      · rw [qrConsVal_baseUpdate_ne k resB.1 hb (fun heq => hkj (qrConsIdx_inj heq)),
          hdec_ne hkj, hfm_cons_ne hkj]
        exact hinv.cons_val_eq k
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_cons_j, List.mem_append, List.mem_singleton] at hx; rw [hdec_j]
        rcases hx with hxm | rfl
        · obtain ⟨hr1, _⟩ := hinv.cons_steps_resp k x hxm
          by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
          · exfalso; rw [List.length_eq_zero_iff] at hz; rw [hz] at hxm; cases hxm
          · have hd := hw_pos (Nat.pos_of_ne_zero hz)
            exact ⟨by rw [hr1, hd], by rw [hr1, hd]; rfl⟩
        · exact ⟨rfl, rfl⟩
      · rw [hfm_cons_ne hkj] at hx; rw [hdec_ne hkj]; exact hinv.cons_steps_resp k x hx
    · by_cases hkj : k = j
      · subst hkj; rw [hdec_j] at hu; cases hu
        by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
        · have hu_eq : w = p := hw_zero hz
          subst hu_eq
          refine ⟨hple, ⟨c5p, by rw [hfm_c5]; exact hc5pm, hc5p⟩, fun m h1m h2m => ?_⟩
          by_cases hmk : m = k
          · subst hmk; exact hdec_j
          · have hmlt : m.val < k.val := Nat.lt_of_le_of_ne h2m (fun h => hmk (Fin.ext h))
            rw [hdec_ne hmk]
            obtain ⟨x, hxm, _, _, hxr⟩ := hwin m h1m hmlt
            have hmem : (x.1, x.2.1, x.2.2.1, x.2.2.1, x.2.2.2) ∈
                st.log.filterMap (isQrConsStep m) := by
              obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hxm
              cases el with
              | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrC7Step] at hfel
              | objStep _ _ _ _ _ _ s0 _ _ =>
                cases s0 <;> simp [isQrC7Step] at hfel
                rcases hfel with ⟨rfl, rfl⟩
                exact List.mem_filterMap.2 ⟨_, hel, by simp [isQrConsStep]⟩
            obtain ⟨hr1, _⟩ := hinv.cons_steps_resp m _ hmem
            rw [← hr1]; exact hxr
        · have hd := hw_pos (Nat.pos_of_ne_zero hz)
          obtain ⟨h1, ⟨c5, hc5m, hc5u⟩, h3⟩ := hinv.cons_prefix_agree k w hd
          refine ⟨h1, ⟨c5, by rw [hfm_c5]; exact hc5m, hc5u⟩, fun m h1m h2m => ?_⟩
          by_cases hmk : m = k
          · subst hmk; exact hdec_j
          · rw [hdec_ne hmk]; exact h3 m h1m h2m
      · rw [hdec_ne hkj] at hu
        obtain ⟨h1, ⟨c5, hc5m, hc5u⟩, h3⟩ := hinv.cons_prefix_agree k u hu
        exact ⟨h1, ⟨c5, by rw [hfm_c5]; exact hc5m, hc5u⟩,
          fun m h1m h2m => consDecision_mono e hlog m (h3 m h1m h2m)⟩
  by_cases hwp : w = p
  · by_cases hj : j.val + 1 < n
    · let j' : Fin n := ⟨j.val + 1, hj⟩
      have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 = .cLoop j' := by
        rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp [hwp, hj, j']
      have hret : (qrImplCore r M n).result
          ((qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2) = none := by
        rw [hsAfter]; rfl
      let e : StepLog (qrImplCore r M n) :=
        StepLog.objStep st.stepIdx inv.opId p (qrConsIdx j) bop resB.2
          inv.localSt (.cLoop j') (none : Option (QrResp n))
      let st' : ImplTraceState (qrImplCore r M n) :=
        { stepIdx := st.stepIdx + 1
          baseVal := qrBaseUpdate st (qrConsIdx j) resB.1
          proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .cLoop j'⟩)
          activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
          records := st.records
          log := st.log ++ [e] }
      have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
        have hresB_def :
            (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop = resB := rfl
        have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
            (.cLoop j' : (qrImplCore r M n).State) := hsAfter
        rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
      have he_c2 : isQrC2Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_c5 : isQrC5Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_q2 : isQrQ2Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_q6 : isQrQ6Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_c7 : ∀ k, isQrC7Step k e =
          if k = j then some (st.stepIdx, inv.opId, p, some w) else none := by
        intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrC7Step]; rw [hresp_eq]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
      have he_q11 : ∀ k, isQrQ11Step k e = none := by intro k; dsimp only [e]; rw [hloc]; rfl
      have he_cons : ∀ k, isQrConsStep k e =
          if k = j then some (st.stepIdx, inv.opId, p, p, some w) else none := by
        intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrConsStep]; rw [hresp_eq]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
      have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
        filterMap_append_none isQrC2Step st.log he_c2
      have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
        filterMap_append_none isQrC5Step st.log he_c5
      have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
        filterMap_append_none isQrQ2Step st.log he_q2
      have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
        filterMap_append_none isQrQ6Step st.log he_q6
      have hg := qrGateInv_of_unchanged hinv
        (qrGateVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_gate j).symm) hfm_c2 hfm_c5 hfm_q2
      have hct := qrCountInv_of_unchanged hinv
        (qrCountVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_count j).symm) hfm_q6
        (fun x hx => by rw [filterMap_append_none isQrQ2Step st.log he_q2]; exact hx)
      have hcs := hcons_tail_helper st' e rfl rfl he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
      have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
      rw [hstep_eq]
      refine ⟨hstep_eq ▸ htr', ?_,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
        hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
        hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
        hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_pr.1, hrec_pr.2⟩
      · intro q invq hq
        dsimp only [st'] at hq
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
          subst hq
          dsimp only [QrActiveInv]
          refine ⟨hopp, by dsimp [j']; omega,
            ⟨c5p, by rw [hfm_c5]; exact hc5pm, hc5id, hc5p⟩,
            fun k hk x hx => ?_, fun _ _ => ?_, fun k h1k h2k => ?_⟩
          · rw [List.filterMap_append] at hx
            rcases List.mem_append.1 hx with hxm | hxe
            · exact hnot k (by dsimp [j'] at hk; omega) x hxm
            · simp only [List.filterMap_cons, List.filterMap_nil, he_c7 k] at hxe
              by_cases hkj : k = j
              · exfalso; dsimp [j'] at hk; omega
              · simp [hkj] at hxe
          · have hprev_eq : (⟨j'.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [j'])
            rw [hprev_eq]; dsimp only [consDecision]
            exact (hdec'_eq e (by simp [he_cons j])).trans (congrArg some hwp)
          · rw [List.filterMap_append]
            by_cases hkj : k = j
            · subst hkj
              exact ⟨(st.stepIdx, inv.opId, q, some w),
                List.mem_append_right _ (by simp [he_c7 k]), rfl, rfl, congrArg some hwp⟩
            · obtain ⟨x, hxm, hrest⟩ := hwin k h1k (by dsimp [j'] at h2k; omega)
              exact ⟨x, List.mem_append_left _ hxm, hrest⟩
        · have hqu : Function.update st.proc p (some ⟨inv.opId, inv.op, .cLoop j'⟩) q =
              st.proc q := by simp [Function.update, hqp]
          rw [hqu] at hq
          exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
            (hinv.proc_inv q invq hq)
    · have hj_last :
          j = ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) Nat.one_pos⟩ :=
        Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
      have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
          .done (.compete true) := by
        rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp [hwp, hj]
      have hret : (qrImplCore r M n).result
          ((qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2) =
          some (.compete true) := by
        rw [hsAfter]; rfl
      let e : StepLog (qrImplCore r M n) :=
        StepLog.objStep st.stepIdx inv.opId p (qrConsIdx j) bop resB.2
          inv.localSt (.done (.compete true)) (some (.compete true))
      let st' : ImplTraceState (qrImplCore r M n) :=
        { stepIdx := st.stepIdx + 1
          baseVal := qrBaseUpdate st (qrConsIdx j) resB.1
          proc := Function.update st.proc p none
          activeSteps := Function.update st.activeSteps p 0
          records := st.records.map (completeRec inv.opId st.stepIdx (.compete true))
          log := st.log ++ [e] }
      have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
        have hresB_def :
            (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop = resB := rfl
        have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
            (.done (.compete true) : (qrImplCore r M n).State) := hsAfter
        rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
      have he_c2 : isQrC2Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_c5 : isQrC5Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_q2 : isQrQ2Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_q6 : isQrQ6Step e = none := by dsimp only [e]; rw [hloc]; rfl
      have he_c7 : ∀ k, isQrC7Step k e =
          if k = j then some (st.stepIdx, inv.opId, p, some w) else none := by
        intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrC7Step]; rw [hresp_eq]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
      have he_q11 : ∀ k, isQrQ11Step k e = none := by intro k; dsimp only [e]; rw [hloc]; rfl
      have he_cons : ∀ k, isQrConsStep k e =
          if k = j then some (st.stepIdx, inv.opId, p, p, some w) else none := by
        intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrConsStep]; rw [hresp_eq]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
      have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
        filterMap_append_none isQrC2Step st.log he_c2
      have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
        filterMap_append_none isQrC5Step st.log he_c5
      have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
        filterMap_append_none isQrQ2Step st.log he_q2
      have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
        filterMap_append_none isQrQ6Step st.log he_q6
      have hg := qrGateInv_of_unchanged hinv
        (qrGateVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_gate j).symm) hfm_c2 hfm_c5 hfm_q2
      have hct := qrCountInv_of_unchanged hinv
        (qrCountVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_count j).symm) hfm_q6
        (fun x hx => by rw [filterMap_append_none isQrQ2Step st.log he_q2]; exact hx)
      have hcs := hcons_tail_helper st' e rfl rfl he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
      have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.compete true) rfl e rfl
        (fun q hq => by
          rw [hopp] at hq
          have hqw : q = p := by cases hq; rfl
          subst hqw
          refine ⟨rfl, Or.inl ⟨rfl, ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt, ?_⟩,
            c5p, by rw [hfm_c5]; exact hc5pm, hc5id, hc5p, hc5_lt⟩⟩
          rw [← hj_last]; dsimp only [consDecision]
          exact (hdec'_eq e (by simp [he_cons j])).trans (congrArg some hwp))
        (fun hq => by rw [hopp] at hq; cases hq)
      rw [hstep_eq]
      refine ⟨hstep_eq ▸ htr', ?_,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
        hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
        hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
        hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_cm.1, hrec_cm.2⟩
      · intro q invq hq
        dsimp only [st'] at hq
        by_cases hqp : q = p
        · subst hqp; simp at hq
        · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
          rw [hqu] at hq
          exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
            (hinv.proc_inv q invq hq)
  · have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
        .done (.compete false) := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]
      have hne : some w ≠ some p := fun h => hwp (Option.some.inj h)
      simp [hne]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2) =
        some (.compete false) := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrConsIdx j) bop resB.2
        inv.localSt (.done (.compete false)) (some (.compete false))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrConsIdx j) resB.1
        proc := Function.update st.proc p none
        activeSteps := Function.update st.activeSteps p 0
        records := st.records.map (completeRec inv.opId st.stepIdx (.compete false))
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def :
          (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop = resB := rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
          (.done (.compete false) : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have he_c2 : isQrC2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c5 : isQrC5Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q2 : isQrQ2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q6 : isQrQ6Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c7 : ∀ k, isQrC7Step k e =
        if k = j then some (st.stepIdx, inv.opId, p, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrC7Step]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have he_q11 : ∀ k, isQrQ11Step k e = none := by intro k; dsimp only [e]; rw [hloc]; rfl
    have he_cons : ∀ k, isQrConsStep k e =
        if k = j then some (st.stepIdx, inv.opId, p, p, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrConsStep]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log he_c2
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log he_c5
    have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log he_q2
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log he_q6
    have hg := qrGateInv_of_unchanged hinv
      (qrGateVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_gate j).symm) hfm_c2 hfm_c5 hfm_q2
    have hct := qrCountInv_of_unchanged hinv
      (qrCountVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_count j).symm) hfm_q6
      (fun x hx => by rw [filterMap_append_none isQrQ2Step st.log he_q2]; exact hx)
    have hcs := hcons_tail_helper st' e rfl rfl he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
    have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.compete false) rfl e rfl
      (fun q hq => by
        rw [hopp] at hq
        have hqp : q = p := by cases hq; rfl
        subst hqp
        refine ⟨rfl, Or.inr ⟨rfl,
          ⟨c5p, by rw [hfm_c5]; exact hc5pm, hc5_lt⟩,
          Or.inr ⟨j, (st.stepIdx, inv.opId, q, some w),
            by rw [List.filterMap_append]; exact List.mem_append_right _ (by simp [he_c7 j]),
            rfl, rfl, fun h => hwp (Option.some.inj h)⟩⟩⟩)
      (fun hq => by rw [hopp] at hq; cases hq)
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
      hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_cm.1, hrec_cm.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)

private theorem qrCoreInv_qLoop {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {p : Fin n} {inv : ActiveInv (qrImplCore r M n)} (hp : st.proc p = some inv)
    {cur j : Fin n} (hloc : inv.localSt = .qLoop cur j)
    (ha : ValidAction (validQrOp (n := n)) st (.step p)) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st (.step p)) := by
  have htr' := traceInv_step hinv.trace ha
  have hactp := hinv.proc_inv p inv hp
  dsimp only [QrActiveInv] at hactp
  rw [hloc] at hactp
  rcases hactp with ⟨hopp, ⟨q6p, hq6pm, hq6id, hq6le⟩, hnot, hcurle, ⟨c5c, hc5cm, hc5c⟩, hprev⟩
  let bop : (qrBaseObj r M n (qrConsIdx j)).Op :=
    cast (congrArg ObjSpec.Op (qrBase_cons_eq r M n j).symm)
      (cur : (mConsensusObjSpec M (Fin n)).Op)
  have hna : (qrImplCore r M n).nextAct p inv.localSt = some ⟨qrConsIdx j, bop⟩ := by
    rw [hloc]; rfl
  have hstep_raw := stepTrace_step_some_act (qrImplCore r M n) st p inv hp _ _ hna
  obtain ⟨hdom_eq, hresp_eq⟩ := qr_cons_spec_eq st j cur
  let resB := (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop
  have hc7_le : (st.log.filterMap (isQrC7Step j)).length ≤ 2 := qr_c7_length_le_two hinv j
  have hq11_lt : (st.log.filterMap (isQrQ11Step j)).length < r := qr_q11_lt_r_of_proc hinv hp hloc
  have hcons_len_lt : (st.log.filterMap (isQrConsStep j)).length < r + 2 := by
    rw [qr_cons_steps_length j st.log]; omega
  have hcons_lt_M : (st.log.filterMap (isQrConsStep j)).length < M := by omega
  obtain ⟨w, hspec_resp, hw_zero, hw_pos, hmatches'⟩ :=
    mConsensus_step_of_matches (by omega : 2 ≤ M) (consDecision st j)
      (st.log.filterMap (isQrConsStep j)).length hcons_lt_M (qrConsVal st j)
      (hinv.cons_val_eq j) cur
  rw [hspec_resp] at hresp_eq
  have hq6_lt : q6p.1 < st.stepIdx := by
    obtain ⟨el, hel, hfel⟩ := List.mem_filterMap.1 hq6pm
    cases el with
    | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ => simp [isQrQ6Step] at hfel
    | objStep _ _ _ _ _ _ s0 _ _ =>
      cases s0 <;> simp [isQrQ6Step] at hfel
      rcases hfel with rfl; exact (hinv.trace.log_records _ hel).1
  have hid_not_q11 : inv.opId ∉ (st.log.filterMap (isQrQ11Step j)).map (fun x => x.2.1) := by
    intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxi⟩
    exact hnot j (Nat.le_refl _) x hx hxi
  have hdec'_eq : ∀ (e : StepLog (qrImplCore r M n)),
      isQrConsStep j e = some (st.stepIdx, inv.opId, p, cur, some w) →
      (((st.log ++ [e]).filterMap (isQrConsStep j)).head?).map (fun x => x.2.2.2.1) =
      some w := by
    intro e he
    rw [filterMap_append_some (isQrConsStep j) st.log he]
    cases hfm : st.log.filterMap (isQrConsStep j) with
    | nil => simp [hw_zero (by rw [hfm]; rfl)]
    | cons x xs =>
      have hd := hw_pos (by rw [hfm]; exact Nat.zero_lt_succ _)
      dsimp only [consDecision] at hd
      rw [hfm] at hd; simpa [List.cons_append] using hd
  have hcons_tail_helper : ∀ (st' : ImplTraceState (qrImplCore r M n))
      (e : StepLog (qrImplCore r M n))
      (hb : st'.baseVal = qrBaseUpdate st (qrConsIdx j) resB.1)
      (hlog : st'.log = st.log ++ [e])
      (he_c2 : isQrC2Step e = none) (he_c5 : isQrC5Step e = none)
      (he_q2 : isQrQ2Step e = none) (he_q6 : isQrQ6Step e = none)
      (he_c7 : ∀ k, isQrC7Step k e = none)
      (he_q11 : ∀ k, isQrQ11Step k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none)
      (he_cons : ∀ k, isQrConsStep k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none),
      (∀ k : Fin n, ((st'.log.filterMap (isQrQ11Step k)).map (fun x => x.2.1)).Nodup) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrQ11Step k),
        x.2.1 ∈ (q6PassedSteps st').map (fun y => y.2.1)) ∧
      (∀ k : Fin n, ((st'.log.filterMap (isQrC7Step k)).map (fun x => x.2.2.1)).Nodup) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step k),
        ∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.1 = x.2.1 ∧ c5.2.2 = x.2.2.1 ∧ c5.1 < x.1) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrC7Step k),
        x.2.2.1.val ≤ k.val ∧
        (x.2.2.1 = k ∨ ∃ h0 : 0 < k.val, consDecision st' ⟨k.val - 1, by omega⟩ = some x.2.2.1)) ∧
      (∀ k : Fin n, (st'.log.filterMap (isQrConsStep k)).length ≤ r + 2) ∧
      (∀ k : Fin n,
        ConsDomMatches M (consDecision st' k) (st'.log.filterMap (isQrConsStep k)).length
          (qrConsVal st' k)) ∧
      (∀ k : Fin n, ∀ x ∈ st'.log.filterMap (isQrConsStep k),
        x.2.2.2.2 = consDecision st' k ∧ x.2.2.2.2.isSome) ∧
      (∀ k : Fin n, ∀ u : Fin n, consDecision st' k = some u →
        u.val ≤ k.val ∧ (∃ c5 ∈ st'.log.filterMap isQrC5Step, c5.2.2 = u) ∧
        ∀ m : Fin n, u.val ≤ m.val → m.val ≤ k.val → consDecision st' m = some u) := by
    intro st' e hb hlog he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step := by
      rw [hlog]; exact filterMap_append_none isQrC5Step st.log he_c5
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step := by
      rw [hlog]; exact filterMap_append_none isQrQ6Step st.log he_q6
    have hqp' : q6PassedSteps st' = q6PassedSteps st := by
      dsimp only [q6PassedSteps]; rw [hfm_q6]
    have hfm_c7 : ∀ k, st'.log.filterMap (isQrC7Step k) = st.log.filterMap (isQrC7Step k) :=
      fun k => by rw [hlog]; exact filterMap_append_none (isQrC7Step k) st.log (he_c7 k)
    have hfm_q11_j : st'.log.filterMap (isQrQ11Step j) =
        st.log.filterMap (isQrQ11Step j) ++ [(st.stepIdx, inv.opId, p, cur, some w)] := by
      rw [hlog]; exact filterMap_append_some (isQrQ11Step j) st.log (by simp [he_q11 j])
    have hfm_q11_ne : ∀ {k}, k ≠ j →
        st'.log.filterMap (isQrQ11Step k) = st.log.filterMap (isQrQ11Step k) := by
      intro k hkj; rw [hlog]
      exact filterMap_append_none (isQrQ11Step k) st.log (by simp [he_q11 k, hkj])
    have hfm_cons_j : st'.log.filterMap (isQrConsStep j) =
        st.log.filterMap (isQrConsStep j) ++ [(st.stepIdx, inv.opId, p, cur, some w)] := by
      rw [hlog]; exact filterMap_append_some (isQrConsStep j) st.log (by simp [he_cons j])
    have hfm_cons_ne : ∀ {k}, k ≠ j →
        st'.log.filterMap (isQrConsStep k) = st.log.filterMap (isQrConsStep k) := by
      intro k hkj; rw [hlog]
      exact filterMap_append_none (isQrConsStep k) st.log (by simp [he_cons k, hkj])
    have hdec_j : consDecision st' j = some w := by
      dsimp only [consDecision]; rw [hlog]
      exact hdec'_eq e (by simp [he_cons j])
    have hdec_ne : ∀ {k}, k ≠ j → consDecision st' k = consDecision st k := by
      intro k hkj; dsimp only [consDecision]; rw [hfm_cons_ne hkj]
    refine ⟨fun k => ?_, fun k x hx => ?_,
      fun k => by rw [hfm_c7 k]; exact hinv.c7_nodup_proc k,
      fun k x hx => by rw [hfm_c7 k] at hx; rw [hfm_c5]; exact hinv.c7_in_c5 k x hx,
      fun k x hx => ?_, fun k => ?_, fun k => ?_, fun k x hx => ?_, fun k u hu => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_q11_j, List.map_append, List.map_singleton]
        exact nodup_snoc_of_not_mem (hinv.q11_nodup_id k) hid_not_q11
      · rw [hfm_q11_ne hkj]; exact hinv.q11_nodup_id k
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_q11_j, List.mem_append, List.mem_singleton] at hx
        rw [hqp']
        rcases hx with hxm | rfl
        · exact hinv.q11_in_q6 k x hxm
        · exact List.mem_map.2 ⟨q6p, List.mem_filter.2 ⟨hq6pm, by simpa using hq6le⟩, hq6id⟩
      · rw [hfm_q11_ne hkj] at hx; rw [hqp']; exact hinv.q11_in_q6 k x hx
    · rw [hfm_c7 k] at hx
      obtain ⟨hle, hel⟩ := hinv.c7_eligible k x hx
      refine ⟨hle, ?_⟩
      rcases hel with rfl | ⟨h0, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h0, consDecision_mono e hlog _ hd⟩
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_cons_j, List.length_append, List.length_singleton]; omega
      · rw [hfm_cons_ne hkj]; exact hinv.cons_steps_le k
    · by_cases hkj : k = j
      · subst hkj
        rw [qrConsVal_baseUpdate_self k resB.1 hb, hdom_eq, hdec_j,
          hfm_cons_j, List.length_append, List.length_singleton]
        by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
        · simpa [hz, hw_zero hz] using hmatches'
        · have hd := hw_pos (Nat.pos_of_ne_zero hz)
          simpa [hz, hd] using hmatches'
      · rw [qrConsVal_baseUpdate_ne k resB.1 hb (fun heq => hkj (qrConsIdx_inj heq)),
          hdec_ne hkj, hfm_cons_ne hkj]
        exact hinv.cons_val_eq k
    · by_cases hkj : k = j
      · subst hkj; rw [hfm_cons_j, List.mem_append, List.mem_singleton] at hx; rw [hdec_j]
        rcases hx with hxm | rfl
        · obtain ⟨hr1, _⟩ := hinv.cons_steps_resp k x hxm
          by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
          · exfalso; rw [List.length_eq_zero_iff] at hz; rw [hz] at hxm; cases hxm
          · have hd := hw_pos (Nat.pos_of_ne_zero hz)
            exact ⟨by rw [hr1, hd], by rw [hr1, hd]; rfl⟩
        · exact ⟨rfl, rfl⟩
      · rw [hfm_cons_ne hkj] at hx; rw [hdec_ne hkj]; exact hinv.cons_steps_resp k x hx
    · by_cases hkj : k = j
      · subst hkj; rw [hdec_j] at hu; cases hu
        by_cases hz : (st.log.filterMap (isQrConsStep k)).length = 0
        · have hu_eq : w = cur := hw_zero hz
          subst hu_eq
          refine ⟨hcurle, ⟨c5c, by rw [hfm_c5]; exact hc5cm, hc5c⟩, fun m h1m h2m => ?_⟩
          by_cases hmk : m = k
          · subst hmk; exact hdec_j
          · rcases hprev with rfl | ⟨h0, hd⟩
            · exfalso; apply hmk; exact Fin.ext (by omega)
            · have hlt : m.val ≤ k.val - 1 := by
                have hmne : m.val ≠ k.val := fun h => hmk (Fin.ext h)
                omega
              rw [hdec_ne hmk]
              exact (hinv.cons_prefix_agree ⟨k.val - 1, by omega⟩ w hd).2.2 m h1m hlt
        · have hd := hw_pos (Nat.pos_of_ne_zero hz)
          obtain ⟨h1, ⟨c5, hc5m, hc5u⟩, h3⟩ := hinv.cons_prefix_agree k w hd
          refine ⟨h1, ⟨c5, by rw [hfm_c5]; exact hc5m, hc5u⟩, fun m h1m h2m => ?_⟩
          by_cases hmk : m = k
          · subst hmk; exact hdec_j
          · rw [hdec_ne hmk]; exact h3 m h1m h2m
      · rw [hdec_ne hkj] at hu
        obtain ⟨h1, ⟨c5, hc5m, hc5u⟩, h3⟩ := hinv.cons_prefix_agree k u hu
        exact ⟨h1, ⟨c5, by rw [hfm_c5]; exact hc5m, hc5u⟩,
          fun m h1m h2m => consDecision_mono e hlog m (h3 m h1m h2m)⟩
  by_cases hj : j.val + 1 < n
  · let j' : Fin n := ⟨j.val + 1, hj⟩
    have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 = .qLoop w j' := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp [hj, j']
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2) = none := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrConsIdx j) bop resB.2
        inv.localSt (.qLoop w j') (none : Option (QrResp n))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrConsIdx j) resB.1
        proc := Function.update st.proc p (some ⟨inv.opId, inv.op, .qLoop w j'⟩)
        activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
        records := st.records
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def :
          (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop = resB := rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
          (.qLoop w j' : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have he_c2 : isQrC2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c5 : isQrC5Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q2 : isQrQ2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q6 : isQrQ6Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c7 : ∀ k, isQrC7Step k e = none := by intro k; dsimp only [e]; rw [hloc]; rfl
    have he_q11 : ∀ k, isQrQ11Step k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrQ11Step]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have he_cons : ∀ k, isQrConsStep k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrConsStep]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log he_c2
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log he_c5
    have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log he_q2
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log he_q6
    have hg := qrGateInv_of_unchanged hinv
      (qrGateVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_gate j).symm) hfm_c2 hfm_c5 hfm_q2
    have hct := qrCountInv_of_unchanged hinv
      (qrCountVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_count j).symm) hfm_q6
      (fun x hx => by rw [filterMap_append_none isQrQ2Step st.log he_q2]; exact hx)
    have hcs := hcons_tail_helper st' e rfl rfl he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
    have hdec_j : consDecision st' j = some w := by
      dsimp only [consDecision]; exact hdec'_eq e (by simp [he_cons j])
    obtain ⟨hwle, ⟨c5w, hc5wm, hc5wp⟩, _⟩ := hcs.2.2.2.2.2.2.2.2 j w hdec_j
    have hrec_pr := qrRecordsInv_preserve (st' := st') hinv rfl e rfl
    rw [hstep_eq]
    refine ⟨hstep_eq ▸ htr', ?_,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
      hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
      hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_pr.1, hrec_pr.2⟩
    · intro q invq hq
      dsimp only [st'] at hq
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        dsimp only [QrActiveInv]
        refine ⟨hopp, ⟨q6p, by rw [hfm_q6]; exact hq6pm, hq6id, hq6le⟩,
          fun k hk x hx => ?_, by dsimp [j']; omega, ⟨c5w, hc5wm, hc5wp⟩, ?_⟩
        · rw [List.filterMap_append] at hx
          rcases List.mem_append.1 hx with hxm | hxe
          · exact hnot k (by dsimp [j'] at hk; omega) x hxm
          · simp only [List.filterMap_cons, List.filterMap_nil, he_q11 k] at hxe
            by_cases hkj : k = j
            · exfalso; dsimp [j'] at hk; omega
            · simp [hkj] at hxe
        · refine Or.inr ⟨by dsimp [j']; omega, ?_⟩
          have hprev_eq : (⟨j'.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [j'])
          rw [hprev_eq]; exact hdec_j
      · have hqu : Function.update st.proc p (some ⟨inv.opId, inv.op, .qLoop w j'⟩) q =
            st.proc q := by simp [Function.update, hqp]
        rw [hqu] at hq
        exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
          (hinv.proc_inv q invq hq)
  · have hj_last :
        j = ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) Nat.one_pos⟩ :=
      Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
    have hsAfter : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
        .done (.query (some w)) := by
      rw [hloc]; dsimp only [qrImplCore]; rw [hresp_eq]; simp [hj]
    have hret : (qrImplCore r M n).result
        ((qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2) =
        some (.query (some w)) := by
      rw [hsAfter]; rfl
    let e : StepLog (qrImplCore r M n) :=
      StepLog.objStep st.stepIdx inv.opId p (qrConsIdx j) bop resB.2
        inv.localSt (.done (.query (some w))) (some (.query (some w)))
    let st' : ImplTraceState (qrImplCore r M n) :=
      { stepIdx := st.stepIdx + 1
        baseVal := qrBaseUpdate st (qrConsIdx j) resB.1
        proc := Function.update st.proc p none
        activeSteps := Function.update st.activeSteps p 0
        records := st.records.map (completeRec inv.opId st.stepIdx (.query (some w)))
        log := st.log ++ [e] }
    have hstep_eq : stepTrace (qrImplCore r M n) st (.step p) = st' := by
      have hresB_def :
          (qrBaseObj r M n (qrConsIdx j)).spec (st.baseVal (qrConsIdx j)) bop = resB := rfl
      have hsAfter' : (qrImplCore r M n).stepObj p inv.localSt (qrConsIdx j) resB.2 =
          (.done (.query (some w)) : (qrImplCore r M n).State) := hsAfter
      rw [hstep_raw]; dsimp only [st', qrBaseUpdate, e]; rw [hresB_def, hret, hsAfter']; rfl
    have he_c2 : isQrC2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c5 : isQrC5Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q2 : isQrQ2Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_q6 : isQrQ6Step e = none := by dsimp only [e]; rw [hloc]; rfl
    have he_c7 : ∀ k, isQrC7Step k e = none := by intro k; dsimp only [e]; rw [hloc]; rfl
    have he_q11 : ∀ k, isQrQ11Step k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrQ11Step]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have he_cons : ∀ k, isQrConsStep k e =
        if k = j then some (st.stepIdx, inv.opId, p, cur, some w) else none := by
      intro k; dsimp only [e]; rw [hloc]; dsimp only [isQrConsStep]; rw [hresp_eq]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := fun h => hjk h.symm; simp [hjk, hkj]
    have hfm_c2 : st'.log.filterMap isQrC2Step = st.log.filterMap isQrC2Step :=
      filterMap_append_none isQrC2Step st.log he_c2
    have hfm_c5 : st'.log.filterMap isQrC5Step = st.log.filterMap isQrC5Step :=
      filterMap_append_none isQrC5Step st.log he_c5
    have hfm_q2 : st'.log.filterMap isQrQ2Step = st.log.filterMap isQrQ2Step :=
      filterMap_append_none isQrQ2Step st.log he_q2
    have hfm_q6 : st'.log.filterMap isQrQ6Step = st.log.filterMap isQrQ6Step :=
      filterMap_append_none isQrQ6Step st.log he_q6
    have hg := qrGateInv_of_unchanged hinv
      (qrGateVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_gate j).symm) hfm_c2 hfm_c5 hfm_q2
    have hct := qrCountInv_of_unchanged hinv
      (qrCountVal_baseUpdate_ne resB.1 rfl (qrConsIdx_ne_count j).symm) hfm_q6
      (fun x hx => by rw [filterMap_append_none isQrQ2Step st.log he_q2]; exact hx)
    have hcs := hcons_tail_helper st' e rfl rfl he_c2 he_c5 he_q2 he_q6 he_c7 he_q11 he_cons
    have hrec_cm := qrRecordsInv_complete (st' := st') hinv p inv hp (.query (some w)) rfl e rfl
      (fun q hq => by rw [hopp] at hq; cases hq)
      (fun _ => Or.inl ⟨w, rfl, ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt, ?_⟩,
        q6p, by rw [hfm_q6]; exact hq6pm, hq6id, hq6le, hq6_lt⟩)
    · rw [hstep_eq]
      refine ⟨hstep_eq ▸ htr', ?_,
        hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1,
        hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2,
        hct.1, hct.2.1, hct.2.2.1, hct.2.2.2.1, hct.2.2.2.2,
        hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
        hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2, hrec_cm.1, hrec_cm.2⟩
      · intro q invq hq
        dsimp only [st'] at hq
        by_cases hqp : q = p
        · subst hqp; simp at hq
        · have hqu : Function.update st.proc p none q = st.proc q := by simp [Function.update, hqp]
          rw [hqu] at hq
          exact qrActiveInv_preserved_objStep st _ hinv.trace p inv hp q invq hq hqp rfl rfl
            (hinv.proc_inv q invq hq)
    · rw [← hj_last]; dsimp only [consDecision]; exact hdec'_eq e (by simp [he_cons j])

private theorem qrCoreInv_step {r M n : ℕ} {hrM : r + 2 ≤ M}
    {st : ImplTraceState (qrImplCore r M n)} (hinv : QrCoreInv hrM st)
    {a : ImplAction n (qrObjSpec r n)} (ha : ValidAction (validQrOp (n := n)) st a) :
    QrCoreInv hrM (stepTrace (qrImplCore r M n) st a) := by
  cases a with
  | invoke p op => exact qrCoreInv_invoke hinv p op ha
  | step p =>
    have hpsome : (st.proc p).isSome = true := ha
    rw [Option.isSome_iff_exists] at hpsome
    rcases hpsome with ⟨inv, hpinv⟩
    cases hs : inv.localSt with
    | cReadGate => exact qrCoreInv_cReadGate hinv hpinv hs ha
    | cWriteGate => exact qrCoreInv_cWriteGate hinv hpinv hs ha
    | cLoop j => exact qrCoreInv_cLoop hinv hpinv hs ha
    | qReadGate => exact qrCoreInv_qReadGate hinv hpinv hs ha
    | qFai i0 => exact qrCoreInv_qFai hinv hpinv hs ha
    | qLoop cur j => exact qrCoreInv_qLoop hinv hpinv hs ha
    | done resp =>
      have hact := hinv.proc_inv p inv hpinv
      dsimp only [QrActiveInv] at hact
      rw [hs] at hact; exact False.elim hact

/-- The inductive trace invariant `QrCoreInv` holds after every valid `qrImplCore` schedule. -/
theorem qrCoreInv_exec {r M n : ℕ} (hrM : r + 2 ≤ M)
    (sched : List (ImplAction n (qrObjSpec r n)))
    (hs : ValidSched (qrImplCore r M n) (validQrOp (n := n)) sched) :
    QrCoreInv hrM (execTrace (qrImplCore r M n) sched) := by
  suffices ∀ (sc : List (ImplAction n (qrObjSpec r n)))
      (st : ImplTraceState (qrImplCore r M n)),
      QrCoreInv hrM st → ValidScheduleFrom (qrImplCore r M n) (validQrOp (n := n)) st sc →
      QrCoreInv hrM (execTraceFrom (qrImplCore r M n) st sc) from
    this sched (initTraceState (qrImplCore r M n)) (qrCoreInv_init r M n hrM) hs
  intro sc
  induction sc with
  | nil => intro st h _; exact h
  | cons a rest ih =>
    intro st h hv
    exact ih (stepTrace (qrImplCore r M n) st a) (qrCoreInv_step h hv.1) hv.2

end QrCoreImplementation

end PNP.Qadri16QrCoreTheorem
