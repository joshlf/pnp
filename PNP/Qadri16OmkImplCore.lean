/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import PNP.Ovens23SwapModelCore
import PNP.Qadri16AsyncObjectModelCore
import PNP.Qadri16TraceExtractionCore

/-!
# Algorithm 3: `O_{m,k}` from `(m + 1)`-Consensus, `Q_1`, Registers, and a Counter (Qadri 2016)

Defines Qadri's wait-free implementation of the Afek–Ellen–Gafni object `O_{m,k}`
(`omkObjSpec m k V`) and its global trace invariant:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70,
  Art. 27, Section 4.3, Algorithm 3 (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version in *Theoretical Computer Science* 826–827 (2020), pp. 2–11
  (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Contents

1. **Base objects and Algorithm 3 (`Section 1`):**
   - `omkNumBase`, `omkBaseObj` (`cons[0..k-1]`, registers `A[j][p]`, `position[0..km-1]`, `count`),
     `OmkCoreState`, and `omkImplCore`.
2. **Ghost histories (`Section 2`):**
   - `omkFills` (winning `compete` steps), `omkFais` (counter steps), `omkQrys` (suffix queries),
     `omkProps` (proposals to `cons[g]`), and `omkDecision`.
3. **Global invariant (`Section 3`):**
   - `OmkActiveOk`, `OmkCoreInv`, and `omkCoreInv_exec` (every valid schedule preserves it).

Indices are `0`-based: the paper's `position[j]` is `position[j - 1]` here, and the paper's group
`g` (`cons[g]`) is group `g - 1`.
-/

set_option autoImplicit false

namespace PNP.Qadri16OmkImplCore

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16TraceExtractionCore

/-! ## Section 1: Base Objects and Algorithm 3 -/

section Algorithm3

/-- Number of base objects used by Algorithm 3 on `n` processes: `k` consensus objects,
`k * m * n` registers `A[j][p]`, `k * m` `Q_1` objects `position[j]`, and one counter. -/
def omkNumBase (m k n : ℕ) : ℕ := k + k * m * n + k * m + 1

/-- Base object array of Algorithm 3:
- indices `0 .. k - 1`: `(m + 1)`-consensus objects `cons[g]` over `V`;
- indices `k .. k + k * m * n - 1`: registers `A[j][p]` (index `k + j * n + p`);
- the next `k * m` indices: `Q_1` objects `position[j]`;
- the last index: the counter `count` (`cappedFAIObjSpec (k - 1)`). -/
def omkBaseObj (m k n : ℕ) (V : Type) (o : Fin (omkNumBase m k n)) : ObjSpec :=
  if o.val < k then mConsensusObjSpec (m + 1) V
  else if o.val < k + k * m * n then registerObjSpec V
  else if o.val < k + k * m * n + k * m then qrObjSpec 1 n
  else cappedFAIObjSpec (k - 1)

/-- The flattened register offset `j * n + p` stays below `k * m * n`. -/
theorem omk_reg_bound {m k n j p : ℕ} (hj : j < k * m) (hp : p < n) : j * n + p < k * m * n := by
  have h1 : (j + 1) * n ≤ k * m * n := Nat.mul_le_mul_right n hj
  rw [Nat.succ_mul] at h1
  omega

/-- Index of `cons[g]`. -/
def omkConsIdx (m k n g : ℕ) (hg : g < k) : Fin (omkNumBase m k n) :=
  ⟨g, by unfold omkNumBase; omega⟩

/-- Index of register `A[j][p]`. -/
def omkRegIdx (m k n j : ℕ) (p : Fin n) (hj : j < k * m) : Fin (omkNumBase m k n) :=
  ⟨k + (j * n + p.val), by have := omk_reg_bound hj p.isLt; unfold omkNumBase; omega⟩

/-- Index of `position[j]`. -/
def omkPosIdx (m k n j : ℕ) (hj : j < k * m) : Fin (omkNumBase m k n) :=
  ⟨k + k * m * n + j, by unfold omkNumBase; omega⟩

/-- Index of the counter `count`. -/
def omkCntIdx (m k n : ℕ) : Fin (omkNumBase m k n) :=
  ⟨k + k * m * n + k * m, by unfold omkNumBase; omega⟩

/-- Any index below `k` holds an `(m + 1)`-consensus object. -/
theorem omkBase_eq_cons_of {m k n : ℕ} {V : Type} (o : Fin (omkNumBase m k n)) (h : o.val < k) :
    omkBaseObj m k n V o = mConsensusObjSpec (m + 1) V := by
  unfold omkBaseObj; simp only [h, ↓reduceIte]

/-- Any index in the register band holds a register. -/
theorem omkBase_eq_reg_of {m k n : ℕ} {V : Type} (o : Fin (omkNumBase m k n))
    (h : k ≤ o.val ∧ o.val < k + k * m * n) : omkBaseObj m k n V o = registerObjSpec V := by
  unfold omkBaseObj; split_ifs <;> first | rfl | omega

/-- Any index in the `position` band holds a `Q_1` object. -/
theorem omkBase_eq_pos_of {m k n : ℕ} {V : Type} (o : Fin (omkNumBase m k n))
    (h : k + k * m * n ≤ o.val ∧ o.val < k + k * m * n + k * m) :
    omkBaseObj m k n V o = qrObjSpec 1 n := by
  unfold omkBaseObj; split_ifs <;> first | rfl | omega

/-- Any index past the `position` band holds the counter. -/
theorem omkBase_eq_cnt_of {m k n : ℕ} {V : Type} (o : Fin (omkNumBase m k n))
    (h : k + k * m * n + k * m ≤ o.val) : omkBaseObj m k n V o = cappedFAIObjSpec (k - 1) := by
  unfold omkBaseObj; split_ifs <;> first | rfl | omega

/-- `cons[g]` is an `(m + 1)`-consensus object. -/
theorem omkBase_cons_eq {m k n g : ℕ} {V : Type} (hg : g < k) :
    omkBaseObj m k n V (omkConsIdx m k n g hg) = mConsensusObjSpec (m + 1) V :=
  omkBase_eq_cons_of _ hg

/-- `A[j][p]` is a register. -/
theorem omkBase_reg_eq {m k n j : ℕ} {V : Type} (p : Fin n) (hj : j < k * m) :
    omkBaseObj m k n V (omkRegIdx m k n j p hj) = registerObjSpec V :=
  omkBase_eq_reg_of _ (by have := omk_reg_bound hj p.isLt; simp only [omkRegIdx]; omega)

/-- `position[j]` is a `Q_1` object. -/
theorem omkBase_pos_eq {m k n j : ℕ} {V : Type} (hj : j < k * m) :
    omkBaseObj m k n V (omkPosIdx m k n j hj) = qrObjSpec 1 n :=
  omkBase_eq_pos_of _ (by simp only [omkPosIdx]; omega)

/-- `count` is a `(k - 1)`-capped fetch-and-increment object. -/
theorem omkBase_cnt_eq {m k n : ℕ} {V : Type} :
    omkBaseObj m k n V (omkCntIdx m k n) = cappedFAIObjSpec (k - 1) :=
  omkBase_eq_cnt_of _ (by simp only [omkCntIdx]; omega)

/-- Decodes a consensus response (`none` outside the consensus band). -/
def omkReadCons {m k n : ℕ} {V : Type} {o : Fin (omkNumBase m k n)}
    (resp : (omkBaseObj m k n V o).Resp) : Option V :=
  if h : o.val < k then cast (congrArg ObjSpec.Resp (omkBase_eq_cons_of o h)) resp else none

/-- Decodes a register response (`none` outside the register band). -/
def omkReadReg {m k n : ℕ} {V : Type} {o : Fin (omkNumBase m k n)}
    (resp : (omkBaseObj m k n V o).Resp) : Option V :=
  if h : k ≤ o.val ∧ o.val < k + k * m * n then
    cast (congrArg ObjSpec.Resp (omkBase_eq_reg_of o h)) resp
  else none

/-- Decodes a `Q_1` response (a losing `compete` outside the `position` band). -/
def omkReadPos {m k n : ℕ} {V : Type} {o : Fin (omkNumBase m k n)}
    (resp : (omkBaseObj m k n V o).Resp) : QrResp n :=
  if h : k + k * m * n ≤ o.val ∧ o.val < k + k * m * n + k * m then
    cast (congrArg ObjSpec.Resp (omkBase_eq_pos_of o h)) resp
  else .compete false

/-- Decodes a counter response (`0` outside the counter slot). -/
def omkReadCnt {m k n : ℕ} {V : Type} {o : Fin (omkNumBase m k n)}
    (resp : (omkBaseObj m k n V o).Resp) : ℕ :=
  if h : k + k * m * n + k * m ≤ o.val then
    cast (congrArg ObjSpec.Resp (omkBase_eq_cnt_of o h)) resp
  else 0

/-- Per-invocation control state of Algorithm 3 for a `suggest(v)` call:
- `scan j v`: line `s3`, about to read `A[j][p]`;
- `write j v`: line `s4`, about to write `v` to `A[j][p]`;
- `comp j v`: line `s5`, about to `compete` on `position[j]`;
- `prop j v`: line `s6`, prefix operation about to propose `v` to `cons[j / m]`;
- `fai v`: line `s10`, about to increment `count`;
- `qry g`: line `s15`, suffix operation of group `g` about to query `position[(g + 1) * m - 1]`;
- `rd g i`: line `s16`, about to read `A[(g + 1) * m - 1][i]`;
- `sprop g w`: line `s17`, about to propose `w` to `cons[g]`;
- `done r`: returned `r`. -/
inductive OmkCoreState (n : ℕ) (V : Type) where
  | scan (j : ℕ) (v : V)
  | write (j : ℕ) (v : V)
  | comp (j : ℕ) (v : V)
  | prop (j : ℕ) (v : V)
  | fai (v : V)
  | qry (g : ℕ)
  | rd (g : ℕ) (i : Fin n)
  | sprop (g : ℕ) (w : V)
  | done (resp : Option V)

/-- Advances the `for` loop of line `s2` past iteration `j`. -/
def omkNextIter (m k n : ℕ) {V : Type} (j : ℕ) (v : V) : OmkCoreState n V :=
  if j + 1 < k * m then .scan (j + 1) v else .fai v

/-- Qadri's Algorithm 3: a wait-free implementation of `O_{m,k}` over `V` on `n` processes from
`cons[0..k-1]` (`(m + 1)`-consensus), registers `A[j][p]`, `Q_1` objects `position[j]`, and a
`(k - 1)`-capped counter. -/
def omkImplCore (m k n : ℕ) (V : Type) :
    ObjImpl n (omkNumBase m k n) (omkBaseObj m k n V) (omkObjSpec m k V) where
  State := OmkCoreState n V
  startOp := fun _ v => if 0 < k * m then .scan 0 v else .fai v
  result := fun s =>
    match s with
    | .done r => some r
    | _ => none
  nextAct := fun p s =>
    match s with
    | .scan j _ =>
      if hj : j < k * m then
        some ⟨omkRegIdx m k n j p hj,
          cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read⟩
      else none
    | .write j v =>
      if hj : j < k * m then
        some ⟨omkRegIdx m k n j p hj,
          cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) (RegOp.write (some v))⟩
      else none
    | .comp j _ =>
      if hj : j < k * m then
        some ⟨omkPosIdx m k n j hj,
          cast (congrArg ObjSpec.Op (omkBase_pos_eq hj).symm) (QrOp.compete p)⟩
      else none
    | .prop j v =>
      if hg : j / m < k then
        some ⟨omkConsIdx m k n (j / m) hg, cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) v⟩
      else none
    | .fai _ => some ⟨omkCntIdx m k n, cast (congrArg ObjSpec.Op omkBase_cnt_eq.symm) ()⟩
    | .qry g =>
      if hj : (g + 1) * m - 1 < k * m then
        some ⟨omkPosIdx m k n ((g + 1) * m - 1) hj,
          cast (congrArg ObjSpec.Op (omkBase_pos_eq hj).symm) QrOp.query⟩
      else none
    | .rd g i =>
      if hj : (g + 1) * m - 1 < k * m then
        some ⟨omkRegIdx m k n ((g + 1) * m - 1) i hj,
          cast (congrArg ObjSpec.Op (omkBase_reg_eq i hj).symm) RegOp.read⟩
      else none
    | .sprop g w =>
      if hg : g < k then
        some ⟨omkConsIdx m k n g hg, cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) w⟩
      else none
    | .done _ => none
  stepLocal := fun _ s =>
    match s with
    | .done r => .done r
    | _ => .done none
  stepObj := fun _ s _ resp =>
    match s with
    | .scan j v =>
      match omkReadReg resp with
      | none => .write j v
      | some _ => omkNextIter m k n j v
    | .write j v => .comp j v
    | .comp j v => if omkReadPos resp = .compete true then .prop j v else omkNextIter m k n j v
    | .prop _ _ => .done (omkReadCons resp)
    | .fai _ => if omkReadCnt resp < k then .qry (k - 1 - omkReadCnt resp) else .done none
    | .qry g =>
      match omkReadPos resp with
      | .query (some i) => .rd g i
      | _ => .done none
    | .rd g _ =>
      match omkReadReg resp with
      | some w => .sprop g w
      | none => .done none
    | .sprop _ _ => .done (omkReadCons resp)
    | .done r => .done r
  startOp_pending := fun _ _ => by
    by_cases h : 0 < k * m
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]

end Algorithm3

/-! ## Section 2: Base Values and Ghost Histories -/

section GhostHistories

variable {m k n : ℕ} {V : Type}

/-- Current state of `cons[g]` (`.fresh` when `g ≥ k`). -/
def omkConsVal (st : ImplTraceState (omkImplCore m k n V)) (g : ℕ) : MConsDom V :=
  if hg : g < k then
    cast (congrArg ObjSpec.Dom (omkBase_cons_eq (m := m) (n := n) (V := V) hg))
      (st.baseVal (omkConsIdx m k n g hg))
  else .fresh

/-- Current value of register `A[j][p]` (`none` when `j ≥ k * m`). -/
def omkRegVal (st : ImplTraceState (omkImplCore m k n V)) (j : ℕ) (p : Fin n) : Option V :=
  if hj : j < k * m then
    cast (congrArg ObjSpec.Dom (omkBase_reg_eq (V := V) p hj)) (st.baseVal (omkRegIdx m k n j p hj))
  else none

/-- Current state of `position[j]` (empty when `j ≥ k * m`). -/
def omkPosVal (st : ImplTraceState (omkImplCore m k n V)) (j : ℕ) : QrState n :=
  if hj : j < k * m then
    cast (congrArg ObjSpec.Dom (omkBase_pos_eq (n := n) (V := V) hj)) (st.baseVal (omkPosIdx m k n j hj))
  else ⟨none, 0⟩

/-- Current value of `count`. -/
def omkCntVal (st : ImplTraceState (omkImplCore m k n V)) : ℕ :=
  cast (congrArg ObjSpec.Dom (omkBase_cnt_eq (m := m) (n := n) (V := V))) (st.baseVal (omkCntIdx m k n))

/-- Stepping a base object through a specification-equality cast agrees with stepping the
target specification. -/
theorem omk_spec_cast {A B : ObjSpec} (h : B = A) (x : B.Dom) (op : A.Op) :
    cast (congrArg ObjSpec.Dom h) (B.spec x (cast (congrArg ObjSpec.Op h.symm) op)).1 =
      (A.spec (cast (congrArg ObjSpec.Dom h) x) op).1 ∧
    cast (congrArg ObjSpec.Resp h) (B.spec x (cast (congrArg ObjSpec.Op h.symm) op)).2 =
      (A.spec (cast (congrArg ObjSpec.Dom h) x) op).2 := by
  subst h; exact ⟨rfl, rfl⟩

/-- Decoding a `cons[g]` response is the specification cast. -/
theorem omkReadCons_idx {g : ℕ} (hg : g < k) (r : (omkBaseObj m k n V (omkConsIdx m k n g hg)).Resp) :
    omkReadCons r = cast (congrArg ObjSpec.Resp (omkBase_cons_eq hg)) r := by
  unfold omkReadCons
  rw [dite_eq_left_of_eq_true (eq_true (show (omkConsIdx m k n g hg).val < k from hg))]; rfl

/-- Decoding an `A[j][p]` response is the specification cast. -/
theorem omkReadReg_idx {j : ℕ} (p : Fin n) (hj : j < k * m)
    (r : (omkBaseObj m k n V (omkRegIdx m k n j p hj)).Resp) :
    omkReadReg r = cast (congrArg ObjSpec.Resp (omkBase_reg_eq p hj)) r := by
  have hb := omk_reg_bound hj p.isLt
  unfold omkReadReg
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [omkRegIdx]; omega))]; rfl

/-- Decoding a `position[j]` response is the specification cast. -/
theorem omkReadPos_idx {j : ℕ} (hj : j < k * m) (r : (omkBaseObj m k n V (omkPosIdx m k n j hj)).Resp) :
    omkReadPos r = cast (congrArg ObjSpec.Resp (omkBase_pos_eq hj)) r := by
  unfold omkReadPos
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [omkPosIdx]; omega))]; rfl

/-- Decoding a `count` response is the specification cast. -/
theorem omkReadCnt_idx (r : (omkBaseObj m k n V (omkCntIdx m k n)).Resp) :
    omkReadCnt r = cast (congrArg ObjSpec.Resp omkBase_cnt_eq) r := by
  unfold omkReadCnt
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [omkCntIdx]; omega))]; rfl

/-- Register indices determine their `(j, p)` coordinates. -/
theorem omkRegIdx_inj {j j' : ℕ} {p p' : Fin n} (hj : j < k * m) (hj' : j' < k * m)
    (h : omkRegIdx m k n j p hj = omkRegIdx m k n j' p' hj') : j = j' ∧ p = p' := by
  have hv : j * n + p.val = j' * n + p'.val := by
    have := congrArg Fin.val h; simp only [omkRegIdx] at this; omega
  have hp := p.isLt
  have hp' := p'.isLt
  have hjj : j = j' := by
    rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * n ≤ j' * n := Nat.mul_le_mul_right n hlt
      rw [Nat.succ_mul] at this; omega
    · exact heq
    · have : (j' + 1) * n ≤ j * n := Nat.mul_le_mul_right n hgt
      rw [Nat.succ_mul] at this; omega
  subst hjj
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- A winning `compete` (line `s5`) at step `t` by invocation `opId` of process `proc`, filling
`position[j]` on behalf of a `suggest(v)` call. -/
structure OmkFill (n : ℕ) (V : Type) where
  -- Step index of the winning `compete`.
  t : ℕ
  -- Invocation identifier.
  opId : ℕ
  -- Invoking process.
  proc : Fin n
  -- Filled position.
  j : ℕ
  -- Argument of the `suggest` call.
  v : V

/-- A `count` step (line `s10`) at step `t` by invocation `opId` receiving value `x`. -/
structure OmkFai (n : ℕ) (V : Type) where
  -- Step index of the increment.
  t : ℕ
  -- Invocation identifier.
  opId : ℕ
  -- Invoking process.
  proc : Fin n
  -- Argument of the `suggest` call.
  v : V
  -- Counter value received.
  x : ℕ

/-- A suffix `query` (line `s15`) at step `t` by invocation `opId` for group `g`. -/
structure OmkQry where
  -- Step index of the query.
  t : ℕ
  -- Invocation identifier.
  opId : ℕ
  -- Suffix group.
  g : ℕ

/-- A proposal (line `s6` or `s17`) at step `t` by invocation `opId` of value `val` to some
`cons[g]`, receiving `resp`. -/
structure OmkProp (V : Type) where
  -- Step index of the proposal.
  t : ℕ
  -- Invocation identifier.
  opId : ℕ
  -- Proposed value.
  val : V
  -- Response of the consensus object.
  resp : Option V

/-- Extracts a winning `compete` step from a log entry. -/
def omkFillOf : StepLog (omkImplCore m k n V) → Option (OmkFill n V)
  | .objStep t opId p _ _ _ (.comp j v) (.prop _ _) _ => some ⟨t, opId, p, j, v⟩
  | _ => none

/-- Extracts a `count` step from a log entry. -/
def omkFaiOf : StepLog (omkImplCore m k n V) → Option (OmkFai n V)
  | .objStep t opId p _ _ bresp (.fai v) _ _ => some ⟨t, opId, p, v, omkReadCnt bresp⟩
  | _ => none

/-- Extracts a suffix `query` step from a log entry. -/
def omkQryOf : StepLog (omkImplCore m k n V) → Option OmkQry
  | .objStep t opId _ _ _ _ (.qry g) _ _ => some ⟨t, opId, g⟩
  | _ => none

/-- Extracts a proposal to `cons[g]` from a log entry. -/
def omkPropOf (g : ℕ) : StepLog (omkImplCore m k n V) → Option (OmkProp V)
  | .objStep t opId _ _ _ bresp (.prop j v) _ _ =>
    if j / m = g then some ⟨t, opId, v, omkReadCons bresp⟩ else none
  | .objStep t opId _ _ _ bresp (.sprop g' w) _ _ =>
    if g' = g then some ⟨t, opId, w, omkReadCons bresp⟩ else none
  | _ => none

/-- Winning `compete` steps, in execution order. -/
def omkFills (st : ImplTraceState (omkImplCore m k n V)) : List (OmkFill n V) :=
  st.log.filterMap omkFillOf

/-- `count` steps, in execution order. -/
def omkFais (st : ImplTraceState (omkImplCore m k n V)) : List (OmkFai n V) :=
  st.log.filterMap omkFaiOf

/-- Suffix `query` steps, in execution order. -/
def omkQrys (st : ImplTraceState (omkImplCore m k n V)) : List OmkQry :=
  st.log.filterMap omkQryOf

/-- Proposals to `cons[g]`, in execution order. -/
def omkProps (st : ImplTraceState (omkImplCore m k n V)) (g : ℕ) : List (OmkProp V) :=
  st.log.filterMap (omkPropOf g)

/-- Decision of `cons[g]`: the first value proposed to it. -/
def omkDecision (st : ImplTraceState (omkImplCore m k n V)) (g : ℕ) : Option V :=
  ((omkProps st g).head?).map OmkProp.val

/-- Agreement between an `(m + 1)`-consensus state `dom`, its decision `d`, and the number of
proposals `len` it has received. -/
def OmkConsMatch (m : ℕ) {V : Type} (d : Option V) (len : ℕ) (dom : MConsDom V) : Prop :=
  if len = 0 then dom = .fresh
  else ∃ dec, d = some dec ∧ if len < m + 1 then dom = .active dec (m - len) else dom = .exhausted

/-- Base array after a step replaces the state of object `o` by `val`. -/
def omkUpd (st : ImplTraceState (omkImplCore m k n V)) (o : Fin (omkNumBase m k n))
    (val : (omkBaseObj m k n V o).Dom) : (o' : Fin (omkNumBase m k n)) → (omkBaseObj m k n V o').Dom :=
  fun o' => if h : o' = o then h ▸ val else st.baseVal o'

/-- `omkUpd` leaves every other object unchanged. -/
theorem omkUpd_ne (st : ImplTraceState (omkImplCore m k n V)) {o o' : Fin (omkNumBase m k n)}
    (val : (omkBaseObj m k n V o).Dom) (h : o' ≠ o) : omkUpd st o val o' = st.baseVal o' := by
  simp [omkUpd, h]

/-- Casting an initial state along a specification equality yields the initial state. -/
theorem omk_cast_init {A B : ObjSpec} (h : A = B) : cast (congrArg ObjSpec.Dom h) A.init = B.init := by
  subst h; rfl

/-- Distinct index values give distinct base objects. -/
theorem omk_idx_ne {N : ℕ} {o o' : Fin N} (h : o.val ≠ o'.val) : o ≠ o' :=
  fun e => h (congrArg Fin.val e)

/-- Updating `A[j][p]` sets its value. -/
theorem omkRegVal_upd_self {st st' : ImplTraceState (omkImplCore m k n V)} {j : ℕ} {p : Fin n}
    (hj : j < k * m) (val : (omkBaseObj m k n V (omkRegIdx m k n j p hj)).Dom)
    (hb : st'.baseVal = omkUpd st (omkRegIdx m k n j p hj) val) :
    omkRegVal st' j p = cast (congrArg ObjSpec.Dom (omkBase_reg_eq p hj)) val := by
  unfold omkRegVal; rw [dite_eq_left_of_eq_true (eq_true hj), hb]; simp [omkUpd]; rfl

/-- Updating another object leaves `A[j][p]` unchanged. -/
theorem omkRegVal_upd_ne {st st' : ImplTraceState (omkImplCore m k n V)} {o : Fin (omkNumBase m k n)}
    (val : (omkBaseObj m k n V o).Dom) (hb : st'.baseVal = omkUpd st o val) (j : ℕ) (p : Fin n)
    (hne : ∀ hj, omkRegIdx m k n j p hj ≠ o) : omkRegVal st' j p = omkRegVal st j p := by
  unfold omkRegVal; split
  · rename_i hj; rw [hb, omkUpd_ne st val (hne hj)]
  · rfl

/-- Updating `position[j]` sets its state. -/
theorem omkPosVal_upd_self {st st' : ImplTraceState (omkImplCore m k n V)} {j : ℕ}
    (hj : j < k * m) (val : (omkBaseObj m k n V (omkPosIdx m k n j hj)).Dom)
    (hb : st'.baseVal = omkUpd st (omkPosIdx m k n j hj) val) :
    omkPosVal st' j = cast (congrArg ObjSpec.Dom (omkBase_pos_eq hj)) val := by
  unfold omkPosVal; rw [dite_eq_left_of_eq_true (eq_true hj), hb]; simp [omkUpd]; rfl

/-- Updating another object leaves `position[j]` unchanged. -/
theorem omkPosVal_upd_ne {st st' : ImplTraceState (omkImplCore m k n V)} {o : Fin (omkNumBase m k n)}
    (val : (omkBaseObj m k n V o).Dom) (hb : st'.baseVal = omkUpd st o val) (j : ℕ)
    (hne : ∀ hj, omkPosIdx m k n j hj ≠ o) : omkPosVal st' j = omkPosVal st j := by
  unfold omkPosVal; split
  · rename_i hj; rw [hb, omkUpd_ne st val (hne hj)]
  · rfl

/-- Updating `cons[g]` sets its state. -/
theorem omkConsVal_upd_self {st st' : ImplTraceState (omkImplCore m k n V)} {g : ℕ}
    (hg : g < k) (val : (omkBaseObj m k n V (omkConsIdx m k n g hg)).Dom)
    (hb : st'.baseVal = omkUpd st (omkConsIdx m k n g hg) val) :
    omkConsVal st' g = cast (congrArg ObjSpec.Dom (omkBase_cons_eq hg)) val := by
  unfold omkConsVal; rw [dite_eq_left_of_eq_true (eq_true hg), hb]; simp [omkUpd]; rfl

/-- Updating another object leaves `cons[g]` unchanged. -/
theorem omkConsVal_upd_ne {st st' : ImplTraceState (omkImplCore m k n V)} {o : Fin (omkNumBase m k n)}
    (val : (omkBaseObj m k n V o).Dom) (hb : st'.baseVal = omkUpd st o val) (g : ℕ)
    (hne : ∀ hg, omkConsIdx m k n g hg ≠ o) : omkConsVal st' g = omkConsVal st g := by
  unfold omkConsVal; split
  · rename_i hg; rw [hb, omkUpd_ne st val (hne hg)]
  · rfl

/-- Updating `count` sets its value. -/
theorem omkCntVal_upd_self {st st' : ImplTraceState (omkImplCore m k n V)}
    (val : (omkBaseObj m k n V (omkCntIdx m k n)).Dom)
    (hb : st'.baseVal = omkUpd st (omkCntIdx m k n) val) :
    omkCntVal st' = cast (congrArg ObjSpec.Dom omkBase_cnt_eq) val := by
  unfold omkCntVal; rw [hb]; simp [omkUpd]; rfl

/-- Updating another object leaves `count` unchanged. -/
theorem omkCntVal_upd_ne {st st' : ImplTraceState (omkImplCore m k n V)} {o : Fin (omkNumBase m k n)}
    (val : (omkBaseObj m k n V o).Dom) (hb : st'.baseVal = omkUpd st o val)
    (hne : omkCntIdx m k n ≠ o) : omkCntVal st' = omkCntVal st := by
  unfold omkCntVal; rw [hb, omkUpd_ne st val hne]

end GhostHistories

/-! ## Section 3: Global Invariant -/

section GlobalInvariant

variable {m k n : ℕ} {V : Type}

/-- Local-state invariant of an active `suggest` invocation `inv` of process `p`. -/
def OmkActiveOk (st : ImplTraceState (omkImplCore m k n V)) (p : Fin n)
    (inv : ActiveInv (omkImplCore m k n V)) : Prop :=
  match inv.localSt with
  | .scan j v =>
    inv.op = v ∧ j < k * m ∧ j ≤ (omkFills st).length ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkFais st).map OmkFai.opId
  | .write j v =>
    inv.op = v ∧ j < k * m ∧ j ≤ (omkFills st).length ∧ omkRegVal st j p = none ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkFais st).map OmkFai.opId
  | .comp j v =>
    inv.op = v ∧ j < k * m ∧ j ≤ (omkFills st).length ∧ omkRegVal st j p = some v ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkFais st).map OmkFai.opId
  | .prop j v =>
    inv.op = v ∧ j < k * m ∧
    (∃ f ∈ omkFills st, f.opId = inv.opId ∧ f.proc = p ∧ f.j = j ∧ f.v = v) ∧
    inv.opId ∉ (omkProps st (j / m)).map OmkProp.opId
  | .fai v =>
    inv.op = v ∧ (omkFills st).length = k * m ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkFais st).map OmkFai.opId
  | .qry g =>
    (∃ a ∈ omkFais st, a.opId = inv.opId ∧ 1 ≤ a.x ∧ a.x < k ∧ g = k - 1 - a.x) ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkQrys st).map OmkQry.opId ∧
    inv.opId ∉ (omkProps st g).map OmkProp.opId
  | .rd g i =>
    (∃ a ∈ omkFais st, a.opId = inv.opId ∧ 1 ≤ a.x ∧ a.x < k ∧ g = k - 1 - a.x) ∧
    (∃ f ∈ omkFills st, f.j = (g + 1) * m - 1 ∧ f.proc = i) ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkProps st g).map OmkProp.opId
  | .sprop g w =>
    (∃ a ∈ omkFais st, a.opId = inv.opId ∧ 1 ≤ a.x ∧ a.x < k ∧ g = k - 1 - a.x) ∧
    (∃ f ∈ omkFills st, f.j = (g + 1) * m - 1 ∧ f.v = w) ∧
    inv.opId ∉ (omkFills st).map OmkFill.opId ∧ inv.opId ∉ (omkProps st g).map OmkProp.opId
  | .done _ => False

/-- Return condition of a completed invocation `id` that returned `r` at step `tEnd`: a prefix
operation returns the response of its proposal to `cons[j / m]`, a counter user receiving
`x ≥ k` returns `⊥` at once, and a suffix operation returns the response of its proposal to
`cons[k - 1 - x]`. -/
def OmkRetOk (st : ImplTraceState (omkImplCore m k n V)) (id tEnd : ℕ) (r : Option V) : Prop :=
  (∃ f ∈ omkFills st, f.opId = id ∧
    ∃ x ∈ omkProps st (f.j / m), x.opId = id ∧ x.t = tEnd ∧ r = x.resp) ∨
  (∃ a ∈ omkFais st, a.opId = id ∧ k ≤ a.x ∧ a.t = tEnd ∧ r = none) ∨
  (∃ a ∈ omkFais st, a.opId = id ∧ a.x < k ∧
    ∃ x ∈ omkProps st (k - 1 - a.x), x.opId = id ∧ x.t = tEnd ∧ r = x.resp)

/-- `OmkRetOk` is monotone in the ghost histories. -/
theorem omkRetOk_mono {st st' : ImplTraceState (omkImplCore m k n V)}
    (hF : ∀ f ∈ omkFills st, f ∈ omkFills st') (hA : ∀ a ∈ omkFais st, a ∈ omkFais st')
    (hP : ∀ g, ∀ x ∈ omkProps st g, x ∈ omkProps st' g) {id tEnd : ℕ} {r : Option V}
    (h : OmkRetOk st id tEnd r) : OmkRetOk st' id tEnd r := by
  rcases h with ⟨f, hf, h1, x, hx, h2⟩ | ⟨a, ha, h⟩ | ⟨a, ha, h1, h2, x, hx, h3⟩
  · exact Or.inl ⟨f, hF f hf, h1, x, hP _ x hx, h2⟩
  · exact Or.inr (Or.inl ⟨a, hA a ha, h⟩)
  · exact Or.inr (Or.inr ⟨a, hA a ha, h1, h2, x, hP _ x hx, h3⟩)

/-- Global trace invariant of Algorithm 3 (Lemma 14, Corollaries 15–16, Observations 17–19). -/
structure OmkCoreInv (st : ImplTraceState (omkImplCore m k n V)) : Prop where
  -- Structural trace invariant.
  trace : TraceInv (fun (_ : Fin n) (_ : V) => True) st
  -- Every active invocation satisfies its local-state invariant.
  active : ∀ p inv, st.proc p = some inv → OmkActiveOk st p inv
  -- The `i`-th winning `compete` fills `position[i]` (Corollary 16).
  fills_idx : (omkFills st).map OmkFill.j = List.range (omkFills st).length
  -- At most `k * m` positions are filled.
  fills_le : (omkFills st).length ≤ k * m
  -- Fillers and counter users are distinct invocations.
  ids_nodup : ((omkFills st).map OmkFill.opId ++ (omkFais st).map OmkFai.opId).Nodup
  -- Every filler has an invocation record carrying its argument.
  fill_rec : ∀ f ∈ omkFills st, ∃ rec ∈ st.records, rec.opId = f.opId ∧ rec.op = f.v ∧ rec.proc = f.proc
  -- Every counter user has an invocation record carrying its argument.
  fai_rec : ∀ a ∈ omkFais st, ∃ rec ∈ st.records, rec.opId = a.opId ∧ rec.op = a.v
  -- Unfilled positions have no winner.
  pos_none : ∀ j, (omkFills st).length ≤ j → (omkPosVal st j).winner = none
  -- Filled positions record their filler.
  pos_some : ∀ f ∈ omkFills st, (omkPosVal st f.j).winner = some f.proc
  -- `position[j]` has served one query per suffix query aimed at it.
  pos_used : ∀ j, j < k * m → (omkPosVal st j).queriesUsed =
    ((omkQrys st).filter (fun q => (q.g + 1) * m - 1 = j)).length
  -- A filler's register holds its argument (Observation 19).
  reg_fill : ∀ f ∈ omkFills st, omkRegVal st f.j f.proc = some f.v
  -- A written register belongs to a filled position or to a pending `compete`.
  reg_some : ∀ j p v, omkRegVal st j p = some v →
    j < (omkFills st).length ∨ ∃ inv, st.proc p = some inv ∧ inv.localSt = .comp j v
  -- Counter steps happen only after every position is filled (Lemma 14, Corollary 15).
  fai_full : omkFais st ≠ [] → (omkFills st).length = k * m
  -- Every fill precedes every counter step.
  fai_after : ∀ f ∈ omkFills st, ∀ a ∈ omkFais st, f.t < a.t
  -- The `i`-th counter step receives `min (i + 1) k` (Observation 17).
  fai_x : ∀ i (a : OmkFai n V), (omkFais st)[i]? = some a → a.x = min (i + 1) k
  -- Value of `count`.
  cnt_val : omkCntVal st = min ((omkFais st).length + 1) k
  -- Each invocation queries at most once.
  qry_nodup : ((omkQrys st).map OmkQry.opId).Nodup
  -- Every query comes from a suffix operation of its group.
  qry_fai : ∀ q ∈ omkQrys st, ∃ a ∈ omkFais st, a.opId = q.opId ∧ a.x < k ∧ q.g = k - 1 - a.x
  -- Each invocation proposes at most once to each `cons[g]`.
  props_nodup : ∀ g, ((omkProps st g).map OmkProp.opId).Nodup
  -- Proposers of `cons[g]` are fillers of group `g` or the suffix operation of group `g`.
  props_mem : ∀ g, ∀ x ∈ omkProps st g,
    (∃ f ∈ omkFills st, f.opId = x.opId ∧ f.j / m = g ∧ f.v = x.val) ∨
    (∃ a ∈ omkFais st, a.opId = x.opId ∧ a.x < k ∧ g = k - 1 - a.x)
  -- At most `m + 1` proposals reach `cons[g]`.
  props_le : ∀ g, (omkProps st g).length ≤ m + 1
  -- State of `cons[g]`.
  cons_val : ∀ g, g < k → OmkConsMatch m (omkDecision st g) (omkProps st g).length (omkConsVal st g)
  -- Every proposal to `cons[g]` returns its decision (Observation 18).
  props_resp : ∀ g, ∀ x ∈ omkProps st g, ∃ d, omkDecision st g = some d ∧ x.resp = some d
  -- The decision of `cons[g]` is the argument of a filler of group `g` that filled before any
  -- proposal reached `cons[g]`.
  dec_origin : ∀ g d, omkDecision st g = some d →
    ∃ f ∈ omkFills st, f.j / m = g ∧ f.v = d ∧ ∀ x ∈ omkProps st g, f.t < x.t
  -- Completed invocations returned the response of their last step.
  rec_ret : ∀ rec ∈ st.records, ∀ tEnd r, rec.retInfo = some (tEnd, r) → OmkRetOk st rec.opId tEnd r

/-- The initial trace state satisfies `OmkCoreInv`. -/
theorem omkCoreInv_init (hk : 0 < k) :
    OmkCoreInv (initTraceState (omkImplCore m k n V)) := by
  have hlog : (initTraceState (omkImplCore m k n V)).log = [] := rfl
  have hF : omkFills (initTraceState (omkImplCore m k n V)) = [] := by simp [omkFills, hlog]
  have hA : omkFais (initTraceState (omkImplCore m k n V)) = [] := by simp [omkFais, hlog]
  have hQ : omkQrys (initTraceState (omkImplCore m k n V)) = [] := by simp [omkQrys, hlog]
  have hP : ∀ g, omkProps (initTraceState (omkImplCore m k n V)) g = [] := by
    intro g; simp [omkProps, hlog]
  have hpos : ∀ j, omkPosVal (initTraceState (omkImplCore m k n V)) j = ⟨none, 0⟩ := by
    intro j; unfold omkPosVal; split
    · rename_i hj
      exact omk_cast_init (omkBase_pos_eq hj)
    · rfl
  have hreg : ∀ j p, omkRegVal (initTraceState (omkImplCore m k n V)) j p = none := by
    intro j p; unfold omkRegVal; split
    · rename_i hj
      exact omk_cast_init (omkBase_reg_eq p hj)
    · rfl
  have hcons : ∀ g, omkConsVal (initTraceState (omkImplCore m k n V)) g = .fresh := by
    intro g; unfold omkConsVal; split
    · rename_i hg
      refine (omk_cast_init (omkBase_cons_eq hg)).trans ?_
      simp [mConsensusObjSpec]
    · rfl
  have hcnt : omkCntVal (initTraceState (omkImplCore m k n V)) = 1 := by
    unfold omkCntVal
    exact omk_cast_init omkBase_cnt_eq
  refine ⟨traceInv_init _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p inv h; simp [initTraceState] at h
  · simp [hF]
  · simp [hF]
  · simp [hF, hA]
  · simp [hF]
  · simp [hA]
  · intro j _; rw [hpos]
  · simp [hF]
  · intro j _; rw [hpos, hQ]; rfl
  · simp [hF]
  · intro j p v h; rw [hreg] at h; cases h
  · intro h; exact absurd hA h
  · simp [hF]
  · intro i a h; rw [hA] at h; simp at h
  · rw [hcnt, hA]; simp; omega
  · simp [hQ]
  · simp [hQ]
  · intro g; simp [hP]
  · intro g; simp [hP]
  · intro g; simp [hP]
  · intro g _; rw [hP, hcons]; simp [OmkConsMatch]
  · intro g; simp [hP]
  · intro g d h; simp [omkDecision, hP] at h
  · intro rec h; simp [initTraceState] at h


/-- Appending a log entry extends the fills by its extraction. -/
theorem omkFills_snoc {st st' : ImplTraceState (omkImplCore m k n V)} {e : StepLog (omkImplCore m k n V)}
    (hlog : st'.log = st.log ++ [e]) : omkFills st' = omkFills st ++ (omkFillOf e).toList := by
  unfold omkFills; rw [hlog, List.filterMap_append]; cases h : omkFillOf e <;> simp [h]

/-- Appending a log entry extends the counter steps by its extraction. -/
theorem omkFais_snoc {st st' : ImplTraceState (omkImplCore m k n V)} {e : StepLog (omkImplCore m k n V)}
    (hlog : st'.log = st.log ++ [e]) : omkFais st' = omkFais st ++ (omkFaiOf e).toList := by
  unfold omkFais; rw [hlog, List.filterMap_append]; cases h : omkFaiOf e <;> simp [h]

/-- Appending a log entry extends the queries by its extraction. -/
theorem omkQrys_snoc {st st' : ImplTraceState (omkImplCore m k n V)} {e : StepLog (omkImplCore m k n V)}
    (hlog : st'.log = st.log ++ [e]) : omkQrys st' = omkQrys st ++ (omkQryOf e).toList := by
  unfold omkQrys; rw [hlog, List.filterMap_append]; cases h : omkQryOf e <;> simp [h]

/-- Appending a log entry extends the proposals to `cons[g]` by its extraction. -/
theorem omkProps_snoc {st st' : ImplTraceState (omkImplCore m k n V)} {e : StepLog (omkImplCore m k n V)}
    (hlog : st'.log = st.log ++ [e]) (g : ℕ) :
    omkProps st' g = omkProps st g ++ (omkPropOf g e).toList := by
  unfold omkProps; rw [hlog, List.filterMap_append]; cases h : omkPropOf g e <;> simp [h]

/-- Shape of an object step by process `p` in Algorithm 3. -/
theorem omk_objStep_shape (st : ImplTraceState (omkImplCore m k n V)) {p : Fin n}
    {inv : ActiveInv (omkImplCore m k n V)} (hp : st.proc p = some inv)
    {o : Fin (omkNumBase m k n)} {bop : (omkBaseObj m k n V o).Op}
    (hna : (omkImplCore m k n V).nextAct p inv.localSt = some ⟨o, bop⟩) :
    (stepTrace (omkImplCore m k n V) st (.step p)).stepIdx = st.stepIdx + 1 ∧
    (stepTrace (omkImplCore m k n V) st (.step p)).baseVal =
      omkUpd st o ((omkBaseObj m k n V o).spec (st.baseVal o) bop).1 ∧
    (stepTrace (omkImplCore m k n V) st (.step p)).log = st.log ++
      [.objStep st.stepIdx inv.opId p o bop ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2
        inv.localSt ((omkImplCore m k n V).stepObj p inv.localSt o
          ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2)
        ((omkImplCore m k n V).result ((omkImplCore m k n V).stepObj p inv.localSt o
          ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2))] ∧
    ((omkImplCore m k n V).result ((omkImplCore m k n V).stepObj p inv.localSt o
        ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2) = none →
      (stepTrace (omkImplCore m k n V) st (.step p)).proc = Function.update st.proc p
        (some ⟨inv.opId, inv.op, (omkImplCore m k n V).stepObj p inv.localSt o
          ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2⟩) ∧
      (stepTrace (omkImplCore m k n V) st (.step p)).records = st.records) ∧
    (∀ r, (omkImplCore m k n V).result ((omkImplCore m k n V).stepObj p inv.localSt o
        ((omkBaseObj m k n V o).spec (st.baseVal o) bop).2) = some r →
      (stepTrace (omkImplCore m k n V) st (.step p)).proc = Function.update st.proc p none ∧
      (stepTrace (omkImplCore m k n V) st (.step p)).records =
        st.records.map (completeRec inv.opId st.stepIdx r)) := by
  have h := stepTrace_step_some_act (omkImplCore m k n V) st p inv hp o bop hna
  refine ⟨by rw [h], by rw [h]; rfl, by rw [h], fun hr => ?_, fun r hr => ?_⟩
  · rw [h]; simp [hr]
  · rw [h]; simp [hr]

/-- Frame rule for the local-state invariant of a process `q` whose registers are untouched,
when ghost histories only grow by entries of other invocations. -/
theorem omkActiveOk_frame {st st' : ImplTraceState (omkImplCore m k n V)} {q : Fin n}
    {inv : ActiveInv (omkImplCore m k n V)} (h : OmkActiveOk st q inv)
    {A : List (OmkFill n V)} {B : List (OmkFai n V)} {C : List OmkQry} {D : ℕ → List (OmkProp V)}
    (hF : omkFills st' = omkFills st ++ A) (hB : omkFais st' = omkFais st ++ B)
    (hC : omkQrys st' = omkQrys st ++ C) (hD : ∀ g, omkProps st' g = omkProps st g ++ D g)
    (hreg : ∀ j, omkRegVal st' j q = omkRegVal st j q)
    (hA : A ≠ [] → (omkFills st).length < k * m)
    (hidA : ∀ f ∈ A, f.opId ≠ inv.opId) (hidB : ∀ a ∈ B, a.opId ≠ inv.opId)
    (hidC : ∀ c ∈ C, c.opId ≠ inv.opId) (hidD : ∀ g, ∀ x ∈ D g, x.opId ≠ inv.opId) :
    OmkActiveOk st' q inv := by
  have nA : inv.opId ∉ A.map OmkFill.opId := by
    simp only [List.mem_map, not_exists, not_and]; exact hidA
  have nB : inv.opId ∉ B.map OmkFai.opId := by
    simp only [List.mem_map, not_exists, not_and]; exact hidB
  have nC : inv.opId ∉ C.map OmkQry.opId := by
    simp only [List.mem_map, not_exists, not_and]; exact hidC
  have nD : ∀ g, inv.opId ∉ (D g).map OmkProp.opId := by
    intro g; simp only [List.mem_map, not_exists, not_and]; exact hidD g
  have hlen : (omkFills st).length ≤ (omkFills st').length := by rw [hF]; simp
  unfold OmkActiveOk at h ⊢
  rw [hF, hB, hC] at *
  simp only [hD, hreg, List.map_append, List.mem_append, not_or, List.length_append] at *
  generalize inv.localSt = s at h ⊢
  cases s with
  | scan j v =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, by omega, ⟨h4, nA⟩, ⟨h5, nB⟩⟩
  | write j v =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, by omega, h4, ⟨h5, nA⟩, ⟨h6, nB⟩⟩
  | comp j v =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, by omega, h4, ⟨h5, nA⟩, ⟨h6, nB⟩⟩
  | prop j v =>
    obtain ⟨h1, h2, ⟨f, hf, hf1⟩, h4⟩ := h
    exact ⟨h1, h2, ⟨f, Or.inl hf, hf1⟩, ⟨h4, nD _⟩⟩
  | fai v =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hAe : A = [] := by
      by_contra hne; have := hA hne; omega
    subst hAe
    exact ⟨h1, by simpa using h2, ⟨h3, nA⟩, ⟨h4, nB⟩⟩
  | qry g =>
    obtain ⟨⟨a, ha, ha1⟩, h2, h3, h4⟩ := h
    exact ⟨⟨a, Or.inl ha, ha1⟩, ⟨h2, nA⟩, ⟨h3, nC⟩, ⟨h4, nD _⟩⟩
  | rd g i =>
    obtain ⟨⟨a, ha, ha1⟩, ⟨f, hf, hf1⟩, h3, h4⟩ := h
    exact ⟨⟨a, Or.inl ha, ha1⟩, ⟨f, Or.inl hf, hf1⟩, ⟨h3, nA⟩, ⟨h4, nD _⟩⟩
  | sprop g w =>
    obtain ⟨⟨a, ha, ha1⟩, ⟨f, hf, hf1⟩, h3, h4⟩ := h
    exact ⟨⟨a, Or.inl ha, ha1⟩, ⟨f, Or.inl hf, hf1⟩, ⟨h3, nA⟩, ⟨h4, nD _⟩⟩
  | done r => exact h

/-- Transfer of `OmkCoreInv` across a step that leaves every ghost history, every non-register
base object, and every record unchanged. -/
theorem omkCoreInv_transfer {st st' : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (htr : TraceInv (fun (_ : Fin n) (_ : V) => True) st')
    (hF : omkFills st' = omkFills st) (hA : omkFais st' = omkFais st)
    (hQ : omkQrys st' = omkQrys st) (hP : ∀ g, omkProps st' g = omkProps st g)
    (hpos : ∀ j, omkPosVal st' j = omkPosVal st j) (hcons : ∀ g, omkConsVal st' g = omkConsVal st g)
    (hcnt : omkCntVal st' = omkCntVal st) (hrec : st'.records = st.records)
    (hact : ∀ p inv, st'.proc p = some inv → OmkActiveOk st' p inv)
    (hregf : ∀ f ∈ omkFills st, omkRegVal st' f.j f.proc = some f.v)
    (hregs : ∀ j p v, omkRegVal st' j p = some v →
      j < (omkFills st).length ∨ ∃ inv, st'.proc p = some inv ∧ inv.localSt = .comp j v) :
    OmkCoreInv st' := by
  have hD : ∀ g, omkDecision st' g = omkDecision st g := by intro g; simp [omkDecision, hP]
  refine ⟨htr, hact, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> simp only [hF, hA, hQ, hP, hpos, hcons, hcnt, hrec, hD]
  · exact hinv.fills_idx
  · exact hinv.fills_le
  · exact hinv.ids_nodup
  · exact hinv.fill_rec
  · exact hinv.fai_rec
  · exact hinv.pos_none
  · exact hinv.pos_some
  · exact hinv.pos_used
  · exact hregf
  · exact hregs
  · exact hinv.fai_full
  · exact hinv.fai_after
  · exact hinv.fai_x
  · exact hinv.cnt_val
  · exact hinv.qry_nodup
  · exact hinv.qry_fai
  · exact hinv.props_nodup
  · exact hinv.props_mem
  · exact hinv.props_le
  · exact hinv.cons_val
  · exact hinv.props_resp
  · exact hinv.dec_origin
  · intro rec hr tEnd r hret
    exact omkRetOk_mono (by simp [hF]) (by simp [hA]) (by simp [hP]) (hinv.rec_ret rec hr tEnd r hret)

/-- Distinct active processes run distinct invocations. -/
theorem omk_opId_ne_of_ne {st : ImplTraceState (omkImplCore m k n V)}
    (htr : TraceInv (fun (_ : Fin n) (_ : V) => True) st) {p q : Fin n} (hpq : q ≠ p)
    {invp invq : ActiveInv (omkImplCore m k n V)} (hp : st.proc p = some invp)
    (hq : st.proc q = some invq) : invq.opId ≠ invp.opId := by
  intro heq
  obtain ⟨_, recp, hrecp, hpid, hpp, _, _⟩ := htr.proc_active p invp hp
  obtain ⟨_, recq, hrecq, hqid, hqp, _, _⟩ := htr.proc_active q invq hq
  have : recq = recp := opRecord_eq_of_opId_eq htr.records_nodup hrecq hrecp
    (by rw [hqid, hpid, heq])
  apply hpq; rw [← hqp, ← hpp, this]

/-- Register read: the base array is unchanged and the response is the register value. -/
theorem omk_reg_read {st : ImplTraceState (omkImplCore m k n V)} {j : ℕ} (p : Fin n)
    (hj : j < k * m) :
    omkUpd st (omkRegIdx m k n j p hj) ((omkBaseObj m k n V (omkRegIdx m k n j p hj)).spec
      (st.baseVal (omkRegIdx m k n j p hj))
      (cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read)).1 = st.baseVal ∧
    omkReadReg ((omkBaseObj m k n V (omkRegIdx m k n j p hj)).spec
      (st.baseVal (omkRegIdx m k n j p hj))
      (cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read)).2 = omkRegVal st j p := by
  obtain ⟨h1, h2⟩ := omk_spec_cast (omkBase_reg_eq (V := V) p hj) (st.baseVal (omkRegIdx m k n j p hj))
    RegOp.read
  refine ⟨?_, ?_⟩
  · have h1' : ((omkBaseObj m k n V (omkRegIdx m k n j p hj)).spec
        (st.baseVal (omkRegIdx m k n j p hj))
        (cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read)).1 =
        st.baseVal (omkRegIdx m k n j p hj) := (cast_inj _).1 h1
    rw [h1']; funext o'; unfold omkUpd; split
    · rename_i h; subst h; rfl
    · rfl
  · rw [omkReadReg_idx, h2]; unfold omkRegVal; rw [dite_eq_left_of_eq_true (eq_true hj)]; rfl

/-- `reg_some` transfers across a step that leaves registers and fills unchanged and only moves
process `p` between non-`comp` states. -/
theorem omk_regSome_transfer {st st' : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {p : Fin n} (hreg : ∀ j q, omkRegVal st' j q = omkRegVal st j q)
    (hne : ∀ q, q ≠ p → st'.proc q = st.proc q)
    (hpc : ∀ inv, st.proc p = some inv → ∀ j v, inv.localSt ≠ .comp j v) :
    ∀ j q v, omkRegVal st' j q = some v →
      j < (omkFills st).length ∨ ∃ inv, st'.proc q = some inv ∧ inv.localSt = .comp j v := by
  intro j q v h
  rw [hreg] at h
  rcases hinv.reg_some j q v h with h1 | ⟨inv, hq, hc⟩
  · exact Or.inl h1
  · by_cases hqp : q = p
    · subst hqp; exact absurd hc (hpc inv hq j v)
    · exact Or.inr ⟨inv, by rw [hne q hqp]; exact hq, hc⟩

/-- The step from `scan j v` (line `s3`) preserves `OmkCoreInv`. -/
theorem omkInv_scan {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {j : ℕ} {v : V} (hs : inv.localSt = .scan j v) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨hop, hj, hle, hnf, hna⟩ := hok
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkRegIdx m k n j p hj, cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read⟩ := by
    rw [hs]; simp only [omkImplCore, hj, ↓reduceDIte]
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, _⟩ := omk_objStep_shape st hp hact
  obtain ⟨hupd, hread⟩ := omk_reg_read (st := st) p hj
  rw [hupd] at hbase
  generalize ((omkBaseObj m k n V (omkRegIdx m k n j p hj)).spec (st.baseVal (omkRegIdx m k n j p hj))
    (cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) RegOp.read)).2 = r at hlog hnone hread
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt (omkRegIdx m k n j p hj) r = sA
    at hlog hnone
  have hsA : sA = match omkRegVal st j p with
      | none => .write j v
      | some _ => omkNextIter m k n j v := by
    rw [← hsAd, hs]; simp only [omkImplCore]; rw [hread]
  rw [hs] at hlog
  have hres : (omkImplCore m k n V).result sA = none := by
    rw [hsA]; split
    · rfl
    · simp only [omkNextIter]; split <;> rfl
  obtain ⟨hproc, hrec⟩ := hnone hres
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g, omkProps st' g = omkProps st g := by
    intro g; simp [omkProps_snoc hlog g, omkPropOf]
  have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
    intro j' q; simp only [omkRegVal, hbase]
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  refine omkCoreInv_transfer hinv htr hF hA hQ hP (fun j' => by simp only [omkPosVal, hbase])
    (fun g => by simp only [omkConsVal, hbase]) (by simp only [omkCntVal, hbase]) hrec ?_
    (fun f hf => by rw [hregE]; exact hinv.reg_fill f hf)
    (omk_regSome_transfer hinv hregE hne (fun inv' hp' j' v' => by
      rw [hp] at hp'; cases hp'; rw [hs]; intro h; cases h))
  intro q invq hq
  by_cases hqp : q = p
  · subst hqp
    rw [hproc, Function.update_self] at hq
    cases hq
    cases hrv : omkRegVal st j q with
    | none =>
      simp only [hrv] at hsA
      subst hsA
      simp only [OmkActiveOk]
      rw [hF, hA, hregE]
      exact ⟨hop, hj, hle, hrv, hnf, hna⟩
    | some w =>
      have hjF : j < (omkFills st).length := by
        rcases hinv.reg_some j q w hrv with h1 | ⟨inv', hq', hc⟩
        · exact h1
        · rw [hp] at hq'; cases hq'; rw [hs] at hc; cases hc
      simp only [hrv, omkNextIter] at hsA
      by_cases hlt : j + 1 < k * m
      · simp only [hlt, ↓reduceIte] at hsA
        subst hsA
        simp only [OmkActiveOk]
        rw [hF, hA]
        exact ⟨hop, hlt, by omega, hnf, hna⟩
      · simp only [hlt, ↓reduceIte] at hsA
        subst hsA
        simp only [OmkActiveOk]
        rw [hF, hA]
        exact ⟨hop, by have := hinv.fills_le; omega, hnf, hna⟩
  · rw [hne q hqp] at hq
    exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := []) (D := fun _ => [])
      (by simp [hF]) (by simp [hA]) (by simp [hQ]) (by simp [hP]) (fun j' => hregE j' q)
      (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The step from `write j v` (line `s4`) preserves `OmkCoreInv`. -/
theorem omkInv_write {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {j : ℕ} {v : V} (hs : inv.localSt = .write j v) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨hop, hj, hle, hrv, hnf, hna⟩ := hok
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkRegIdx m k n j p hj,
        cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) (RegOp.write (some v))⟩ := by
    rw [hs]; simp only [omkImplCore, hj, ↓reduceDIte]
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, _⟩ := omk_objStep_shape st hp hact
  obtain ⟨h1, _⟩ := omk_spec_cast (omkBase_reg_eq (V := V) p hj)
    (st.baseVal (omkRegIdx m k n j p hj)) (RegOp.write (some v))
  generalize ((omkBaseObj m k n V (omkRegIdx m k n j p hj)).spec (st.baseVal (omkRegIdx m k n j p hj))
    (cast (congrArg ObjSpec.Op (omkBase_reg_eq p hj).symm) (RegOp.write (some v)))).2 = r at hlog hnone
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt (omkRegIdx m k n j p hj) r = sA
    at hlog hnone
  have hsA : sA = .comp j v := by rw [← hsAd, hs]; rfl
  rw [hs] at hlog
  have hres : (omkImplCore m k n V).result sA = none := by rw [hsA]; rfl
  obtain ⟨hproc, hrec⟩ := hnone hres
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g, omkProps st' g = omkProps st g := by
    intro g; simp [omkProps_snoc hlog g, omkPropOf]
  have hbnd := omk_reg_bound hj p.isLt
  have hregE : ∀ j' q, omkRegVal st' j' q = if j' = j ∧ q = p then some v else omkRegVal st j' q := by
    intro j' q
    split
    · rename_i hjq; obtain ⟨rfl, rfl⟩ := hjq
      rw [omkRegVal_upd_self hj _ hbase]; exact h1
    · rename_i hjq
      apply omkRegVal_upd_ne _ hbase
      intro hj' heq; exact hjq (omkRegIdx_inj hj' hj heq)
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  refine omkCoreInv_transfer hinv htr hF hA hQ hP
    (fun j' => omkPosVal_upd_ne _ hbase j' (fun hj' => omk_idx_ne (by
      simp only [omkPosIdx, omkRegIdx]; omega)))
    (fun g => omkConsVal_upd_ne _ hbase g (fun hg => omk_idx_ne (by
      simp only [omkConsIdx, omkRegIdx]; omega)))
    (omkCntVal_upd_ne _ hbase (omk_idx_ne (by simp only [omkCntIdx, omkRegIdx]; omega))) hrec ?_ ?_ ?_
  · intro q invq hq
    by_cases hqp : q = p
    · subst hqp
      rw [hproc, Function.update_self] at hq
      cases hq
      subst hsA
      simp only [OmkActiveOk]
      rw [hF, hA, hregE]
      exact ⟨hop, hj, hle, by simp, hnf, hna⟩
    · rw [hne q hqp] at hq
      exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := []) (D := fun _ => [])
        (by simp [hF]) (by simp [hA]) (by simp [hQ]) (by simp [hP])
        (fun j' => by rw [hregE]; simp [hqp]) (by simp) (by simp) (by simp) (by simp) (by simp)
  · intro f hf
    rw [hregE]
    split
    · rename_i hjq; obtain ⟨h1', h2'⟩ := hjq
      have := hinv.reg_fill f hf
      rw [h1', h2', hrv] at this; cases this
    · exact hinv.reg_fill f hf
  · intro j' q w hw
    rw [hregE] at hw
    split at hw
    · rename_i hjq; obtain ⟨rfl, rfl⟩ := hjq
      cases hw
      exact Or.inr ⟨⟨inv.opId, inv.op, sA⟩, by rw [hproc, Function.update_self], by rw [hsA]⟩
    · rcases hinv.reg_some j' q w hw with h1' | ⟨inv', hq', hc⟩
      · exact Or.inl h1'
      · by_cases hqp : q = p
        · subst hqp; rw [hp] at hq'; cases hq'; rw [hs] at hc; cases hc
        · exact Or.inr ⟨inv', by rw [hne q hqp]; exact hq', hc⟩

/-- Updating an object with its own current state leaves the base array unchanged. -/
theorem omkUpd_self_eq (st : ImplTraceState (omkImplCore m k n V)) (o : Fin (omkNumBase m k n)) :
    omkUpd st o (st.baseVal o) = st.baseVal := by
  funext o'; unfold omkUpd; split
  · rename_i h; subst h; rfl
  · rfl

/-- Every filled position index is below the number of fills. -/
theorem omk_fill_j_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) : f.j < (omkFills st).length := by
  have h : f.j ∈ (omkFills st).map OmkFill.j := List.mem_map.2 ⟨f, hf, rfl⟩
  rw [hinv.fills_idx, List.mem_range] at h; exact h

/-- Every position below the number of fills has a filler (Corollary 16). -/
theorem omk_fill_of_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {j : ℕ} (hj : j < (omkFills st).length) : ∃ f ∈ omkFills st, f.j = j := by
  have h : j ∈ (omkFills st).map OmkFill.j := by rw [hinv.fills_idx, List.mem_range]; exact hj
  obtain ⟨f, hf, hfj⟩ := List.mem_map.1 h
  exact ⟨f, hf, hfj⟩

/-- Each position has at most one filler. -/
theorem omk_fill_unique {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f₁ f₂ : OmkFill n V} (h₁ : f₁ ∈ omkFills st) (h₂ : f₂ ∈ omkFills st) (hj : f₁.j = f₂.j) :
    f₁ = f₂ := by
  have hnd : ((omkFills st).map OmkFill.j).Nodup := by rw [hinv.fills_idx]; exact List.nodup_range
  exact List.inj_on_of_nodup_map hnd h₁ h₂ hj

/-- An invocation that is neither a filler nor a counter user has not proposed. -/
theorem omk_not_prop_of {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {id : ℕ} (hnf : id ∉ (omkFills st).map OmkFill.opId) (hna : id ∉ (omkFais st).map OmkFai.opId)
    (g : ℕ) : id ∉ (omkProps st g).map OmkProp.opId := by
  intro hmem
  obtain ⟨x, hx, hxid⟩ := List.mem_map.1 hmem
  rcases hinv.props_mem g x hx with ⟨f, hf, hfid, _⟩ | ⟨a, ha, haid, _⟩
  · exact hnf (List.mem_map.2 ⟨f, hf, hfid.trans hxid⟩)
  · exact hna (List.mem_map.2 ⟨a, ha, haid.trans hxid⟩)

/-- The step from `comp j v` (line `s5`) preserves `OmkCoreInv`. -/
theorem omkInv_comp {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {j : ℕ} {v : V} (hs : inv.localSt = .comp j v) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨hop, hj, hle, hrv, hnf, hna⟩ := hok
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkPosIdx m k n j hj,
        cast (congrArg ObjSpec.Op (omkBase_pos_eq hj).symm) (QrOp.compete p)⟩ := by
    rw [hs]; simp only [omkImplCore, hj, ↓reduceDIte]
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, _⟩ := omk_objStep_shape st hp hact
  obtain ⟨h1, h2⟩ := omk_spec_cast (omkBase_pos_eq (V := V) (n := n) hj)
    (st.baseVal (omkPosIdx m k n j hj)) (QrOp.compete p)
  have hpv : cast (congrArg ObjSpec.Dom (omkBase_pos_eq hj)) (st.baseVal (omkPosIdx m k n j hj)) =
      omkPosVal st j := by
    unfold omkPosVal; rw [dite_eq_left_of_eq_true (eq_true hj)]; rfl
  rw [hpv] at h1 h2
  generalize ((omkBaseObj m k n V (omkPosIdx m k n j hj)).spec (st.baseVal (omkPosIdx m k n j hj))
    (cast (congrArg ObjSpec.Op (omkBase_pos_eq hj).symm) (QrOp.compete p))).1 = r1 at hbase h1
  generalize ((omkBaseObj m k n V (omkPosIdx m k n j hj)).spec (st.baseVal (omkPosIdx m k n j hj))
    (cast (congrArg ObjSpec.Op (omkBase_pos_eq hj).symm) (QrOp.compete p))).2 = r at hlog hnone h2
  have hread : omkReadPos r = ((qrObjSpec 1 n).spec (omkPosVal st j) (QrOp.compete p)).2 := by
    rw [omkReadPos_idx, h2]
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt (omkPosIdx m k n j hj) r = sA
    at hlog hnone
  have hsA : sA = if omkReadPos r = .compete true then .prop j v else omkNextIter m k n j v := by
    rw [← hsAd, hs]; rfl
  rw [hs] at hlog
  have hres : (omkImplCore m k n V).result sA = none := by
    rw [hsA]; split
    · rfl
    · simp only [omkNextIter]; split <;> rfl
  obtain ⟨hproc, hrec⟩ := hnone hres
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g, omkProps st' g = omkProps st g := by
    intro g; simp [omkProps_snoc hlog g, omkPropOf]
  rcases Nat.lt_or_ge j (omkFills st).length with hlt | hge
  · -- `position[j]` is already filled: the `compete` loses and the base array is unchanged.
    obtain ⟨f, hf, hfj⟩ := omk_fill_of_lt hinv hlt
    have hw := hinv.pos_some f hf
    rw [hfj] at hw
    have hspec : (qrObjSpec 1 n).spec (omkPosVal st j) (QrOp.compete p) =
        (omkPosVal st j, .compete false) := by
      rcases hps : omkPosVal st j with ⟨wn, u⟩
      rw [hps] at hw; simp only at hw; subst hw; rfl
    rw [hspec] at h1 hread
    have hr1 : r1 = st.baseVal (omkPosIdx m k n j hj) := (cast_inj _).1 (h1.trans hpv.symm)
    rw [hr1, omkUpd_self_eq] at hbase
    simp only [hread, omkNextIter] at hsA
    have hF : omkFills st' = omkFills st := by
      rw [omkFills_snoc hlog]
      by_cases hlt' : j + 1 < k * m
      · simp only [hlt', ↓reduceIte] at hsA; subst hsA; simp [omkFillOf]
      · simp only [hlt', ↓reduceIte] at hsA; subst hsA; simp [omkFillOf]
    have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
      intro j' q; simp only [omkRegVal, hbase]
    refine omkCoreInv_transfer hinv htr hF hA hQ hP (fun j' => by simp only [omkPosVal, hbase])
      (fun g => by simp only [omkConsVal, hbase]) (by simp only [omkCntVal, hbase]) hrec ?_
      (fun f hf => by rw [hregE]; exact hinv.reg_fill f hf) ?_
    · intro q invq hq
      by_cases hqp : q = p
      · subst hqp
        rw [hproc, Function.update_self] at hq
        cases hq
        by_cases hlt' : j + 1 < k * m
        · simp only [hlt', ↓reduceIte] at hsA
          subst hsA
          simp only [OmkActiveOk]
          rw [hF, hA]
          exact ⟨hop, hlt', by omega, hnf, hna⟩
        · simp only [hlt', ↓reduceIte] at hsA
          subst hsA
          simp only [OmkActiveOk]
          rw [hF, hA]
          exact ⟨hop, by have := hinv.fills_le; omega, hnf, hna⟩
      · rw [hne q hqp] at hq
        exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := [])
          (D := fun _ => []) (by simp [hF]) (by simp [hA]) (by simp [hQ]) (by simp [hP])
          (fun j' => hregE j' q) (by simp) (by simp) (by simp) (by simp) (by simp)
    · intro j' q w hw'
      rw [hregE] at hw'
      rcases hinv.reg_some j' q w hw' with h1' | ⟨inv', hq', hc⟩
      · exact Or.inl h1'
      · by_cases hqp : q = p
        · subst hqp; rw [hp] at hq'; cases hq'; rw [hs] at hc; cases hc; exact Or.inl hlt
        · exact Or.inr ⟨inv', by rw [hne q hqp]; exact hq', hc⟩
  · -- `position[j]` is empty: the `compete` wins and `position[j]` becomes filled.
    have hjF : j = (omkFills st).length := by omega
    have hw := hinv.pos_none j (by omega)
    have hspec : (qrObjSpec 1 n).spec (omkPosVal st j) (QrOp.compete p) =
        (⟨some p, (omkPosVal st j).queriesUsed⟩, .compete true) := by
      rcases hps : omkPosVal st j with ⟨wn, u⟩
      rw [hps] at hw; simp only at hw; subst hw; rfl
    rw [hspec] at h1 hread
    simp only [hread, ↓reduceIte] at hsA
    subst hsA
    have hF : omkFills st' = omkFills st ++ [⟨st.stepIdx, inv.opId, p, j, v⟩] := by
      rw [omkFills_snoc hlog]; rfl
    have hposE : ∀ j', omkPosVal st' j' =
        if j' = j then ⟨some p, (omkPosVal st j).queriesUsed⟩ else omkPosVal st j' := by
      intro j'
      split
      · rename_i h; subst h; rw [omkPosVal_upd_self hj _ hbase]; exact h1
      · rename_i h
        exact omkPosVal_upd_ne _ hbase j' (fun hj' => omk_idx_ne (by simp only [omkPosIdx]; omega))
    have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
      intro j' q
      exact omkRegVal_upd_ne _ hbase j' q (fun hj' => omk_idx_ne (by
        have := omk_reg_bound hj' q.isLt; simp only [omkPosIdx, omkRegIdx]; omega))
    have hconsE : ∀ g, omkConsVal st' g = omkConsVal st g := fun g =>
      omkConsVal_upd_ne _ hbase g (fun hg => omk_idx_ne (by simp only [omkConsIdx, omkPosIdx]; omega))
    have hcntE : omkCntVal st' = omkCntVal st :=
      omkCntVal_upd_ne _ hbase (omk_idx_ne (by simp only [omkCntIdx, omkPosIdx]; omega))
    have hD : ∀ g, omkDecision st' g = omkDecision st g := by intro g; simp [omkDecision, hP]
    have hfaie : omkFais st = [] := by
      by_contra hne'; have := hinv.fai_full hne'; omega
    obtain ⟨_, rec0, hrec0, hid0, hpr0, hop0, _⟩ := hinv.trace.proc_active p inv hp
    refine ⟨htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro q invq hq
      by_cases hqp : q = p
      · subst hqp
        rw [hproc, Function.update_self] at hq
        cases hq
        simp only [OmkActiveOk]
        rw [hF, hP]
        exact ⟨hop, hj, ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl⟩,
          omk_not_prop_of hinv hnf hna _⟩
      · rw [hne q hqp] at hq
        have hid := omk_opId_ne_of_ne hinv.trace hqp hp hq
        exact omkActiveOk_frame (hinv.active q invq hq) (A := [⟨st.stepIdx, inv.opId, p, j, v⟩])
          (B := []) (C := []) (D := fun _ => []) hF (by simp [hA]) (by simp [hQ]) (by simp [hP])
          (fun j' => hregE j' q) (fun _ => by omega) (by simp; exact fun h => hid h.symm)
          (by simp) (by simp) (by simp)
    · rw [hF, List.map_append, hinv.fills_idx, List.length_append, List.length_singleton,
        List.range_succ, hjF]; rfl
    · rw [hF, List.length_append, List.length_singleton]; omega
    · rw [hF, hA, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
        List.nodup_middle, List.nodup_cons]
      exact ⟨by simp only [List.mem_append, not_or]; exact ⟨hnf, hna⟩, hinv.ids_nodup⟩
    · intro f hf
      rw [hF, List.mem_append, List.mem_singleton] at hf
      rw [hrec]
      rcases hf with hf | rfl
      · exact hinv.fill_rec f hf
      · exact ⟨rec0, hrec0, hid0, hop0.trans hop, hpr0⟩
    · rw [hA, hrec]; exact hinv.fai_rec
    · intro j' hj'
      rw [hF, List.length_append, List.length_singleton] at hj'
      rw [hposE]; simp only [show j' ≠ j by omega, ↓reduceIte]; exact hinv.pos_none j' (by omega)
    · intro f hf
      rw [hF, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · have := omk_fill_j_lt hinv hf
        rw [hposE]; simp only [show f.j ≠ j by omega, ↓reduceIte]; exact hinv.pos_some f hf
      · rw [hposE]; simp
    · intro j' hj'
      rw [hposE, hQ]
      split
      · rename_i h; subst h; exact hinv.pos_used j' hj'
      · exact hinv.pos_used j' hj'
    · intro f hf
      rw [hF, List.mem_append, List.mem_singleton] at hf
      rw [hregE]
      rcases hf with hf | rfl
      · exact hinv.reg_fill f hf
      · exact hrv
    · intro j' q w hw'
      rw [hregE] at hw'
      rw [hF, List.length_append, List.length_singleton]
      rcases hinv.reg_some j' q w hw' with h1' | ⟨inv', hq', hc⟩
      · exact Or.inl (by omega)
      · by_cases hqp : q = p
        · subst hqp; rw [hp] at hq'; cases hq'; rw [hs] at hc; cases hc; exact Or.inl (by omega)
        · exact Or.inr ⟨inv', by rw [hne q hqp]; exact hq', hc⟩
    · rw [hA, hfaie]; intro h; exact absurd rfl h
    · rw [hA, hfaie]; intro _ _ a ha; cases ha
    · rw [hA]; exact hinv.fai_x
    · rw [hcntE, hA]; exact hinv.cnt_val
    · rw [hQ]; exact hinv.qry_nodup
    · rw [hQ, hA]; exact hinv.qry_fai
    · simp only [hP]; exact hinv.props_nodup
    · intro g x hx
      rw [hP] at hx
      rw [hF, hA]
      rcases hinv.props_mem g x hx with ⟨f, hf, h⟩ | h
      · exact Or.inl ⟨f, List.mem_append_left _ hf, h⟩
      · exact Or.inr h
    · simp only [hP]; exact hinv.props_le
    · simp only [hP, hD, hconsE]; exact hinv.cons_val
    · simp only [hP, hD]; exact hinv.props_resp
    · intro g d hd
      rw [hD] at hd
      obtain ⟨f, hf, h⟩ := hinv.dec_origin g d hd
      rw [hF, hP]
      exact ⟨f, List.mem_append_left _ hf, h⟩
    · intro rec hr tEnd r' hret
      rw [hrec] at hr
      exact omkRetOk_mono (fun f hf => by rw [hF]; exact List.mem_append_left _ hf)
        (fun a ha => by rw [hA]; exact ha) (fun g x hx => by rw [hP]; exact hx)
        (hinv.rec_ret rec hr tEnd r' hret)

/-- Every log entry was recorded before the current step index. -/
theorem omk_log_stepIdx_lt {st : ImplTraceState (omkImplCore m k n V)}
    (htr : TraceInv (fun (_ : Fin n) (_ : V) => True) st) {e : StepLog (omkImplCore m k n V)}
    (he : e ∈ st.log) : e.stepIdx < st.stepIdx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  rw [(htr.log_indices i hi).1, htr.stepIdx_eq_log_len]; exact hi

/-- A fill carries the step index of its log entry. -/
theorem omkFillOf_t {e : StepLog (omkImplCore m k n V)} {f : OmkFill n V}
    (h : omkFillOf e = some f) : f.t = e.stepIdx := by
  unfold omkFillOf at h; split at h
  · cases h; rfl
  · cases h

/-- A counter step carries the step index of its log entry. -/
theorem omkFaiOf_t {e : StepLog (omkImplCore m k n V)} {a : OmkFai n V}
    (h : omkFaiOf e = some a) : a.t = e.stepIdx := by
  unfold omkFaiOf at h; split at h
  · cases h; rfl
  · cases h

/-- A proposal carries the step index of its log entry. -/
theorem omkPropOf_t {g : ℕ} {e : StepLog (omkImplCore m k n V)} {x : OmkProp V}
    (h : omkPropOf g e = some x) : x.t = e.stepIdx := by
  unfold omkPropOf at h; split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- Fills happened before the current step. -/
theorem omk_fill_t_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) : f.t < st.stepIdx := by
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hf
  rw [omkFillOf_t hfe]; exact omk_log_stepIdx_lt hinv.trace he

/-- Counter steps happened before the current step. -/
theorem omk_fai_t_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a : OmkFai n V} (ha : a ∈ omkFais st) : a.t < st.stepIdx := by
  obtain ⟨e, he, hae⟩ := List.mem_filterMap.1 ha
  rw [omkFaiOf_t hae]; exact omk_log_stepIdx_lt hinv.trace he

/-- Proposals happened before the current step. -/
theorem omk_prop_t_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {g : ℕ} {x : OmkProp V} (hx : x ∈ omkProps st g) : x.t < st.stepIdx := by
  obtain ⟨e, he, hxe⟩ := List.mem_filterMap.1 hx
  rw [omkPropOf_t hxe]; exact omk_log_stepIdx_lt hinv.trace he

/-- A duplicate-free list whose elements are pairwise equal has at most one element. -/
theorem omk_length_le_one {α : Type} :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) → l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, hnd, h => by
    exfalso
    have hab := h a (by simp) b (by simp)
    subst hab
    simp at hnd

/-- Two counter steps receiving the same value below `k` coincide (Observation 17). -/
theorem omk_fai_unique {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a a' : OmkFai n V} (ha : a ∈ omkFais st) (ha' : a' ∈ omkFais st) (hx : a.x = a'.x)
    (hk : a.x < k) : a = a' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 ha'
  have h1 := hinv.fai_x i _ (List.getElem?_eq_getElem hi)
  have h2 := hinv.fai_x i' _ (List.getElem?_eq_getElem hi')
  have : i = i' := by omega
  subst this; rfl

/-- Group `g` has at most `m` fillers. -/
theorem omk_group_fills_le (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (g : ℕ) :
    ((omkFills st).filter (fun f => f.j / m = g)).length ≤ m := by
  have hnd : (((omkFills st).filter (fun f => f.j / m = g)).map OmkFill.j).Nodup := by
    have h0 : ((omkFills st).map OmkFill.j).Nodup := by rw [hinv.fills_idx]; exact List.nodup_range
    exact (List.Sublist.map _ List.filter_sublist).nodup h0
  have hsub : ((omkFills st).filter (fun f => f.j / m = g)).map OmkFill.j ⊆ List.range' (g * m) m := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    have hfg : f.j / m = g := by simpa using (List.mem_filter.1 hf).2
    have h1 := Nat.div_add_mod f.j m
    have h2 := Nat.mod_lt f.j hm
    rw [hfg, Nat.mul_comm] at h1
    simp only [List.mem_range']
    exact ⟨f.j - g * m, by omega, by omega⟩
  have := (hnd.subperm hsub).length_le
  simpa using this

/-- Room left in `cons[g]` for one more proposer that has not proposed yet. -/
theorem omk_props_room (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) (g : ℕ) {id : ℕ}
    (hid : (∃ f ∈ omkFills st, f.opId = id ∧ f.j / m = g) ∨
      (∃ a ∈ omkFais st, a.opId = id ∧ a.x < k ∧ g = k - 1 - a.x))
    (hnot : id ∉ (omkProps st g).map OmkProp.opId) : (omkProps st g).length ≤ m := by
  let L1 := (omkFills st).filter (fun f => f.j / m = g)
  let L2 := (omkFais st).filter (fun a => a.x < k ∧ g = k - 1 - a.x)
  let S := L1.map OmkFill.opId ++ L2.map OmkFai.opId
  have h1 : L1.length ≤ m := omk_group_fills_le hm hinv g
  have h2 : L2.length ≤ 1 := by
    apply omk_length_le_one
    · have hnd : (omkFais st).Nodup :=
        List.Nodup.of_map OmkFai.opId (List.nodup_append.1 hinv.ids_nodup).2.1
      exact hnd.filter _
    · intro a ha b hb
      have ha' := List.mem_filter.1 ha
      have hb' := List.mem_filter.1 hb
      simp only [decide_eq_true_eq] at ha' hb'
      exact omk_fai_unique hinv ha'.1 hb'.1 (by omega) ha'.2.1
  have hmemS : ∀ x : OmkProp V, x ∈ omkProps st g → x.opId ∈ S := by
    intro x hx
    rcases hinv.props_mem g x hx with ⟨f, hf, hfid, hfg, _⟩ | ⟨a, ha, haid, hak, hag⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simpa using hfg⟩, hfid⟩)
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using ⟨hak, hag⟩⟩, haid⟩)
  have hidS : id ∈ S := by
    rcases hid with ⟨f, hf, hfid, hfg⟩ | ⟨a, ha, haid, hak, hag⟩
    · exact List.mem_append_left _ (List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simpa using hfg⟩, hfid⟩)
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using ⟨hak, hag⟩⟩, haid⟩)
  have hsub : (omkProps st g).map OmkProp.opId ⊆ S.erase id := by
    intro y hy
    have hyne : y ≠ id := fun h => hnot (h ▸ hy)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (List.mem_erase_of_ne hyne).2 (hmemS x hx)
  have hlen := ((hinv.props_nodup g).subperm hsub).length_le
  rw [List.length_map, List.length_erase_of_mem hidS] at hlen
  have hS : S.length = L1.length + L2.length := by simp [S]
  omega

/-- One proposal to an `(m + 1)`-consensus object with at most `m` earlier proposals returns its
decision and keeps `OmkConsMatch`. -/
theorem omkCons_step (hm : 0 < m) {d : Option V} {len : ℕ} {dom : MConsDom V}
    (hmatch : OmkConsMatch m d len dom) (hlen : len ≤ m) (hd : len = 0 → d = none) (v : V) :
    ((mConsensusObjSpec (m + 1) V).spec dom v).2 = some (d.getD v) ∧
    OmkConsMatch m (some (d.getD v)) (len + 1) ((mConsensusObjSpec (m + 1) V).spec dom v).1 := by
  unfold OmkConsMatch at hmatch ⊢
  by_cases h0 : len = 0
  · subst h0
    rw [hd rfl]
    simp only [↓reduceIte] at hmatch
    subst hmatch
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [mConsensusObjSpec]
  · simp only [h0, ↓reduceIte] at hmatch
    obtain ⟨dec, rfl, hdom⟩ := hmatch
    have hlt : len < m + 1 := by omega
    simp only [hlt, ↓reduceIte] at hdom
    subst hdom
    rcases hml : m - len with _ | k'
    · have hlt2 : ¬ (len + 1 < m + 1) := by omega
      simp [mConsensusObjSpec, hlt2]
    · have hlt2 : len + 1 < m + 1 := by omega
      have hk' : m - (len + 1) = k' := by omega
      simp [mConsensusObjSpec, hlt2, hk']

/-- Records after completing invocation `id` keep the identifiers, operations, and processes of
existing records. -/
theorem omk_rec_complete_keep {recs : List (OpRecord n (omkObjSpec m k V))} {id t : ℕ}
    {r : (omkObjSpec m k V).Resp} {P : ℕ → V → Fin n → Prop}
    (h : ∃ rec ∈ recs, P rec.opId rec.op rec.proc) :
    ∃ rec ∈ recs.map (completeRec id t r), P rec.opId rec.op rec.proc := by
  obtain ⟨rec, hrec, hP⟩ := h
  exact ⟨completeRec id t r rec, List.mem_map_of_mem hrec, by simpa using hP⟩

/-- Completed records after completing invocation `id` are old completed records or `id`. -/
theorem omk_rec_complete_ret {recs : List (OpRecord n (omkObjSpec m k V))} {id t : ℕ}
    {r : (omkObjSpec m k V).Resp} {rec' : OpRecord n (omkObjSpec m k V)}
    (hrec' : rec' ∈ recs.map (completeRec id t r))
    {tEnd : ℕ} {r' : (omkObjSpec m k V).Resp} (hret : rec'.retInfo = some (tEnd, r')) :
    (rec'.opId = id ∧ tEnd = t ∧ r' = r) ∨
    (rec'.opId ≠ id ∧ ∃ rec ∈ recs, rec.opId = rec'.opId ∧ rec.retInfo = some (tEnd, r')) := by
  obtain ⟨rec, hrec, rfl⟩ := List.mem_map.1 hrec'
  by_cases hid : rec.opId = id
  · rw [completeRec_eq_of_eq hid] at hret ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at hret
    exact Or.inl ⟨hid, hret.1.symm, hret.2.symm⟩
  · rw [completeRec_eq_of_ne hid] at hret ⊢
    exact Or.inr ⟨hid, rec, hrec, rfl, hret⟩

/-- A proposal step (line `s6` or `s17`) by `p` of `w` to `cons[g]` preserves `OmkCoreInv`, given
that the proposer belongs to group `g` and that `w` is the argument of a filler of group `g`. -/
theorem omkInv_propose (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {g : ℕ} (hg : g < k) {w : V}
    (hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkConsIdx m k n g hg, cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) w⟩)
    (hstep : ∀ r, (omkImplCore m k n V).stepObj p inv.localSt (omkConsIdx m k n g hg) r =
      .done (omkReadCons r))
    (hext : ∀ (t id : ℕ) (bop : (omkBaseObj m k n V (omkConsIdx m k n g hg)).Op)
      (r : (omkBaseObj m k n V (omkConsIdx m k n g hg)).Resp) (sA : OmkCoreState n V)
      (ret : Option (Option V)),
      omkFillOf (.objStep t id p (omkConsIdx m k n g hg) bop r inv.localSt sA ret) = none ∧
      omkFaiOf (.objStep t id p (omkConsIdx m k n g hg) bop r inv.localSt sA ret) = none ∧
      omkQryOf (.objStep t id p (omkConsIdx m k n g hg) bop r inv.localSt sA ret) = none ∧
      ∀ g', omkPropOf g' (.objStep t id p (omkConsIdx m k n g hg) bop r inv.localSt sA ret) =
        if g' = g then some ⟨t, id, w, omkReadCons r⟩ else none)
    (hnc : ∀ j v, inv.localSt ≠ .comp j v)
    (hnp : inv.opId ∉ (omkProps st g).map OmkProp.opId)
    (hmem : (∃ f ∈ omkFills st, f.opId = inv.opId ∧ f.j / m = g ∧ f.v = w) ∨
      (∃ a ∈ omkFais st, a.opId = inv.opId ∧ a.x < k ∧ g = k - 1 - a.x))
    (horig : ∃ f ∈ omkFills st, f.j / m = g ∧ f.v = w) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, _, hsome⟩ := omk_objStep_shape st hp hact
  obtain ⟨h1, h2⟩ := omk_spec_cast (omkBase_cons_eq (m := m) (n := n) (V := V) hg)
    (st.baseVal (omkConsIdx m k n g hg)) w
  have hcv : cast (congrArg ObjSpec.Dom (omkBase_cons_eq hg)) (st.baseVal (omkConsIdx m k n g hg)) =
      omkConsVal st g := by
    unfold omkConsVal; rw [dite_eq_left_of_eq_true (eq_true hg)]; rfl
  rw [hcv] at h1 h2
  have hroom : (omkProps st g).length ≤ m := by
    refine omk_props_room hm hinv g ?_ hnp
    rcases hmem with ⟨f, hf, hf1, hf2, _⟩ | h
    · exact Or.inl ⟨f, hf, hf1, hf2⟩
    · exact Or.inr h
  have hd0 : (omkProps st g).length = 0 → omkDecision st g = none := by
    intro h; rw [List.length_eq_zero_iff] at h; simp [omkDecision, h]
  obtain ⟨hc2, hc1⟩ := omkCons_step hm (hinv.cons_val g hg) hroom hd0 w
  rw [hc2] at h2
  generalize hdv : (omkDecision st g).getD w = dv at h2 hc1
  generalize ((omkBaseObj m k n V (omkConsIdx m k n g hg)).spec (st.baseVal (omkConsIdx m k n g hg))
    (cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) w)).1 = r1 at hbase h1
  generalize ((omkBaseObj m k n V (omkConsIdx m k n g hg)).spec (st.baseVal (omkConsIdx m k n g hg))
    (cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) w)).2 = r at hlog hsome h2
  have hread : omkReadCons r = some dv := by rw [omkReadCons_idx, h2]
  obtain ⟨he1, he2, he3, he4⟩ := hext st.stepIdx inv.opId
    (cast (congrArg ObjSpec.Op (omkBase_cons_eq hg).symm) w) r
    ((omkImplCore m k n V).stepObj p inv.localSt (omkConsIdx m k n g hg) r)
    ((omkImplCore m k n V).result ((omkImplCore m k n V).stepObj p inv.localSt
      (omkConsIdx m k n g hg) r))
  obtain ⟨hproc, hrec⟩ := hsome (some dv) (by rw [hstep r, hread]; rfl)
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by rw [omkFills_snoc hlog, he1]; simp
  have hA : omkFais st' = omkFais st := by rw [omkFais_snoc hlog, he2]; simp
  have hQ : omkQrys st' = omkQrys st := by rw [omkQrys_snoc hlog, he3]; simp
  have hP : ∀ g', omkProps st' g' = omkProps st g' ++
      (if g' = g then [(⟨st.stepIdx, inv.opId, w, some dv⟩ : OmkProp V)] else []) := by
    intro g'; rw [omkProps_snoc hlog g', he4 g', hread]; split <;> simp
  have hPg : omkProps st' g = omkProps st g ++ [⟨st.stepIdx, inv.opId, w, some dv⟩] := by
    rw [hP]; simp
  have hPne : ∀ g', g' ≠ g → omkProps st' g' = omkProps st g' := by
    intro g' hg'; rw [hP]; simp [hg']
  have hPsub : ∀ g', ∀ x ∈ omkProps st g', x ∈ omkProps st' g' := by
    intro g' x hx; rw [hP]; exact List.mem_append_left _ hx
  have hdec_old : ∀ d, omkDecision st g = some d → dv = d := by
    intro d hd; rw [← hdv, hd]; rfl
  have hDg : omkDecision st' g = some dv := by
    rw [omkDecision, hPg]
    cases hpg : omkProps st g with
    | nil =>
      have : omkDecision st g = none := by simp [omkDecision, hpg]
      rw [this] at hdv; simp at hdv; simp [hdv]
    | cons x xs =>
      have : omkDecision st g = some x.val := by simp [omkDecision, hpg]
      rw [hdec_old _ this]; simp
  have hDne : ∀ g', g' ≠ g → omkDecision st' g' = omkDecision st g' := by
    intro g' hg'; simp [omkDecision, hPne g' hg']
  have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
    intro j' q
    exact omkRegVal_upd_ne _ hbase j' q (fun hj' => omk_idx_ne (by
      simp only [omkConsIdx, omkRegIdx]; omega))
  have hposE : ∀ j', omkPosVal st' j' = omkPosVal st j' := fun j' =>
    omkPosVal_upd_ne _ hbase j' (fun hj' => omk_idx_ne (by simp only [omkConsIdx, omkPosIdx]; omega))
  have hcntE : omkCntVal st' = omkCntVal st :=
    omkCntVal_upd_ne _ hbase (omk_idx_ne (by simp only [omkCntIdx, omkConsIdx]; omega))
  have hconsE : ∀ g', omkConsVal st' g' = if g' = g then cast (congrArg ObjSpec.Dom (omkBase_cons_eq hg)) r1
      else omkConsVal st g' := by
    intro g'
    by_cases h : g' = g
    · subst h; simp only [↓reduceIte]; exact omkConsVal_upd_self hg _ hbase
    · simp only [h, ↓reduceIte]
      exact omkConsVal_upd_ne _ hbase g' (fun hg' => omk_idx_ne (by simp only [omkConsIdx]; omega))
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q invq hq
    by_cases hqp : q = p
    · subst hqp; rw [hproc, Function.update_self] at hq; cases hq
    · rw [hne q hqp] at hq
      have hid := omk_opId_ne_of_ne hinv.trace hqp hp hq
      exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := [])
        (D := fun g' => if g' = g then [⟨st.stepIdx, inv.opId, w, some dv⟩] else [])
        (by simp [hF]) (by simp [hA]) (by simp [hQ]) hP (fun j' => hregE j' q) (by simp)
        (by simp) (by simp) (by simp)
        (by intro g' x hx; split at hx
            · simp at hx; subst hx; exact fun h => hid h.symm
            · cases hx)
  · rw [hF]; exact hinv.fills_idx
  · rw [hF]; exact hinv.fills_le
  · rw [hF, hA]; exact hinv.ids_nodup
  · intro f hf; rw [hF] at hf; rw [hrec]
    exact omk_rec_complete_keep (P := fun i o pr => i = f.opId ∧ o = f.v ∧ pr = f.proc)
      (hinv.fill_rec f hf)
  · intro a ha; rw [hA] at ha; rw [hrec]
    exact omk_rec_complete_keep (P := fun i o _ => i = a.opId ∧ o = a.v) (hinv.fai_rec a ha)
  · intro j' hj'; rw [hposE]; rw [hF] at hj'; exact hinv.pos_none j' hj'
  · intro f hf; rw [hposE]; rw [hF] at hf; exact hinv.pos_some f hf
  · intro j' hj'; rw [hposE, hQ]; exact hinv.pos_used j' hj'
  · intro f hf; rw [hregE]; rw [hF] at hf; exact hinv.reg_fill f hf
  · rw [hF]
    exact omk_regSome_transfer hinv hregE hne (fun inv' hp' j v => by
      rw [hp] at hp'; cases hp'; exact hnc j v)
  · rw [hA, hF]; exact hinv.fai_full
  · rw [hA, hF]; exact hinv.fai_after
  · rw [hA]; exact hinv.fai_x
  · rw [hcntE, hA]; exact hinv.cnt_val
  · rw [hQ]; exact hinv.qry_nodup
  · rw [hQ, hA]; exact hinv.qry_fai
  · intro g'
    by_cases hg' : g' = g
    · subst hg'; rw [hPg, List.map_append, List.nodup_append]
      refine ⟨hinv.props_nodup _, List.nodup_singleton _, ?_⟩
      intro a ha b hb; simp at hb; subst hb; intro h; subst h; exact hnp ha
    · rw [hPne g' hg']; exact hinv.props_nodup g'
  · intro g' x hx
    rw [hF, hA]
    rw [hP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hinv.props_mem g' x hx
    · split at hx
      · rename_i hg'; subst hg'; simp at hx; subst hx
        rcases hmem with ⟨f, hf, h1', h2', h3'⟩ | ⟨a, ha, h1', h2', h3'⟩
        · exact Or.inl ⟨f, hf, h1', h2', h3'⟩
        · exact Or.inr ⟨a, ha, h1', h2', h3'⟩
      · cases hx
  · intro g'
    by_cases hg' : g' = g
    · subst hg'; rw [hPg, List.length_append, List.length_singleton]; omega
    · rw [hPne g' hg']; exact hinv.props_le g'
  · intro g' hg'k
    rw [hconsE]
    by_cases hg' : g' = g
    · subst hg'; simp only [↓reduceIte]; rw [hDg, hPg, List.length_append, List.length_singleton, h1]
      exact hc1
    · simp only [hg', ↓reduceIte]; rw [hDne g' hg', hPne g' hg']; exact hinv.cons_val g' hg'k
  · intro g' x hx
    by_cases hg' : g' = g
    · subst hg'
      rw [hDg]
      rw [hPg, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨d, hd, hxr⟩ := hinv.props_resp g' x hx
        exact ⟨dv, rfl, by rw [hxr, hdec_old d hd]⟩
      · exact ⟨dv, rfl, rfl⟩
    · rw [hDne g' hg']; rw [hPne g' hg'] at hx; exact hinv.props_resp g' x hx
  · intro g' d hd
    by_cases hg' : g' = g
    · subst hg'
      rw [hDg] at hd; cases hd
      rw [hF, hPg]
      cases hpg : omkProps st g' with
      | nil =>
        have h0 : omkDecision st g' = none := by simp [omkDecision, hpg]
        rw [h0] at hdv; simp at hdv; subst hdv
        obtain ⟨f, hf, hfg, hfv⟩ := horig
        refine ⟨f, hf, hfg, hfv, ?_⟩
        intro x hx; simp at hx; subst hx; exact omk_fill_t_lt hinv hf
      | cons x0 xs =>
        have h0 : omkDecision st g' = some x0.val := by simp [omkDecision, hpg]
        obtain ⟨f, hf, hfg, hfv, hft⟩ := hinv.dec_origin g' _ h0
        refine ⟨f, hf, hfg, by rw [hfv, hdec_old _ h0], ?_⟩
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hft x (by rw [hpg]; exact hx)
        · simp at hx; subst hx; exact omk_fill_t_lt hinv hf
    · rw [hDne g' hg'] at hd
      obtain ⟨f, hf, h⟩ := hinv.dec_origin g' d hd
      rw [hF, hPne g' hg']; exact ⟨f, hf, h⟩
  · intro rec' hr' tEnd r' hret
    rw [hrec] at hr'
    rcases omk_rec_complete_ret hr' hret with ⟨hid, ht, hr⟩ | ⟨_, rec, hrec0, hid, hret0⟩
    · subst ht; subst hr; rw [hid]
      rcases hmem with ⟨f, hf, hf1, hf2, _⟩ | ⟨a, ha, ha1, ha2, ha3⟩
      · refine Or.inl ⟨f, by rw [hF]; exact hf, hf1, ⟨st.stepIdx, inv.opId, w, some dv⟩, ?_, rfl, rfl, rfl⟩
        rw [hf2, hPg]; exact List.mem_append_right _ List.mem_cons_self
      · refine Or.inr (Or.inr ⟨a, by rw [hA]; exact ha, ha1, ha2,
          ⟨st.stepIdx, inv.opId, w, some dv⟩, ?_, rfl, rfl, rfl⟩)
        rw [← ha3, hPg]; exact List.mem_append_right _ List.mem_cons_self
    · rw [← hid]
      exact omkRetOk_mono (fun f hf => by rw [hF]; exact hf) (fun a ha => by rw [hA]; exact ha)
        hPsub (hinv.rec_ret rec hrec0 tEnd r' hret0)

/-- The suffix position `(g + 1) * m - 1` lies in group `g`. -/
theorem omk_P_div (hm : 0 < m) (g : ℕ) : ((g + 1) * m - 1) / m = g := by
  have h1 : (g + 1) * m = g * m + m := by rw [Nat.add_mul, Nat.one_mul]
  apply Nat.div_eq_of_lt_le <;> omega

/-- The suffix position of a group below `k - 1` is a valid position. -/
theorem omk_P_lt (hm : 0 < m) {g x : ℕ} (hx1 : 1 ≤ x) (hxk : x < k) (hg : g = k - 1 - x) :
    (g + 1) * m - 1 < k * m := by
  have h1 : (g + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
  have h2 : 0 < (g + 1) * m := Nat.mul_pos (by omega) hm
  omega

/-- The step from `prop j v` (line `s6`) preserves `OmkCoreInv`. -/
theorem omkInv_prop (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {j : ℕ} {v : V} (hs : inv.localSt = .prop j v) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨_, hj, ⟨f, hf, hfid, _, hfj, hfv⟩, hnp⟩ := hok
  have hg : j / m < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  refine omkInv_propose hm hinv hp hg (w := v) ?_ ?_ ?_ ?_ hnp
    (Or.inl ⟨f, hf, hfid, by rw [hfj], hfv⟩) ⟨f, hf, by rw [hfj], hfv⟩
  · rw [hs]; simp only [omkImplCore, hg, ↓reduceDIte]
  · intro r; rw [hs]; rfl
  · intro t id bop r sA ret
    rw [hs]
    refine ⟨rfl, rfl, rfl, fun g' => ?_⟩
    unfold omkPropOf
    by_cases h : g' = j / m
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro j' v' h; rw [hs] at h; cases h

/-- The step from `sprop g w` (line `s17`) preserves `OmkCoreInv`. -/
theorem omkInv_sprop (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {g : ℕ} {w : V} (hs : inv.localSt = .sprop g w) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨⟨a, ha, haid, _, hxk, hga⟩, ⟨f, hf, hfj, hfv⟩, _, hnp⟩ := hok
  have hg : g < k := by omega
  refine omkInv_propose hm hinv hp hg (w := w) ?_ ?_ ?_ ?_ hnp
    (Or.inr ⟨a, ha, haid, hxk, hga⟩) ⟨f, hf, by rw [hfj, omk_P_div hm], hfv⟩
  · rw [hs]; simp only [omkImplCore, hg, ↓reduceDIte]
  · intro r; rw [hs]; rfl
  · intro t id bop r sA ret
    rw [hs]
    refine ⟨rfl, rfl, rfl, fun g' => ?_⟩
    unfold omkPropOf
    by_cases h : g' = g
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro j' v' h; rw [hs] at h; cases h

/-- Every counter step receives a positive value. -/
theorem omk_fai_x_pos {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    (hk : 0 < k) {a : OmkFai n V} (ha : a ∈ omkFais st) : 1 ≤ a.x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have := hinv.fai_x i _ (List.getElem?_eq_getElem hi)
  omega

/-- The step from `fai v` (line `s10`) preserves `OmkCoreInv`. -/
theorem omkInv_fai (hk : 0 < k) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {v : V} (hs : inv.localSt = .fai v) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨hop, hFkm, hnf, hna⟩ := hok
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkCntIdx m k n, cast (congrArg ObjSpec.Op omkBase_cnt_eq.symm) ()⟩ := by
    rw [hs]; rfl
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, hsome⟩ := omk_objStep_shape st hp hact
  obtain ⟨h1, h2⟩ := omk_spec_cast (omkBase_cnt_eq (m := m) (n := n) (V := V))
    (st.baseVal (omkCntIdx m k n)) ()
  change _ = ((cappedFAIObjSpec (k - 1)).spec (omkCntVal st) ()).1 at h1
  change _ = ((cappedFAIObjSpec (k - 1)).spec (omkCntVal st) ()).2 at h2
  have hspec : ((cappedFAIObjSpec (k - 1)).spec (omkCntVal st) ()).2 = min ((omkFais st).length + 1) k ∧
      ((cappedFAIObjSpec (k - 1)).spec (omkCntVal st) ()).1 = min ((omkFais st).length + 2) k := by
    rw [hinv.cnt_val]; simp only [cappedFAIObjSpec]; split <;> constructor <;> omega
  rw [hspec.1] at h2
  rw [hspec.2] at h1
  generalize hxdef : min ((omkFais st).length + 1) k = x at h2
  generalize ((omkBaseObj m k n V (omkCntIdx m k n)).spec (st.baseVal (omkCntIdx m k n))
    (cast (congrArg ObjSpec.Op omkBase_cnt_eq.symm) ())).1 = r1 at hbase h1
  generalize ((omkBaseObj m k n V (omkCntIdx m k n)).spec (st.baseVal (omkCntIdx m k n))
    (cast (congrArg ObjSpec.Op omkBase_cnt_eq.symm) ())).2 = r at hlog hnone hsome h2
  have hread : omkReadCnt r = x := by rw [omkReadCnt_idx, h2]
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt (omkCntIdx m k n) r = sA
    at hlog hnone hsome
  have hsA : sA = if x < k then .qry (k - 1 - x) else .done none := by
    rw [← hsAd, hs]; show (if omkReadCnt r < k then _ else _) = _; rw [hread]
  rw [hs] at hlog
  have hPR : (x < k ∧ (stepTrace (omkImplCore m k n V) st (.step p)).proc =
        Function.update st.proc p (some ⟨inv.opId, inv.op, .qry (k - 1 - x)⟩) ∧
        (stepTrace (omkImplCore m k n V) st (.step p)).records = st.records) ∨
      (k ≤ x ∧ (stepTrace (omkImplCore m k n V) st (.step p)).proc = Function.update st.proc p none ∧
        (stepTrace (omkImplCore m k n V) st (.step p)).records =
          st.records.map (completeRec inv.opId st.stepIdx none)) := by
    by_cases hxk : x < k
    · have hsA' : sA = .qry (k - 1 - x) := by rw [hsA]; simp only [hxk, ↓reduceIte]; rfl
      obtain ⟨h3, h4⟩ := hnone (by rw [hsA']; rfl)
      exact Or.inl ⟨hxk, by rw [h3, hsA'], h4⟩
    · have hsA' : sA = .done none := by rw [hsA]; simp only [hxk, ↓reduceIte]; rfl
      obtain ⟨h3, h4⟩ := hsome none (by rw [hsA']; rfl)
      exact Or.inr ⟨by omega, h3, h4⟩
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st ++ [⟨st.stepIdx, inv.opId, p, v, x⟩] := by
    rw [omkFais_snoc hlog]; simp [omkFaiOf, hread]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g, omkProps st' g = omkProps st g := by
    intro g; simp [omkProps_snoc hlog g, omkPropOf]
  have hAsub : ∀ a ∈ omkFais st, a ∈ omkFais st' := by
    intro a ha; rw [hA]; exact List.mem_append_left _ ha
  have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
    intro j' q
    exact omkRegVal_upd_ne _ hbase j' q (fun hj' => omk_idx_ne (by
      have := omk_reg_bound hj' q.isLt; simp only [omkCntIdx, omkRegIdx]; omega))
  have hposE : ∀ j', omkPosVal st' j' = omkPosVal st j' := fun j' =>
    omkPosVal_upd_ne _ hbase j' (fun hj' => omk_idx_ne (by simp only [omkCntIdx, omkPosIdx]; omega))
  have hconsE : ∀ g, omkConsVal st' g = omkConsVal st g := fun g =>
    omkConsVal_upd_ne _ hbase g (fun hg => omk_idx_ne (by simp only [omkCntIdx, omkConsIdx]; omega))
  have hcntE : omkCntVal st' = min ((omkFais st).length + 2) k := by
    rw [omkCntVal_upd_self _ hbase]; exact h1
  have hD : ∀ g, omkDecision st' g = omkDecision st g := by intro g; simp [omkDecision, hP]
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq
    rcases hPR with ⟨_, hpr, _⟩ | ⟨_, hpr, _⟩ <;> rw [hpr, Function.update_of_ne hq]
  have hnq : inv.opId ∉ (omkQrys st).map OmkQry.opId := by
    intro hmem
    obtain ⟨q, hq, hqid⟩ := List.mem_map.1 hmem
    obtain ⟨a, ha, haid, _⟩ := hinv.qry_fai q hq
    exact hna (List.mem_map.2 ⟨a, ha, haid.trans hqid⟩)
  obtain ⟨_, rec0, hrec0, hid0, _, hop0, _⟩ := hinv.trace.proc_active p inv hp
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q invq hq
    by_cases hqp : q = p
    · subst hqp
      rcases hPR with ⟨hxk, hpr, _⟩ | ⟨_, hpr, _⟩
      · rw [hpr, Function.update_self] at hq
        cases hq
        simp only [OmkActiveOk]
        rw [hF, hA, hQ, hP]
        refine ⟨⟨⟨st.stepIdx, inv.opId, q, v, x⟩, List.mem_append_right _ List.mem_cons_self, rfl,
          by show 1 ≤ x; omega, hxk, rfl⟩, hnf, hnq, omk_not_prop_of hinv hnf hna _⟩
      · rw [hpr, Function.update_self] at hq; cases hq
    · rw [hne q hqp] at hq
      have hid := omk_opId_ne_of_ne hinv.trace hqp hp hq
      exact omkActiveOk_frame (hinv.active q invq hq) (A := [])
        (B := [⟨st.stepIdx, inv.opId, p, v, x⟩]) (C := []) (D := fun _ => [])
        (by simp [hF]) hA (by simp [hQ]) (by simp [hP]) (fun j' => hregE j' q) (by simp)
        (by simp) (by simp; exact fun h => hid h.symm) (by simp) (by simp)
  · rw [hF]; exact hinv.fills_idx
  · rw [hF]; exact hinv.fills_le
  · rw [hF, hA, List.map_append, ← List.append_assoc, List.nodup_append]
    refine ⟨hinv.ids_nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro h; subst h
    rcases List.mem_append.1 ha with h | h
    · exact hnf h
    · exact hna h
  · intro f hf
    rw [hF] at hf
    rcases hPR with ⟨_, _, hrec⟩ | ⟨_, _, hrec⟩ <;> rw [hrec]
    · exact hinv.fill_rec f hf
    · exact omk_rec_complete_keep (P := fun i o pr => i = f.opId ∧ o = f.v ∧ pr = f.proc)
        (hinv.fill_rec f hf)
  · intro a ha
    have hex : ∃ rec ∈ st.records, rec.opId = a.opId ∧ rec.op = a.v := by
      rw [hA, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hinv.fai_rec a ha
      · exact ⟨rec0, hrec0, hid0, hop0.trans hop⟩
    rcases hPR with ⟨_, _, hrec⟩ | ⟨_, _, hrec⟩ <;> rw [hrec]
    · exact hex
    · obtain ⟨rec, hrec', h⟩ := hex
      exact omk_rec_complete_keep (P := fun i o _ => i = a.opId ∧ o = a.v) ⟨rec, hrec', h⟩
  · intro j' hj'; rw [hposE]; rw [hF] at hj'; exact hinv.pos_none j' hj'
  · intro f hf; rw [hposE]; rw [hF] at hf; exact hinv.pos_some f hf
  · intro j' hj'; rw [hposE, hQ]; exact hinv.pos_used j' hj'
  · intro f hf; rw [hregE]; rw [hF] at hf; exact hinv.reg_fill f hf
  · rw [hF]
    exact omk_regSome_transfer hinv hregE hne (fun inv' hp' j v' => by
      rw [hp] at hp'; cases hp'; rw [hs]; intro h; cases h)
  · rw [hF]; intro _; exact hFkm
  · intro f hf a ha
    rw [hF] at hf
    rw [hA, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hinv.fai_after f hf a ha
    · exact omk_fill_t_lt hinv hf
  · intro i a h
    rw [hA] at h
    by_cases hi : i < (omkFais st).length
    · rw [List.getElem?_append_left hi] at h; exact hinv.fai_x i a h
    · rw [List.getElem?_append_right (by omega)] at h
      rcases hh : i - (omkFais st).length with _ | i'
      · rw [hh] at h; simp at h; subst h; show x = min (i + 1) k; rw [← hxdef]; congr 1; omega
      · rw [hh] at h; simp at h
  · rw [hcntE, hA, List.length_append, List.length_singleton]
  · rw [hQ]; exact hinv.qry_nodup
  · intro q hq
    rw [hQ] at hq
    obtain ⟨a, ha, h⟩ := hinv.qry_fai q hq
    exact ⟨a, hAsub a ha, h⟩
  · simp only [hP]; exact hinv.props_nodup
  · intro g x' hx'
    rw [hP] at hx'
    rw [hF]
    rcases hinv.props_mem g x' hx' with h | ⟨a, ha, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, hAsub a ha, h⟩
  · simp only [hP]; exact hinv.props_le
  · simp only [hP, hD, hconsE]; exact hinv.cons_val
  · simp only [hP, hD]; exact hinv.props_resp
  · simp only [hF, hP, hD]; exact hinv.dec_origin
  · intro rec' hr' tEnd r' hret
    have hmono : ∀ id tEnd r', OmkRetOk st id tEnd r' → OmkRetOk st' id tEnd r' := fun _ _ _ h =>
      omkRetOk_mono (fun f hf => by rw [hF]; exact hf) hAsub (fun g x hx => by rw [hP]; exact hx) h
    rcases hPR with ⟨_, _, hrec⟩ | ⟨hkx, _, hrec⟩
    · rw [hrec] at hr'; exact hmono _ _ _ (hinv.rec_ret rec' hr' tEnd r' hret)
    · rw [hrec] at hr'
      rcases omk_rec_complete_ret hr' hret with ⟨hid, ht, hr⟩ | ⟨_, rec, hrec1, hid, hret0⟩
      · subst ht; subst hr; rw [hid]
        exact Or.inr (Or.inl ⟨⟨st.stepIdx, inv.opId, p, v, x⟩,
          by rw [hA]; exact List.mem_append_right _ List.mem_cons_self, rfl, hkx, rfl, rfl⟩)
      · rw [← hid]; exact hmono _ _ _ (hinv.rec_ret rec hrec1 tEnd r' hret0)

/-- Distinct groups have distinct suffix positions. -/
theorem omk_P_inj (hm : 0 < m) {g g' : ℕ} (h : (g + 1) * m - 1 = (g' + 1) * m - 1) : g = g' := by
  have h1 : 0 < (g + 1) * m := Nat.mul_pos (by omega) hm
  have h2 : 0 < (g' + 1) * m := Nat.mul_pos (by omega) hm
  have h3 : (g + 1) * m = (g' + 1) * m := by omega
  have := Nat.eq_of_mul_eq_mul_right hm h3
  omega

/-- The step from `qry g` (line `s15`) preserves `OmkCoreInv`. -/
theorem omkInv_qry (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {g : ℕ} (hs : inv.localSt = .qry g) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨⟨a, ha, haid, hx1, hxk, hga⟩, hnf, hnq, hnp⟩ := hok
  have hPk := omk_P_lt hm hx1 hxk hga
  have hFkm : (omkFills st).length = k * m := hinv.fai_full (List.ne_nil_of_mem ha)
  obtain ⟨f, hf, hfj⟩ := omk_fill_of_lt hinv (j := (g + 1) * m - 1) (by omega)
  have hw := hinv.pos_some f hf
  rw [hfj] at hw
  have hu : (omkPosVal st ((g + 1) * m - 1)).queriesUsed = 0 := by
    rw [hinv.pos_used _ hPk, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hqP
    simp only [decide_eq_true_eq] at hqP
    have hqg := omk_P_inj hm hqP
    obtain ⟨a', ha', ha'id, ha'k, hqa'⟩ := hinv.qry_fai q hq
    have hx1' := omk_fai_x_pos hinv (by omega) ha'
    have haa : a' = a := omk_fai_unique hinv ha' ha (by omega) ha'k
    subst haa
    exact hnq (List.mem_map.2 ⟨q, hq, ha'id.symm.trans haid⟩)
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkPosIdx m k n ((g + 1) * m - 1) hPk,
        cast (congrArg ObjSpec.Op (omkBase_pos_eq hPk).symm) QrOp.query⟩ := by
    rw [hs]; simp only [omkImplCore, hPk, ↓reduceDIte]
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, _⟩ := omk_objStep_shape st hp hact
  obtain ⟨h1, h2⟩ := omk_spec_cast (omkBase_pos_eq (V := V) (n := n) hPk)
    (st.baseVal (omkPosIdx m k n ((g + 1) * m - 1) hPk)) QrOp.query
  have hpv : cast (congrArg ObjSpec.Dom (omkBase_pos_eq hPk))
      (st.baseVal (omkPosIdx m k n ((g + 1) * m - 1) hPk)) = omkPosVal st ((g + 1) * m - 1) := by
    unfold omkPosVal; rw [dite_eq_left_of_eq_true (eq_true hPk)]; rfl
  rw [hpv] at h1 h2
  have hspec : (qrObjSpec 1 n).spec (omkPosVal st ((g + 1) * m - 1)) QrOp.query =
      (⟨some f.proc, 1⟩, .query (some f.proc)) := by
    rcases hps : omkPosVal st ((g + 1) * m - 1) with ⟨wn, u⟩
    rw [hps] at hw hu; simp only at hw hu; subst hw; subst hu; rfl
  rw [hspec] at h1 h2
  generalize ((omkBaseObj m k n V (omkPosIdx m k n ((g + 1) * m - 1) hPk)).spec
    (st.baseVal (omkPosIdx m k n ((g + 1) * m - 1) hPk))
    (cast (congrArg ObjSpec.Op (omkBase_pos_eq hPk).symm) QrOp.query)).1 = r1 at hbase h1
  generalize ((omkBaseObj m k n V (omkPosIdx m k n ((g + 1) * m - 1) hPk)).spec
    (st.baseVal (omkPosIdx m k n ((g + 1) * m - 1) hPk))
    (cast (congrArg ObjSpec.Op (omkBase_pos_eq hPk).symm) QrOp.query)).2 = r at hlog hnone h2
  have hread : omkReadPos r = .query (some f.proc) := by rw [omkReadPos_idx, h2]
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt
    (omkPosIdx m k n ((g + 1) * m - 1) hPk) r = sA at hlog hnone
  have hsA : sA = .rd g f.proc := by
    rw [← hsAd, hs]; show (match omkReadPos r with | .query (some i) => _ | _ => _) = _; rw [hread]
  rw [hs] at hlog
  obtain ⟨hproc, hrec⟩ := hnone (by rw [hsA]; rfl)
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st ++ [⟨st.stepIdx, inv.opId, g⟩] := by
    rw [omkQrys_snoc hlog]; rfl
  have hP : ∀ g', omkProps st' g' = omkProps st g' := by
    intro g'; simp [omkProps_snoc hlog g', omkPropOf]
  have hD : ∀ g', omkDecision st' g' = omkDecision st g' := by intro g'; simp [omkDecision, hP]
  have hposE : ∀ j', omkPosVal st' j' =
      if j' = (g + 1) * m - 1 then ⟨some f.proc, 1⟩ else omkPosVal st j' := by
    intro j'
    by_cases h : j' = (g + 1) * m - 1
    · subst h; simp only [↓reduceIte]; rw [omkPosVal_upd_self hPk _ hbase]; exact h1
    · simp only [h, ↓reduceIte]
      exact omkPosVal_upd_ne _ hbase j' (fun hj' => omk_idx_ne (by simp only [omkPosIdx]; omega))
  have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
    intro j' q
    exact omkRegVal_upd_ne _ hbase j' q (fun hj' => omk_idx_ne (by
      have := omk_reg_bound hj' q.isLt; simp only [omkPosIdx, omkRegIdx]; omega))
  have hconsE : ∀ g', omkConsVal st' g' = omkConsVal st g' := fun g' =>
    omkConsVal_upd_ne _ hbase g' (fun hg => omk_idx_ne (by simp only [omkConsIdx, omkPosIdx]; omega))
  have hcntE : omkCntVal st' = omkCntVal st :=
    omkCntVal_upd_ne _ hbase (omk_idx_ne (by simp only [omkCntIdx, omkPosIdx]; omega))
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q invq hq
    by_cases hqp : q = p
    · subst hqp
      rw [hproc, Function.update_self] at hq
      cases hq
      rw [hsA]
      simp only [OmkActiveOk]
      rw [hF, hA, hP]
      exact ⟨⟨a, ha, haid, hx1, hxk, hga⟩, ⟨f, hf, hfj, rfl⟩, hnf, hnp⟩
    · rw [hne q hqp] at hq
      have hid := omk_opId_ne_of_ne hinv.trace hqp hp hq
      exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := [])
        (C := [⟨st.stepIdx, inv.opId, g⟩]) (D := fun _ => [])
        (by simp [hF]) (by simp [hA]) hQ (by simp [hP]) (fun j' => hregE j' q) (by simp)
        (by simp) (by simp) (by simp; exact fun h => hid h.symm) (by simp)
  · rw [hF]; exact hinv.fills_idx
  · rw [hF]; exact hinv.fills_le
  · rw [hF, hA]; exact hinv.ids_nodup
  · rw [hF, hrec]; exact hinv.fill_rec
  · rw [hA, hrec]; exact hinv.fai_rec
  · intro j' hj'
    rw [hF] at hj'
    rw [hposE]; simp only [show j' ≠ (g + 1) * m - 1 by omega, ↓reduceIte]
    exact hinv.pos_none j' hj'
  · intro f' hf'
    rw [hF] at hf'
    rw [hposE]
    by_cases h : f'.j = (g + 1) * m - 1
    · simp only [h, ↓reduceIte]
      rw [omk_fill_unique hinv hf' hf (h.trans hfj.symm)]
    · simp only [h, ↓reduceIte]; exact hinv.pos_some f' hf'
  · intro j' hj'
    rw [hposE, hQ, List.filter_append]
    by_cases h : j' = (g + 1) * m - 1
    · subst h; simp only [↓reduceIte]
      rw [List.length_append, ← hinv.pos_used _ hj', hu]; simp
    · simp only [h, ↓reduceIte]
      rw [List.length_append, ← hinv.pos_used _ hj']
      simp [Ne.symm h]
  · intro f' hf'; rw [hregE]; rw [hF] at hf'; exact hinv.reg_fill f' hf'
  · rw [hF]
    exact omk_regSome_transfer hinv hregE hne (fun inv' hp' j v' => by
      rw [hp] at hp'; cases hp'; rw [hs]; intro h; cases h)
  · rw [hA, hF]; exact hinv.fai_full
  · rw [hA, hF]; exact hinv.fai_after
  · rw [hA]; exact hinv.fai_x
  · rw [hcntE, hA]; exact hinv.cnt_val
  · rw [hQ, List.map_append, List.nodup_append]
    refine ⟨hinv.qry_nodup, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy; intro h; subst h; exact hnq hx
  · intro q hq
    rw [hA]
    rw [hQ, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hinv.qry_fai q hq
    · exact ⟨a, ha, haid, hxk, hga⟩
  · simp only [hP]; exact hinv.props_nodup
  · simp only [hP, hF, hA]; exact hinv.props_mem
  · simp only [hP]; exact hinv.props_le
  · simp only [hP, hD, hconsE]; exact hinv.cons_val
  · simp only [hP, hD]; exact hinv.props_resp
  · simp only [hF, hP, hD]; exact hinv.dec_origin
  · intro rec hr tEnd r' hret
    rw [hrec] at hr
    exact omkRetOk_mono (fun f hf => by rw [hF]; exact hf) (fun a ha => by rw [hA]; exact ha)
      (fun g x hx => by rw [hP]; exact hx) (hinv.rec_ret rec hr tEnd r' hret)

/-- The step from `rd g i` (line `s16`) preserves `OmkCoreInv`. -/
theorem omkInv_rd (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {p : Fin n} {inv : ActiveInv (omkImplCore m k n V)}
    (hp : st.proc p = some inv) {g : ℕ} {i : Fin n} (hs : inv.localSt = .rd g i) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.step p)) := by
  have hok := hinv.active p inv hp
  unfold OmkActiveOk at hok; rw [hs] at hok
  obtain ⟨⟨a, ha, haid, hx1, hxk, hga⟩, ⟨f, hf, hfj, hfp⟩, hnf, hnp⟩ := hok
  have hPk := omk_P_lt hm hx1 hxk hga
  have hact : (omkImplCore m k n V).nextAct p inv.localSt =
      some ⟨omkRegIdx m k n ((g + 1) * m - 1) i hPk,
        cast (congrArg ObjSpec.Op (omkBase_reg_eq i hPk).symm) RegOp.read⟩ := by
    rw [hs]; simp only [omkImplCore, hPk, ↓reduceDIte]
  have htr := traceInv_step hinv.trace (a := .step p) (by simp [ValidAction, hp])
  obtain ⟨_, hbase, hlog, hnone, _⟩ := omk_objStep_shape st hp hact
  obtain ⟨hupd, hread⟩ := omk_reg_read (st := st) i hPk
  rw [hupd] at hbase
  have hrv : omkRegVal st ((g + 1) * m - 1) i = some f.v := by
    rw [← hfj, ← hfp]; exact hinv.reg_fill f hf
  rw [hrv] at hread
  generalize ((omkBaseObj m k n V (omkRegIdx m k n ((g + 1) * m - 1) i hPk)).spec
    (st.baseVal (omkRegIdx m k n ((g + 1) * m - 1) i hPk))
    (cast (congrArg ObjSpec.Op (omkBase_reg_eq i hPk).symm) RegOp.read)).2 = r at hlog hnone hread
  generalize hsAd : (omkImplCore m k n V).stepObj p inv.localSt
    (omkRegIdx m k n ((g + 1) * m - 1) i hPk) r = sA at hlog hnone
  have hsA : sA = .sprop g f.v := by
    rw [← hsAd, hs]; show (match omkReadReg r with | some w => _ | none => _) = _; rw [hread]
  rw [hs] at hlog
  obtain ⟨hproc, hrec⟩ := hnone (by rw [hsA]; rfl)
  generalize hst' : stepTrace (omkImplCore m k n V) st (.step p) = st' at *
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g', omkProps st' g' = omkProps st g' := by
    intro g'; simp [omkProps_snoc hlog g', omkPropOf]
  have hregE : ∀ j' q, omkRegVal st' j' q = omkRegVal st j' q := by
    intro j' q; simp only [omkRegVal, hbase]
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  refine omkCoreInv_transfer hinv htr hF hA hQ hP (fun j' => by simp only [omkPosVal, hbase])
    (fun g => by simp only [omkConsVal, hbase]) (by simp only [omkCntVal, hbase]) hrec ?_
    (fun f hf => by rw [hregE]; exact hinv.reg_fill f hf)
    (omk_regSome_transfer hinv hregE hne (fun inv' hp' j' v' => by
      rw [hp] at hp'; cases hp'; rw [hs]; intro h; cases h))
  intro q invq hq
  by_cases hqp : q = p
  · subst hqp
    rw [hproc, Function.update_self] at hq
    cases hq
    rw [hsA]
    simp only [OmkActiveOk]
    rw [hF, hA, hP]
    exact ⟨⟨a, ha, haid, hx1, hxk, hga⟩, ⟨f, hf, hfj, rfl⟩, hnf, hnp⟩
  · rw [hne q hqp] at hq
    exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := []) (D := fun _ => [])
      (by simp [hF]) (by simp [hA]) (by simp [hQ]) (by simp [hP]) (fun j' => hregE j' q)
      (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Under `OmkActiveOk`, every active invocation is poised on a base object. -/
theorem omk_nextAct_isSome (hm : 0 < m) {st : ImplTraceState (omkImplCore m k n V)} {p : Fin n}
    {inv : ActiveInv (omkImplCore m k n V)} (h : OmkActiveOk st p inv) :
    ((omkImplCore m k n V).nextAct p inv.localSt).isSome := by
  unfold OmkActiveOk at h
  generalize inv.localSt = s at h ⊢
  cases s with
  | scan j v => obtain ⟨_, hj, _⟩ := h; simp [omkImplCore, hj]
  | write j v => obtain ⟨_, hj, _⟩ := h; simp [omkImplCore, hj]
  | comp j v => obtain ⟨_, hj, _⟩ := h; simp [omkImplCore, hj]
  | prop j v =>
    obtain ⟨_, hj, _⟩ := h
    have hg : j / m < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
    simp [omkImplCore, hg]
  | fai v => rfl
  | qry g =>
    obtain ⟨⟨a, _, _, hx1, hxk, hga⟩, _⟩ := h
    simp [omkImplCore, omk_P_lt hm hx1 hxk hga]
  | rd g i =>
    obtain ⟨⟨a, _, _, hx1, hxk, hga⟩, _⟩ := h
    simp [omkImplCore, omk_P_lt hm hx1 hxk hga]
  | sprop g w =>
    obtain ⟨⟨a, _, _, _, hxk, hga⟩, _⟩ := h
    simp [omkImplCore, show g < k by omega]
  | done r => exact h.elim

/-- Fillers are invocations started before the current step. -/
theorem omk_fill_opId_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {f : OmkFill n V} (hf : f ∈ omkFills st) : f.opId < st.stepIdx := by
  obtain ⟨rec, hrec, hid, _⟩ := hinv.fill_rec f hf
  obtain ⟨h1, h2, _⟩ := hinv.trace.records_bounds rec hrec
  omega

/-- Counter users are invocations started before the current step. -/
theorem omk_fai_opId_lt {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {a : OmkFai n V} (ha : a ∈ omkFais st) : a.opId < st.stepIdx := by
  obtain ⟨rec, hrec, hid, _⟩ := hinv.fai_rec a ha
  obtain ⟨h1, h2, _⟩ := hinv.trace.records_bounds rec hrec
  omega

/-- An invocation step preserves `OmkCoreInv`. -/
theorem omkInv_invoke {st : ImplTraceState (omkImplCore m k n V)} (hinv : OmkCoreInv st)
    {p : Fin n} {v : V} (hp : st.proc p = none) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st (.invoke p v)) := by
  have htr := traceInv_step hinv.trace (a := .invoke p v) ⟨hp, trivial⟩
  have hshape := stepTrace_invoke_none (omkImplCore m k n V) st p v hp
  generalize hst' : stepTrace (omkImplCore m k n V) st (.invoke p v) = st' at *
  have hlog : st'.log = st.log ++ [.invoke st.stepIdx p v] := by rw [hshape]
  have hbase : st'.baseVal = st.baseVal := by rw [hshape]
  have hproc : st'.proc = Function.update st.proc p
      (some ⟨st.stepIdx, v, (omkImplCore m k n V).startOp p v⟩) := by rw [hshape]
  have hrecs : st'.records = st.records ++
      [{ opId := st.stepIdx, proc := p, op := v, startTime := st.stepIdx, retInfo := none }] := by
    rw [hshape]
  have hF : omkFills st' = omkFills st := by simp [omkFills_snoc hlog, omkFillOf]
  have hA : omkFais st' = omkFais st := by simp [omkFais_snoc hlog, omkFaiOf]
  have hQ : omkQrys st' = omkQrys st := by simp [omkQrys_snoc hlog, omkQryOf]
  have hP : ∀ g, omkProps st' g = omkProps st g := by
    intro g; simp [omkProps_snoc hlog g, omkPropOf]
  have hD : ∀ g, omkDecision st' g = omkDecision st g := by intro g; simp [omkDecision, hP]
  have hregE : ∀ j q, omkRegVal st' j q = omkRegVal st j q := by
    intro j q; simp only [omkRegVal, hbase]
  have hne : ∀ q, q ≠ p → st'.proc q = st.proc q := by
    intro q hq; rw [hproc, Function.update_of_ne hq]
  have hsub : ∀ rec ∈ st.records, rec ∈ st'.records := by
    intro rec hrec; rw [hrecs]; exact List.mem_append_left _ hrec
  have hnf : st.stepIdx ∉ (omkFills st).map OmkFill.opId := by
    intro hmem; obtain ⟨f, hf, hfid⟩ := List.mem_map.1 hmem
    have := omk_fill_opId_lt hinv hf; omega
  have hna : st.stepIdx ∉ (omkFais st).map OmkFai.opId := by
    intro hmem; obtain ⟨a, ha, haid⟩ := List.mem_map.1 hmem
    have := omk_fai_opId_lt hinv ha; omega
  refine ⟨htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q invq hq
    by_cases hqp : q = p
    · subst hqp
      rw [hproc, Function.update_self] at hq
      cases hq
      simp only [OmkActiveOk, omkImplCore]
      rw [hF, hA]
      by_cases hkm : 0 < k * m
      · simp only [hkm, ↓reduceIte]; exact ⟨rfl, trivial, Nat.zero_le _, hnf, hna⟩
      · simp only [hkm, ↓reduceIte]
        exact ⟨rfl, by have := hinv.fills_le; omega, hnf, hna⟩
    · rw [hne q hqp] at hq
      exact omkActiveOk_frame (hinv.active q invq hq) (A := []) (B := []) (C := []) (D := fun _ => [])
        (by simp [hF]) (by simp [hA]) (by simp [hQ]) (by simp [hP]) (fun j => hregE j q)
        (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [hF]; exact hinv.fills_idx
  · rw [hF]; exact hinv.fills_le
  · rw [hF, hA]; exact hinv.ids_nodup
  · intro f hf; rw [hF] at hf
    obtain ⟨rec, hrec, h⟩ := hinv.fill_rec f hf; exact ⟨rec, hsub rec hrec, h⟩
  · intro a ha; rw [hA] at ha
    obtain ⟨rec, hrec, h⟩ := hinv.fai_rec a ha; exact ⟨rec, hsub rec hrec, h⟩
  · simp only [omkPosVal, hbase, hF]; exact hinv.pos_none
  · simp only [omkPosVal, hbase, hF]; exact hinv.pos_some
  · simp only [omkPosVal, hbase, hQ]; exact hinv.pos_used
  · simp only [hregE, hF]; exact hinv.reg_fill
  · rw [hF]
    exact omk_regSome_transfer hinv hregE hne (fun inv' hp' => by rw [hp] at hp'; cases hp')
  · rw [hA, hF]; exact hinv.fai_full
  · rw [hA, hF]; exact hinv.fai_after
  · rw [hA]; exact hinv.fai_x
  · simp only [omkCntVal, hbase, hA]; exact hinv.cnt_val
  · rw [hQ]; exact hinv.qry_nodup
  · rw [hQ, hA]; exact hinv.qry_fai
  · simp only [hP]; exact hinv.props_nodup
  · simp only [hP, hF, hA]; exact hinv.props_mem
  · simp only [hP]; exact hinv.props_le
  · simp only [omkConsVal, hbase, hP, hD]; exact hinv.cons_val
  · simp only [hP, hD]; exact hinv.props_resp
  · simp only [hF, hP, hD]; exact hinv.dec_origin
  · intro rec hr tEnd r hret
    rw [hrecs, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact omkRetOk_mono (fun f hf => by rw [hF]; exact hf) (fun a ha => by rw [hA]; exact ha)
        (fun g x hx => by rw [hP]; exact hx) (hinv.rec_ret rec hr tEnd r hret)
    · cases hret

/-- Every valid action preserves `OmkCoreInv`. -/
theorem omkCoreInv_step (hm : 0 < m) (hk : 0 < k) {st : ImplTraceState (omkImplCore m k n V)}
    (hinv : OmkCoreInv st) {a : ImplAction n (omkObjSpec m k V)}
    (ha : ValidAction (fun (_ : Fin n) (_ : V) => True) st a) :
    OmkCoreInv (stepTrace (omkImplCore m k n V) st a) := by
  cases a with
  | invoke p v => exact omkInv_invoke hinv ha.1
  | step p =>
    obtain ⟨inv, hp⟩ : ∃ inv, st.proc p = some inv := Option.isSome_iff_exists.1 ha
    have hok := hinv.active p inv hp
    cases hs : inv.localSt with
    | scan j v => exact omkInv_scan hinv hp hs
    | write j v => exact omkInv_write hinv hp hs
    | comp j v => exact omkInv_comp hinv hp hs
    | prop j v => exact omkInv_prop hm hinv hp hs
    | fai v => exact omkInv_fai hk hinv hp hs
    | qry g => exact omkInv_qry hm hinv hp hs
    | rd g i => exact omkInv_rd hm hinv hp hs
    | sprop g w => exact omkInv_sprop hm hinv hp hs
    | done r => unfold OmkActiveOk at hok; rw [hs] at hok; exact hok.elim

/-- **Lemma 14 and Corollaries 15–16 (Qadri 2016), as an invariant:** every valid schedule of
Algorithm 3 reaches a state satisfying `OmkCoreInv`. -/
theorem omkCoreInv_exec (hm : 0 < m) (hk : 0 < k) (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    OmkCoreInv (execTrace (omkImplCore m k n V) sched) := by
  suffices h : ∀ (sc : List (ImplAction n (omkObjSpec m k V))) (st : ImplTraceState (omkImplCore m k n V)),
      OmkCoreInv st → ValidScheduleFrom (omkImplCore m k n V) (fun _ _ => True) st sc →
      OmkCoreInv (execTraceFrom (omkImplCore m k n V) st sc) from
    h sched _ (omkCoreInv_init hk) hs
  intro sc
  induction sc with
  | nil => intro st h _; exact h
  | cons a rest ih => intro st h hv; exact ih _ (omkCoreInv_step hm hk h hv.1) hv.2

end GlobalInvariant

end PNP.Qadri16OmkImplCore
