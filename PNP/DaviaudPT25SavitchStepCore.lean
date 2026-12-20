/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25CombinatorsCore

/-!
# Configuration Encodings, Local Transition Windows, and One-Pass Step Verifier

This module builds on `PNP.DaviaudPT25CombinatorsCore` to provide:
1. **Configuration Symbols and 3-Cell Local Window (Section 1):**
   - `CfgSym`, `cfgAlpha`, `CfgSym.toFin`, `CfgSym.ofFin`, `encCfg`, `ValidCfg`, `sinkCfg`,
     `DetTM.effTrans`, `winLeft`, `winRight`, `localNextCell`, and `detTM_step_iff_localWindow`.
2. **One-Pass Finite-State Transition Verifier and `MProg` Checkers (Section 2):**
   - `PassState`, `stepPass`, `runPass`, `runPass_eq_afterHead_iff`, `AcceptSinkState`,
     `runAcceptSink_eq_sawAccept_iff`, `SavitchStep`, `BaseCfgTape`, `scanPairProg`,
     `checkDetStepProg`, `checkAcceptSinkProg`, and `checkSavitchStepProg`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-! ## Section 1: Configuration Encoding and 3-Cell Local Transition Window -/

/-- Cell-level configuration symbol for a single-tape TM: either a plain tape cell (`cell sym`)
    or the active head scanning `sym` in state `state` (`head state sym`). -/
inductive CfgSym (Q A : Nat) : Type where
  | cell (sym : Fin A)
  | head (state : Fin Q) (sym : Fin A)
  deriving DecidableEq

/-- Size of the configuration cell alphabet `(Q + 1) * A`. -/
def cfgAlpha (Q A : Nat) : Nat := (Q + 1) * A

/-- Extracts the underlying tape symbol from a `CfgSym`. -/
def CfgSym.sym {Q A : Nat} : CfgSym Q A -> Fin A
  | .cell a => a
  | .head _ a => a

/-- Extracts the control state if the head is at this cell, or `none` otherwise. -/
def CfgSym.state? {Q A : Nat} : CfgSym Q A -> Option (Fin Q)
  | .cell _ => none
  | .head q _ => some q

/-- Encodes a `CfgSym Q A` as a canonical index in `Fin (cfgAlpha Q A)`. -/
def CfgSym.toFin {Q A : Nat} : CfgSym Q A -> Fin (cfgAlpha Q A)
  | .cell a =>
    Fin.mk a.val (by
      dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; omega)
  | .head q a =>
    Fin.mk ((q.val + 1) * A + a.val) (by
      dsimp only [cfgAlpha]
      have hmul : (q.val + 1) * A <= Q * A := Nat.mul_le_mul_right A q.isLt
      have hsp : (Q + 1) * A = Q * A + A := by rw [Nat.add_mul, Nat.one_mul]
      have ha : a.val < A := a.isLt
      omega)

/-- Decodes an index in `Fin (cfgAlpha Q A)` back into `CfgSym Q A` (requires `0 < A`). -/
def CfgSym.ofFin {Q A : Nat} (hA : 0 < A) (x : Fin (cfgAlpha Q A)) : CfgSym Q A :=
  let q := x.val / A
  let r := x.val % A
  have hr : r < A := Nat.mod_lt x.val hA
  match hq : q with
  | 0 => .cell (Fin.mk r hr)
  | q' + 1 =>
    have hqLt : q' < Q := by
      have hdiv : x.val / A < Q + 1 := by
        have hlt := x.isLt; dsimp only [cfgAlpha] at hlt
        exact (Nat.div_lt_iff_lt_mul hA).mpr hlt
      dsimp only [q] at hq; omega
    .head (Fin.mk q' hqLt) (Fin.mk r hr)

/-- `CfgSym.ofFin` is a left inverse of `CfgSym.toFin`. -/
theorem CfgSym.ofFin_toFin {Q A : Nat} (hA : 0 < A) (s : CfgSym Q A) :
    CfgSym.ofFin hA s.toFin = s := by
  cases s with
  | cell a =>
    dsimp only [CfgSym.ofFin, CfgSym.toFin]
    have hdiv : a.val / A = 0 := Nat.div_eq_of_lt a.isLt
    have hmod : a.val % A = a.val := Nat.mod_eq_of_lt a.isLt
    split
    . apply congrArg CfgSym.cell; apply Fin.ext; exact hmod
    . rename_i q' hq; rw [hdiv] at hq; cases hq
  | head q a =>
    dsimp only [CfgSym.ofFin, CfgSym.toFin]
    have hdiv : ((q.val + 1) * A + a.val) / A = q.val + 1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
    have hmod : ((q.val + 1) * A + a.val) % A = a.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    split
    . rename_i hq; rw [hdiv] at hq; cases hq
    . rename_i q' hq; rw [hdiv] at hq
      have hqq : q' = q.val := by omega
      congr 1
      . exact Fin.ext hqq
      . exact Fin.ext hmod

/-- `CfgSym.toFin` is a left inverse of `CfgSym.ofFin`. -/
theorem CfgSym.toFin_ofFin {Q A : Nat} (hA : 0 < A) (x : Fin (cfgAlpha Q A)) :
    (CfgSym.ofFin hA x).toFin = x := by
  dsimp only [CfgSym.ofFin]
  have hdm : A * (x.val / A) + x.val % A = x.val := Nat.div_add_mod x.val A
  split
  . rename_i hq; apply Fin.ext; dsimp only [CfgSym.toFin]; rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
  . rename_i q' hq; apply Fin.ext; dsimp only [CfgSym.toFin]
    rw [hq, Nat.mul_comm] at hdm; exact hdm

/-- Encodes the first `S` cells of a `TMCfg` as a length-`S` configuration word. -/
def encCfg {Q A : Nat} (S : Nat) (c : TMCfg Q A) : Fin S -> CfgSym Q A :=
  fun i => if i.val = c.head then .head c.state (c.tape i.val) else .cell (c.tape i.val)

/-- Predicate stating that `w : Fin S -> CfgSym Q A` contains exactly one head cell. -/
def ValidCfg {Q A S : Nat} (w : Fin S -> CfgSym Q A) : Prop :=
  exists h : Fin S, exists q : Fin Q, exists a : Fin A,
    w h = .head q a /\ forall i : Fin S, Not (i = h) -> exists a' : Fin A, w i = .cell a'

/-- The all-blank no-head configuration word used as a unique accepting sink in Savitch reachability. -/
def sinkCfg {Q A : Nat} (hA : 0 < A) (S : Nat) : Fin S -> CfgSym Q A :=
  fun _ => .cell (Fin.mk 0 hA)

/-- The sink word `sinkCfg` contains no head and is therefore never a `ValidCfg`. -/
theorem not_validCfg_sinkCfg {Q A S : Nat} (hA : 0 < A) :
    Not (ValidCfg (sinkCfg (Q := Q) hA S)) := by
  intro hv; cases hv with | intro h hh => cases hh with | intro q hq => cases hq with | intro a ha =>
  dsimp only [sinkCfg] at ha; cases ha.1

/-- Encoding any configuration with `c.head < S` yields a `ValidCfg`. -/
theorem encCfg_valid {Q A S : Nat} (c : TMCfg Q A) (hh : c.head < S) :
    ValidCfg (encCfg S c) := by
  refine Exists.intro (Fin.mk c.head hh) (Exists.intro c.state (Exists.intro (c.tape c.head) (And.intro ?_ ?_)))
  . dsimp only [encCfg]; exact ite_eq_left rfl
  . intro i hne; dsimp only [encCfg]
    have hval : Not (i.val = c.head) := fun h => hne (Fin.ext h)
    rw [ite_eq_right hval]; exact Exists.intro (c.tape i.val) rfl

/-- Two space-`S` configurations have identical `encCfg S` words iff their state, head, and
    tape cells `< S` coincide. -/
theorem encCfg_eq_iff {Q A S : Nat} {c1 c2 : TMCfg Q A} (h1 : c1.head < S) :
    encCfg S c1 = encCfg S c2 <->
      c1.state = c2.state /\ c1.head = c2.head /\ forall i : Nat, i < S -> c1.tape i = c2.tape i := by
  constructor
  . intro heq
    have hh1 : encCfg S c1 (Fin.mk c1.head h1) = encCfg S c2 (Fin.mk c1.head h1) :=
      congrFun heq (Fin.mk c1.head h1)
    dsimp only [encCfg] at hh1; rw [ite_eq_left rfl] at hh1
    by_cases hhd : c1.head = c2.head
    . rw [ite_eq_left hhd] at hh1; injection hh1 with hst _
      refine And.intro hst (And.intro hhd ?_)
      intro i hi
      have hci := congrFun heq (Fin.mk i hi)
      dsimp only [encCfg] at hci; rw [<- hhd] at hci
      by_cases hic : i = c1.head
      . rw [ite_eq_left hic, ite_eq_left hic] at hci; injection hci
      . rw [ite_eq_right hic, ite_eq_right hic] at hci; injection hci
    . rw [ite_eq_right hhd] at hh1; cases hh1
  . intro h; funext i; dsimp only [encCfg]
    rw [h.1, h.2.1, h.2.2 i.val i.isLt]

/-- Effective transition of `DetTM` `M` treating `accept` and `reject` as self-looping `.stay` steps. -/
def DetTM.effTrans (M : DetTM) (q : Fin M.numStates) (a : Fin M.alphaSize) :
    TMTrans M.numStates M.alphaSize :=
  if q = M.accept || q = M.reject then { nextState := q, writeSym := a, move := .stay }
  else M.delta q a

/-- Unifies halted and non-halted cases of `DetTM.step` via `DetTM.effTrans`. -/
theorem DetTM.step_eq_effTrans (M : DetTM) (c : TMCfg M.numStates M.alphaSize) :
    M.step c =
      let t := M.effTrans c.state (c.tape c.head)
      { state := t.nextState, head := applyMove c.head t.move,
        tape := writeTape c.tape c.head t.writeSym } := by
  dsimp only [DetTM.step, DetTM.effTrans]
  cases hb : (c.state = M.accept || c.state = M.reject)
  . rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  . rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [applyMove]; cases c; congr 1
    exact (writeTape_same _ _).symm

/-- Left neighbor of cell `i` in a length-`S` configuration word (`none` at cell `0`). -/
def winLeft {Q A S : Nat} (w : Fin S -> CfgSym Q A) (i : Fin S) : Option (CfgSym Q A) :=
  if h : 0 < i.val then some (w (Fin.mk (i.val - 1) (by omega))) else none

/-- Right neighbor of cell `i` in a length-`S` configuration word (`none` at cell `S - 1`). -/
def winRight {Q A S : Nat} (w : Fin S -> CfgSym Q A) (i : Fin S) : Option (CfgSym Q A) :=
  if h : i.val + 1 < S then some (w (Fin.mk (i.val + 1) h)) else none

/-- Deterministic 3-cell local transition window for `DetTM` `M`: predicts the next cell symbol
    from `(left, cur, right)`, returning `none` if multiple heads appear or the head leaves
    cells `0 .. S - 1`. -/
def localNextCell (M : DetTM)
    (left : Option (CfgSym M.numStates M.alphaSize))
    (cur : CfgSym M.numStates M.alphaSize)
    (right : Option (CfgSym M.numStates M.alphaSize)) :
    Option (CfgSym M.numStates M.alphaSize) :=
  match cur with
  | .head q a =>
    match left, right with
    | some (.head _ _), _ => none
    | _, some (.head _ _) => none
    | _, _ =>
      let t := M.effTrans q a
      match t.move with
      | .stay => some (.head t.nextState t.writeSym)
      | .left =>
        match left with
        | none => some (.head t.nextState t.writeSym)
        | some _ => some (.cell t.writeSym)
      | .right =>
        match right with
        | none => none
        | some _ => some (.cell t.writeSym)
  | .cell a =>
    match left, right with
    | some (.head _ _), some (.head _ _) => none
    | some (.head qL aL), _ =>
      let tL := M.effTrans qL aL
      match tL.move with
      | .right => some (.head tL.nextState a)
      | .stay | .left => some (.cell a)
    | _, some (.head qR aR) =>
      let tR := M.effTrans qR aR
      match tR.move with
      | .left => some (.head tR.nextState a)
      | .stay | .right => some (.cell a)
    | _, _ => some (.cell a)

private theorem localNextCell_encCfg_head_escape (M : DetTM) {S : Nat}
    (c1 : TMCfg M.numStates M.alphaSize) (h1 : c1.head < S)
    (hesc : Not ((M.step c1).head < S)) :
    localNextCell M (winLeft (encCfg S c1) (Fin.mk c1.head h1))
      (encCfg S c1 (Fin.mk c1.head h1))
      (winRight (encCfg S c1) (Fin.mk c1.head h1)) = none := by
  rw [M.step_eq_effTrans] at hesc; dsimp only [] at hesc
  have hcur : encCfg S c1 (Fin.mk c1.head h1) = .head c1.state (c1.tape c1.head) := by
    dsimp only [encCfg]; exact ite_eq_left rfl
  have hmv : (M.effTrans c1.state (c1.tape c1.head)).move = .right /\ Not (c1.head + 1 < S) := by
    cases htm : (M.effTrans c1.state (c1.tape c1.head)).move
    . rw [htm] at hesc; dsimp only [applyMove] at hesc; omega
    . rw [htm] at hesc; dsimp only [applyMove] at hesc; omega
    . rw [htm] at hesc; dsimp only [applyMove] at hesc; exact And.intro rfl (by omega)
  have hR : winRight (encCfg S c1) (Fin.mk c1.head h1) = none := by
    dsimp only [winRight]; exact dite_right hmv.2
  rw [hcur, hR]
  dsimp only [winLeft]
  by_cases hz : 0 < c1.head
  . rw [dite_left hz]
    have hL : encCfg S c1 (Fin.mk (c1.head - 1) (by omega)) = .cell (c1.tape (c1.head - 1)) := by
      dsimp only [encCfg]; exact ite_eq_right (by omega)
    rw [hL]; dsimp only [localNextCell]; rw [hmv.1]
  . rw [dite_right hz]; dsimp only [localNextCell]; rw [hmv.1]

private theorem localNextCell_encCfg_inSpace (M : DetTM) {S : Nat}
    (c1 : TMCfg M.numStates M.alphaSize) (_h1 : c1.head < S)
    (h2 : (M.step c1).head < S) (i : Fin S) :
    localNextCell M (winLeft (encCfg S c1) i) (encCfg S c1 i) (winRight (encCfg S c1) i) =
      some (encCfg S (M.step c1) i) := by
  rw [M.step_eq_effTrans]; rw [M.step_eq_effTrans] at h2; dsimp only [] at h2; dsimp only []
  by_cases hi : i.val = c1.head
  . have hcur : encCfg S c1 i = .head c1.state (c1.tape c1.head) := by
      dsimp only [encCfg]; rw [ite_eq_left hi, hi]
    rw [hcur]
    have hLcase : (0 < c1.head /\ winLeft (encCfg S c1) i = some (.cell (c1.tape (c1.head - 1)))) \/
        (c1.head = 0 /\ winLeft (encCfg S c1) i = none) := by
      dsimp only [winLeft]; by_cases hz : 0 < i.val
      . rw [dite_left hz]; left; refine And.intro (by omega) ?_
        dsimp only [encCfg]; rw [ite_eq_right (by omega), hi]
      . rw [dite_right hz]; right; exact And.intro (by omega) rfl
    have hRcase : (c1.head + 1 < S /\ winRight (encCfg S c1) i = some (.cell (c1.tape (c1.head + 1)))) \/
        (Not (c1.head + 1 < S) /\ winRight (encCfg S c1) i = none) := by
      dsimp only [winRight]; by_cases hlt : i.val + 1 < S
      . rw [dite_left hlt]; left; refine And.intro (by omega) ?_
        dsimp only [encCfg]; rw [ite_eq_right (by omega), hi]
      . rw [dite_right hlt]; right; exact And.intro (by omega) rfl
    cases hLcase with
    | inl hL =>
      have hneL : Not (c1.head = c1.head - 1) := by omega
      have hneR : Not (c1.head = c1.head + 1) := by omega
      cases hRcase with
      | inl hR =>
        rw [hL.2, hR.2]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_right hneL).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left rfl).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_right hneR).symm
      | inr hR =>
        rw [hL.2, hR.2]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_right hneL).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left rfl).symm
        . rw [htm] at h2; dsimp only [applyMove] at h2; exact False.elim (hR.1 h2)
    | inr hL =>
      have heqL : c1.head = c1.head - 1 := by omega
      have hneR : Not (c1.head = c1.head + 1) := by omega
      cases hRcase with
      | inl hR =>
        rw [hL.2, hR.2]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left heqL).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left rfl).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_right hneR).symm
      | inr hR =>
        rw [hL.2, hR.2]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left heqL).symm
        . congr 1; rw [hi, writeTape_self]; exact (ite_eq_left rfl).symm
        . rw [htm] at h2; dsimp only [applyMove] at h2; exact False.elim (hR.1 h2)
  . have hcur : encCfg S c1 i = .cell (c1.tape i.val) := by dsimp only [encCfg]; exact ite_eq_right hi
    rw [hcur]
    by_cases hLP : 0 < i.val /\ i.val - 1 = c1.head
    . have hL : winLeft (encCfg S c1) i = some (.head c1.state (c1.tape c1.head)) := by
        dsimp only [winLeft]; rw [dite_left hLP.1]; dsimp only [encCfg]; rw [ite_eq_left hLP.2, hLP.2]
      have hR : winRight (encCfg S c1) i = none \/
          exists aR, winRight (encCfg S c1) i = some (.cell aR) := by
        dsimp only [winRight]; by_cases hlt : i.val + 1 < S
        . rw [dite_left hlt]; right; refine Exists.intro (c1.tape (i.val + 1)) ?_
          dsimp only [encCfg]; rw [ite_eq_right (by omega : Not (i.val + 1 = c1.head))]
        . rw [dite_right hlt]; exact Or.inl rfl
      have hneL : Not (i.val = c1.head - 1) := by omega
      have heqR : i.val = c1.head + 1 := by omega
      rw [hL]; cases hR with
      | inl hRn =>
        rw [hRn]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneL).symm
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hi).symm
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_left heqR).symm
      | inr hRs =>
        cases hRs with | intro aR haR =>
        rw [haR]; dsimp only [localNextCell, encCfg]
        cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneL).symm
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hi).symm
        . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_left heqR).symm
    . by_cases hRP : i.val + 1 < S /\ i.val + 1 = c1.head
      . have hR : winRight (encCfg S c1) i = some (.head c1.state (c1.tape c1.head)) := by
          dsimp only [winRight]; rw [dite_left hRP.1]; dsimp only [encCfg]; rw [ite_eq_left hRP.2, hRP.2]
        have hL : winLeft (encCfg S c1) i = none \/
            exists aL, winLeft (encCfg S c1) i = some (.cell aL) := by
          dsimp only [winLeft]; by_cases hz : 0 < i.val
          . rw [dite_left hz]; right; refine Exists.intro (c1.tape (i.val - 1)) ?_
            dsimp only [encCfg]; rw [ite_eq_right (by omega : Not (i.val - 1 = c1.head))]
          . rw [dite_right hz]; exact Or.inl rfl
        have heqL : i.val = c1.head - 1 := by omega
        have hneR : Not (i.val = c1.head + 1) := by omega
        rw [hR]; cases hL with
        | inl hLn =>
          rw [hLn]; dsimp only [localNextCell, encCfg]
          cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_left heqL).symm
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hi).symm
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneR).symm
        | inr hLs =>
          cases hLs with | intro aL haL =>
          rw [haL]; dsimp only [localNextCell, encCfg]
          cases htm : (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove]
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_left heqL).symm
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hi).symm
          . congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneR).symm
      . have hL : winLeft (encCfg S c1) i = none \/
            exists aL, winLeft (encCfg S c1) i = some (.cell aL) := by
          dsimp only [winLeft]; by_cases hz : 0 < i.val
          . rw [dite_left hz]; right; refine Exists.intro (c1.tape (i.val - 1)) ?_
            dsimp only [encCfg]; rw [ite_eq_right (fun h => hLP (And.intro hz h))]
          . rw [dite_right hz]; exact Or.inl rfl
        have hR : winRight (encCfg S c1) i = none \/
            exists aR, winRight (encCfg S c1) i = some (.cell aR) := by
          dsimp only [winRight]; by_cases hlt : i.val + 1 < S
          . rw [dite_left hlt]; right; refine Exists.intro (c1.tape (i.val + 1)) ?_
            dsimp only [encCfg]; rw [ite_eq_right (fun h => hRP (And.intro hlt h))]
          . rw [dite_right hlt]; exact Or.inl rfl
        have hneMove : Not (i.val = applyMove c1.head (M.effTrans c1.state (c1.tape c1.head)).move) := by
          cases (M.effTrans c1.state (c1.tape c1.head)).move <;> dsimp only [applyMove] <;> omega
        cases hL with
        | inl hLn =>
          cases hR with
          | inl hRn =>
            rw [hLn, hRn]; dsimp only [localNextCell, encCfg]
            congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneMove).symm
          | inr hRs =>
            cases hRs with | intro aR haR =>
            rw [hLn, haR]; dsimp only [localNextCell, encCfg]
            congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneMove).symm
        | inr hLs =>
          cases hLs with | intro aL haL =>
          cases hR with
          | inl hRn =>
            rw [haL, hRn]; dsimp only [localNextCell, encCfg]
            congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneMove).symm
          | inr hRs =>
            cases hRs with | intro aR haR =>
            rw [haL, haR]; dsimp only [localNextCell, encCfg]
            congr 1; rw [writeTape_ne _ _ hi]; exact (ite_eq_right hneMove).symm

/-- Exact 3-cell local window characterization of a space-`S` deterministic TM step. -/
theorem detTM_step_iff_localWindow (M : DetTM) {S : Nat}
    (c1 : TMCfg M.numStates M.alphaSize) (h1 : c1.head < S)
    (w2 : Fin S -> CfgSym M.numStates M.alphaSize) :
    ((M.step c1).head < S /\ w2 = encCfg S (M.step c1)) <->
      forall i : Fin S,
        localNextCell M (winLeft (encCfg S c1) i) (encCfg S c1 i) (winRight (encCfg S c1) i) =
          some (w2 i) := by
  constructor
  . intro h i; rw [h.2]; exact localNextCell_encCfg_inSpace M c1 h1 h.1 i
  . intro hwin
    have h2 : (M.step c1).head < S := by
      by_cases hlt : (M.step c1).head < S
      . exact hlt
      . have hnone := localNextCell_encCfg_head_escape M c1 h1 hlt
        have hsome := hwin (Fin.mk c1.head h1)
        rw [hnone] at hsome; cases hsome
    refine And.intro h2 ?_
    funext i
    have h1i := localNextCell_encCfg_inSpace M c1 h1 h2 i
    have h2i := hwin i
    rw [h1i] at h2i; injection h2i with hEq; exact hEq.symm

/-! ## Section 2: One-Pass Finite-State Transition Verifier and `MProg` Checkers -/

/-- Five-case state machine for one-pass left-to-right verification of a single space-`S`
    deterministic Turing machine step without assuming input validity. -/
inductive PassState (Q : Nat) : Type where
  | beforeHead
  | sawLeftIncoming (qNext : Fin Q)
  | sawRightOutgoing (qNext : Fin Q)
  | afterHead
  | bad
  deriving DecidableEq

/-- One left-to-right transition of the one-pass verifier on cell pair `(x, y)`, where
    `isFirst = true` marks cell index `0` (needed for left-boundary head clamping). -/
def stepPass (M : DetTM) (isFirst : Bool) (st : PassState M.numStates)
    (x y : CfgSym M.numStates M.alphaSize) : PassState M.numStates :=
  match st with
  | .beforeHead =>
    match x, y with
    | .cell a, .cell b => if a = b then .beforeHead else .bad
    | .cell a, .head q' b => if a = b then .sawLeftIncoming q' else .bad
    | .head q a, .head q' b =>
      let t := M.effTrans q a
      if q' = t.nextState && b = t.writeSym &&
          (t.move = .stay || (isFirst && t.move = .left)) then .afterHead else .bad
    | .head q a, .cell b =>
      let t := M.effTrans q a
      if t.move = .right && b = t.writeSym then .sawRightOutgoing t.nextState else .bad
  | .sawLeftIncoming qExp =>
    match x, y with
    | .head q a, .cell b =>
      let t := M.effTrans q a
      if t.move = .left && t.nextState = qExp && b = t.writeSym then .afterHead else .bad
    | _, _ => .bad
  | .sawRightOutgoing qExp =>
    match x, y with
    | .cell a, .head q' b => if q' = qExp && a = b then .afterHead else .bad
    | _, _ => .bad
  | .afterHead =>
    match x, y with
    | .cell a, .cell b => if a = b then .afterHead else .bad
    | _, _ => .bad
  | .bad => .bad

/-- Runs `stepPass` across prefix cells `0 .. k - 1` of `(w1, w2)`. -/
def runPassPrefix (M : DetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym M.numStates M.alphaSize) :
    (k : Nat) -> k <= S -> PassState M.numStates
  | 0, _ => .beforeHead
  | k + 1, hk =>
    stepPass M (decide (k = 0)) (runPassPrefix M S w1 w2 k (Nat.le_of_succ_le hk))
      (w1 (Fin.mk k hk)) (w2 (Fin.mk k hk))

/-- Runs the one-pass verifier across all `S` cells of `(w1, w2)`. -/
def runPass (M : DetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym M.numStates M.alphaSize) : PassState M.numStates :=
  runPassPrefix M S w1 w2 S (Nat.le_refl S)

private def PassPrefixSound (M : DetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym M.numStates M.alphaSize) (k : Nat) (hk : k <= S) :
    PassState M.numStates -> Prop
  | .beforeHead =>
    forall j (hj : j < k), exists a,
      w1 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell a /\
      w2 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell a
  | .sawLeftIncoming qExp =>
    exists _ : 0 < k,
      (forall j (hj : j < k - 1), exists a,
        w1 (Fin.mk j (by omega)) = .cell a /\ w2 (Fin.mk j (by omega)) = .cell a) /\
      exists a, w1 (Fin.mk (k - 1) (by omega)) = .cell a /\
        w2 (Fin.mk (k - 1) (by omega)) = .head qExp a
  | .sawRightOutgoing qExp =>
    exists _ : 0 < k,
      (forall j (hj : j < k - 1), exists a,
        w1 (Fin.mk j (by omega)) = .cell a /\ w2 (Fin.mk j (by omega)) = .cell a) /\
      exists q a, w1 (Fin.mk (k - 1) (by omega)) = .head q a /\
        (M.effTrans q a).move = .right /\ (M.effTrans q a).nextState = qExp /\
        w2 (Fin.mk (k - 1) (by omega)) = .cell (M.effTrans q a).writeSym
  | .afterHead =>
    exists h : Nat, exists hh : h < k, exists q a,
      w1 (Fin.mk h (Nat.lt_of_lt_of_le hh hk)) = .head q a /\
      applyMove h (M.effTrans q a).move < k /\
      (forall j (hj : j < k), Not (j = h) ->
        exists aj, w1 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell aj) /\
      (forall j (hj : j < k),
        let t := M.effTrans q a
        let symJ := if j = h then t.writeSym else (w1 (Fin.mk j (Nat.lt_of_lt_of_le hj hk))).sym
        w2 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) =
          if j = applyMove h t.move then .head t.nextState symJ else .cell symJ)
  | .bad => True

private theorem runPassPrefix_sound (M : DetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym M.numStates M.alphaSize) :
    forall (k : Nat) (hk : k <= S),
      PassPrefixSound M S w1 w2 k hk (runPassPrefix M S w1 w2 k hk) := by
  intro k; induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk; dsimp only [runPassPrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    cases hst : runPassPrefix M S w1 w2 k (Nat.le_of_succ_le hk)
    . rw [hst] at hprev; dsimp only [PassPrefixSound] at hprev
      cases hx : w1 (Fin.mk k hk) with
      | cell a =>
        cases hy : w2 (Fin.mk k hk) with
        | cell b =>
          dsimp only [stepPass]; by_cases hab : a = b
          . rw [ite_eq_left hab]; dsimp only [PassPrefixSound]
            intro j hj; by_cases hjk : j = k
            . subst hjk; exact Exists.intro a (And.intro hx (by rw [hy, hab]))
            . exact hprev j (by omega)
          . rw [ite_eq_right hab]; trivial
        | head q' b =>
          dsimp only [stepPass]; by_cases hab : a = b
          . rw [ite_eq_left hab]; dsimp only [PassPrefixSound]
            refine Exists.intro (Nat.zero_lt_succ k) (And.intro (fun j hj => hprev j (by omega)) ?_)
            have hsub : Fin.mk (k + 1 - 1) (by omega : k + 1 - 1 < S) = Fin.mk k hk := Fin.ext (Nat.add_sub_cancel k 1)
            exact Exists.intro a (And.intro (by rw [hsub]; exact hx) (by rw [hsub, hy, hab]))
          . rw [ite_eq_right hab]; trivial
      | head q a =>
        cases hy : w2 (Fin.mk k hk) with
        | head q' b =>
          dsimp only [stepPass]
          by_cases hcond : (q' = (M.effTrans q a).nextState && b = (M.effTrans q a).writeSym &&
              ((M.effTrans q a).move = .stay || (decide (k = 0) && (M.effTrans q a).move = .left))) = true
          . rw [ite_eq_left hcond]; dsimp only [PassPrefixSound]
            have hc1 : q' = (M.effTrans q a).nextState := by
              have h1 := (Bool.and_eq_true _ _).mp hcond
              have h2 := (Bool.and_eq_true _ _).mp h1.1
              exact of_decide_eq_true h2.1
            have hc2 : b = (M.effTrans q a).writeSym := by
              have h1 := (Bool.and_eq_true _ _).mp hcond
              have h2 := (Bool.and_eq_true _ _).mp h1.1
              exact of_decide_eq_true h2.2
            have hc3 : (M.effTrans q a).move = .stay \/ (k = 0 /\ (M.effTrans q a).move = .left) := by
              have h1 := (Bool.and_eq_true _ _).mp hcond
              cases (Bool.or_eq_true _ _).mp h1.2 with
              | inl hs => exact Or.inl (of_decide_eq_true hs)
              | inr hl =>
                have h2 := (Bool.and_eq_true _ _).mp hl
                exact Or.inr (And.intro (of_decide_eq_true h2.1) (of_decide_eq_true h2.2))
            have hmvEq : applyMove k (M.effTrans q a).move = k := by
              cases hc3 with
              | inl hs => rw [hs]; rfl
              | inr hl => rw [hl.1, hl.2]; rfl
            refine Exists.intro k (Exists.intro (Nat.lt_succ_self k) (Exists.intro q (Exists.intro a
              (And.intro hx (And.intro (by omega) (And.intro ?_ ?_))))))
            . intro j hj hne; cases hprev j (by omega) with | intro aj haj => exact Exists.intro aj haj.1
            . intro j hj; rw [hmvEq]
              by_cases hjk : j = k
              . subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl, hy, hc1, hc2]
              . rw [ite_eq_right hjk, ite_eq_right hjk]
                cases hprev j (by omega) with | intro aj haj => rw [haj.1, haj.2]; rfl
          . rw [ite_eq_right hcond]; trivial
        | cell b =>
          dsimp only [stepPass]
          by_cases hcond : ((M.effTrans q a).move = .right && b = (M.effTrans q a).writeSym) = true
          . rw [ite_eq_left hcond]; dsimp only [PassPrefixSound]
            have hc1 : (M.effTrans q a).move = .right :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
            have hc2 : b = (M.effTrans q a).writeSym :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
            refine Exists.intro (Nat.zero_lt_succ k) (And.intro (fun j hj => hprev j (by omega)) ?_)
            have hsub : Fin.mk (k + 1 - 1) (by omega : k + 1 - 1 < S) = Fin.mk k hk := Fin.ext (Nat.add_sub_cancel k 1)
            exact Exists.intro q (Exists.intro a
              (And.intro (by rw [hsub]; exact hx) (And.intro hc1 (And.intro rfl (by rw [hsub, hy, hc2])))))
          . rw [ite_eq_right hcond]; trivial
    . rename_i qExp; rw [hst] at hprev; dsimp only [PassPrefixSound] at hprev
      cases hx : w1 (Fin.mk k hk) with
      | cell _ => dsimp only [stepPass]; trivial
      | head q a =>
        cases hy : w2 (Fin.mk k hk) with
        | head _ _ => dsimp only [stepPass]; trivial
        | cell b =>
          dsimp only [stepPass]
          by_cases hcond : ((M.effTrans q a).move = .left && (M.effTrans q a).nextState = qExp &&
              b = (M.effTrans q a).writeSym) = true
          . rw [ite_eq_left hcond]; dsimp only [PassPrefixSound]
            have h1 := (Bool.and_eq_true _ _).mp hcond
            have h2 := (Bool.and_eq_true _ _).mp h1.1
            have hmv : (M.effTrans q a).move = .left := of_decide_eq_true h2.1
            have hqE : (M.effTrans q a).nextState = qExp := of_decide_eq_true h2.2
            have hbE : b = (M.effTrans q a).writeSym := of_decide_eq_true h1.2
            have hmvEq : applyMove k (M.effTrans q a).move = k - 1 := by rw [hmv]; rfl
            cases hprev with | intro hkPos hprev =>
            cases hprev.2 with | intro aPrev haPrev =>
            refine Exists.intro k (Exists.intro (Nat.lt_succ_self k) (Exists.intro q (Exists.intro a
              (And.intro hx (And.intro (by omega) (And.intro ?_ ?_))))))
            . intro j hj hne
              by_cases hjp : j = k - 1
              . subst hjp; exact Exists.intro aPrev haPrev.1
              . cases hprev.1 j (by omega) with | intro aj haj => exact Exists.intro aj haj.1
            . intro j hj; rw [hmvEq]
              by_cases hjk : j = k
              . subst hjk
                have hneP : Not (j = j - 1) := by omega
                rw [ite_eq_left rfl, ite_eq_right hneP, hy, hbE]
              . rw [ite_eq_right hjk]; by_cases hjp : j = k - 1
                . subst hjp; rw [ite_eq_left rfl, haPrev.1, haPrev.2, hqE]; rfl
                . rw [ite_eq_right hjp]
                  cases hprev.1 j (by omega) with | intro aj haj => rw [haj.1, haj.2]; rfl
          . rw [ite_eq_right hcond]; trivial
    . rename_i qExp; rw [hst] at hprev; dsimp only [PassPrefixSound] at hprev
      cases hx : w1 (Fin.mk k hk) with
      | head _ _ => dsimp only [stepPass]; trivial
      | cell a =>
        cases hy : w2 (Fin.mk k hk) with
        | cell _ => dsimp only [stepPass]; trivial
        | head q' b =>
          dsimp only [stepPass]
          by_cases hcond : (q' = qExp && a = b) = true
          . rw [ite_eq_left hcond]; dsimp only [PassPrefixSound]
            have hqE : q' = qExp := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
            have hab : a = b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
            cases hprev with | intro hkPos hprev =>
            cases hprev.2 with | intro qP hqP => cases hqP with | intro aP haP =>
            have hmvEq : applyMove (k - 1) (M.effTrans qP aP).move = k := by
              rw [haP.2.1]; dsimp only [applyMove]; omega
            refine Exists.intro (k - 1) (Exists.intro (by omega) (Exists.intro qP (Exists.intro aP
              (And.intro haP.1 (And.intro (by omega) (And.intro ?_ ?_))))))
            . intro j hj hne
              by_cases hjk : j = k
              . subst hjk; exact Exists.intro a hx
              . cases hprev.1 j (by omega) with | intro aj haj => exact Exists.intro aj haj.1
            . intro j hj; rw [hmvEq]
              by_cases hjk : j = k
              . subst hjk
                have hneP : Not (j = j - 1) := by omega
                rw [ite_eq_right hneP, ite_eq_left rfl, hx, hy, hqE, <- haP.2.2.1, hab]; rfl
              . rw [ite_eq_right hjk]; by_cases hjp : j = k - 1
                . subst hjp; rw [ite_eq_left rfl, haP.2.2.2]
                . rw [ite_eq_right hjp]
                  cases hprev.1 j (by omega) with | intro aj haj => rw [haj.1, haj.2]; rfl
          . rw [ite_eq_right hcond]; trivial
    . rw [hst] at hprev; dsimp only [PassPrefixSound] at hprev
      cases hx : w1 (Fin.mk k hk) with
      | head _ _ => dsimp only [stepPass]; trivial
      | cell a =>
        cases hy : w2 (Fin.mk k hk) with
        | head _ _ => dsimp only [stepPass]; trivial
        | cell b =>
          dsimp only [stepPass]; by_cases hab : a = b
          . rw [ite_eq_left hab]; dsimp only [PassPrefixSound]
            cases hprev with | intro h hh => cases hh with | intro hhk hq =>
            cases hq with | intro q ha => cases ha with | intro a0 hspec =>
            refine Exists.intro h (Exists.intro (Nat.lt_succ_of_lt hhk) (Exists.intro q (Exists.intro a0
              (And.intro hspec.1 (And.intro (Nat.lt_succ_of_lt hspec.2.1) (And.intro ?_ ?_))))))
            . intro j hj hne; by_cases hjk : j = k
              . subst hjk; exact Exists.intro a hx
              . exact hspec.2.2.1 j (by omega) hne
            . intro j hj; by_cases hjk : j = k
              . subst hjk
                have hneh : Not (j = h) := by omega
                have hnem : Not (j = applyMove h (M.effTrans q a0).move) := by omega
                rw [ite_eq_right hneh, ite_eq_right hnem, hx, hy, hab]; rfl
              . exact hspec.2.2.2 j (by omega)
          . rw [ite_eq_right hab]; trivial
    . dsimp only [stepPass]; trivial

private theorem runPassPrefix_complete (M : DetTM) {S : Nat}
    (c1 : TMCfg M.numStates M.alphaSize) (_h1 : c1.head < S) (_h2 : (M.step c1).head < S) :
    forall (k : Nat) (hk : k <= S),
      let t := M.effTrans c1.state (c1.tape c1.head)
      let h' := applyMove c1.head t.move
      runPassPrefix M S (encCfg S c1) (encCfg S (M.step c1)) k hk =
        if k <= c1.head /\ k <= h' then .beforeHead
        else if h' < k /\ k <= c1.head then .sawLeftIncoming t.nextState
        else if c1.head < k /\ k <= h' then .sawRightOutgoing t.nextState
        else .afterHead := by
  let t := M.effTrans c1.state (c1.tape c1.head)
  let h' := applyMove c1.head t.move
  have hstep := M.step_eq_effTrans c1
  intro k; induction k with
  | zero =>
    intro _; dsimp only [runPassPrefix]
    exact (ite_eq_left (And.intro (Nat.zero_le _) (Nat.zero_le _))).symm
  | succ k ih =>
    intro hk; dsimp only [runPassPrefix]; rw [ih (Nat.le_of_succ_le hk)]
    have hcell1 : forall i (hi : i < S), Not (i = c1.head) ->
        encCfg S c1 (Fin.mk i hi) = .cell (c1.tape i) := fun i hi hne => by
      dsimp only [encCfg]; exact ite_eq_right hne
    have hcell2 : forall i (hi : i < S), Not (i = h') -> Not (i = c1.head) ->
        encCfg S (M.step c1) (Fin.mk i hi) = .cell (c1.tape i) := fun i hi hne' hne => by
      rw [hstep]; dsimp only [encCfg]
      rw [ite_eq_right hne', writeTape_ne _ _ hne]
    by_cases hle1 : k <= c1.head /\ k <= h'
    . rw [ite_eq_left hle1]
      by_cases hlt1 : k + 1 <= c1.head /\ k + 1 <= h'
      . rw [ite_eq_left hlt1, hcell1 k hk (by omega), hcell2 k hk (by omega) (by omega)]
        dsimp only [stepPass]; exact ite_eq_left rfl
      . rw [ite_eq_right hlt1]
        by_cases hkh : k = c1.head
        . by_cases hkh' : k = h'
          . have hneA : Not (h' < k + 1 /\ k + 1 <= c1.head) := by omega
            have hneB : Not (c1.head < k + 1 /\ k + 1 <= h') := by omega
            rw [ite_eq_right hneA, ite_eq_right hneB]
            have hx : encCfg S c1 (Fin.mk k hk) = .head c1.state (c1.tape c1.head) := by
              dsimp only [encCfg]; rw [ite_eq_left hkh, hkh]
            have hy : encCfg S (M.step c1) (Fin.mk k hk) = .head t.nextState t.writeSym := by
              rw [hstep]; dsimp only [encCfg]; rw [ite_eq_left hkh', hkh, writeTape_self]
            rw [hx, hy]; dsimp only [stepPass]
            have hcond : (t.nextState = t.nextState && t.writeSym = t.writeSym &&
                (t.move = .stay || (decide (k = 0) && t.move = .left))) = true := by
              have hmv : t.move = .stay \/ (k = 0 /\ t.move = .left) := by
                cases hm : t.move
                . right; dsimp only [h'] at hkh'; rw [hm] at hkh'; dsimp only [applyMove] at hkh'
                  exact And.intro (by omega) rfl
                . left; rfl
                . dsimp only [h'] at hkh'; rw [hm] at hkh'; dsimp only [applyMove] at hkh'; omega
              cases hmv with
              | inl hs => simp only [hs, decide_true, Bool.true_and, Bool.true_or]
              | inr hl => simp only [hl.1, hl.2, decide_true, Bool.true_and, Bool.or_true]
            exact ite_eq_left hcond
          . have htm : t.move = .right /\ h' = k + 1 := by
              cases hm : t.move
              . dsimp only [h'] at hle1 hkh'; rw [hm] at hle1 hkh'; dsimp only [applyMove] at hle1 hkh'; omega
              . dsimp only [h'] at hkh'; rw [hm] at hkh'; dsimp only [applyMove] at hkh'; omega
              . dsimp only [h']; rw [hm]; dsimp only [applyMove]; exact And.intro rfl (by omega)
            have hneA : Not (h' < k + 1 /\ k + 1 <= c1.head) := by omega
            have hB : c1.head < k + 1 /\ k + 1 <= h' := by omega
            rw [ite_eq_right hneA, ite_eq_left hB]
            have hx : encCfg S c1 (Fin.mk k hk) = .head c1.state (c1.tape c1.head) := by
              dsimp only [encCfg]; rw [ite_eq_left hkh, hkh]
            have hy : encCfg S (M.step c1) (Fin.mk k hk) = .cell t.writeSym := by
              rw [hstep]; dsimp only [encCfg]; rw [ite_eq_right hkh', hkh, writeTape_self]
            rw [hx, hy]; dsimp only [stepPass]
            have hcond : (t.move = .right && t.writeSym = t.writeSym) = true := by
              simp only [htm.1, decide_true, Bool.true_and]
            exact ite_eq_left hcond
        . have htm : t.move = .left /\ h' = k /\ c1.head = k + 1 := by
            cases hm : t.move
            . dsimp only [h'] at hle1 hlt1; rw [hm] at hle1 hlt1; dsimp only [applyMove] at hle1 hlt1
              dsimp only [h']; rw [hm]; dsimp only [applyMove]
              exact And.intro rfl (And.intro (by omega) (by omega))
            . dsimp only [h'] at hle1 hlt1; rw [hm] at hle1 hlt1; dsimp only [applyMove] at hle1 hlt1; omega
            . dsimp only [h'] at hle1 hlt1; rw [hm] at hle1 hlt1; dsimp only [applyMove] at hle1 hlt1; omega
          have hA : h' < k + 1 /\ k + 1 <= c1.head := by omega
          rw [ite_eq_left hA, hcell1 k hk hkh]
          have hy : encCfg S (M.step c1) (Fin.mk k hk) = .head t.nextState (c1.tape k) := by
            rw [hstep]; dsimp only [encCfg]; rw [ite_eq_left htm.2.1.symm, writeTape_ne _ _ hkh]
          rw [hy]; dsimp only [stepPass]; exact ite_eq_left rfl
    . rw [ite_eq_right hle1]
      have hne0 : Not (k + 1 <= c1.head /\ k + 1 <= h') := by omega
      rw [ite_eq_right hne0]
      by_cases hLI : h' < k /\ k <= c1.head
      . rw [ite_eq_left hLI]
        have htm : t.move = .left /\ k = c1.head /\ h' = k - 1 := by
          cases hm : t.move
          . dsimp only [h'] at hLI; rw [hm] at hLI; dsimp only [applyMove] at hLI
            dsimp only [h']; rw [hm]; dsimp only [applyMove]
            exact And.intro rfl (And.intro (by omega) (by omega))
          . dsimp only [h'] at hLI; rw [hm] at hLI; dsimp only [applyMove] at hLI; omega
          . dsimp only [h'] at hLI; rw [hm] at hLI; dsimp only [applyMove] at hLI; omega
        have hneA : Not (h' < k + 1 /\ k + 1 <= c1.head) := by omega
        have hneB : Not (c1.head < k + 1 /\ k + 1 <= h') := by omega
        rw [ite_eq_right hneA, ite_eq_right hneB]
        have hx : encCfg S c1 (Fin.mk k hk) = .head c1.state (c1.tape c1.head) := by
          dsimp only [encCfg]; rw [ite_eq_left htm.2.1, htm.2.1]
        have hy : encCfg S (M.step c1) (Fin.mk k hk) = .cell t.writeSym := by
          rw [hstep]; dsimp only [encCfg]; rw [ite_eq_right (by omega : Not (k = h')), htm.2.1, writeTape_self]
        rw [hx, hy]; dsimp only [stepPass]
        have hcond : (t.move = .left && t.nextState = t.nextState && t.writeSym = t.writeSym) = true := by
          simp only [htm.1, decide_true, Bool.true_and]
        exact ite_eq_left hcond
      . rw [ite_eq_right hLI]
        by_cases hRO : c1.head < k /\ k <= h'
        . rw [ite_eq_left hRO]
          have htm : t.move = .right /\ k = h' /\ k = c1.head + 1 := by
            cases hm : t.move
            . dsimp only [h'] at hRO; rw [hm] at hRO; dsimp only [applyMove] at hRO; omega
            . dsimp only [h'] at hRO; rw [hm] at hRO; dsimp only [applyMove] at hRO; omega
            . dsimp only [h'] at hRO; rw [hm] at hRO; dsimp only [applyMove] at hRO
              dsimp only [h']; rw [hm]; dsimp only [applyMove]
              exact And.intro rfl (And.intro (by omega) (by omega))
          have hneA : Not (h' < k + 1 /\ k + 1 <= c1.head) := by omega
          have hneB : Not (c1.head < k + 1 /\ k + 1 <= h') := by omega
          rw [ite_eq_right hneA, ite_eq_right hneB]
          rw [hcell1 k hk (by omega)]
          have hy : encCfg S (M.step c1) (Fin.mk k hk) = .head t.nextState (c1.tape k) := by
            rw [hstep]; dsimp only [encCfg]
            rw [ite_eq_left htm.2.1, writeTape_ne _ _ (by omega : Not (k = c1.head))]
          rw [hy]; dsimp only [stepPass]
          have hcond : (t.nextState = t.nextState && c1.tape k = c1.tape k) = true := by
            simp only [decide_true, Bool.true_and]
          exact ite_eq_left hcond
        . rw [ite_eq_right hRO]
          have hgt : c1.head < k /\ h' < k := by omega
          have hneA : Not (h' < k + 1 /\ k + 1 <= c1.head) := by omega
          have hneB : Not (c1.head < k + 1 /\ k + 1 <= h') := by omega
          rw [ite_eq_right hneA, ite_eq_right hneB]
          rw [hcell1 k hk (by omega), hcell2 k hk (by omega) (by omega)]
          dsimp only [stepPass]; exact ite_eq_left rfl

/-- Exact characterization of the one-pass verifier: `runPass M S w1 w2 = .afterHead` iff
    `(w1, w2)` encodes a valid space-`S` single step of `DetTM` `M` (without assuming `ValidCfg w1`). -/
theorem runPass_eq_afterHead_iff (M : DetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym M.numStates M.alphaSize) :
    runPass M S w1 w2 = .afterHead <->
      exists c1 : TMCfg M.numStates M.alphaSize,
        c1.head < S /\ (M.step c1).head < S /\
        w1 = encCfg S c1 /\ w2 = encCfg S (M.step c1) := by
  constructor
  . intro ha
    have hs := runPassPrefix_sound M S w1 w2 S (Nat.le_refl S)
    dsimp only [runPass] at ha; rw [ha] at hs; dsimp only [PassPrefixSound] at hs
    cases hs with | intro h hh => cases hh with | intro hhS hq =>
    cases hq with | intro q hrest => cases hrest with | intro a hspec =>
    let c1 : TMCfg M.numStates M.alphaSize :=
      { state := q, head := h
        tape := fun i => if hi : i < S then (w1 (Fin.mk i hi)).sym else Fin.mk 0 (by have := M.hAlpha; omega) }
    have hcTapeH : c1.tape h = a := by
      dsimp only [c1]; rw [dite_left hhS, hspec.1]; rfl
    have hcStep : M.step c1 =
        let t := M.effTrans q a
        { state := t.nextState, head := applyMove h t.move, tape := writeTape c1.tape h t.writeSym } := by
      rw [M.step_eq_effTrans]; dsimp only [c1]; rw [<- hcTapeH]
    refine Exists.intro c1 (And.intro hhS (And.intro ?_ (And.intro ?_ ?_)))
    . rw [hcStep]; exact hspec.2.1
    . funext i; dsimp only [encCfg, c1]; by_cases hi : i.val = h
      . rw [ite_eq_left hi, dite_left i.isLt]
        have hiEq : i = Fin.mk h hhS := Fin.ext hi
        rw [hiEq, hspec.1]; rfl
      . rw [ite_eq_right hi, dite_left i.isLt]
        cases hspec.2.2.1 i.val i.isLt hi with | intro aj haj => rw [haj]; rfl
    . funext i; rw [hcStep]; dsimp only [encCfg]
      have h2i := hspec.2.2.2 i.val i.isLt
      rw [h2i]
      have hsym : (if i.val = h then (M.effTrans q a).writeSym else (w1 i).sym) =
          writeTape c1.tape h (M.effTrans q a).writeSym i.val := by
        by_cases hi : i.val = h
        . rw [ite_eq_left hi, hi, writeTape_self]
        . rw [ite_eq_right hi, writeTape_ne _ _ hi]; dsimp only [c1]; rw [dite_left i.isLt]
      rw [hsym]
  . intro hex; cases hex with | intro c1 hc1 =>
    rw [hc1.2.2.1, hc1.2.2.2]; dsimp only [runPass]
    rw [runPassPrefix_complete M c1 hc1.1 hc1.2.1 S (Nat.le_refl S)]
    have h2 : applyMove c1.head (M.effTrans c1.state (c1.tape c1.head)).move < S := by
      have := hc1.2.1; rw [M.step_eq_effTrans] at this; exact this
    have hne1 : Not (S <= c1.head /\ S <= applyMove c1.head (M.effTrans c1.state (c1.tape c1.head)).move) := by omega
    have hne2 : Not (applyMove c1.head (M.effTrans c1.state (c1.tape c1.head)).move < S /\ S <= c1.head) := by omega
    have hne3 : Not (c1.head < S /\ S <= applyMove c1.head (M.effTrans c1.state (c1.tape c1.head)).move) := by omega
    rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]

/-- Three-state automaton for one-pass verification of the accepting-to-sink transition. -/
inductive AcceptSinkState : Type where
  | beforeAccept
  | sawAccept
  | bad
  deriving DecidableEq

/-- One step of the accepting-to-sink verifier on cell pair `(x, y)`. -/
def stepAcceptSink (N : NondetTM) (st : AcceptSinkState)
    (x y : CfgSym N.numStates N.alphaSize) : AcceptSinkState :=
  if y = .cell (Fin.mk 0 (by have := N.hAlpha; omega)) then
    match st, x with
    | .beforeAccept, .cell _ => .beforeAccept
    | .beforeAccept, .head q _ => if q = N.accept then .sawAccept else .bad
    | .sawAccept, .cell _ => .sawAccept
    | _, _ => .bad
  else .bad

/-- Runs `stepAcceptSink` over prefix `0 .. k - 1` of `(w1, w2)`. -/
def runAcceptSinkPrefix (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) : (k : Nat) -> k <= S -> AcceptSinkState
  | 0, _ => .beforeAccept
  | k + 1, hk =>
    stepAcceptSink N (runAcceptSinkPrefix N S w1 w2 k (Nat.le_of_succ_le hk))
      (w1 (Fin.mk k hk)) (w2 (Fin.mk k hk))

/-- Runs `stepAcceptSink` across all `S` cells of `(w1, w2)`. -/
def runAcceptSink (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) : AcceptSinkState :=
  runAcceptSinkPrefix N S w1 w2 S (Nat.le_refl S)

private def AcceptSinkSound (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) (k : Nat) (hk : k <= S) :
    AcceptSinkState -> Prop
  | .beforeAccept =>
    forall j (hj : j < k),
      w2 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell (Fin.mk 0 (by have := N.hAlpha; omega)) /\
      exists a, w1 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell a
  | .sawAccept =>
    (forall j (hj : j < k),
      w2 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell (Fin.mk 0 (by have := N.hAlpha; omega))) /\
    exists h : Nat, exists hh : h < k, exists a,
      w1 (Fin.mk h (Nat.lt_of_lt_of_le hh hk)) = .head N.accept a /\
      forall j (hj : j < k), Not (j = h) ->
        exists aj, w1 (Fin.mk j (Nat.lt_of_lt_of_le hj hk)) = .cell aj
  | .bad => True

private theorem runAcceptSinkPrefix_sound (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) :
    forall (k : Nat) (hk : k <= S),
      AcceptSinkSound N S w1 w2 k hk (runAcceptSinkPrefix N S w1 w2 k hk) := by
  intro k; induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro hk; dsimp only [runAcceptSinkPrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    dsimp only [stepAcceptSink]
    by_cases hy0 : w2 (Fin.mk k hk) = .cell (Fin.mk 0 (by have := N.hAlpha; omega))
    . rw [ite_eq_left hy0]
      cases hst : runAcceptSinkPrefix N S w1 w2 k (Nat.le_of_succ_le hk)
      . rw [hst] at hprev; dsimp only [AcceptSinkSound] at hprev
        cases hx : w1 (Fin.mk k hk) with
        | cell a =>
          dsimp only [AcceptSinkSound]; intro j hj; by_cases hjk : j = k
          . subst hjk; exact And.intro hy0 (Exists.intro a hx)
          . exact hprev j (by omega)
        | head q a =>
          dsimp only []; by_cases hqa : q = N.accept
          . rw [ite_eq_left hqa]; dsimp only [AcceptSinkSound]
            refine And.intro (fun j hj => by
              by_cases hjk : j = k
              . subst hjk; exact hy0
              . exact (hprev j (by omega)).1) ?_
            refine Exists.intro k (Exists.intro (Nat.lt_succ_self k) (Exists.intro a
              (And.intro (by rw [hx, hqa]) (fun j hj hne => (hprev j (by omega)).2))))
          . rw [ite_eq_right hqa]; trivial
      . rw [hst] at hprev; dsimp only [AcceptSinkSound] at hprev
        cases hx : w1 (Fin.mk k hk) with
        | cell a =>
          dsimp only [AcceptSinkSound]
          cases hprev.2 with | intro h hh => cases hh with | intro hhk ha => cases ha with | intro a0 ha0 =>
          refine And.intro (fun j hj => by
            by_cases hjk : j = k
            . subst hjk; exact hy0
            . exact hprev.1 j (by omega)) ?_
          refine Exists.intro h (Exists.intro (Nat.lt_succ_of_lt hhk) (Exists.intro a0 (And.intro ha0.1 ?_)))
          intro j hj hne; by_cases hjk : j = k
          . subst hjk; exact Exists.intro a hx
          . exact ha0.2 j (by omega) hne
        | head _ _ => trivial
      . trivial
    . rw [ite_eq_right hy0]; trivial

private theorem runAcceptSinkPrefix_complete (N : NondetTM) {S : Nat}
    (c1 : TMCfg N.numStates N.alphaSize) (_h1 : c1.head < S) (hacc : c1.state = N.accept) :
    forall (k : Nat) (hk : k <= S),
      runAcceptSinkPrefix N S (encCfg S c1) (sinkCfg (by have := N.hAlpha; omega) S) k hk =
        if k <= c1.head then .beforeAccept else .sawAccept := by
  intro k; induction k with
  | zero => intro _; dsimp only [runAcceptSinkPrefix]; exact (ite_eq_left (Nat.zero_le _)).symm
  | succ k ih =>
    intro hk; dsimp only [runAcceptSinkPrefix]; rw [ih (Nat.le_of_succ_le hk)]
    dsimp only [stepAcceptSink, sinkCfg]; rw [ite_eq_left rfl]
    by_cases hle : k <= c1.head
    . rw [ite_eq_left hle]
      by_cases hlt : k + 1 <= c1.head
      . rw [ite_eq_left hlt]
        have hx : encCfg S c1 (Fin.mk k hk) = .cell (c1.tape k) := by
          dsimp only [encCfg]; exact ite_eq_right (by omega)
        rw [hx]
      . rw [ite_eq_right hlt]
        have hkh : k = c1.head := by omega
        have hx : encCfg S c1 (Fin.mk k hk) = .head c1.state (c1.tape c1.head) := by
          dsimp only [encCfg]; rw [ite_eq_left hkh, hkh]
        rw [hx]; exact ite_eq_left hacc
    . rw [ite_eq_right hle, ite_eq_right (by omega : Not (k + 1 <= c1.head))]
      have hx : encCfg S c1 (Fin.mk k hk) = .cell (c1.tape k) := by
        dsimp only [encCfg]; exact ite_eq_right (by omega)
      rw [hx]

/-- Exact characterization of `runAcceptSink`: accepts iff `w1` is a valid accepting space-`S`
    configuration and `w2 = sinkCfg`. -/
theorem runAcceptSink_eq_sawAccept_iff (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) :
    runAcceptSink N S w1 w2 = .sawAccept <->
      (w2 = sinkCfg (by have := N.hAlpha; omega) S /\
       exists c1 : TMCfg N.numStates N.alphaSize,
         c1.head < S /\ c1.state = N.accept /\ w1 = encCfg S c1) := by
  constructor
  . intro hs
    have hsp := runAcceptSinkPrefix_sound N S w1 w2 S (Nat.le_refl S)
    dsimp only [runAcceptSink] at hs; rw [hs] at hsp; dsimp only [AcceptSinkSound] at hsp
    cases hsp.2 with | intro h hh => cases hh with | intro hhS ha => cases ha with | intro a ha =>
    refine And.intro (funext (fun i => hsp.1 i.val i.isLt)) ?_
    let c1 : TMCfg N.numStates N.alphaSize :=
      { state := N.accept, head := h
        tape := fun i => if hi : i < S then (w1 (Fin.mk i hi)).sym else Fin.mk 0 (by have := N.hAlpha; omega) }
    refine Exists.intro c1 (And.intro hhS (And.intro rfl ?_))
    funext i; dsimp only [encCfg, c1]; by_cases hi : i.val = h
    . rw [ite_eq_left hi, dite_left i.isLt]
      have hiEq : i = Fin.mk h hhS := Fin.ext hi
      rw [hiEq, ha.1]; rfl
    . rw [ite_eq_right hi, dite_left i.isLt]
      cases ha.2 i.val i.isLt hi with | intro aj haj => rw [haj]; rfl
  . intro h; cases h.2 with | intro c1 hc1 =>
    rw [h.1, hc1.2.2]; dsimp only [runAcceptSink]
    rw [runAcceptSinkPrefix_complete N c1 hc1.1 hc1.2.1 S (Nat.le_refl S)]
    exact ite_eq_right (by have := hc1.1; omega)

/-- Reflexive one-step Savitch graph edge relation on length-`S` configuration words:
    reflexive self-loops, space-`S` nondeterministic transitions of `N`, and transitions from
    any valid accepting space-`S` configuration into the unique sink word `sinkCfg`. -/
def SavitchStep (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) : Prop :=
  w1 = w2 \/
  (exists b : Bool, exists c1 : TMCfg N.numStates N.alphaSize,
    c1.head < S /\ (N.step b c1).head < S /\
    w1 = encCfg S c1 /\ w2 = encCfg S (N.step b c1)) \/
  (w2 = sinkCfg (by have := N.hAlpha; omega) S /\
   exists c1 : TMCfg N.numStates N.alphaSize,
     c1.head < S /\ c1.state = N.accept /\ w1 = encCfg S c1)

/-- Reduces `SavitchStep N S` to equality plus the three one-pass finite-state checkers. -/
theorem savitchStep_iff_passes (N : NondetTM) (S : Nat)
    (w1 w2 : Fin S -> CfgSym N.numStates N.alphaSize) :
    SavitchStep N S w1 w2 <->
      w1 = w2 \/
      runPass (N.branch false) S w1 w2 = .afterHead \/
      runPass (N.branch true) S w1 w2 = .afterHead \/
      runAcceptSink N S w1 w2 = .sawAccept := by
  dsimp only [SavitchStep]
  rw [runPass_eq_afterHead_iff (N.branch false) S w1 w2,
      runPass_eq_afterHead_iff (N.branch true) S w1 w2,
      runAcceptSink_eq_sawAccept_iff N S w1 w2]
  constructor
  . intro h; cases h with
    | inl heq => exact Or.inl heq
    | inr hrest => cases hrest with
      | inl hstep =>
        cases hstep with | intro b hb =>
          cases b with
          | false => exact Or.inr (Or.inl hb)
          | true => exact Or.inr (Or.inr (Or.inl hb))
      | inr hacc => exact Or.inr (Or.inr (Or.inr hacc))
  . intro h; cases h with
    | inl heq => exact Or.inl heq
    | inr hrest => cases hrest with
      | inl hf => exact Or.inr (Or.inl (Exists.intro false hf))
      | inr hrest2 => cases hrest2 with
        | inl ht => exact Or.inr (Or.inl (Exists.intro true ht))
        | inr hacc => exact Or.inr (Or.inr hacc)

/-- Predicate stating that `f : Nat -> Fin alpha` stores the length-`S` configuration word `w`
    as base-`cfgAlpha Q A` digits `1 + (w i).toFin.val` terminated by blank `0` at cell `S`. -/
def BaseCfgTape {Q A alpha S : Nat} (f : Nat -> Fin alpha) (w : Fin S -> CfgSym Q A) : Prop :=
  IsBaseNum (cfgAlpha Q A) f S /\ forall i : Fin S, (f i.val).val = 1 + (w i).toFin.val

/-- Decodes a base-`cfgAlpha Q A` tape back into a length-`S` configuration word. -/
def decTapeCfg (Q A : Nat) (hA : 0 < A) {alpha : Nat} (S : Nat) (f : Nat -> Fin alpha) :
    Fin S -> CfgSym Q A :=
  fun i =>
    if h : 1 <= (f i.val).val /\ (f i.val).val <= cfgAlpha Q A then
      CfgSym.ofFin hA (Fin.mk ((f i.val).val - 1) (by omega))
    else .cell (Fin.mk 0 hA)

/-- Any valid base-`cfgAlpha Q A` tape of width `S` satisfies `BaseCfgTape` for its decoded word. -/
theorem baseCfgTape_decTapeCfg {Q A alpha S : Nat} (hA : 0 < A) {f : Nat -> Fin alpha}
    (hnum : IsBaseNum (cfgAlpha Q A) f S) :
    BaseCfgTape f (decTapeCfg Q A hA S f) := by
  refine And.intro hnum (fun i => ?_)
  have hi := hnum.1 i.val i.isLt; rw [Nat.zero_add] at hi
  dsimp only [decTapeCfg]; rw [dite_left hi, CfgSym.toFin_ofFin hA]; dsimp only []; omega

/-- Two configuration words encoded on the same tape must be equal. -/
theorem baseCfgTape_unique {Q A alpha S : Nat} (hA : 0 < A) {f : Nat -> Fin alpha}
    {w1 w2 : Fin S -> CfgSym Q A} (h1 : BaseCfgTape f w1) (h2 : BaseCfgTape f w2) :
    w1 = w2 := by
  funext i
  have heq : (w1 i).toFin = (w2 i).toFin := Fin.ext (by
    have e1 := h1.2 i; have e2 := h2.2 i; omega)
  have hinv := congrArg (CfgSym.ofFin hA) heq
  rw [CfgSym.ofFin_toFin hA, CfgSym.ofFin_toFin hA] at hinv; exact hinv

/-- Pointwise agreement on cells `0 .. S - 1` of two `BaseCfgTape` tapes matches word equality. -/
theorem baseCfgTape_eq_iff {Q A alpha S : Nat} (hA : 0 < A) {f1 f2 : Nat -> Fin alpha}
    {w1 w2 : Fin S -> CfgSym Q A} (h1 : BaseCfgTape f1 w1) (h2 : BaseCfgTape f2 w2) :
    (forall i : Nat, i < S -> f1 i = f2 i) <-> w1 = w2 := by
  constructor
  . intro hall; funext i
    have hfi : (f1 i.val).val = (f2 i.val).val := congrArg Fin.val (hall i.val i.isLt)
    have e1 := h1.2 i; have e2 := h2.2 i
    have htf : (w1 i).toFin = (w2 i).toFin := Fin.ext (by omega)
    have hinv := congrArg (CfgSym.ofFin hA) htf
    rw [CfgSym.ofFin_toFin hA, CfgSym.ofFin_toFin hA] at hinv; exact hinv
  . intro heq i hi; subst heq; apply Fin.ext
    have e1 := h1.2 (Fin.mk i hi); have e2 := h2.2 (Fin.mk i hi)
    dsimp only [] at e1 e2; omega

/-- `writeBaseZero` produces a `BaseCfgTape` encoding `sinkCfg`. -/
theorem baseCfgTape_writeBaseZero {Q A alpha S : Nat} (hA3 : 3 <= A) (hAlpha : 3 <= alpha)
    (f : Nat -> Fin alpha) :
    let f' := fun i => if i < S then Fin.mk 1 (by omega)
      else if i = S then Fin.mk 0 (by omega) else f i
    BaseCfgTape f' (sinkCfg (Q := Q) (Nat.lt_of_lt_of_le (by decide : 0 < 3) hA3) S) := by
  have hC : 1 <= cfgAlpha Q A := by
    dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; omega
  refine And.intro (isBaseNum_writeBaseZero hAlpha hC f).1 (fun i => ?_)
  dsimp only [sinkCfg, CfgSym.toFin]; rw [ite_eq_left i.isLt]

private theorem cfgAlpha_ge_three {Q A : Nat} (hA : 3 <= A) : 3 <= cfgAlpha Q A := by
  dsimp only [cfgAlpha]; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem two_mul_add_three_le_cfgAlpha {Q A : Nat} (hA : 3 <= A) :
    2 * Q + 3 <= cfgAlpha Q A := by
  dsimp only [cfgAlpha]
  have hm : (Q + 1) * 3 <= (Q + 1) * A := Nat.mul_le_mul_left (Q + 1) hA
  omega

/-- Encodes `PassState Q` as a tape symbol in `Fin alpha` (requiring `cfgAlpha Q A + 1 <= alpha`). -/
def encPass {Q A alpha : Nat} (hA : 3 <= A) (hAlpha : cfgAlpha Q A + 1 <= alpha) :
    PassState Q -> Fin alpha
  | .beforeHead => Fin.mk 0 (by have := cfgAlpha_ge_three (Q := Q) hA; omega)
  | .afterHead => Fin.mk 1 (by have := cfgAlpha_ge_three (Q := Q) hA; omega)
  | .bad => Fin.mk 2 (by have := cfgAlpha_ge_three (Q := Q) hA; omega)
  | .sawLeftIncoming q =>
    Fin.mk (3 + q.val) (by
      have := two_mul_add_three_le_cfgAlpha (Q := Q) hA; have := q.isLt; omega)
  | .sawRightOutgoing q =>
    Fin.mk (3 + Q + q.val) (by
      have := two_mul_add_three_le_cfgAlpha (Q := Q) hA; have := q.isLt; omega)

/-- Decodes a tape symbol in `Fin alpha` back into `PassState Q`. -/
def decPass {Q alpha : Nat} (v : Fin alpha) : PassState Q :=
  if v.val = 0 then .beforeHead
  else if v.val = 1 then .afterHead
  else if v.val = 2 then .bad
  else if h1 : 3 <= v.val /\ v.val < 3 + Q then
    .sawLeftIncoming (Fin.mk (v.val - 3) (by omega))
  else if h2 : 3 + Q <= v.val /\ v.val < 3 + 2 * Q then
    .sawRightOutgoing (Fin.mk (v.val - (3 + Q)) (by omega))
  else .bad

/-- `decPass` is a left inverse of `encPass`. -/
theorem decPass_encPass {Q A alpha : Nat} (hA : 3 <= A) (hAlpha : cfgAlpha Q A + 1 <= alpha)
    (s : PassState Q) : decPass (Q := Q) (encPass hA hAlpha s) = s := by
  cases s with
  | beforeHead => rfl
  | afterHead => rfl
  | bad => rfl
  | sawLeftIncoming q =>
    dsimp only [encPass, decPass]
    have hq := q.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_left (by omega : 3 <= 3 + q.val /\ 3 + q.val < 3 + Q)]
    congr 1; apply Fin.ext; dsimp only []; omega
  | sawRightOutgoing q =>
    dsimp only [encPass, decPass]
    have hq := q.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dite_right (by omega : Not (3 <= 3 + Q + q.val /\ 3 + Q + q.val < 3 + Q)),
      dite_left (by omega : 3 + Q <= 3 + Q + q.val /\ 3 + Q + q.val < 3 + 2 * Q)]
    congr 1; apply Fin.ext; dsimp only []; omega

/-- Encodes `AcceptSinkState` as a tape symbol in `Fin alpha`. -/
def encAcceptSink {alpha : Nat} (hA : 3 <= alpha) : AcceptSinkState -> Fin alpha
  | .beforeAccept => Fin.mk 0 (by omega)
  | .sawAccept => Fin.mk 1 (by omega)
  | .bad => Fin.mk 2 (by omega)

/-- Decodes a tape symbol in `Fin alpha` into `AcceptSinkState`. -/
def decAcceptSink {alpha : Nat} (v : Fin alpha) : AcceptSinkState :=
  if v.val = 0 then .beforeAccept else if v.val = 1 then .sawAccept else .bad

/-- `decAcceptSink` is a left inverse of `encAcceptSink`. -/
theorem decAcceptSink_encAcceptSink {alpha : Nat} (hA : 3 <= alpha) (s : AcceptSinkState) :
    decAcceptSink (encAcceptSink hA s) = s := by
  cases s <;> rfl

/-- Generic one-pass finite-state fold over aligned pairs `(t1[i], t2[i])` for `i < n` guided by
    unary `tLim`, storing `boolSym hA (finalState = sAcc)` in `tRes` and rewinding `t1`, `t2`. -/
def scanPairProg {k alpha : Nat} (hA : 3 <= alpha)
    (s0 sAcc : Fin alpha) (stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha)
    (tLim t1 t2 tSt tRes : Fin k) : MProg k alpha :=
  let stepCell (isFirst : Bool) : MProg k alpha :=
    .branchSym t1 (fun a1 =>
      .branchSym t2 (fun a2 => mapCell tSt (fun s => stepFn isFirst s a1 a2)))
  .seq (.write tSt s0)
    (.seq (forUnary tLim
      (.seq (.condStart tLim (stepCell true) (stepCell false))
            (.seq (.move t1 .right) (.move t2 .right))))
      (.seq (.cond tSt (fun s => decide (s = sAcc))
              (.write tRes (boolSym hA true))
              (.write tRes (boolSym hA false)))
            (.seq (rewind t1) (rewind t2))))

/-- `scanPairProg` is deterministic. -/
theorem scanPairProg_isDet {k alpha : Nat} (hA : 3 <= alpha)
    (s0 sAcc : Fin alpha) (stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha)
    (tLim t1 t2 tSt tRes : Fin k) :
    (scanPairProg hA s0 sAcc stepFn tLim t1 t2 tSt tRes).isDet = true := by
  have hcell : forall b, ((List.finRange alpha).all (fun a1 =>
      (List.finRange alpha).all (fun a2 => (mapCell tSt (fun s => stepFn b s a1 a2)).isDet))) = true := by
    intro b; rw [List.all_eq_true]; intro a1 _; rw [List.all_eq_true]; intro a2 _; rfl
  have hbody : (MProg.seq (.condStart tLim
      (.branchSym t1 (fun a1 => .branchSym t2 (fun a2 => mapCell tSt (fun s => stepFn true s a1 a2))))
      (.branchSym t1 (fun a1 => .branchSym t2 (fun a2 => mapCell tSt (fun s => stepFn false s a1 a2)))))
      (.seq (.move t1 .right) (.move t2 .right))).isDet = true := by
    dsimp only [MProg.isDet, MProg.move]; rw [hcell true, hcell false]; rfl
  dsimp only [scanPairProg]; dsimp only [MProg.isDet, MProg.write]
  rw [forUnary_isDet hbody, MProg.cond_isDet rfl rfl, rewind_isDet, rewind_isDet]; rfl

private def scanPairFold {alpha : Nat} (s0 : Fin alpha)
    (stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha)
    (f1 f2 : Nat -> Fin alpha) : Nat -> Fin alpha
  | 0 => s0
  | i + 1 => stepFn (decide (i = 0)) (scanPairFold s0 stepFn f1 f2 i) (f1 i) (f2 i)

/-- Big-step specification of `scanPairProg`. -/
theorem scanPairProg_eval {k alpha S n : Nat} (hA : 3 <= alpha)
    (s0 sAcc : Fin alpha) (stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha)
    {tLim t1 t2 tSt tRes : Fin k} {st : MState k alpha}
    (hL1 : Not (tLim = t1)) (hL2 : Not (tLim = t2)) (hLS : Not (tLim = tSt)) (hLR : Not (tLim = tRes))
    (h12 : Not (t1 = t2)) (h1S : Not (t1 = tSt)) (h1R : Not (t1 = tRes))
    (h2S : Not (t2 = tSt)) (h2R : Not (t2 = tRes)) (hSR : Not (tSt = tRes))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) :
    let sFin := scanPairFold s0 stepFn (st.tapes t1) (st.tapes t2) n
    EvalMProg S (scanPairProg hA s0 sAcc stepFn tLim t1 t2 tSt tRes) st
      ((st.write tSt sFin).write tRes (boolSym hA (decide (sFin = sAcc)))) := by
  let fold := scanPairFold s0 stepFn (st.tapes t1) (st.tapes t2)
  let inv (i : Nat) : MState k alpha := (((st.write tSt (fold i)).setHead tLim i).setHead t1 i).setHead t2 i
  have hinv0 : inv 0 = st.write tSt s0 := by
    dsimp only [inv, fold, scanPairFold]
    have h1 : (st.write tSt s0).setHead tLim 0 = st.write tSt s0 := by
      have : (st.write tSt s0).heads tLim = 0 := hhL
      rw [<- this, MState.setHead_same]
    have h2 : (st.write tSt s0).setHead t1 0 = st.write tSt s0 := by
      have : (st.write tSt s0).heads t1 = 0 := hh1
      rw [<- this, MState.setHead_same]
    have h3 : (st.write tSt s0).setHead t2 0 = st.write tSt s0 := by
      have : (st.write tSt s0).heads t2 = 0 := hh2
      rw [<- this, MState.setHead_same]
    rw [h1, h2, h3]
  have hinit : EvalMProg S (.write tSt s0) st (inv 0) := by rw [hinv0]; exact EvalMProg.write hsp
  let stepCell (isFirst : Bool) : MProg k alpha :=
    .branchSym t1 (fun a1 => .branchSym t2 (fun a2 => mapCell tSt (fun s => stepFn isFirst s a1 a2)))
  have hfor : EvalMProg S (forUnary tLim
      (.seq (.condStart tLim (stepCell true) (stepCell false))
        (.seq (.move t1 .right) (.move t2 .right)))) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (evalMProg_inSpace hinit).2
      (by dsimp only [inv, MState.setHead]; rw [ite_eq_right hL2, ite_eq_right hL1, ite_eq_left rfl])
      hn (by dsimp only [inv, MState.setHead, MState.write]; rw [ite_eq_right hLS]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hr1 : (inv i).read t1 = st.tapes t1 i := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1S]
    have hr2 : (inv i).read t2 = st.tapes t2 i := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2S]
    have hrS : (inv i).read tSt = fold i := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_left rfl, ite_eq_right (fun h => h2S h.symm), ite_eq_right (fun h => h1S h.symm),
        ite_eq_right (fun h => hLS h.symm), writeTape_self]
    have hstepEval : EvalMProg S (.condStart tLim (stepCell true) (stepCell false)) (inv i)
        ((inv i).write tSt (fold (i + 1))) := by
      by_cases hi0 : i = 0
      . refine EvalMProg.condStartZero hspi (by rw [hhdi, hi0])
          (EvalMProg.branchSym hspi (EvalMProg.branchSym hspi ?_))
        have hm := mapCell_eval (t := tSt) (f := fun s => stepFn true s ((inv i).read t1) ((inv i).read t2)) hspi
        have hEq : stepFn true ((inv i).read tSt) ((inv i).read t1) ((inv i).read t2) = fold (i + 1) := by
          rw [hrS, hr1, hr2]; dsimp only [fold, scanPairFold]; rw [decide_eq_true hi0]
        rw [hEq] at hm; exact hm
      . refine EvalMProg.condStartPos hspi (by rw [hhdi]; exact hi0)
          (EvalMProg.branchSym hspi (EvalMProg.branchSym hspi ?_))
        have hm := mapCell_eval (t := tSt) (f := fun s => stepFn false s ((inv i).read t1) ((inv i).read t2)) hspi
        have hEq : stepFn false ((inv i).read tSt) ((inv i).read t1) ((inv i).read t2) = fold (i + 1) := by
          rw [hrS, hr1, hr2]; dsimp only [fold, scanPairFold]; rw [decide_eq_false hi0]
        rw [hEq] at hm; exact hm
    have hwrEq : (inv i).write tSt (fold (i + 1)) =
        (((st.write tSt (fold (i + 1))).setHead tLim i).setHead t1 i).setHead t2 i := by
      dsimp only [inv, MState.write, MState.setHead]; congr 1; funext t'
      by_cases hs : t' = tSt
      . subst hs; simp only [ite_true]
        rw [ite_eq_right (fun h => h2S h.symm), ite_eq_right (fun h => h1S h.symm),
          ite_eq_right (fun h => hLS h.symm)]
        funext j; by_cases hj : j = st.heads t'
        . rw [hj, writeTape_self, writeTape_self]
        . rw [writeTape_ne _ _ hj, writeTape_ne _ _ hj, writeTape_ne _ _ hj]
      . simp only [ite_eq_right hs]
    rw [hwrEq] at hstepEval
    have hspM := (evalMProg_inSpace hstepEval).2
    have hm1 := EvalMProg.move (t := t1) (mv := .right) hspM (by
      dsimp only [MState.setHead, applyMove]; rw [ite_eq_right h12, ite_eq_left rfl]; omega)
    have hm2 := EvalMProg.move (t := t2) (mv := .right) (evalMProg_inSpace hm1).2 (by
      dsimp only [MState.move, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => h12 h.symm), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hstepEval (EvalMProg.seq hm1 hm2))
      (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.setHead]
      rw [ite_eq_right hL2, ite_eq_right hL1, ite_eq_right hL2, ite_eq_right hL1, ite_eq_left rfl]
    . dsimp only [MState.move, inv, MState.setHead, MState.write]; rw [ite_eq_right hLS, ite_eq_right hLS]
    . dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
      by_cases hl : t' = tLim
      . subst hl; simp only [ite_true, ite_eq_right hL1, ite_eq_right hL2]
      . by_cases h1 : t' = t1
        . subst h1; simp only [ite_true, ite_eq_right hl, ite_eq_right h12]
        . by_cases h2 : t' = t2
          . subst h2; simp only [ite_true, ite_eq_right hl, ite_eq_right h1]
          . simp only [ite_eq_right hl, ite_eq_right h1, ite_eq_right h2]
  have hspF := (evalMProg_inSpace hfor).2
  have hreadF : ((inv n).setHead tLim 0).read tSt = fold n := by
    dsimp only [MState.read, inv, MState.setHead, MState.write]
    rw [ite_eq_left rfl, ite_eq_right (fun h => hLS h.symm), ite_eq_right (fun h => h2S h.symm),
      ite_eq_right (fun h => h1S h.symm), ite_eq_right (fun h => hLS h.symm), writeTape_self]
  have hcond : EvalMProg S (.cond tSt (fun s => decide (s = sAcc))
      (.write tRes (boolSym hA true)) (.write tRes (boolSym hA false)))
      ((inv n).setHead tLim 0)
      (((inv n).setHead tLim 0).write tRes (boolSym hA (decide (fold n = sAcc)))) := by
    by_cases hacc : fold n = sAcc
    . rw [decide_eq_true hacc]
      exact EvalMProg.condTrue hspF (by rw [hreadF]; exact decide_eq_true hacc) (EvalMProg.write hspF)
    . rw [decide_eq_false hacc]
      exact EvalMProg.condFalse hspF (by rw [hreadF]; exact decide_eq_false hacc) (EvalMProg.write hspF)
  have hrw1 := rewind_eval (t := t1) (evalMProg_inSpace hcond).2
  have hrw2 := rewind_eval (t := t2) (evalMProg_inSpace hrw1).2
  have hend : (((((inv n).setHead tLim 0).write tRes (boolSym hA (decide (fold n = sAcc)))).setHead
      t1 0).setHead t2 0) = (st.write tSt (fold n)).write tRes (boolSym hA (decide (fold n = sAcc))) := by
    dsimp only [inv, MState.setHead, MState.write]; congr 1
    . funext t'
      by_cases h2 : t' = t2
      . subst h2; rw [ite_eq_left rfl]; exact hh2.symm
      . by_cases h1 : t' = t1
        . subst h1; rw [ite_eq_right h2, ite_eq_left rfl]; exact hh1.symm
        . by_cases hl : t' = tLim
          . subst hl; rw [ite_eq_right h2, ite_eq_right h1, ite_eq_left rfl]; exact hhL.symm
          . simp only [ite_eq_right h2, ite_eq_right h1, ite_eq_right hl]
    . funext t'; by_cases hr : t' = tRes
      . subst hr; simp only [ite_true]
        rw [ite_eq_right (fun h => hSR h.symm), ite_eq_right (fun h => hLR h.symm),
          ite_eq_right (fun h => h2R h.symm), ite_eq_right (fun h => h1R h.symm),
          ite_eq_right (fun h => hLR h.symm)]
      . simp only [ite_eq_right hr]
  rw [hend] at hrw2
  exact EvalMProg.seq hinit (EvalMProg.seq hfor (EvalMProg.seq hcond (EvalMProg.seq hrw1 hrw2)))

/-- Deterministic one-pass `MProg` checking whether `BaseCfgTape` encodings on `t1` and `t2`
    satisfy `runPass M S w1 w2 = .afterHead`, storing the result in `tRes`. -/
def checkDetStepProg {k alpha : Nat} (M : DetTM)
    (hAlpha : cfgAlpha M.numStates M.alphaSize + 1 <= alpha)
    (tLim t1 t2 tSt tRes : Fin k) : MProg k alpha :=
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := M.numStates) M.hAlpha; omega
  let decSym (a : Fin alpha) : Option (CfgSym M.numStates M.alphaSize) :=
    if h : 1 <= a.val /\ a.val <= cfgAlpha M.numStates M.alphaSize then
      some (CfgSym.ofFin (by have := M.hAlpha; omega) (Fin.mk (a.val - 1) (by omega)))
    else none
  scanPairProg hA3 (encPass M.hAlpha hAlpha .beforeHead) (encPass M.hAlpha hAlpha .afterHead)
    (fun isFirst s a1 a2 =>
      match decSym a1, decSym a2 with
      | some c1, some c2 => encPass M.hAlpha hAlpha (stepPass M isFirst (decPass s) c1 c2)
      | _, _ => encPass M.hAlpha hAlpha .bad)
    tLim t1 t2 tSt tRes

/-- `checkDetStepProg` is deterministic. -/
theorem checkDetStepProg_isDet {k alpha : Nat} (M : DetTM)
    (hAlpha : cfgAlpha M.numStates M.alphaSize + 1 <= alpha) (tLim t1 t2 tSt tRes : Fin k) :
    (checkDetStepProg M hAlpha tLim t1 t2 tSt tRes).isDet = true := by
  dsimp only [checkDetStepProg]; exact scanPairProg_isDet _ _ _ _ _ _ _ _ _

/-- Big-step specification of `checkDetStepProg` on `BaseCfgTape` inputs `w1` and `w2`. -/
theorem checkDetStepProg_eval {k alpha S n : Nat} (M : DetTM)
    (hAlpha : cfgAlpha M.numStates M.alphaSize + 1 <= alpha)
    {tLim t1 t2 tSt tRes : Fin k} {st : MState k alpha}
    {w1 w2 : Fin n -> CfgSym M.numStates M.alphaSize}
    (hL1 : Not (tLim = t1)) (hL2 : Not (tLim = t2)) (hLS : Not (tLim = tSt)) (hLR : Not (tLim = tRes))
    (h12 : Not (t1 = t2)) (h1S : Not (t1 = tSt)) (h1R : Not (t1 = tRes))
    (h2S : Not (t2 = tSt)) (h2R : Not (t2 = tRes)) (hSR : Not (tSt = tRes))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hb1 : BaseCfgTape (st.tapes t1) w1) (hb2 : BaseCfgTape (st.tapes t2) w2) :
    have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := M.numStates) M.hAlpha; omega
    exists sFin : Fin alpha,
      EvalMProg S (checkDetStepProg M hAlpha tLim t1 t2 tSt tRes) st
        ((st.write tSt sFin).write tRes (boolSym hA3 (decide (runPass M n w1 w2 = .afterHead)))) := by
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := M.numStates) M.hAlpha; omega
  let decSym (a : Fin alpha) : Option (CfgSym M.numStates M.alphaSize) :=
    if h : 1 <= a.val /\ a.val <= cfgAlpha M.numStates M.alphaSize then
      some (CfgSym.ofFin (by have := M.hAlpha; omega) (Fin.mk (a.val - 1) (by omega)))
    else none
  let stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha := fun isFirst s a1 a2 =>
    match decSym a1, decSym a2 with
    | some c1, some c2 => encPass M.hAlpha hAlpha (stepPass M isFirst (decPass s) c1 c2)
    | _, _ => encPass M.hAlpha hAlpha .bad
  have hfold : forall (j : Nat) (hj : j <= n),
      scanPairFold (encPass M.hAlpha hAlpha .beforeHead) stepFn (st.tapes t1) (st.tapes t2) j =
        encPass M.hAlpha hAlpha (runPassPrefix M n w1 w2 j hj) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; dsimp only [scanPairFold, runPassPrefix]; rw [ih (Nat.le_of_succ_le hj)]
      have h1d : decSym (st.tapes t1 j) = some (w1 (Fin.mk j hj)) := by
        have hb := hb1.1.1 j hj; rw [Nat.zero_add] at hb
        dsimp only [decSym]; rw [dite_left hb]; congr 1
        have heq : Fin.mk ((st.tapes t1 j).val - 1) (by omega) = (w1 (Fin.mk j hj)).toFin :=
          Fin.ext (by have h := hb1.2 (Fin.mk j hj); dsimp only [] at h; dsimp only []; omega)
        rw [heq, CfgSym.ofFin_toFin]
      have h2d : decSym (st.tapes t2 j) = some (w2 (Fin.mk j hj)) := by
        have hb := hb2.1.1 j hj; rw [Nat.zero_add] at hb
        dsimp only [decSym]; rw [dite_left hb]; congr 1
        have heq : Fin.mk ((st.tapes t2 j).val - 1) (by omega) = (w2 (Fin.mk j hj)).toFin :=
          Fin.ext (by have h := hb2.2 (Fin.mk j hj); dsimp only [] at h; dsimp only []; omega)
        rw [heq, CfgSym.ofFin_toFin]
      dsimp only [stepFn]; rw [h1d, h2d, decPass_encPass M.hAlpha hAlpha]
  have hev := scanPairProg_eval hA3 (encPass M.hAlpha hAlpha .beforeHead)
    (encPass M.hAlpha hAlpha .afterHead) stepFn hL1 hL2 hLS hLR h12 h1S h1R h2S h2R hSR
    hsp hhL hh1 hh2 hn hu
  have hfin : scanPairFold (encPass M.hAlpha hAlpha .beforeHead) stepFn (st.tapes t1) (st.tapes t2) n =
      encPass M.hAlpha hAlpha (runPass M n w1 w2) := hfold n (Nat.le_refl n)
  have heqDec : decide (encPass M.hAlpha hAlpha (runPass M n w1 w2) = encPass M.hAlpha hAlpha .afterHead) =
      decide (runPass M n w1 w2 = .afterHead) := by
    by_cases h : runPass M n w1 w2 = .afterHead
    . rw [decide_eq_true (congrArg _ h), decide_eq_true h]
    . rw [decide_eq_false h, decide_eq_false (fun he => h (by
        have hi := congrArg (decPass (Q := M.numStates)) he
        rw [decPass_encPass M.hAlpha hAlpha, decPass_encPass M.hAlpha hAlpha] at hi; exact hi))]
  dsimp only [] at hev; rw [hfin, heqDec] at hev
  dsimp only [checkDetStepProg]; exact Exists.intro _ hev

/-- Deterministic one-pass `MProg` checking whether `BaseCfgTape` encodings on `t1` and `t2`
    satisfy `runAcceptSink N n w1 w2 = .sawAccept`, storing the result in `tRes`. -/
def checkAcceptSinkProg {k alpha : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    (tLim t1 t2 tSt tRes : Fin k) : MProg k alpha :=
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
  let decSym (a : Fin alpha) : Option (CfgSym N.numStates N.alphaSize) :=
    if h : 1 <= a.val /\ a.val <= cfgAlpha N.numStates N.alphaSize then
      some (CfgSym.ofFin (by have := N.hAlpha; omega) (Fin.mk (a.val - 1) (by omega)))
    else none
  scanPairProg hA3 (encAcceptSink hA3 .beforeAccept) (encAcceptSink hA3 .sawAccept)
    (fun _ s a1 a2 =>
      match decSym a1, decSym a2 with
      | some c1, some c2 => encAcceptSink hA3 (stepAcceptSink N (decAcceptSink s) c1 c2)
      | _, _ => encAcceptSink hA3 .bad)
    tLim t1 t2 tSt tRes

/-- `checkAcceptSinkProg` is deterministic. -/
theorem checkAcceptSinkProg_isDet {k alpha : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha) (tLim t1 t2 tSt tRes : Fin k) :
    (checkAcceptSinkProg N hAlpha tLim t1 t2 tSt tRes).isDet = true := by
  dsimp only [checkAcceptSinkProg]; exact scanPairProg_isDet _ _ _ _ _ _ _ _ _

/-- Big-step specification of `checkAcceptSinkProg` on `BaseCfgTape` inputs `w1` and `w2`. -/
theorem checkAcceptSinkProg_eval {k alpha S n : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    {tLim t1 t2 tSt tRes : Fin k} {st : MState k alpha}
    {w1 w2 : Fin n -> CfgSym N.numStates N.alphaSize}
    (hL1 : Not (tLim = t1)) (hL2 : Not (tLim = t2)) (hLS : Not (tLim = tSt)) (hLR : Not (tLim = tRes))
    (h12 : Not (t1 = t2)) (h1S : Not (t1 = tSt)) (h1R : Not (t1 = tRes))
    (h2S : Not (t2 = tSt)) (h2R : Not (t2 = tRes)) (hSR : Not (tSt = tRes))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hb1 : BaseCfgTape (st.tapes t1) w1) (hb2 : BaseCfgTape (st.tapes t2) w2) :
    have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
    exists sFin : Fin alpha,
      EvalMProg S (checkAcceptSinkProg N hAlpha tLim t1 t2 tSt tRes) st
        ((st.write tSt sFin).write tRes (boolSym hA3 (decide (runAcceptSink N n w1 w2 = .sawAccept)))) := by
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
  let decSym (a : Fin alpha) : Option (CfgSym N.numStates N.alphaSize) :=
    if h : 1 <= a.val /\ a.val <= cfgAlpha N.numStates N.alphaSize then
      some (CfgSym.ofFin (by have := N.hAlpha; omega) (Fin.mk (a.val - 1) (by omega)))
    else none
  let stepFn : Bool -> Fin alpha -> Fin alpha -> Fin alpha -> Fin alpha := fun _ s a1 a2 =>
    match decSym a1, decSym a2 with
    | some c1, some c2 => encAcceptSink hA3 (stepAcceptSink N (decAcceptSink s) c1 c2)
    | _, _ => encAcceptSink hA3 .bad
  have hfold : forall (j : Nat) (hj : j <= n),
      scanPairFold (encAcceptSink hA3 .beforeAccept) stepFn (st.tapes t1) (st.tapes t2) j =
        encAcceptSink hA3 (runAcceptSinkPrefix N n w1 w2 j hj) := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj; dsimp only [scanPairFold, runAcceptSinkPrefix]; rw [ih (Nat.le_of_succ_le hj)]
      have h1d : decSym (st.tapes t1 j) = some (w1 (Fin.mk j hj)) := by
        have hb := hb1.1.1 j hj; rw [Nat.zero_add] at hb
        dsimp only [decSym]; rw [dite_left hb]; congr 1
        have heq : Fin.mk ((st.tapes t1 j).val - 1) (by omega) = (w1 (Fin.mk j hj)).toFin :=
          Fin.ext (by have h := hb1.2 (Fin.mk j hj); dsimp only [] at h; dsimp only []; omega)
        rw [heq, CfgSym.ofFin_toFin]
      have h2d : decSym (st.tapes t2 j) = some (w2 (Fin.mk j hj)) := by
        have hb := hb2.1.1 j hj; rw [Nat.zero_add] at hb
        dsimp only [decSym]; rw [dite_left hb]; congr 1
        have heq : Fin.mk ((st.tapes t2 j).val - 1) (by omega) = (w2 (Fin.mk j hj)).toFin :=
          Fin.ext (by have h := hb2.2 (Fin.mk j hj); dsimp only [] at h; dsimp only []; omega)
        rw [heq, CfgSym.ofFin_toFin]
      dsimp only [stepFn]; rw [h1d, h2d, decAcceptSink_encAcceptSink hA3]
  have hev := scanPairProg_eval hA3 (encAcceptSink hA3 .beforeAccept)
    (encAcceptSink hA3 .sawAccept) stepFn hL1 hL2 hLS hLR h12 h1S h1R h2S h2R hSR
    hsp hhL hh1 hh2 hn hu
  have hfin : scanPairFold (encAcceptSink hA3 .beforeAccept) stepFn (st.tapes t1) (st.tapes t2) n =
      encAcceptSink hA3 (runAcceptSink N n w1 w2) := hfold n (Nat.le_refl n)
  have heqDec : decide (encAcceptSink hA3 (runAcceptSink N n w1 w2) = encAcceptSink hA3 .sawAccept) =
      decide (runAcceptSink N n w1 w2 = .sawAccept) := by
    by_cases h : runAcceptSink N n w1 w2 = .sawAccept
    . rw [decide_eq_true (congrArg _ h), decide_eq_true h]
    . rw [decide_eq_false h, decide_eq_false (fun he => h (by
        have hi := congrArg decAcceptSink he
        rw [decAcceptSink_encAcceptSink hA3, decAcceptSink_encAcceptSink hA3] at hi; exact hi))]
  dsimp only [] at hev; rw [hfin, heqDec] at hev
  dsimp only [checkAcceptSinkProg]; exact Exists.intro _ hev

/-- Deterministic `MProg` deciding the complete `SavitchStep N n w1 w2` predicate on `BaseCfgTape`
    tapes `t1`, `t2`, storing `boolSym _ (SavitchStep N n w1 w2)` in `tRes`. -/
def checkSavitchStepProg {k alpha : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    (tLim t1 t2 tSt tRes : Fin k) : MProg k alpha :=
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
  let isFalse (a : Fin alpha) : Bool := decide (a = boolSym hA3 false)
  .seq (eqBounded hA3 tLim t1 t2 tRes)
    (.seq (.cond tRes isFalse (checkDetStepProg (N.branch false) hAlpha tLim t1 t2 tSt tRes) .skip)
      (.seq (.cond tRes isFalse (checkDetStepProg (N.branch true) hAlpha tLim t1 t2 tSt tRes) .skip)
        (.cond tRes isFalse (checkAcceptSinkProg N hAlpha tLim t1 t2 tSt tRes) .skip)))

/-- `checkSavitchStepProg` is deterministic. -/
theorem checkSavitchStepProg_isDet {k alpha : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha) (tLim t1 t2 tSt tRes : Fin k) :
    (checkSavitchStepProg N hAlpha tLim t1 t2 tSt tRes).isDet = true := by
  dsimp only [checkSavitchStepProg, MProg.isDet]
  rw [eqBounded_isDet,
      MProg.cond_isDet (checkDetStepProg_isDet (N.branch false) hAlpha tLim t1 t2 tSt tRes) rfl,
      MProg.cond_isDet (checkDetStepProg_isDet (N.branch true) hAlpha tLim t1 t2 tSt tRes) rfl,
      MProg.cond_isDet (checkAcceptSinkProg_isDet N hAlpha tLim t1 t2 tSt tRes) rfl]; rfl

private theorem boolSym_true_ne_false_local {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  dsimp only [boolSym]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

private theorem write_write_self_local {k alpha : Nat} (st : MState k alpha) (t : Fin k)
    (v1 v2 : Fin alpha) : (st.write t v1).write t v2 = st.write t v2 := by
  dsimp only [MState.write]; congr 1; funext t'; by_cases h : t' = t
  . subst h; simp only [ite_true]; funext i; by_cases hi : i = st.heads t'
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
  . simp only [ite_eq_right h]

private theorem write_comm_local {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (v1 v2 : Fin alpha) :
    (st.write t1 v1).write t2 v2 = (st.write t2 v2).write t1 v1 := by
  dsimp only [MState.write]; congr 1; funext t'
  by_cases h1 : t' = t1
  . subst h1; rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne]
  . by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left rfl, ite_eq_right h1]
    . rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

/-- Big-step specification of `checkSavitchStepProg`. -/
theorem checkSavitchStepProg_eval {k alpha S n : Nat} (N : NondetTM)
    (hAlpha : cfgAlpha N.numStates N.alphaSize + 1 <= alpha)
    {tLim t1 t2 tSt tRes : Fin k} {st : MState k alpha}
    {w1 w2 : Fin n -> CfgSym N.numStates N.alphaSize}
    (hL1 : Not (tLim = t1)) (hL2 : Not (tLim = t2)) (hLS : Not (tLim = tSt)) (hLR : Not (tLim = tRes))
    (h12 : Not (t1 = t2)) (h1S : Not (t1 = tSt)) (h1R : Not (t1 = tRes))
    (h2S : Not (t2 = tSt)) (h2R : Not (t2 = tRes)) (hSR : Not (tSt = tRes))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n)
    (hb1 : BaseCfgTape (st.tapes t1) w1) (hb2 : BaseCfgTape (st.tapes t2) w2) :
    have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
    exists sFin : Fin alpha,
      EvalMProg S (checkSavitchStepProg N hAlpha tLim t1 t2 tSt tRes) st
        ((st.write tSt sFin).write tRes
          (boolSym hA3 (decide (w1 = w2 \/ runPass (N.branch false) n w1 w2 = .afterHead \/
            runPass (N.branch true) n w1 w2 = .afterHead \/
            runAcceptSink N n w1 w2 = .sawAccept)))) := by
  have hA3 : 3 <= alpha := by have := cfgAlpha_ge_three (Q := N.numStates) N.hAlpha; omega
  have hA0 : 0 < N.alphaSize := by have := N.hAlpha; omega
  let isFalse (a : Fin alpha) : Bool := decide (a = boolSym hA3 false)
  let pF := checkDetStepProg (N.branch false) hAlpha tLim t1 t2 tSt tRes
  let pT := checkDetStepProg (N.branch true) hAlpha tLim t1 t2 tSt tRes
  let pA := checkAcceptSinkProg N hAlpha tLim t1 t2 tSt tRes
  have heq := eqBounded_eval hA3 hL1 hL2 hLR h12 h1R h2R hsp hhL hh1 hh2 hn hu
  have hEqB : decide (forall i, i < n -> st.tapes t1 i = st.tapes t2 i) = decide (w1 = w2) := by
    by_cases hw : w1 = w2
    . rw [decide_eq_true hw, decide_eq_true ((baseCfgTape_eq_iff hA0 hb1 hb2).mpr hw)]
    . rw [decide_eq_false hw, decide_eq_false (fun h => hw ((baseCfgTape_eq_iff hA0 hb1 hb2).mp h))]
  rw [hEqB] at heq
  have hsp1 := (evalMProg_inSpace heq).2
  have hreadW : forall (s : MState k alpha) (b : Bool), (s.write tRes (boolSym hA3 b)).read tRes = boolSym hA3 b := by
    intro s b; dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  by_cases h0 : w1 = w2
  . rw [decide_eq_true h0] at heq hsp1
    have htf : isFalse ((st.write tRes (boolSym hA3 true)).read tRes) = false := by
      rw [hreadW]; exact decide_eq_false (boolSym_true_ne_false_local hA3)
    have h2 := EvalMProg.condFalse (pT := pF) hsp1 htf (EvalMProg.skip hsp1)
    have h3 := EvalMProg.condFalse (pT := pT) hsp1 htf (EvalMProg.skip hsp1)
    have h4 := EvalMProg.condFalse (pT := pA) hsp1 htf (EvalMProg.skip hsp1)
    have hsame : (st.write tSt (st.read tSt)).write tRes (boolSym hA3 true) = st.write tRes (boolSym hA3 true) := by
      have hs : st.write tSt (st.read tSt) = st := by
        cases st; dsimp only [MState.write, MState.read]; congr 1; funext t'; by_cases h : t' = tSt
        . subst h; rw [ite_eq_left rfl, writeTape_same]
        . exact ite_eq_right h
      rw [hs]
    refine Exists.intro (st.read tSt) ?_
    rw [decide_eq_true (Or.inl h0), hsame]
    exact EvalMProg.seq heq (EvalMProg.seq h2 (EvalMProg.seq h3 h4))
  . rw [decide_eq_false h0] at heq hsp1
    have hff1 : isFalse ((st.write tRes (boolSym hA3 false)).read tRes) = true := by
      rw [hreadW]; exact decide_eq_true rfl
    have htpL1 : (st.write tRes (boolSym hA3 false)).tapes tLim = st.tapes tLim := by
      dsimp only [MState.write]; exact ite_eq_right hLR
    have htp11 : (st.write tRes (boolSym hA3 false)).tapes t1 = st.tapes t1 := by
      dsimp only [MState.write]; exact ite_eq_right h1R
    have htp21 : (st.write tRes (boolSym hA3 false)).tapes t2 = st.tapes t2 := by
      dsimp only [MState.write]; exact ite_eq_right h2R
    cases checkDetStepProg_eval (N.branch false) hAlpha hL1 hL2 hLS hLR h12 h1S h1R h2S h2R hSR
        hsp1 hhL hh1 hh2 hn (by rw [htpL1]; exact hu) (by rw [htp11]; exact hb1) (by rw [htp21]; exact hb2) with
    | intro s1 hs1 =>
      rw [write_comm_local st (fun h => hSR h.symm), write_write_self_local] at hs1
      have hc1 := EvalMProg.condTrue (pF := .skip) hsp1 hff1 hs1
      have hsp2 := (evalMProg_inSpace hc1).2
      by_cases h1 : runPass (N.branch false) n w1 w2 = .afterHead
      . rw [decide_eq_true h1] at hc1 hsp2
        have htf2 : isFalse (((st.write tSt s1).write tRes (boolSym hA3 true)).read tRes) = false := by
          rw [hreadW]; exact decide_eq_false (boolSym_true_ne_false_local hA3)
        have hc2 := EvalMProg.condFalse (pT := pT) hsp2 htf2 (EvalMProg.skip hsp2)
        have hc3 := EvalMProg.condFalse (pT := pA) hsp2 htf2 (EvalMProg.skip hsp2)
        refine Exists.intro s1 ?_
        rw [decide_eq_true (Or.inr (Or.inl h1))]
        exact EvalMProg.seq heq (EvalMProg.seq hc1 (EvalMProg.seq hc2 hc3))
      . rw [decide_eq_false h1] at hc1 hsp2
        have hff2 : isFalse (((st.write tSt s1).write tRes (boolSym hA3 false)).read tRes) = true := by
          rw [hreadW]; exact decide_eq_true rfl
        have htpL2 : ((st.write tSt s1).write tRes (boolSym hA3 false)).tapes tLim = st.tapes tLim := by
          dsimp only [MState.write]; rw [ite_eq_right hLR, ite_eq_right hLS]
        have htp12 : ((st.write tSt s1).write tRes (boolSym hA3 false)).tapes t1 = st.tapes t1 := by
          dsimp only [MState.write]; rw [ite_eq_right h1R, ite_eq_right h1S]
        have htp22 : ((st.write tSt s1).write tRes (boolSym hA3 false)).tapes t2 = st.tapes t2 := by
          dsimp only [MState.write]; rw [ite_eq_right h2R, ite_eq_right h2S]
        cases checkDetStepProg_eval (N.branch true) hAlpha hL1 hL2 hLS hLR h12 h1S h1R h2S h2R hSR
            hsp2 hhL hh1 hh2 hn (by rw [htpL2]; exact hu) (by rw [htp12]; exact hb1) (by rw [htp22]; exact hb2) with
        | intro s2 hs2 =>
          rw [write_comm_local (st.write tSt s1) (fun h => hSR h.symm),
            write_write_self_local, write_write_self_local] at hs2
          have hc2 := EvalMProg.condTrue (pF := .skip) hsp2 hff2 hs2
          have hsp3 := (evalMProg_inSpace hc2).2
          by_cases h2 : runPass (N.branch true) n w1 w2 = .afterHead
          . rw [decide_eq_true h2] at hc2 hsp3
            have htf3 : isFalse (((st.write tSt s2).write tRes (boolSym hA3 true)).read tRes) = false := by
              rw [hreadW]; exact decide_eq_false (boolSym_true_ne_false_local hA3)
            have hc3 := EvalMProg.condFalse (pT := pA) hsp3 htf3 (EvalMProg.skip hsp3)
            refine Exists.intro s2 ?_
            rw [decide_eq_true (Or.inr (Or.inr (Or.inl h2)))]
            exact EvalMProg.seq heq (EvalMProg.seq hc1 (EvalMProg.seq hc2 hc3))
          . rw [decide_eq_false h2] at hc2 hsp3
            have hff3 : isFalse (((st.write tSt s2).write tRes (boolSym hA3 false)).read tRes) = true := by
              rw [hreadW]; exact decide_eq_true rfl
            have htpL3 : ((st.write tSt s2).write tRes (boolSym hA3 false)).tapes tLim = st.tapes tLim := by
              dsimp only [MState.write]; rw [ite_eq_right hLR, ite_eq_right hLS]
            have htp13 : ((st.write tSt s2).write tRes (boolSym hA3 false)).tapes t1 = st.tapes t1 := by
              dsimp only [MState.write]; rw [ite_eq_right h1R, ite_eq_right h1S]
            have htp23 : ((st.write tSt s2).write tRes (boolSym hA3 false)).tapes t2 = st.tapes t2 := by
              dsimp only [MState.write]; rw [ite_eq_right h2R, ite_eq_right h2S]
            cases checkAcceptSinkProg_eval N hAlpha hL1 hL2 hLS hLR h12 h1S h1R h2S h2R hSR
                hsp3 hhL hh1 hh2 hn (by rw [htpL3]; exact hu) (by rw [htp13]; exact hb1) (by rw [htp23]; exact hb2) with
            | intro s3 hs3 =>
              rw [write_comm_local (st.write tSt s2) (fun h => hSR h.symm),
                write_write_self_local, write_write_self_local] at hs3
              have hc3 := EvalMProg.condTrue (pF := .skip) hsp3 hff3 hs3
              have hdecEq : decide (runAcceptSink N n w1 w2 = .sawAccept) =
                  decide (w1 = w2 \/ runPass (N.branch false) n w1 w2 = .afterHead \/
                    runPass (N.branch true) n w1 w2 = .afterHead \/
                    runAcceptSink N n w1 w2 = .sawAccept) := by
                by_cases h3 : runAcceptSink N n w1 w2 = .sawAccept
                . rw [decide_eq_true h3, decide_eq_true (Or.inr (Or.inr (Or.inr h3)))]
                . rw [decide_eq_false h3, decide_eq_false (fun h => by
                    cases h with
                    | inl e0 => exact h0 e0
                    | inr r1 => cases r1 with
                      | inl e1 => exact h1 e1
                      | inr r2 => cases r2 with
                        | inl e2 => exact h2 e2
                        | inr e3 => exact h3 e3)]
              rw [hdecEq] at hc3
              exact Exists.intro s3 (EvalMProg.seq heq (EvalMProg.seq hc1 (EvalMProg.seq hc2 hc3)))

end PNP.DaviaudPT25
