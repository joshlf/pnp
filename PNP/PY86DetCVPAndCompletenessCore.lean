/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86CookLevinAndCVPCompletenessCore

/-!
# Deterministic Exponential Tableau Compilation into `SuccinctCVP`

This module formalizes the deterministic exponential-time tableau compilation underlying the
Galperin–Wigderson (1983) / Wagner (1986) / Papadimitriou–Yannakakis (1986) `EXP`-completeness
of `SuccinctCVP` (*"A note on succinct representations of graphs"*, *Information and Control*
**71**(3):181–185, `doi:10.1016/s0019-9958(86)80009-2`):

- Concrete `O_M((m + |x| + 1)^2)`-gate succinct circuit `detTableauSuccinctCVP M x m` compiling
  any deterministic 1-tape `PYNTM` running for `2^m - 1` steps into a monotone-indexed DAG for
  `cvpLang`, with verified well-formedness and quadratic size bound
  (`detTableauSuccinctCVP_wf_size`) and exact per-gate bit-level specification
  (`detTableauSuccinctCVP_gate_spec`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.PY86DetCVPAndCompletenessCore

open PNP.PY86SuccinctCircuitAndNExpModelCore
open PNP.PY86Succinct3SATAndGraphNExpCompleteCore
open PNP.PY86CookLevinAndCVPCompletenessCore

private theorem py86_clGb_orAll : ∀ es : List BExpr,
    (BExpr.orAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl
  | e :: es => by simp [BExpr.orAll, BExpr.gateBound, py86_clGb_orAll es]; omega

private theorem py86_clGb_andAll : ∀ es : List BExpr,
    (BExpr.andAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1
  | [] => rfl
  | e :: es => by simp [BExpr.andAll, BExpr.gateBound, py86_clGb_andAll es]; omega

private theorem py86_bitsOfNat_eq_iff {L a b : Nat} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    bitsOfNat L a = bitsOfNat L b ↔ a = b := by
  constructor
  · intro h
    have := congrArg natOfBits h
    rwa [natOfBits_bitsOfNat_of_lt ha, natOfBits_bitsOfNat_of_lt hb] at this
  · intro h; rw [h]
/-! ## Section 1: Deterministic Exponential Tableau Compilation into `SuccinctCVP` -/

/-- Relative cell source for a predecessor wire in the deterministic `PYNTM` tableau DAG. -/
inductive CvpRel where
  -- Same cell `(t, p)`.
  | same
  -- Previous tape position `(t, p - 1)` in the same row (redirected to slot `0` at `p = 0`).
  | prevP
  -- Upper-left cell `(t - 1, p - 1)` (redirected to slot `0` at `p = 0`).
  | prevTL
  -- Upper-center cell `(t - 1, p)`.
  | prevTC
  -- Upper-right cell `(t - 1, p + 1)` (redirected to slot `0` at `p = 2^m - 1`).
  | prevTR
  deriving DecidableEq, Repr

/-- Local gate template inside one cell `(t, p)` of the deterministic `PYNTM` CVP tableau. -/
structure CvpSlot where
  -- Opcode bit 0 (matching `evalCvpOp`).
  op0 : Bool
  -- Opcode bit 1 (matching `evalCvpOp`).
  op1 : Bool
  -- Relative source cell of predecessor wire `u`.
  uRel : CvpRel
  -- Local slot index of predecessor wire `u`.
  uSlot : Nat
  -- Relative source cell of predecessor wire `v`.
  vRel : CvpRel
  -- Local slot index of predecessor wire `v`.
  vSlot : Nat
  deriving DecidableEq, Repr

/-- Constant-`false` slot template (`op0 = false, op1 = false`). -/
def cvpFalseSlot : CvpSlot := ⟨false, false, .same, 0, .same, 0⟩

/-- Small accumulator for building the static local gate list of a cell `(t, p)`. -/
structure CvpCellBuilder where
  -- Accumulated local gate slots.
  slots : List CvpSlot

/-- Initial builder with slot `0` (`false`), slot `1` (`isP0`, overridden at `p = 0`), and
slot `2` (`!isP0`). -/
def CvpCellBuilder.init : CvpCellBuilder :=
  ⟨[cvpFalseSlot, cvpFalseSlot, ⟨true, false, .same, 1, .same, 0⟩]⟩

/-- Emit one `CvpSlot` and return its assigned local slot index. -/
def CvpCellBuilder.emit (b : CvpCellBuilder) (sl : CvpSlot) : CvpCellBuilder × Nat :=
  (⟨b.slots ++ [sl]⟩, b.slots.length)

/-- Emit a `NOT` gate on local slot `s`. -/
def CvpCellBuilder.emitNot (b : CvpCellBuilder) (s : Nat) : CvpCellBuilder × Nat :=
  b.emit ⟨true, false, .same, s, .same, 0⟩

/-- Emit an `AND` gate on two `(CvpRel, slot)` inputs. -/
def CvpCellBuilder.emitAnd (b : CvpCellBuilder) (r1 : CvpRel) (s1 : Nat)
    (r2 : CvpRel) (s2 : Nat) : CvpCellBuilder × Nat :=
  b.emit ⟨false, true, r1, s1, r2, s2⟩

/-- Emit an `OR` gate on two `(CvpRel, slot)` inputs. -/
def CvpCellBuilder.emitOr (b : CvpCellBuilder) (r1 : CvpRel) (s1 : Nat)
    (r2 : CvpRel) (s2 : Nat) : CvpCellBuilder × Nat :=
  b.emit ⟨true, true, r1, s1, r2, s2⟩

/-- Fold a list of `(CvpRel, slot)` inputs into an `OR` chain (empty list maps to slot `0`). -/
def CvpCellBuilder.emitOrList (b : CvpCellBuilder) : List (CvpRel × Nat) → CvpCellBuilder × Nat
  | [] => (b, 0)
  | (r, s) :: rest =>
      let (b1, wRest) := b.emitOrList rest
      b1.emitOr r s .same wRest

/-- Shift `prevTL`/`prevTC`/`prevTR` slot indices by `off` once `tagBase` is known. -/
def CvpSlot.shiftPrevT (off : Nat) (sl : CvpSlot) : CvpSlot :=
  let sh (r : CvpRel) (s : Nat) : Nat := match r with
    | .prevTL | .prevTC | .prevTR => s + off
    | _ => s
  { sl with uSlot := sh sl.uRel sl.uSlot, vSlot := sh sl.vRel sl.vSlot }

/-- All `(q, a)` pairs for `q < clStates M`, `a < 3`. -/
def cvpDetPairs (M : PYNTM) : List (Nat × Nat) :=
  (List.range (clStates M)).flatMap fun q => (List.range 3).map fun a => (q, a)

/-- Membership characterization for `cvpDetPairs M`. -/
theorem mem_cvpDetPairs (M : PYNTM) (q a : Nat) :
    (q, a) ∈ cvpDetPairs M ↔ q < clStates M ∧ a < 3 := by
  unfold cvpDetPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨q', hq', a', ha', heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact ⟨hq', ha'⟩
  · rintro ⟨hq, ha⟩; exact ⟨q, hq, a, ha, rfl⟩

/-- Emit the helper gates for the `t > 0` deterministic cell update of `M`, returning
`(builder, tagWires)` where `tagWires[c]` computes `cellTag[c]` in symbolic `prevT` coordinates. -/
def cvpBuildBody (M : PYNTM) : CvpCellBuilder × List Nat :=
  let S := clStates M
  let pairs := cvpDetPairs M
  let (b1, arrQ) := (List.range S).foldl (fun (acc : CvpCellBuilder × List Nat) q' =>
    let rIn := pairs.filterMap fun (q, a) =>
      let tr := M.trans q (tapeSymOfNat a) false
      if tr.1 == q' && tr.2.2 == .right then some (.prevTL, clTagHead q a) else none
    let lIn := pairs.filterMap fun (q, a) =>
      let tr := M.trans q (tapeSymOfNat a) false
      if tr.1 == q' && tr.2.2 == .left then some (.prevTR, clTagHead q a) else none
    let (bA, wR) := acc.1.emitOrList rIn
    let (bB, wL) := bA.emitOrList lIn
    let (bC, wQ) := bB.emitOr .same wR .same wL
    (bC, acc.2 ++ [wQ])) (CvpCellBuilder.init, [])
  let (b2, anyArr) := b1.emitOrList (arrQ.map fun w => (.same, w))
  let (b3, noArr) := b2.emitNot anyArr
  (List.range (clNumCell M)).foldl (fun (acc : CvpCellBuilder × List Nat) c =>
    if c < 3 then
      let rLeave := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.2.1.toNat == c && tr.2.2 == .right then some (.prevTC, clTagHead q a0) else none
      let lLeave := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.2.1.toNat == c && tr.2.2 == .left then some (.prevTC, clTagHead q a0) else none
      let (bA, wR) := acc.1.emitOrList rLeave
      let (bB, wL0) := bA.emitOrList lLeave
      let (bC, wL) := bB.emitAnd .same wL0 .same 2
      let (bD, wLeave) := bC.emitOr .same wR .same wL
      let (bE, wFrame) := bD.emitAnd .same noArr .prevTC (clTagSym c)
      let (bF, wOut) := bE.emitOr .same wLeave .same wFrame
      (bF, acc.2 ++ [wOut])
    else
      let q' := (c - 3) / 3
      let a' := (c - 3) % 3
      let stayIn := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.1 == q' && tr.2.1.toNat == a' && tr.2.2 == .stay then
          some (.prevTC, clTagHead q a0) else none
      let clampIn := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.1 == q' && tr.2.1.toNat == a' && tr.2.2 == .left then
          some (.prevTC, clTagHead q a0) else none
      let (bA, wS) := acc.1.emitOrList stayIn
      let (bB, wC0) := bA.emitOrList clampIn
      let (bC, wC) := bB.emitAnd .same wC0 .same 1
      let (bD, wHere) := bC.emitOr .same wS .same wC
      let (bE, wArr) := bD.emitAnd .same (arrQ.getD q' 0) .prevTC (clTagSym a')
      let (bF, wOut) := bE.emitOr .same wHere .same wArr
      (bF, acc.2 ++ [wOut])) (b3, [])

/-- Starting local slot index of the `clNumCell M` cell-tag outputs. -/
def cvpTagBase (M : PYNTM) : Nat := (cvpBuildBody M).1.slots.length

/-- Local slot index of `acc0` (OR of accept-head symbols `0` and `1`). -/
def cvpAcc0Slot (M : PYNTM) : Nat := cvpTagBase M + clNumCell M

/-- Local slot index of `acc1` (`accHere`: accepting head at `(t, p)`). -/
def cvpAcc1Slot (M : PYNTM) : Nat := cvpTagBase M + clNumCell M + 1

/-- Slot bit-width `B ≥ 2` satisfying `cvpAcc1Slot M + 1 < 2 ^ B`. -/
def cvpSlotBits (M : PYNTM) : Nat := Nat.log2 (cvpAcc1Slot M + 2) + 2

/-- `cvpSlotBits M ≥ 2` and `cvpAcc1Slot M + 1 < 2 ^ cvpSlotBits M`. -/
theorem cvpSlotBits_spec (M : PYNTM) :
    2 ≤ cvpSlotBits M ∧ cvpAcc1Slot M + 1 < 2 ^ cvpSlotBits M := by
  unfold cvpSlotBits
  refine ⟨by omega, ?_⟩
  have hlt : cvpAcc1Slot M + 2 < 2 ^ (Nat.log2 (cvpAcc1Slot M + 2) + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hle : 2 ^ (Nat.log2 (cvpAcc1Slot M + 2) + 1) ≤ 2 ^ (Nat.log2 (cvpAcc1Slot M + 2) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Local slot index of `accPref` (always the final slot `2 ^ cvpSlotBits M - 1`). -/
def cvpAccPrefSlot (M : PYNTM) : Nat := 2 ^ cvpSlotBits M - 1

/-- Full `2 ^ cvpSlotBits M`-entry static local gate template for `t > 0` cells of `M`. -/
def cvpCellSlots (M : PYNTM) : List CvpSlot :=
  let body := cvpBuildBody M
  let base := body.1.slots.length
  let shifted := body.1.slots.map (CvpSlot.shiftPrevT base)
  let copyTags := (List.range (clNumCell M)).map fun c =>
    (⟨true, true, .same, body.2.getD c 0, .same, 0⟩ : CvpSlot)
  let acc0 : CvpSlot :=
    if 1 < clStates M then
      ⟨true, true, .same, base + clTagHead 1 0, .same, base + clTagHead 1 1⟩
    else cvpFalseSlot
  let acc1 : CvpSlot :=
    if 1 < clStates M then
      ⟨true, true, .same, base + clNumCell M, .same, base + clTagHead 1 2⟩
    else cvpFalseSlot
  let pref := shifted ++ copyTags ++ [acc0, acc1]
  let pad := List.replicate (cvpAccPrefSlot M - pref.length) cvpFalseSlot
  let accPref : CvpSlot := ⟨true, true, .prevP, cvpAccPrefSlot M, .same, cvpAcc1Slot M⟩
  pref ++ pad ++ [accPref]

/-- Pure gate specification of gate `(t, p, s)` in the `2^m × 2^m` deterministic tableau DAG:
returns `(op0, op1, uGate, vGate)`. -/
def cvpGateSpec (M : PYNTM) (x : Word) (m t p s : Nat) : Bool × Bool × Nat × Nat :=
  let B := cvpSlotBits M
  let base := cvpTagBase M
  let cell (t' p' s' : Nat) : Nat := s' + 2 ^ B * (p' + 2 ^ m * t')
  let resolve (r : CvpRel) (sl : Nat) : Nat :=
    match r with
    | .same => cell t p sl
    | .prevP => if p = 0 then cell t 0 0 else cell t (p - 1) sl
    | .prevTL => if t = 0 || p = 0 then cell t p 0 else cell (t - 1) (p - 1) sl
    | .prevTC => if t = 0 then cell t p 0 else cell (t - 1) p sl
    | .prevTR => if t = 0 || p + 1 = 2 ^ m then cell t p 0 else cell (t - 1) (p + 1) sl
  if t = 0 then
    if base ≤ s && s < base + clNumCell M then
      let c := s - base
      let initTag := clExpectedTag (PYNTM.initConfig x) p
      (c == initTag, false, cell 0 p 0, cell 0 p 0)
    else if base + clNumCell M ≤ s then
      let slot := (cvpCellSlots M).getD s cvpFalseSlot
      (slot.op0, slot.op1, resolve slot.uRel slot.uSlot, resolve slot.vRel slot.vSlot)
    else
      (false, false, cell 0 p 0, cell 0 p 0)
  else
    if s = 1 then
      (p == 0, false, cell t p 0, cell t p 0)
    else
      let slot := (cvpCellSlots M).getD s cvpFalseSlot
      (slot.op0, slot.op1, resolve slot.uRel slot.uSlot, resolve slot.vRel slot.vSlot)

/-- Single-cell evaluator on `CvpCellBuilder` given prior-row tag predicates `prevL`, `prevC`,
`prevR` and boundary flag `isP0`. -/
def evalCvpBodySlots (prevL prevC prevR : Nat → Bool) (isP0 : Bool) :
    List CvpSlot → List Bool
  | [] => []
  | sl :: rest =>
      let rec go (idx : Nat) (acc : List Bool) : List CvpSlot → List Bool
        | [] => acc
        | g :: gs =>
            let rd (r : CvpRel) (s : Nat) : Bool := match r with
              | .same => acc.getD s false
              | .prevP => false
              | .prevTL => prevL s
              | .prevTC => prevC s
              | .prevTR => prevR s
            let v := if idx = 1 then isP0
              else evalCvpOp g.op0 g.op1 (rd g.uRel g.uSlot) (rd g.vRel g.vSlot)
            go (idx + 1) (acc ++ [v]) gs
      go 0 [] (sl :: rest)

private theorem evalCvpBodySlots_go_length (prevL prevC prevR : Nat → Bool) (isP0 : Bool) :
    ∀ (idx : Nat) (acc : List Bool) (gs : List CvpSlot),
      (evalCvpBodySlots.go prevL prevC prevR isP0 idx acc gs).length = acc.length + gs.length
  | _, acc, [] => by simp [evalCvpBodySlots.go]
  | idx, acc, g :: gs => by
      simp only [evalCvpBodySlots.go, evalCvpBodySlots_go_length, List.length_append,
        List.length_cons, List.length_nil]; omega

private theorem evalCvpBodySlots_go_append (prevL prevC prevR : Nat → Bool) (isP0 : Bool) :
    ∀ (idx : Nat) (acc : List Bool) (gs₁ gs₂ : List CvpSlot),
      evalCvpBodySlots.go prevL prevC prevR isP0 idx acc (gs₁ ++ gs₂) =
        evalCvpBodySlots.go prevL prevC prevR isP0 (idx + gs₁.length)
          (evalCvpBodySlots.go prevL prevC prevR isP0 idx acc gs₁) gs₂
  | idx, acc, [], gs₂ => by simp [evalCvpBodySlots.go]
  | idx, acc, g :: gs₁, gs₂ => by
      simp only [List.cons_append, evalCvpBodySlots.go, evalCvpBodySlots_go_append,
        List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Prefix invariance of `evalCvpBodySlots.go`: already-computed slots `< acc.length` are
unchanged by appending further slots. -/
theorem evalCvpBodySlots_go_prefix (prevL prevC prevR : Nat → Bool) (isP0 : Bool) :
    ∀ (idx : Nat) (acc : List Bool) (gs : List CvpSlot) {i : Nat}, i < acc.length →
      (evalCvpBodySlots.go prevL prevC prevR isP0 idx acc gs).getD i false = acc.getD i false
  | _, acc, [], _, _ => rfl
  | idx, acc, g :: gs, i, hi => by
      unfold evalCvpBodySlots.go
      rw [evalCvpBodySlots_go_prefix prevL prevC prevR isP0 (idx + 1) _ gs (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

/-- Well-formedness invariant on a `CvpCellBuilder`: slots `0, 1, 2` match `init`, every `.same`
wire is strictly `< current index`, no `.prevP` appears, and every `.prevT*` slot is `< limPrev`. -/
def CvpCellBuilder.WF (b : CvpCellBuilder) (limPrev : Nat) : Prop :=
  3 ≤ b.slots.length ∧
  b.slots.getD 0 cvpFalseSlot = cvpFalseSlot ∧
  b.slots.getD 1 cvpFalseSlot = cvpFalseSlot ∧
  b.slots.getD 2 cvpFalseSlot = ⟨true, false, .same, 1, .same, 0⟩ ∧
  ∀ i, (hi : i < b.slots.length) →
    let sl := b.slots[i]
    sl.uRel ≠ .prevP ∧ sl.vRel ≠ .prevP ∧
    (sl.uRel = .same → 0 < i → sl.uSlot < i) ∧
    (sl.vRel = .same → 0 < i → sl.vSlot < i) ∧
    (sl.uRel ≠ .same → sl.uSlot < limPrev) ∧
    (sl.vRel ≠ .same → sl.vSlot < limPrev)

private theorem cvpBuilder_init_wf (lim : Nat) : CvpCellBuilder.init.WF lim := by
  refine ⟨by decide, rfl, rfl, rfl, fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by simp [CvpCellBuilder.init] at hi; omega) with
    rfl | rfl | rfl <;> simp [CvpCellBuilder.init, cvpFalseSlot]

/-- Exact values of the three base slots (`0 = false`, `1 = isP0`, `2 = !isP0`) of any well-formed
`CvpCellBuilder`. -/
theorem cvpBuilder_eval_012 (prevL prevC prevR : Nat → Bool) (isP0 : Bool)
    {b : CvpCellBuilder} {lim : Nat} (hb : b.WF lim) :
    (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD 0 false = false ∧
    (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD 1 false = isP0 ∧
    (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD 2 false = !isP0 := by
  rcases hb with ⟨h3, h0, h1, h2, _⟩
  match hs : b.slots with
  | s0 :: s1 :: s2 :: rest =>
      simp only [hs, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      subst h0; subst h1; subst h2
      have hgo : evalCvpBodySlots prevL prevC prevR isP0
          (cvpFalseSlot :: cvpFalseSlot :: ⟨true, false, .same, 1, .same, 0⟩ :: rest) =
          evalCvpBodySlots.go prevL prevC prevR isP0 3 [false, isP0, !isP0] rest := by
        simp [evalCvpBodySlots, evalCvpBodySlots.go, cvpFalseSlot, evalCvpOp]
      rw [hgo]
      refine ⟨by rw [evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by simp)]; rfl,
        by rw [evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by simp)]; rfl,
        by rw [evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by simp)]; rfl⟩
  | [] | [_] | [_, _] => simp [hs] at h3

private theorem cvpBuilder_emit_wf {b : CvpCellBuilder} {lim : Nat} {sl : CvpSlot}
    (hb : b.WF lim) (huP : sl.uRel ≠ .prevP) (hvP : sl.vRel ≠ .prevP)
    (huS : sl.uRel = .same → sl.uSlot < b.slots.length)
    (hvS : sl.vRel = .same → sl.vSlot < b.slots.length)
    (huT : sl.uRel ≠ .same → sl.uSlot < lim) (hvT : sl.vRel ≠ .same → sl.vSlot < lim) :
    (b.emit sl).1.WF lim := by
  rcases hb with ⟨h3, h0, h1, h2, hrest⟩
  have hgetD (k : Nat) (hk : k < b.slots.length) :
      (b.slots ++ [sl]).getD k cvpFalseSlot = b.slots.getD k cvpFalseSlot := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
  refine ⟨by simp [CvpCellBuilder.emit]; omega,
    by change (b.slots ++ [sl]).getD 0 cvpFalseSlot = _; rw [hgetD 0 (by omega)]; exact h0,
    by change (b.slots ++ [sl]).getD 1 cvpFalseSlot = _; rw [hgetD 1 (by omega)]; exact h1,
    by change (b.slots ++ [sl]).getD 2 cvpFalseSlot = _; rw [hgetD 2 (by omega)]; exact h2,
    fun i hi => ?_⟩
  simp only [CvpCellBuilder.emit, List.length_append, List.length_singleton] at hi
  by_cases hlt : i < b.slots.length
  · simp only [CvpCellBuilder.emit, List.getElem_append_left hlt]; exact hrest i hlt
  · have hiEq : i = b.slots.length := by omega
    subst hiEq
    simp only [CvpCellBuilder.emit, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    exact ⟨huP, hvP, fun h _ => huS h, fun h _ => hvS h, huT, hvT⟩

private theorem cvpBuilder_eval_emit (prevL prevC prevR : Nat → Bool) (isP0 : Bool)
    {b : CvpCellBuilder} (h3 : 3 ≤ b.slots.length) (sl : CvpSlot) :
    let vals0 := evalCvpBodySlots prevL prevC prevR isP0 b.slots
    let vals1 := evalCvpBodySlots prevL prevC prevR isP0 (b.emit sl).1.slots
    (∀ i < b.slots.length, vals1.getD i false = vals0.getD i false) ∧
    vals1.getD b.slots.length false =
      evalCvpOp sl.op0 sl.op1
        (match sl.uRel with
         | .same => vals0.getD sl.uSlot false | .prevP => false
         | .prevTL => prevL sl.uSlot | .prevTC => prevC sl.uSlot | .prevTR => prevR sl.uSlot)
        (match sl.vRel with
         | .same => vals0.getD sl.vSlot false | .prevP => false
         | .prevTL => prevL sl.vSlot | .prevTC => prevC sl.vSlot | .prevTR => prevR sl.vSlot) := by
  cases hs : b.slots with
  | nil => simp [hs] at h3
  | cons s0 rest =>
      have hlen : b.slots.length = rest.length + 1 := by simp [hs]
      have hne1 : rest.length + 1 ≠ 1 := by omega
      have heq : evalCvpBodySlots prevL prevC prevR isP0 (b.emit sl).1.slots =
          evalCvpBodySlots.go prevL prevC prevR isP0 (rest.length + 1)
            (evalCvpBodySlots prevL prevC prevR isP0 b.slots) [sl] := by
        simp only [CvpCellBuilder.emit, hs, List.cons_append, evalCvpBodySlots]
        rw [show s0 :: (rest ++ [sl]) = (s0 :: rest) ++ [sl] from rfl,
          evalCvpBodySlots_go_append]
        simp [List.length_cons]
      have hv0len : (evalCvpBodySlots prevL prevC prevR isP0 b.slots).length = b.slots.length := by
        simp [hs, evalCvpBodySlots, evalCvpBodySlots_go_length]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [heq, evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by rw [hv0len, hs]; exact hi), hs]
      · rw [heq]
        unfold evalCvpBodySlots.go; unfold evalCvpBodySlots.go
        simp only [hne1, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hv0len, hs]),
          hv0len, hs, Nat.sub_self]
        rfl

private theorem cvpBuilder_emitOrList_spec (prevL prevC prevR : Nat → Bool) (isP0 : Bool)
    {lim : Nat} : ∀ (ws : List (CvpRel × Nat)) (b : CvpCellBuilder),
    b.WF lim →
    (∀ p ∈ ws, p.1 ≠ .prevP ∧ (p.1 = .same → p.2 < b.slots.length) ∧ (p.1 ≠ .same → p.2 < lim)) →
    let res := b.emitOrList ws
    res.1.WF lim ∧ b.slots.length ≤ res.1.slots.length ∧ res.2 < res.1.slots.length ∧
    (∀ i < b.slots.length,
      (evalCvpBodySlots prevL prevC prevR isP0 res.1.slots).getD i false =
        (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD i false) ∧
    (evalCvpBodySlots prevL prevC prevR isP0 res.1.slots).getD res.2 false =
      ws.any fun p => match p.1 with
        | .same => (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD p.2 false
        | .prevP => false
        | .prevTL => prevL p.2 | .prevTC => prevC p.2 | .prevTR => prevR p.2
  | [], b, hb, _ =>
      ⟨hb, le_refl _, by have := hb.1; simp [CvpCellBuilder.emitOrList]; omega, fun _ _ => rfl,
        (cvpBuilder_eval_012 prevL prevC prevR isP0 hb).1⟩
  | (r, s) :: rest, b, hb, hws => by
      have hp0 := hws (r, s) (List.mem_cons_self ..)
      have hrest := fun p hp => hws p (List.mem_cons_of_mem _ hp)
      obtain ⟨wf1, le1, lt1, pref1, ev1⟩ :=
        cvpBuilder_emitOrList_spec prevL prevC prevR isP0 rest b hb hrest
      set r1 := b.emitOrList rest
      have wf2 : (r1.1.emitOr r s .same r1.2).1.WF lim :=
        cvpBuilder_emit_wf wf1 hp0.1 (by intro h; cases h) (fun h => Nat.lt_of_lt_of_le (hp0.2.1 h) le1)
          (fun _ => lt1) hp0.2.2 (by intro h; exact False.elim (h rfl))
      obtain ⟨pref2, ev2⟩ := cvpBuilder_eval_emit prevL prevC prevR isP0 wf1.1
        ⟨true, true, r, s, .same, r1.2⟩
      refine ⟨wf2,
        by change b.slots.length ≤ (r1.1.emit ⟨true, true, r, s, .same, r1.2⟩).1.slots.length
           simp [CvpCellBuilder.emit]; omega,
        by simp [CvpCellBuilder.emitOrList, CvpCellBuilder.emitOr, CvpCellBuilder.emit],
        fun i hi => by
          change (evalCvpBodySlots prevL prevC prevR isP0
            (r1.1.emit ⟨true, true, r, s, .same, r1.2⟩).1.slots).getD i false = _
          rw [pref2 i (Nat.lt_of_lt_of_le hi le1), pref1 i hi], ?_⟩
      change (evalCvpBodySlots prevL prevC prevR isP0
        (r1.1.emit ⟨true, true, r, s, .same, r1.2⟩).1.slots).getD r1.1.slots.length false = _
      rw [ev2, ev1]; unfold evalCvpOp; dsimp only
      have hhead : (match r with
        | .same => (evalCvpBodySlots prevL prevC prevR isP0 r1.1.slots).getD s false
        | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s) =
        (match r with
        | .same => (evalCvpBodySlots prevL prevC prevR isP0 b.slots).getD s false
        | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s) := by
        cases r with
        | same => exact pref1 s (hp0.2.1 rfl)
        | _ => rfl
      rw [hhead]; simp only [List.any_cons]; cases r <;> rfl

/-- Master specification of `cvpBuildBody M`: well-formedness and exact 1-step semantic update
on every cell tag `c < clNumCell M` for any prior-row configuration `cfg`. -/
theorem cvpBuildBody_spec (M : PYNTM) :
    (cvpBuildBody M).1.WF (clNumCell M) ∧
    (cvpBuildBody M).2.length = clNumCell M ∧
    (∀ c < clNumCell M, (cvpBuildBody M).2.getD c 0 < (cvpBuildBody M).1.slots.length) ∧
    (∀ (m p : Nat) (cfg : TMConfig), cfg.state < clStates M → cfg.head < 2 ^ m → p < 2 ^ m →
      let prevL (c : Nat) : Bool := decide (0 < p ∧ c = clExpectedTag cfg (p - 1))
      let prevC (c : Nat) : Bool := decide (c = clExpectedTag cfg p)
      let prevR (c : Nat) : Bool := decide (p + 1 < 2 ^ m ∧ c = clExpectedTag cfg (p + 1))
      let vals := evalCvpBodySlots prevL prevC prevR (p == 0) (cvpBuildBody M).1.slots
      ∀ c < clNumCell M,
        vals.getD ((cvpBuildBody M).2.getD c 0) false =
          decide (c = clExpectedTag (M.step false cfg) p)) := by
  set S := clStates M; set N := clNumCell M; set pairs := cvpDetPairs M
  let stepArr (acc : CvpCellBuilder × List Nat) (q' : Nat) : CvpCellBuilder × List Nat :=
    let rIn := pairs.filterMap fun (q, a) =>
      let tr := M.trans q (tapeSymOfNat a) false
      if tr.1 == q' && tr.2.2 == .right then some (.prevTL, clTagHead q a) else none
    let lIn := pairs.filterMap fun (q, a) =>
      let tr := M.trans q (tapeSymOfNat a) false
      if tr.1 == q' && tr.2.2 == .left then some (.prevTR, clTagHead q a) else none
    let (bA, wR) := acc.1.emitOrList rIn
    let (bB, wL) := bA.emitOrList lIn
    let (bC, wQ) := bB.emitOr .same wR .same wL
    (bC, acc.2 ++ [wQ])
  have hArrFold : ∀ (k : Nat), k ≤ S →
      let res := (List.range k).foldl stepArr (CvpCellBuilder.init, [])
      res.1.WF N ∧ res.2.length = k ∧
      (∀ q' < k, res.2.getD q' 0 < res.1.slots.length) ∧
      (∀ (prevL prevC prevR : Nat → Bool) (isP0 : Bool) (q' : Nat), q' < k →
        (evalCvpBodySlots prevL prevC prevR isP0 res.1.slots).getD (res.2.getD q' 0) false =
          ((pairs.any fun (q, a) =>
              (M.trans q (tapeSymOfNat a) false).1 == q' &&
              ((M.trans q (tapeSymOfNat a) false).2.2 == .right) && prevL (clTagHead q a)) ||
           (pairs.any fun (q, a) =>
              (M.trans q (tapeSymOfNat a) false).1 == q' &&
              ((M.trans q (tapeSymOfNat a) false).2.2 == .left) && prevR (clTagHead q a)))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨cvpBuilder_init_wf N, rfl, fun _ h => by omega, fun _ _ _ _ _ h => by omega⟩
    | succ k ih =>
        intro hk
        obtain ⟨wf0, len0, lt0, ev0⟩ := ih (by omega)
        set r0 := (List.range k).foldl stepArr (CvpCellBuilder.init, [])
        have hfold : (List.range (k + 1)).foldl stepArr (CvpCellBuilder.init, []) =
            stepArr r0 k := by rw [List.range_succ, List.foldl_append]; rfl
        rw [hfold]
        let rIn : List (CvpRel × Nat) := pairs.filterMap fun (q, a) =>
          let tr := M.trans q (tapeSymOfNat a) false
          if tr.1 == k && tr.2.2 == .right then some (.prevTL, clTagHead q a) else none
        let lIn : List (CvpRel × Nat) := pairs.filterMap fun (q, a) =>
          let tr := M.trans q (tapeSymOfNat a) false
          if tr.1 == k && tr.2.2 == .left then some (.prevTR, clTagHead q a) else none
        have hrIn : ∀ p ∈ rIn, p.1 ≠ .prevP ∧ (p.1 = .same → p.2 < r0.1.slots.length) ∧ (p.1 ≠ .same → p.2 < N) := by
          intro p hp; simp only [rIn, List.mem_filterMap, pairs] at hp
          rcases hp with ⟨⟨q, a⟩, hmem, hif⟩
          obtain ⟨hq, ha⟩ := (mem_cvpDetPairs M q a).mp hmem
          split_ifs at hif; cases hif
          exact ⟨(fun h => by cases h), (fun h => by cases h),
            (fun _ => by unfold clTagHead N clNumCell; omega)⟩
        have hlIn : ∀ p ∈ lIn, p.1 ≠ .prevP ∧ (p.1 = .same → p.2 < (r0.1.emitOrList rIn).1.slots.length) ∧
            (p.1 ≠ .same → p.2 < N) := by
          intro p hp; simp only [lIn, List.mem_filterMap, pairs] at hp
          rcases hp with ⟨⟨q, a⟩, hmem, hif⟩
          obtain ⟨hq, ha⟩ := (mem_cvpDetPairs M q a).mp hmem
          split_ifs at hif; cases hif
          exact ⟨(fun h => by cases h), (fun h => by cases h),
            (fun _ => by unfold clTagHead N clNumCell; omega)⟩
        obtain ⟨wfA, leA, ltA, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
          (fun _ => false) false rIn r0.1 wf0 hrIn
        obtain ⟨wfB, leB, ltB, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
          (fun _ => false) false lIn (r0.1.emitOrList rIn).1 wfA hlIn
        set bA := r0.1.emitOrList rIn
        set bB := bA.1.emitOrList lIn
        set bC := bB.1.emitOr .same bA.2 .same bB.2
        have wfC : bC.1.WF N :=
          cvpBuilder_emit_wf wfB (by intro h; cases h) (by intro h; cases h) (fun _ => Nat.lt_of_lt_of_le ltA leB)
            (fun _ => ltB) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
        have leTot : r0.1.slots.length ≤ bC.1.slots.length := by
          have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
          omega
        refine ⟨wfC, by simp [stepArr, len0], fun q' hq' => ?_, fun prevL prevC prevR isP0 q' hq' => ?_⟩
        · by_cases hlt : q' < k
          · change (r0.2 ++ [bC.2]).getD q' 0 < bC.1.slots.length
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
            exact Nat.lt_of_lt_of_le (lt0 q' hlt) leTot
          · have hqEq : q' = k := by omega
            subst q'
            change (r0.2 ++ [bC.2]).getD k 0 < bC.1.slots.length
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
            simp [bC, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
        · obtain ⟨_, _, _, prefA, evA⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 rIn r0.1 wf0 hrIn
          obtain ⟨_, _, _, prefB, evB⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 lIn bA.1 wfA hlIn
          obtain ⟨prefC, evC⟩ := cvpBuilder_eval_emit prevL prevC prevR isP0 wfB.1
            ⟨true, true, .same, bA.2, .same, bB.2⟩
          by_cases hlt : q' < k
          · have hgetq : (r0.2 ++ [bC.2]).getD q' 0 = r0.2.getD q' 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            change (evalCvpBodySlots prevL prevC prevR isP0 bC.1.slots).getD
              ((r0.2 ++ [bC.2]).getD q' 0) false = _
            rw [hgetq]
            have hw := lt0 q' hlt
            dsimp only [bC, CvpCellBuilder.emitOr]
            rw [prefC _ (Nat.lt_of_lt_of_le hw (Nat.le_trans leA leB)),
              prefB _ (Nat.lt_of_lt_of_le hw leA), prefA _ hw]
            exact ev0 prevL prevC prevR isP0 q' hlt
          · have hqEq : q' = k := by omega
            subst q'
            have hgetq : (r0.2 ++ [bC.2]).getD k 0 = bC.2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
              rfl
            change (evalCvpBodySlots prevL prevC prevR isP0 bC.1.slots).getD
              ((r0.2 ++ [bC.2]).getD k 0) false = _
            rw [hgetq]
            dsimp only [bC, CvpCellBuilder.emitOr]
            change (evalCvpBodySlots prevL prevC prevR isP0
              (bB.1.emit ⟨true, true, .same, bA.2, .same, bB.2⟩).1.slots).getD bB.1.slots.length false = _
            rw [evC]; unfold evalCvpOp; dsimp only
            rw [prefB _ ltA, evA, evB]
            have hAnyR : (rIn.any fun p => match p.1 with
                | .same => (evalCvpBodySlots prevL prevC prevR isP0 r0.1.slots).getD p.2 false
                | .prevP => false | .prevTL => prevL p.2 | .prevTC => prevC p.2
                | .prevTR => prevR p.2) =
                pairs.any fun (q, a) =>
                  (M.trans q (tapeSymOfNat a) false).1 == k &&
                  ((M.trans q (tapeSymOfNat a) false).2.2 == .right) && prevL (clTagHead q a) := by
              apply Bool.eq_iff_iff.mpr
              simp only [rIn, List.any_eq_true, List.mem_filterMap, Bool.and_eq_true]
              constructor
              · rintro ⟨p, ⟨⟨q, a⟩, hmem, hif⟩, hpv⟩
                split_ifs at hif with hc
                cases hif
                exact ⟨(q, a), hmem, hc, hpv⟩
              · rintro ⟨⟨q, a⟩, hmem, hc, hpv⟩
                exact ⟨(.prevTL, clTagHead q a), ⟨(q, a), hmem, by simp [hc]⟩, hpv⟩
            have hAnyL : (lIn.any fun p => match p.1 with
                | .same => (evalCvpBodySlots prevL prevC prevR isP0 bA.1.slots).getD p.2 false
                | .prevP => false | .prevTL => prevL p.2 | .prevTC => prevC p.2
                | .prevTR => prevR p.2) =
                pairs.any fun (q, a) =>
                  (M.trans q (tapeSymOfNat a) false).1 == k &&
                  ((M.trans q (tapeSymOfNat a) false).2.2 == .left) && prevR (clTagHead q a) := by
              apply Bool.eq_iff_iff.mpr
              simp only [lIn, List.any_eq_true, List.mem_filterMap, Bool.and_eq_true]
              constructor
              · rintro ⟨p, ⟨⟨q, a⟩, hmem, hif⟩, hpv⟩
                split_ifs at hif with hc
                cases hif
                exact ⟨(q, a), hmem, hc, hpv⟩
              · rintro ⟨⟨q, a⟩, hmem, hc, hpv⟩
                exact ⟨(.prevTR, clTagHead q a), ⟨(q, a), hmem, by simp [hc]⟩, hpv⟩
            rw [hAnyR, hAnyL]
  obtain ⟨wf1, len1, lt1, ev1⟩ := hArrFold S (le_refl S)
  set r1 := (List.range S).foldl stepArr (CvpCellBuilder.init, [])
  set b1 := r1.1; set arrQ := r1.2
  have harrMap : ∀ p ∈ arrQ.map fun w => (CvpRel.same, w),
      p.1 ≠ .prevP ∧ (p.1 = .same → p.2 < b1.slots.length) ∧ (p.1 ≠ .same → p.2 < N) := by
    intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨w, hw, rfl⟩
    refine ⟨(by intro h; cases h), fun _ => ?_, fun h => False.elim (h rfl)⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
    have := lt1 idx (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using this
  obtain ⟨wf2, le2, lt2, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
    (fun _ => false) false (arrQ.map fun w => (.same, w)) b1 wf1 harrMap
  set r2 := b1.emitOrList (arrQ.map fun w => (.same, w))
  set r3 := r2.1.emitNot r2.2
  have wf3 : r3.1.WF N :=
    cvpBuilder_emit_wf wf2 (by intro h; cases h) (by intro h; cases h) (fun _ => lt2)
      (fun _ => by have := wf2.1; dsimp only; omega)
      (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
  have le13 : b1.slots.length ≤ r3.1.slots.length := by
    have : r2.1.slots.length < r3.1.slots.length := by simp [r3, CvpCellBuilder.emitNot, CvpCellBuilder.emit]
    omega
  have hnoArrLt : r3.2 < r3.1.slots.length := by simp [r3, CvpCellBuilder.emitNot, CvpCellBuilder.emit]
  have hnoArrEv (prevL prevC prevR : Nat → Bool) (isP0 : Bool) :
      (evalCvpBodySlots prevL prevC prevR isP0 r3.1.slots).getD r3.2 false =
        !((List.range S).any fun q' =>
          (evalCvpBodySlots prevL prevC prevR isP0 b1.slots).getD (arrQ.getD q' 0) false) := by
    obtain ⟨_, _, _, _, ev2⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0
      (arrQ.map fun w => (.same, w)) b1 wf1 harrMap
    obtain ⟨_, ev3⟩ := cvpBuilder_eval_emit prevL prevC prevR isP0 wf2.1 ⟨true, false, .same, r2.2, .same, 0⟩
    dsimp only [r3, CvpCellBuilder.emitNot]
    change (evalCvpBodySlots prevL prevC prevR isP0
      (r2.1.emit ⟨true, false, .same, r2.2, .same, 0⟩).1.slots).getD r2.1.slots.length false = _
    rw [ev3]; unfold evalCvpOp; dsimp only; rw [ev2]; congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hv⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_iff_getElem.mp hw
      exact ⟨q', by omega, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq'] using hv⟩
    · rintro ⟨q', hq', hv⟩
      have hqL : q' < arrQ.length := by omega
      exact ⟨(.same, arrQ[q']), ⟨arrQ[q'], List.getElem_mem hqL, rfl⟩,
        by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqL] using hv⟩
  let stepTag (acc : CvpCellBuilder × List Nat) (c : Nat) : CvpCellBuilder × List Nat :=
    if c < 3 then
      let rLeave := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.2.1.toNat == c && tr.2.2 == .right then some (.prevTC, clTagHead q a0) else none
      let lLeave := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.2.1.toNat == c && tr.2.2 == .left then some (.prevTC, clTagHead q a0) else none
      let (bA, wR) := acc.1.emitOrList rLeave
      let (bB, wL0) := bA.emitOrList lLeave
      let (bC, wL) := bB.emitAnd .same wL0 .same 2
      let (bD, wLeave) := bC.emitOr .same wR .same wL
      let (bE, wFrame) := bD.emitAnd .same r3.2 .prevTC (clTagSym c)
      let (bF, wOut) := bE.emitOr .same wLeave .same wFrame
      (bF, acc.2 ++ [wOut])
    else
      let q' := (c - 3) / 3; let a' := (c - 3) % 3
      let stayIn := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.1 == q' && tr.2.1.toNat == a' && tr.2.2 == .stay then
          some (.prevTC, clTagHead q a0) else none
      let clampIn := pairs.filterMap fun (q, a0) =>
        let tr := M.trans q (tapeSymOfNat a0) false
        if tr.1 == q' && tr.2.1.toNat == a' && tr.2.2 == .left then
          some (.prevTC, clTagHead q a0) else none
      let (bA, wS) := acc.1.emitOrList stayIn
      let (bB, wC0) := bA.emitOrList clampIn
      let (bC, wC) := bB.emitAnd .same wC0 .same 1
      let (bD, wHere) := bC.emitOr .same wS .same wC
      let (bE, wArr) := bD.emitAnd .same (arrQ.getD q' 0) .prevTC (clTagSym a')
      let (bF, wOut) := bE.emitOr .same wHere .same wArr
      (bF, acc.2 ++ [wOut])
  have hTagFold : ∀ (k : Nat), k ≤ N →
      let res := (List.range k).foldl stepTag (r3.1, [])
      res.1.WF N ∧ r3.1.slots.length ≤ res.1.slots.length ∧ res.2.length = k ∧
      (∀ c < k, res.2.getD c 0 < res.1.slots.length) ∧
      (∀ (prevL prevC prevR : Nat → Bool) (isP0 : Bool),
        (∀ i < r3.1.slots.length,
          (evalCvpBodySlots prevL prevC prevR isP0 res.1.slots).getD i false =
            (evalCvpBodySlots prevL prevC prevR isP0 r3.1.slots).getD i false) ∧
        (∀ c < k,
          (evalCvpBodySlots prevL prevC prevR isP0 res.1.slots).getD (res.2.getD c 0) false =
            if c < 3 then
              ((pairs.any fun (q, a0) =>
                  (M.trans q (tapeSymOfNat a0) false).2.1.toNat == c &&
                  ((M.trans q (tapeSymOfNat a0) false).2.2 == .right) &&
                  prevC (clTagHead q a0)) ||
               ((pairs.any fun (q, a0) =>
                  (M.trans q (tapeSymOfNat a0) false).2.1.toNat == c &&
                  ((M.trans q (tapeSymOfNat a0) false).2.2 == .left) &&
                  prevC (clTagHead q a0)) && !isP0)) ||
              ((evalCvpBodySlots prevL prevC prevR isP0 r3.1.slots).getD r3.2 false &&
               prevC (clTagSym c))
            else
              let q' := (c - 3) / 3; let a' := (c - 3) % 3
              ((pairs.any fun (q, a0) =>
                  (M.trans q (tapeSymOfNat a0) false).1 == q' &&
                  (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                  ((M.trans q (tapeSymOfNat a0) false).2.2 == .stay) &&
                  prevC (clTagHead q a0)) ||
               ((pairs.any fun (q, a0) =>
                  (M.trans q (tapeSymOfNat a0) false).1 == q' &&
                  (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                  ((M.trans q (tapeSymOfNat a0) false).2.2 == .left) &&
                  prevC (clTagHead q a0)) && isP0)) ||
              ((evalCvpBodySlots prevL prevC prevR isP0 b1.slots).getD (arrQ.getD q' 0) false &&
               prevC (clTagSym a')))) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨wf3, le_refl _, rfl, fun _ h => by omega,
          fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ h => by omega⟩⟩
    | succ k ih =>
        intro hk
        obtain ⟨wf0, le0, len0, lt0, ev0⟩ := ih (by omega)
        set acc0 := (List.range k).foldl stepTag (r3.1, [])
        have hfold : (List.range (k + 1)).foldl stepTag (r3.1, []) = stepTag acc0 k := by
          rw [List.range_succ, List.foldl_append]; rfl
        rw [hfold]
        have hfmWF (cond : Nat × Nat → Bool) (lenB : Nat) :
            ∀ p ∈ pairs.filterMap (fun (q, a0) =>
              if cond (q, a0) then some (CvpRel.prevTC, clTagHead q a0) else none),
              p.1 ≠ .prevP ∧ (p.1 = .same → p.2 < lenB) ∧ (p.1 ≠ .same → p.2 < N) := by
          intro p hp; simp only [List.mem_filterMap, pairs] at hp
          rcases hp with ⟨⟨q, a0⟩, hmem, hif⟩
          obtain ⟨hq, ha⟩ := (mem_cvpDetPairs M q a0).mp hmem
          split_ifs at hif; cases hif
          exact ⟨(fun h => by cases h), (fun h => by cases h),
            (fun _ => by unfold clTagHead N clNumCell; omega)⟩
        have hfmAny (prevL prevC prevR : Nat → Bool) (isP0 : Bool) (bb : CvpCellBuilder)
            (cond : Nat × Nat → Bool) :
            ((pairs.filterMap fun (q, a0) =>
              if cond (q, a0) then some (CvpRel.prevTC, clTagHead q a0) else none).any fun p =>
                match p.1 with
                | .same => (evalCvpBodySlots prevL prevC prevR isP0 bb.slots).getD p.2 false
                | .prevP => false | .prevTL => prevL p.2 | .prevTC => prevC p.2
                | .prevTR => prevR p.2) =
            pairs.any fun (q, a0) => cond (q, a0) && prevC (clTagHead q a0) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filterMap, Bool.and_eq_true]
          constructor
          · rintro ⟨p, ⟨⟨q, a0⟩, hmem, hif⟩, hpv⟩
            split_ifs at hif with hc; cases hif; exact ⟨(q, a0), hmem, hc, hpv⟩
          · rintro ⟨⟨q, a0⟩, hmem, hc, hpv⟩
            exact ⟨(.prevTC, clTagHead q a0), ⟨(q, a0), hmem, by simp [hc]⟩, hpv⟩
        by_cases hk3 : k < 3
        · let rLeave := pairs.filterMap fun (q, a0) =>
            if ((M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .right)) then
              some (CvpRel.prevTC, clTagHead q a0) else none
          let lLeave := pairs.filterMap fun (q, a0) =>
            if ((M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .left)) then
              some (CvpRel.prevTC, clTagHead q a0) else none
          have hrW := hfmWF (fun (q, a0) => (M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
            ((M.trans q (tapeSymOfNat a0) false).2.2 == .right)) acc0.1.slots.length
          obtain ⟨wfA, leA, ltA, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
            (fun _ => false) false rLeave acc0.1 wf0 hrW
          set bA := acc0.1.emitOrList rLeave
          have hlW := hfmWF (fun (q, a0) => (M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
            ((M.trans q (tapeSymOfNat a0) false).2.2 == .left)) bA.1.slots.length
          obtain ⟨wfB, leB, ltB, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
            (fun _ => false) false lLeave bA.1 wfA hlW
          set bB := bA.1.emitOrList lLeave
          set bC := bB.1.emitAnd .same bB.2 .same 2
          have wfC : bC.1.WF N := cvpBuilder_emit_wf wfB (by intro h; cases h) (by intro h; cases h) (fun _ => ltB)
            (fun _ => by have := wfB.1; dsimp only; omega)
            (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          set bD := bC.1.emitOr .same bA.2 .same bC.2
          have ltA_C : bA.2 < bC.1.slots.length := by
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            omega
          have ltC : bC.2 < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
          have wfD : bD.1.WF N := cvpBuilder_emit_wf wfC (by intro h; cases h) (by intro h; cases h) (fun _ => ltA_C)
            (fun _ => ltC) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          set bE := bD.1.emitAnd .same r3.2 .prevTC (clTagSym k)
          have hnoArrD : r3.2 < bD.1.slots.length := by
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bC.1.slots.length < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            omega
          have wfE : bE.1.WF N := cvpBuilder_emit_wf wfD (by intro h; cases h) (by intro h; cases h) (fun _ => hnoArrD)
            (fun h => by cases h) (fun h => False.elim (h rfl))
            (fun _ => by dsimp only; unfold clTagSym N clNumCell; omega)
          set bF := bE.1.emitOr .same bD.2 .same bE.2
          have ltD_E : bD.2 < bE.1.slots.length := by
            have : bD.2 < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            have : bD.1.slots.length < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            omega
          have ltE : bE.2 < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
          have wfF : bF.1.WF N := cvpBuilder_emit_wf wfE (by intro h; cases h) (by intro h; cases h) (fun _ => ltD_E)
            (fun _ => ltE) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          have hstepEq : stepTag acc0 k = (bF.1, acc0.2 ++ [bF.2]) := by
            dsimp only [stepTag]; simp only [hk3, ↓reduceIte]; rfl
          rw [hstepEq]
          have hlenChain : acc0.1.slots.length ≤ bF.1.slots.length := by
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bC.1.slots.length < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            have : bD.1.slots.length < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bE.1.slots.length < bF.1.slots.length := by simp [bF, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            omega
          refine ⟨wfF, Nat.le_trans le0 hlenChain, by simp [len0], fun c hc => ?_,
            fun prevL prevC prevR isP0 => ?_⟩
          · by_cases hlt : c < k
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              exact Nat.lt_of_lt_of_le (lt0 c hlt) hlenChain
            · have hcEq : c = k := by omega
              subst c
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
              simp [bF, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
          · obtain ⟨_, _, _, prefA, evA⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 rLeave acc0.1 wf0 hrW
            obtain ⟨_, _, _, prefB, evB⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 lLeave bA.1 wfA hlW
            obtain ⟨prefC, evC⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfB.1 ⟨false, true, .same, bB.2, .same, 2⟩
            obtain ⟨prefD, evD⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfC.1 ⟨true, true, .same, bA.2, .same, bC.2⟩
            obtain ⟨prefE, evE⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfD.1
                ⟨false, true, .same, r3.2, .prevTC, clTagSym k⟩
            obtain ⟨prefF, evF⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfE.1 ⟨true, true, .same, bD.2, .same, bE.2⟩
            have hprefAll (i : Nat) (hi : i < acc0.1.slots.length) :
                (evalCvpBodySlots prevL prevC prevR isP0 bF.1.slots).getD i false =
                  (evalCvpBodySlots prevL prevC prevR isP0 acc0.1.slots).getD i false := by
              have h1 : i < bA.1.slots.length := Nat.lt_of_lt_of_le hi leA
              have h2 : i < bB.1.slots.length := Nat.lt_of_lt_of_le h1 leB
              have h3 : i < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]; omega
              have h4 : i < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]; omega
              have h5 : i < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]; omega
              dsimp only [bF, CvpCellBuilder.emitOr]
              rw [prefF i h5]
              dsimp only [bE, CvpCellBuilder.emitAnd]
              rw [prefE i h4]
              dsimp only [bD, CvpCellBuilder.emitOr]
              rw [prefD i h3]
              dsimp only [bC, CvpCellBuilder.emitAnd]
              rw [prefC i h2, prefB i h1, prefA i hi]
            refine ⟨fun i hi => by rw [hprefAll i (Nat.lt_of_lt_of_le hi le0), (ev0 prevL prevC prevR isP0).1 i hi],
              fun c hc => ?_⟩
            by_cases hlt : c < k
            · have hget : (acc0.2 ++ [bF.2]).getD c 0 = acc0.2.getD c 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
              dsimp only
              rw [hget, hprefAll _ (lt0 c hlt)]
              exact (ev0 prevL prevC prevR isP0).2 c hlt
            · have hcEq : c = k := by omega
              subst c
              have hget : (acc0.2 ++ [bF.2]).getD k 0 = bF.2 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
                rfl
              dsimp only
              rw [hget]
              simp only [hk3, ↓reduceIte]
              change (evalCvpBodySlots prevL prevC prevR isP0 bF.1.slots).getD bE.1.slots.length false = _
              dsimp only [bF, CvpCellBuilder.emitOr]
              rw [evF]; unfold evalCvpOp; dsimp only
              have hD_lt : bD.2 < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
              have hbE2 : bE.2 = bD.1.slots.length := rfl
              rw [hbE2]
              dsimp only [bE, CvpCellBuilder.emitAnd]
              rw [evE]; unfold evalCvpOp; dsimp only
              have hr3_D : (evalCvpBodySlots prevL prevC prevR isP0 bD.1.slots).getD r3.2 false =
                  (evalCvpBodySlots prevL prevC prevR isP0 r3.1.slots).getD r3.2 false := by
                have hr3_acc : r3.2 < acc0.1.slots.length := Nat.lt_of_lt_of_le hnoArrLt le0
                have h1 : r3.2 < bA.1.slots.length := Nat.lt_of_lt_of_le hr3_acc leA
                have h2 : r3.2 < bB.1.slots.length := Nat.lt_of_lt_of_le h1 leB
                have h3 : r3.2 < bC.1.slots.length := by
                  have : bB.1.slots.length < bC.1.slots.length := by
                    simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
                  omega
                dsimp only [bD, CvpCellBuilder.emitOr]
                rw [prefD _ h3]
                dsimp only [bC, CvpCellBuilder.emitAnd]
                rw [prefC _ h2, prefB _ h1, prefA _ hr3_acc,
                  (ev0 prevL prevC prevR isP0).1 _ hnoArrLt]
              rw [hr3_D, prefE _ hD_lt]
              have hbD2 : bD.2 = bC.1.slots.length := rfl
              rw [hbD2]
              dsimp only [bD, CvpCellBuilder.emitOr]
              rw [evD]; unfold evalCvpOp; dsimp only
              have h2val := (cvpBuilder_eval_012 prevL prevC prevR isP0 wfB).2.2
              have hbC2 : bC.2 = bB.1.slots.length := rfl
              rw [hbC2]
              dsimp only [bC, CvpCellBuilder.emitAnd]
              rw [prefC _ (Nat.lt_of_lt_of_le ltA leB), prefB _ ltA, evC]; unfold evalCvpOp; dsimp only
              rw [evA, evB, h2val]
              rw [hfmAny prevL prevC prevR isP0 acc0.1 (fun (q, a0) =>
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .right)),
                hfmAny prevL prevC prevR isP0 bA.1 (fun (q, a0) =>
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == k &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .left))]
        · set q' := (k - 3) / 3; set a' := (k - 3) % 3
          have hq'S : q' < S := by unfold N clNumCell at hk; omega
          have ha'3 : a' < 3 := by omega
          let stayIn := pairs.filterMap fun (q, a0) =>
            if ((M.trans q (tapeSymOfNat a0) false).1 == q' &&
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .stay)) then
              some (CvpRel.prevTC, clTagHead q a0) else none
          let clampIn := pairs.filterMap fun (q, a0) =>
            if ((M.trans q (tapeSymOfNat a0) false).1 == q' &&
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .left)) then
              some (CvpRel.prevTC, clTagHead q a0) else none
          have hsW := hfmWF (fun (q, a0) => (M.trans q (tapeSymOfNat a0) false).1 == q' &&
            (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
            ((M.trans q (tapeSymOfNat a0) false).2.2 == .stay)) acc0.1.slots.length
          obtain ⟨wfA, leA, ltA, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
            (fun _ => false) false stayIn acc0.1 wf0 hsW
          set bA := acc0.1.emitOrList stayIn
          have hcW := hfmWF (fun (q, a0) => (M.trans q (tapeSymOfNat a0) false).1 == q' &&
            (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
            ((M.trans q (tapeSymOfNat a0) false).2.2 == .left)) bA.1.slots.length
          obtain ⟨wfB, leB, ltB, _, _⟩ := cvpBuilder_emitOrList_spec (fun _ => false) (fun _ => false)
            (fun _ => false) false clampIn bA.1 wfA hcW
          set bB := bA.1.emitOrList clampIn
          set bC := bB.1.emitAnd .same bB.2 .same 1
          have wfC : bC.1.WF N := cvpBuilder_emit_wf wfB (by intro h; cases h) (by intro h; cases h) (fun _ => ltB)
            (fun _ => by have := wfB.1; dsimp only; omega)
            (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          set bD := bC.1.emitOr .same bA.2 .same bC.2
          have ltA_C : bA.2 < bC.1.slots.length := by
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            omega
          have ltC : bC.2 < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
          have wfD : bD.1.WF N := cvpBuilder_emit_wf wfC (by intro h; cases h) (by intro h; cases h) (fun _ => ltA_C)
            (fun _ => ltC) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          set bE := bD.1.emitAnd .same (arrQ.getD q' 0) .prevTC (clTagSym a')
          have harrD : arrQ.getD q' 0 < bD.1.slots.length := by
            have hlt_b1 := lt1 q' hq'S
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bC.1.slots.length < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            omega
          have wfE : bE.1.WF N := cvpBuilder_emit_wf wfD (by intro h; cases h) (by intro h; cases h) (fun _ => harrD)
            (fun h => by cases h) (fun h => False.elim (h rfl))
            (fun _ => by dsimp only; unfold clTagSym N clNumCell; omega)
          set bF := bE.1.emitOr .same bD.2 .same bE.2
          have ltD_E : bD.2 < bE.1.slots.length := by
            have : bD.2 < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            have : bD.1.slots.length < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            omega
          have ltE : bE.2 < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
          have wfF : bF.1.WF N := cvpBuilder_emit_wf wfE (by intro h; cases h) (by intro h; cases h) (fun _ => ltD_E)
            (fun _ => ltE) (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
          have hstepEq : stepTag acc0 k = (bF.1, acc0.2 ++ [bF.2]) := by
            dsimp only [stepTag]; simp only [hk3, ↓reduceIte]; rfl
          rw [hstepEq]
          have hlenChain : acc0.1.slots.length ≤ bF.1.slots.length := by
            have : bB.1.slots.length < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bC.1.slots.length < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            have : bD.1.slots.length < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
            have : bE.1.slots.length < bF.1.slots.length := by simp [bF, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
            omega
          refine ⟨wfF, Nat.le_trans le0 hlenChain, by simp [len0], fun c hc => ?_,
            fun prevL prevC prevR isP0 => ?_⟩
          · by_cases hlt : c < k
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              exact Nat.lt_of_lt_of_le (lt0 c hlt) hlenChain
            · have hcEq : c = k := by omega
              subst c
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
              simp [bF, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
          · obtain ⟨_, _, _, prefA, evA⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 stayIn acc0.1 wf0 hsW
            obtain ⟨_, _, _, prefB, evB⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0 clampIn bA.1 wfA hcW
            obtain ⟨prefC, evC⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfB.1 ⟨false, true, .same, bB.2, .same, 1⟩
            obtain ⟨prefD, evD⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfC.1 ⟨true, true, .same, bA.2, .same, bC.2⟩
            obtain ⟨prefE, evE⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfD.1
                ⟨false, true, .same, arrQ.getD q' 0, .prevTC, clTagSym a'⟩
            obtain ⟨prefF, evF⟩ :=
              cvpBuilder_eval_emit prevL prevC prevR isP0 wfE.1 ⟨true, true, .same, bD.2, .same, bE.2⟩
            have hprefAll (i : Nat) (hi : i < acc0.1.slots.length) :
                (evalCvpBodySlots prevL prevC prevR isP0 bF.1.slots).getD i false =
                  (evalCvpBodySlots prevL prevC prevR isP0 acc0.1.slots).getD i false := by
              have h1 : i < bA.1.slots.length := Nat.lt_of_lt_of_le hi leA
              have h2 : i < bB.1.slots.length := Nat.lt_of_lt_of_le h1 leB
              have h3 : i < bC.1.slots.length := by simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]; omega
              have h4 : i < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]; omega
              have h5 : i < bE.1.slots.length := by simp [bE, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]; omega
              dsimp only [bF, CvpCellBuilder.emitOr]
              rw [prefF i h5]
              dsimp only [bE, CvpCellBuilder.emitAnd]
              rw [prefE i h4]
              dsimp only [bD, CvpCellBuilder.emitOr]
              rw [prefD i h3]
              dsimp only [bC, CvpCellBuilder.emitAnd]
              rw [prefC i h2, prefB i h1, prefA i hi]
            refine ⟨fun i hi => by rw [hprefAll i (Nat.lt_of_lt_of_le hi le0), (ev0 prevL prevC prevR isP0).1 i hi],
              fun c hc => ?_⟩
            by_cases hlt : c < k
            · have hget : (acc0.2 ++ [bF.2]).getD c 0 = acc0.2.getD c 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                  ← List.getD_eq_getElem?_getD]
              dsimp only
              rw [hget, hprefAll _ (lt0 c hlt)]
              exact (ev0 prevL prevC prevR isP0).2 c hlt
            · have hcEq : c = k := by omega
              subst c
              have hget : (acc0.2 ++ [bF.2]).getD k 0 = bF.2 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len0, Nat.sub_self]
                rfl
              dsimp only
              rw [hget]
              simp only [hk3, ↓reduceIte]
              change (evalCvpBodySlots prevL prevC prevR isP0 bF.1.slots).getD bE.1.slots.length false = _
              dsimp only [bF, CvpCellBuilder.emitOr]
              rw [evF]; unfold evalCvpOp; dsimp only
              have hD_lt : bD.2 < bD.1.slots.length := by simp [bD, CvpCellBuilder.emitOr, CvpCellBuilder.emit]
              have hbE2 : bE.2 = bD.1.slots.length := rfl
              rw [hbE2]
              dsimp only [bE, CvpCellBuilder.emitAnd]
              rw [evE]; unfold evalCvpOp; dsimp only
              have harr_D : (evalCvpBodySlots prevL prevC prevR isP0 bD.1.slots).getD (arrQ.getD q' 0) false =
                  (evalCvpBodySlots prevL prevC prevR isP0 b1.slots).getD (arrQ.getD q' 0) false := by
                have hlt_b1 := lt1 q' hq'S
                have hlt_r3 : arrQ.getD q' 0 < r3.1.slots.length := Nat.lt_of_lt_of_le hlt_b1 le13
                have hlt_acc : arrQ.getD q' 0 < acc0.1.slots.length := Nat.lt_of_lt_of_le hlt_r3 le0
                have h1 : arrQ.getD q' 0 < bA.1.slots.length := Nat.lt_of_lt_of_le hlt_acc leA
                have h2 : arrQ.getD q' 0 < bB.1.slots.length := Nat.lt_of_lt_of_le h1 leB
                have h3 : arrQ.getD q' 0 < bC.1.slots.length := by
                  have : bB.1.slots.length < bC.1.slots.length := by
                    simp [bC, CvpCellBuilder.emitAnd, CvpCellBuilder.emit]
                  omega
                obtain ⟨_, _, _, pref2, _⟩ := cvpBuilder_emitOrList_spec prevL prevC prevR isP0
                  (arrQ.map fun w => (.same, w)) b1 wf1 harrMap
                obtain ⟨pref3, _⟩ := cvpBuilder_eval_emit prevL prevC prevR isP0 wf2.1
                  ⟨true, false, .same, r2.2, .same, 0⟩
                dsimp only [bD, CvpCellBuilder.emitOr]
                rw [prefD _ h3]
                dsimp only [bC, CvpCellBuilder.emitAnd]
                rw [prefC _ h2, prefB _ h1, prefA _ hlt_acc,
                  (ev0 prevL prevC prevR isP0).1 _ hlt_r3]
                dsimp only [r3, CvpCellBuilder.emitNot]
                rw [pref3 _ (Nat.lt_of_lt_of_le hlt_b1 le2), pref2 _ hlt_b1]
              rw [harr_D, prefE _ hD_lt]
              have hbD2 : bD.2 = bC.1.slots.length := rfl
              rw [hbD2]
              dsimp only [bD, CvpCellBuilder.emitOr]
              rw [evD]; unfold evalCvpOp; dsimp only
              have h1val := (cvpBuilder_eval_012 prevL prevC prevR isP0 wfB).2.1
              have hbC2 : bC.2 = bB.1.slots.length := rfl
              rw [hbC2]
              dsimp only [bC, CvpCellBuilder.emitAnd]
              rw [prefC _ (Nat.lt_of_lt_of_le ltA leB), prefB _ ltA, evC]; unfold evalCvpOp; dsimp only
              rw [evA, evB, h1val]
              rw [hfmAny prevL prevC prevR isP0 acc0.1 (fun (q, a0) =>
                (M.trans q (tapeSymOfNat a0) false).1 == q' &&
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .stay)),
                hfmAny prevL prevC prevR isP0 bA.1 (fun (q, a0) =>
                (M.trans q (tapeSymOfNat a0) false).1 == q' &&
                (M.trans q (tapeSymOfNat a0) false).2.1.toNat == a' &&
                ((M.trans q (tapeSymOfNat a0) false).2.2 == .left))]
  obtain ⟨wfEnd, _, lenEnd, ltEnd, evEnd⟩ := hTagFold N (le_refl N)
  refine ⟨wfEnd, lenEnd, ltEnd, fun m p cfg hq hhd hp => ?_⟩
  intro prevL prevC prevR vals c hc
  change (evalCvpBodySlots prevL prevC prevR (p == 0)
    ((List.range N).foldl stepTag (r3.1, [])).1.slots).getD
    (((List.range N).foldl stepTag (r3.1, [])).2.getD c 0) false = _
  rw [(evEnd prevL prevC prevR (p == 0)).2 c hc]
  -- Simplify `prevL/prevC/prevR` on `clTagHead` and `clTagSym`
  set h := cfg.head; set q := cfg.state; set a := (cfg.tape h).toNat
  set tr := M.trans q (cfg.tape h) false
  have ha3 : a < 3 := tapeSym_toNat_lt _
  have htr_q : tr.1 < S := Nat.mod_lt _ (Nat.succ_pos _)
  have htr_a : tr.2.1.toNat < 3 := tapeSym_toNat_lt _
  have hPrevHead (p' : Nat) (q0 a0 : Nat) (ha0 : a0 < 3) :
      (clTagHead q0 a0 = clExpectedTag cfg p') ↔ (p' = h ∧ q0 = q ∧ a0 = a) := by
    unfold clExpectedTag clTagHead clTagSym
    split_ifs with hpe
    · subst hpe; constructor
      · intro heq
        have ha3' : (cfg.tape cfg.head).toNat < 3 := tapeSym_toNat_lt _
        refine ⟨rfl, ?_, ?_⟩
        · dsimp only [q]; omega
        · dsimp only [a, h]; omega
      · rintro ⟨_, rfl, rfl⟩; rfl
    · have := tapeSym_toNat_lt (cfg.tape p')
      exact ⟨fun heq => by omega, fun ⟨hp', _, _⟩ => False.elim (hpe hp')⟩
  have hPrevSym (p' : Nat) (a0 : Nat) (ha0 : a0 < 3) :
      (clTagSym a0 = clExpectedTag cfg p') ↔ (p' ≠ h ∧ a0 = (cfg.tape p').toNat) := by
    unfold clExpectedTag clTagHead clTagSym
    split_ifs with hpe
    · exact ⟨fun heq => by omega, fun ⟨hne, _⟩ => False.elim (hne hpe)⟩
    · exact ⟨fun heq => ⟨hpe, heq⟩, fun ⟨_, heq⟩ => heq⟩
  have hArrQ (q' : Nat) (hq' : q' < S) :
      (evalCvpBodySlots prevL prevC prevR (p == 0) b1.slots).getD (arrQ.getD q' 0) false =
        decide ((0 < p ∧ p - 1 = h ∧ tr.1 = q' ∧ tr.2.2 = .right) ∨
                (p + 1 < 2 ^ m ∧ p + 1 = h ∧ tr.1 = q' ∧ tr.2.2 = .left)) := by
    rw [ev1 prevL prevC prevR (p == 0) q' hq']
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      prevL, prevR, pairs]
    constructor
    · rintro (⟨⟨q0, a0⟩, hmem, ⟨h1, h2⟩, hpos, htag⟩ | ⟨⟨q0, a0⟩, hmem, ⟨h1, h2⟩, hlt, htag⟩)
      · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
        obtain ⟨hp1, rfl, rfl⟩ := (hPrevHead (p - 1) q0 a0 ha0).mp htag
        simp only [a, tapeSymOfNat_toNat] at h1 h2; left; exact ⟨hpos, hp1, h1, h2⟩
      · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
        obtain ⟨hp1, rfl, rfl⟩ := (hPrevHead (p + 1) q0 a0 ha0).mp htag
        simp only [a, tapeSymOfNat_toNat] at h1 h2; right; exact ⟨hlt, hp1, h1, h2⟩
    · rintro (⟨hpos, hp1, h1, h2⟩ | ⟨hlt, hp1, h1, h2⟩)
      · left; refine ⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
          ⟨by simpa [a, tr] using h1, by simpa [a, tr] using h2⟩, hpos,
          (hPrevHead (p - 1) q a ha3).mpr ⟨hp1, rfl, rfl⟩⟩
      · right; refine ⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
          ⟨by simpa [a, tr] using h1, by simpa [a, tr] using h2⟩, hlt,
          (hPrevHead (p + 1) q a ha3).mpr ⟨hp1, rfl, rfl⟩⟩
  have hNoArr : (evalCvpBodySlots prevL prevC prevR (p == 0) r3.1.slots).getD r3.2 false =
      !decide ((0 < p ∧ p - 1 = h ∧ tr.2.2 = .right) ∨ (p + 1 < 2 ^ m ∧ p + 1 = h ∧ tr.2.2 = .left)) := by
    rw [hnoArrEv]; congr 1; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨q', hq', hv⟩
      rw [hArrQ q' hq'] at hv; simp only [decide_eq_true_eq] at hv
      rcases hv with ⟨h1, h2, _, h4⟩ | ⟨h1, h2, _, h4⟩
      · left; exact ⟨h1, h2, h4⟩
      · right; exact ⟨h1, h2, h4⟩
    · rintro (⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩)
      · refine ⟨tr.1, htr_q, ?_⟩; rw [hArrQ tr.1 htr_q]; exact decide_eq_true (Or.inl ⟨h1, h2, rfl, h4⟩)
      · refine ⟨tr.1, htr_q, ?_⟩; rw [hArrQ tr.1 htr_q]; exact decide_eq_true (Or.inr ⟨h1, h2, rfl, h4⟩)
  have hStepDef : M.step false cfg =
      { state := tr.1
        head := match tr.2.2 with | .stay => h | .left => h - 1 | .right => h + 1
        tape := fun p' => if p' = h then tr.2.1 else cfg.tape p' } := rfl
  rw [hStepDef]
  by_cases hc3 : c < 3
  · simp only [hc3, ↓reduceIte, hNoArr]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not, prevC, pairs]
    cases hd : tr.2.2 with
    | stay =>
        simp only [reduceCtorEq, false_and, and_false, exists_false, or_false, false_or,
          not_or, not_false_eq_true, true_and, and_true]
        by_cases hph : p = h
        · subst hph
          simp only [clExpectedTag, ↓reduceIte, clTagHead, clTagSym]
          constructor
          · rintro ((⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩, _⟩) | htag)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
            · exact False.elim (((hPrevSym h c hc3).mp htag).1 rfl)
          · intro heq; omega
        · simp only [clExpectedTag, hph, ↓reduceIte, clTagSym]
          constructor
          · rintro ((⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩) | htag)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
            · exact ((hPrevSym p c hc3).mp htag).2
          · intro heq; right; exact (hPrevSym p c hc3).mpr ⟨hph, heq⟩
    | right =>
        by_cases hph : p = h
        · subst hph; simp only [clExpectedTag, show h ≠ h + 1 by omega, ↓reduceIte, clTagSym]
          constructor
          · rintro ((⟨⟨q0, a0⟩, hmem, ⟨h1, _⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩, _⟩) | ⟨_, htag⟩)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h1; exact h1.symm
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
            · exact False.elim (((hPrevSym h c hc3).mp htag).1 rfl)
          · intro heq; left; left; refine ⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
              ⟨by simpa [a, tr] using heq.symm, by simpa [a, tr] using hd⟩,
              (hPrevHead h q a ha3).mpr ⟨rfl, rfl, rfl⟩⟩
        · by_cases hpR : p = h + 1
          · subst hpR; simp only [clExpectedTag, clTagHead, ↓reduceIte, show h + 1 ≠ h by omega,
              show 0 < h + 1 by omega, show h + 1 - 1 = h by omega, true_and, true_or,
              not_true_eq_false, false_and, or_false]
            constructor
            · rintro (⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead (h + 1) q0 a0 ha0).mp htag).1)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead (h + 1) q0 a0 ha0).mp htag).1)
            · intro heq; omega
          · simp only [clExpectedTag, clTagSym, hpR, hph, ↓reduceIte]
            have hneL : ¬ (0 < p ∧ p - 1 = h) := by omega
            have hnoArr : ¬ (0 < p ∧ p - 1 = h ∧ True ∨ p + 1 < 2 ^ m ∧ p + 1 = h ∧ TapeDir.right = TapeDir.left) := by
              rintro (⟨h1, h2, _⟩ | ⟨_, _, h3⟩); exact hneL ⟨h1, h2⟩; cases h3
            simp only [hnoArr, not_false_eq_true, true_and]
            constructor
            · rintro ((⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩) | htag)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
              · exact ((hPrevSym p c hc3).mp htag).2
            · intro heq; right; exact (hPrevSym p c hc3).mpr ⟨hph, heq⟩
    | left =>
        by_cases hph : p = h
        · subst hph
          by_cases hh0 : h = 0
          · simp only [hh0, clExpectedTag, clTagHead, Nat.zero_sub, ↓reduceIte,
              not_true_eq_false, and_false, or_false, beq_self_eq_true, Bool.not_true, Bool.and_false]
            constructor
            · rintro ((⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨_, hne⟩) | ⟨_, htag⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead 0 q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
              · cases hne
              · exact False.elim (((hPrevSym 0 c hc3).mp htag).1 hh0.symm)
            · intro heq; omega
          · simp only [clExpectedTag, clTagSym, show h ≠ h - 1 by omega, ↓reduceIte, hh0,
              beq_iff_eq, not_false_eq_true, and_true]
            constructor
            · rintro ((⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, ⟨h1, _⟩, htag⟩, _⟩) | ⟨_, htag⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h1; exact h1.symm
              · exact False.elim (((hPrevSym h c hc3).mp htag).1 rfl)
            · intro heq; left; right
              refine ⟨⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
                ⟨by simpa [a, tr] using heq.symm, by simpa [a, tr] using hd⟩,
                (hPrevHead h q a ha3).mpr ⟨rfl, rfl, rfl⟩⟩, by simp [hh0]⟩
        · by_cases hpL : p = h - 1
          · subst hpL
            have hhpos : 0 < h := by omega
            have hp1h : h - 1 + 1 = h := by omega
            have hp1lt : h - 1 + 1 < 2 ^ m := by omega
            have hyesArr : 0 < h - 1 ∧ h - 1 - 1 = h ∧ TapeDir.left = TapeDir.right ∨
                h - 1 + 1 < 2 ^ m ∧ h - 1 + 1 = h ∧ True := Or.inr ⟨hp1lt, hp1h, trivial⟩
            simp only [clExpectedTag, clTagHead, ↓reduceIte, hph, hyesArr,
              not_true_eq_false, false_and, or_false]
            constructor
            · rintro (⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead (h - 1) q0 a0 ha0).mp htag).1)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead (h - 1) q0 a0 ha0).mp htag).1)
            · intro heq; omega
          · simp only [clExpectedTag, clTagSym, hpL, hph, ↓reduceIte]
            have hneR : ¬ (p + 1 < 2 ^ m ∧ p + 1 = h) := by omega
            have hnoArr : ¬ (0 < p ∧ p - 1 = h ∧ TapeDir.left = TapeDir.right ∨
                p + 1 < 2 ^ m ∧ p + 1 = h ∧ True) := by
              rintro (⟨_, _, h1⟩ | ⟨h1, h2, _⟩); cases h1; exact hneR ⟨h1, h2⟩
            simp only [hnoArr, not_false_eq_true, true_and]
            constructor
            · rintro ((⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩) | htag)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
              · exact ((hPrevSym p c hc3).mp htag).2
            · intro heq; right; exact (hPrevSym p c hc3).mpr ⟨hph, heq⟩
  · simp only [hc3, ↓reduceIte]
    set q' := (c - 3) / 3; set a' := (c - 3) % 3
    have hq'S : q' < S := by unfold N clNumCell at hc; omega
    have ha'3 : a' < 3 := by omega
    have hcEq : c = clTagHead q' a' := by unfold clTagHead; omega
    rw [hArrQ q' hq'S]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
      prevC, pairs]
    cases hd : tr.2.2 with
    | stay =>
        simp only [reduceCtorEq, and_false, false_and, or_false, exists_false]
        by_cases hph : p = h
        · subst hph; simp only [hcEq, clExpectedTag, clTagHead, ↓reduceIte]
          constructor
          · rintro (⟨⟨q0, a0⟩, hmem, ⟨⟨h1, h2⟩, _⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩, _⟩)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h1 h2; rw [h1, h2]
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead h q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
          · intro heq
            have h1 : tr.1 = q' := by omega
            have h2 : tr.2.1.toNat = a' := by omega
            left; exact ⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
              ⟨⟨by simpa [a, tr] using h1, by simpa [a, tr] using h2⟩, by simpa [a, tr] using hd⟩,
              (hPrevHead h q a ha3).mpr ⟨rfl, rfl, rfl⟩⟩
        · simp only [hcEq, clExpectedTag, clTagHead, clTagSym, hph, ↓reduceIte]
          have := tapeSym_toNat_lt (cfg.tape p)
          constructor
          · rintro (⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim (hph ((hPrevHead p q0 a0 ha0).mp htag).1)
          · intro heq; omega
    | right =>
        simp only [reduceCtorEq, and_false, false_and, or_false, exists_false, false_or]
        by_cases hpR : p = h + 1
        · subst hpR; simp only [hcEq, clExpectedTag, clTagHead, ↓reduceIte,
            show h + 1 ≠ h by omega, show 0 < h + 1 by omega,
            show h + 1 - 1 = h by omega, true_and, and_true]
          constructor
          · rintro ((⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩) | ⟨h1, htag⟩)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim ((show h + 1 ≠ h by omega) ((hPrevHead (h + 1) q0 a0 ha0).mp htag).1)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim ((show h + 1 ≠ h by omega) ((hPrevHead (h + 1) q0 a0 ha0).mp htag).1)
            · have h2 := ((hPrevSym (h + 1) a' ha'3).mp htag).2; rw [h1, h2]
          · intro heq; right
            have hlt_t := tapeSym_toNat_lt (cfg.tape (h + 1))
            have h1 : tr.1 = q' := by omega
            have h2 : a' = (cfg.tape (h + 1)).toNat := by omega
            exact ⟨h1, (hPrevSym (h + 1) a' ha'3).mpr ⟨by omega, h2⟩⟩
        · simp only [hcEq, clExpectedTag, clTagHead, clTagSym, hpR, ↓reduceIte]
          have hneL : ¬ (0 < p ∧ p - 1 = h ∧ tr.1 = q' ∧ True) := fun ⟨h1, h2, _, _⟩ => hpR (by omega)
          simp only [hneL, false_and, or_false]
          constructor
          · rintro (⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩, _⟩)
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead p q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
            · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              obtain ⟨_, rfl, rfl⟩ := (hPrevHead p q0 a0 ha0).mp htag
              simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
          · intro heq; split_ifs at heq with hph
            · omega
            · have := tapeSym_toNat_lt (cfg.tape p); omega
    | left =>
        simp only [reduceCtorEq, and_false, false_and, false_or, exists_false]
        by_cases hh0 : h = 0
        · have hcfgH : cfg.head = 0 := hh0
          simp only [hh0, hcfgH, Nat.zero_sub]
          by_cases hp0 : p = 0
          · subst hp0; simp only [hcEq, clExpectedTag, clTagHead, ↓reduceIte,
              show ¬ (0 + 1 = 0) by omega, false_and, and_false, or_false, and_true, beq_self_eq_true]
            constructor
            · rintro (⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨⟨q0, a0⟩, hmem, ⟨⟨h1, h2⟩, _⟩, htag⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead 0 q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead 0 q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h1 h2; rw [h1, h2]
            · intro heq; right
              have h1 : tr.1 = q' := by omega
              have h2 : tr.2.1.toNat = a' := by omega
              exact ⟨(q, a), (mem_cvpDetPairs M q a).mpr ⟨hq, ha3⟩,
                ⟨⟨by simpa [a, tr] using h1, by simpa [a, tr] using h2⟩, by simpa [a, tr] using hd⟩,
                (hPrevHead 0 q a ha3).mpr ⟨hh0.symm, rfl, rfl⟩⟩
          · simp only [hcEq, clExpectedTag, clTagHead, clTagSym, hp0, ↓reduceIte,
              and_false, or_false, false_or, show ¬ (p + 1 = 0) by omega, false_and]
            constructor
            · rintro ⟨⟨q0, a0⟩, hmem, _, htag⟩
              obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
              exact False.elim (hp0 (hh0 ▸ ((hPrevHead p q0 a0 ha0).mp htag).1))
            · intro heq; have := tapeSym_toNat_lt (cfg.tape p); omega
        · by_cases hpL : p = h - 1
          · subst hpL
            have hp1h : h - 1 + 1 = h := by omega
            have hlt_h : h < 2 ^ m := by omega
            have hne : h - 1 ≠ h := by omega
            simp only [hcEq, clExpectedTag, clTagHead, ↓reduceIte, hne, hp1h, hlt_h, true_and, and_true]
            constructor
            · rintro ((⟨⟨q0, a0⟩, hmem, _, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, _⟩) | ⟨h1, htag⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hne ((hPrevHead (h - 1) q0 a0 ha0).mp htag).1)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                exact False.elim (hne ((hPrevHead (h - 1) q0 a0 ha0).mp htag).1)
              · have h2 := ((hPrevSym (h - 1) a' ha'3).mp htag).2; rw [h1, h2]
            · intro heq; right
              have hlt_t := tapeSym_toNat_lt (cfg.tape (h - 1))
              have h1 : tr.1 = q' := by omega
              have h2 : a' = (cfg.tape (h - 1)).toNat := by omega
              exact ⟨h1, (hPrevSym (h - 1) a' ha'3).mpr ⟨hne, h2⟩⟩
          · simp only [hcEq, clExpectedTag, clTagHead, clTagSym, hpL, ↓reduceIte]
            have hneR : ¬ (p + 1 < 2 ^ m ∧ p + 1 = h ∧ tr.1 = q' ∧ True) := fun ⟨_, h2, _, _⟩ => hpL (by omega)
            simp only [hneR, false_and, or_false]
            constructor
            · rintro (⟨⟨q0, a0⟩, hmem, ⟨_, h2⟩, htag⟩ | ⟨⟨⟨q0, a0⟩, hmem, _, htag⟩, hp0⟩)
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                obtain ⟨_, rfl, rfl⟩ := (hPrevHead p q0 a0 ha0).mp htag
                simp only [a, tapeSymOfNat_toNat] at h2; rw [hd] at h2; cases h2
              · obtain ⟨_, ha0⟩ := (mem_cvpDetPairs M q0 a0).mp hmem
                have := ((hPrevHead p q0 a0 ha0).mp htag).1; omega
            · intro heq; split_ifs at heq with hph
              · omega
              · have := tapeSym_toNat_lt (cfg.tape p); omega

/-- Bit `j` of `(natOfBits ws + 1)` as an `O(j)`-gate `BExpr`. -/
def bexprIncBit (ws : List Nat) (j : Nat) : BExpr :=
  BExpr.xor (.wire (ws.getD j 0)) (.eqConst (ws.take j) (List.replicate j true))

/-- Bit `j` of `(natOfBits ws - 1)` (for `natOfBits ws > 0`) as an `O(j)`-gate `BExpr`. -/
def bexprDecBit (ws : List Nat) (j : Nat) : BExpr :=
  BExpr.xor (.wire (ws.getD j 0)) (.eqConst (ws.take j) (List.replicate j false))

/-- Exact bit-`j` arithmetic identity for `bexprIncBit` on `bitsOfNat m a`. -/
theorem bexprIncBit_eval {ws : List Nat} {m a j : Nat} {val : Nat → Bool}
    (hmap : ws.map val = bitsOfNat m a) (hj : j < m) :
    (bexprIncBit ws j).eval val = (bitsOfNat m (a + 1)).getD j false := by
  have hlen : ws.length = m := by
    have := congrArg List.length hmap; simp at this; exact this
  have hget : val (ws.getD j 0) = (bitsOfNat m a).getD j false := by
    have hjw : j < ws.length := by omega
    rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hjw]
    rfl
  have htake : (ws.take j).map val = bitsOfNat j (a % 2 ^ j) := by
    rw [List.map_take, hmap, bitsOfNat_take m j a (by omega), bitsOfNat_mod]
  unfold bexprIncBit
  rw [BExpr.eval_xor, BExpr.eval, BExpr.eval, hget, htake, replicate_true_eq_bitsOfNat,
    bitsOfNat_getD_of_lt hj, bitsOfNat_getD_of_lt hj]
  have hmod : a % 2 ^ j < 2 ^ j := Nat.mod_lt a (Nat.two_pow_pos j)
  have hmax : 2 ^ j - 1 < 2 ^ j := by have := @Nat.one_le_two_pow j; omega
  have heqIff : (bitsOfNat j (a % 2 ^ j) = bitsOfNat j (2 ^ j - 1)) ↔ a % 2 ^ j = 2 ^ j - 1 :=
    py86_bitsOfNat_eq_iff hmod hmax
  have hdiv := (Nat.mod_add_div a (2 ^ j)).symm
  by_cases hc : a % 2 ^ j = 2 ^ j - 1
  · have hdiv1 : (a + 1) / 2 ^ j = a / 2 ^ j + 1 := by
      have ha1 : a + 1 = 0 + 2 ^ j * (a / 2 ^ j + 1) := by
        have := @Nat.one_le_two_pow j; rw [Nat.mul_add, Nat.mul_one]; omega
      rw [ha1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]; simp
    simp only [heqIff, hc, decide_true, hdiv1]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with h0 | h1
    · simp [h0, Nat.add_mod]
    · simp [h1, Nat.add_mod]
  · have hdiv1 : (a + 1) / 2 ^ j = a / 2 ^ j := by
      have ha1 : a + 1 = (a % 2 ^ j + 1) + 2 ^ j * (a / 2 ^ j) := by omega
      rw [ha1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by omega : a % 2 ^ j + 1 < 2 ^ j), Nat.zero_add]
    simp only [heqIff, hc, decide_false, hdiv1, Bool.bne_false]

/-- Exact bit-`j` arithmetic identity for `bexprDecBit` on `bitsOfNat m a` (`0 < a`). -/
theorem bexprDecBit_eval {ws : List Nat} {m a j : Nat} {val : Nat → Bool}
    (hmap : ws.map val = bitsOfNat m a) (ha : 0 < a) (hj : j < m) :
    (bexprDecBit ws j).eval val = (bitsOfNat m (a - 1)).getD j false := by
  have hlen : ws.length = m := by
    have := congrArg List.length hmap; simp at this; exact this
  have hget : val (ws.getD j 0) = (bitsOfNat m a).getD j false := by
    have hjw : j < ws.length := by omega
    rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hjw]
    rfl
  have htake : (ws.take j).map val = bitsOfNat j (a % 2 ^ j) := by
    rw [List.map_take, hmap, bitsOfNat_take m j a (by omega), bitsOfNat_mod]
  unfold bexprDecBit
  rw [BExpr.eval_xor, BExpr.eval, BExpr.eval, hget, htake, replicate_false_eq_bitsOfNat,
    bitsOfNat_getD_of_lt hj, bitsOfNat_getD_of_lt hj]
  have hmod : a % 2 ^ j < 2 ^ j := Nat.mod_lt a (Nat.two_pow_pos j)
  have heqIff : (bitsOfNat j (a % 2 ^ j) = bitsOfNat j 0) ↔ a % 2 ^ j = 0 :=
    py86_bitsOfNat_eq_iff hmod (Nat.two_pow_pos j)
  have hdiv := (Nat.mod_add_div a (2 ^ j)).symm
  by_cases hc : a % 2 ^ j = 0
  · have hqpos : 1 ≤ a / 2 ^ j := by
      have : a = 2 ^ j * (a / 2 ^ j) := by omega
      rcases Nat.eq_zero_or_pos (a / 2 ^ j) with hz | hp
      · rw [hz, Nat.mul_zero] at this; omega
      · exact hp
    have hdiv1 : (a - 1) / 2 ^ j = a / 2 ^ j - 1 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have ha1 : a - 1 = (2 ^ j - 1) + 2 ^ j * (a / 2 ^ j - 1) := by
        have hmul : 2 ^ j * (a / 2 ^ j) = 2 ^ j * (a / 2 ^ j - 1) + 2 ^ j := by
          rw [← Nat.mul_succ, show (a / 2 ^ j - 1).succ = a / 2 ^ j by omega]
        omega
      rw [ha1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.zero_add]
    simp only [heqIff, hc, decide_true, hdiv1]
    have hsucc : a / 2 ^ j = (a / 2 ^ j - 1) + 1 := by omega
    conv => lhs; rw [hsucc]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j - 1) with h0 | h1
    · simp [h0, Nat.add_mod]
    · simp [h1, Nat.add_mod]
  · have hdiv1 : (a - 1) / 2 ^ j = a / 2 ^ j := by
      have ha1 : a - 1 = (a % 2 ^ j - 1) + 2 ^ j * (a / 2 ^ j) := by omega
      rw [ha1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (by omega : a % 2 ^ j - 1 < 2 ^ j), Nat.zero_add]
    simp only [heqIff, hc, decide_false, hdiv1, Bool.bne_false]

/-- Gate-count width `k = cvpSlotBits M + 2 * m` for `detTableauSuccinctCVP M x m`. -/
def detCvpK (M : PYNTM) (m : Nat) : Nat := cvpSlotBits M + 2 * m

/-- Input bit-width `2 * detCvpK M m + 2` for `detTableauSuccinctCVP M x m`. -/
def detCvpInputs (M : PYNTM) (m : Nat) : Nat := 2 * detCvpK M m + 2

/-- Wire slice helper inside `List.range (detCvpInputs M m)`. -/
def detCvpSlice (M : PYNTM) (m off len : Nat) : List Nat :=
  ((List.range (detCvpInputs M m)).drop off).take len

/-- `BExpr` computing bit `b` of a predecessor address (`u` when `isV = false`, `v` when `isV = true`)
for `detTableauSuccinctCVP M x m`. -/
def detCvpPredBitExpr (M : PYNTM) (m b : Nat) (isV : Bool) : BExpr :=
  let B := cvpSlotBits M; let k := detCvpK M m; let base := cvpTagBase M
  let sW := detCvpSlice M m (k + 2) B
  let pW := detCvpSlice M m (k + 2 + B) m
  let tW := detCvpSlice M m (k + 2 + B + m) m
  let isT0 := BExpr.eqConst tW (List.replicate m false)
  let isP0 := BExpr.eqConst pW (List.replicate m false)
  let isPMax := BExpr.eqConst pW (List.replicate m true)
  let slots := cvpCellSlots M
  let getRel (sl : CvpSlot) : CvpRel := if isV then sl.vRel else sl.uRel
  let getSlot (sl : CvpSlot) : Nat := if isV then sl.vSlot else sl.uSlot
  if b < B then
    let matchSlots (allowAll : Bool) : BExpr :=
      BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
        if (!allowAll && s < base + clNumCell M) || (allowAll && s == 1) then none
        else
          let sl := slots.getD s cvpFalseSlot
          if (getSlot sl / 2 ^ b) % 2 == 0 then none
          else
            let guard : BExpr := match getRel sl with
              | .same => .const true
              | .prevP => .not isP0
              | .prevTL => .and (.not isT0) (.not isP0)
              | .prevTC => .not isT0
              | .prevTR => .and (.not isT0) (.not isPMax)
            some (.and (BExpr.eqNat sW B s) guard))
    BExpr.ite isT0 (matchSlots false) (matchSlots true)
  else if b < B + m then
    let j := b - B
    let usePrevP : BExpr := BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
      let sl := slots.getD s cvpFalseSlot
      match getRel sl with
      | .prevP =>
          if s < base + clNumCell M then
            some (.and (.not isT0) (.and (BExpr.eqNat sW B s) (.not isP0)))
          else some (.and (BExpr.eqNat sW B s) (.not isP0))
      | .prevTL =>
          if s == 1 then none
          else some (.and (.not isT0) (.and (BExpr.eqNat sW B s) (.not isP0)))
      | _ => none)
    let useNextP : BExpr := BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
      let sl := slots.getD s cvpFalseSlot
      match getRel sl with
      | .prevTR =>
          if s == 1 then none
          else some (.and (.not isT0) (.and (BExpr.eqNat sW B s) (.not isPMax)))
      | _ => none)
    BExpr.ite usePrevP (bexprDecBit pW j) (BExpr.ite useNextP (bexprIncBit pW j) (.wire (pW.getD j 0)))
  else
    let j := b - (B + m)
    let usePrevT : BExpr := BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
      let sl := slots.getD s cvpFalseSlot
      match getRel sl with
      | .prevTL =>
          if s == 1 then none
          else some (.and (.not isT0) (.and (BExpr.eqNat sW B s) (.not isP0)))
      | .prevTC =>
          if s == 1 then none
          else some (.and (.not isT0) (BExpr.eqNat sW B s))
      | .prevTR =>
          if s == 1 then none
          else some (.and (.not isT0) (.and (BExpr.eqNat sW B s) (.not isPMax)))
      | _ => none)
    BExpr.ite usePrevT (bexprDecBit tW j) (.wire (tW.getD j 0))

/-- Initial-row `(p, tagSlot)` pairs for `1 ≤ p < min x.length (2^m)` in `detTableauExpr`. -/
def detCvpInitPairs (M : PYNTM) (x : Word) (m : Nat) : List (Nat × Nat) :=
  ((List.range x.length).filter fun i => decide (1 ≤ i ∧ i < 2 ^ m)).map fun i =>
    (i, cvpTagBase M + clTagSym (TapeSym.ofBool (x.getD i false)).toNat)

/-- Complete `BExpr` defining the deterministic exponential tableau succinct CVP circuit for
`(M, x, m)`. -/
def detTableauExpr (M : PYNTM) (x : Word) (m : Nat) : BExpr :=
  let B := cvpSlotBits M; let k := detCvpK M m; let base := cvpTagBase M
  let rW := detCvpSlice M m 0 (k + 2)
  let sW := detCvpSlice M m (k + 2) B
  let pW := detCvpSlice M m (k + 2 + B) m
  let tW := detCvpSlice M m (k + 2 + B + m) m
  let isT0 := BExpr.eqConst tW (List.replicate m false)
  let isP0 := BExpr.eqConst pW (List.replicate m false)
  let slots := cvpCellSlots M
  let a0 := if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0
  let op0T0 := BExpr.orAll [
    .and isP0 (BExpr.eqNat sW B (base + clTagHead 0 a0)),
    .initMatches pW sW m B (detCvpInitPairs M x m),
    .andAll [.not isP0, .not (.ltConst pW x.length), BExpr.eqNat sW B (base + clTagSym 0)],
    BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
      if base + clNumCell M ≤ s && (slots.getD s cvpFalseSlot).op0 then
        some (BExpr.eqNat sW B s) else none)]
  let op0Pos := BExpr.orAll [
    .and (BExpr.eqNat sW B 1) isP0,
    BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
      if s != 1 && (slots.getD s cvpFalseSlot).op0 then some (BExpr.eqNat sW B s) else none)]
  let op0Expr := BExpr.ite isT0 op0T0 op0Pos
  let op1T0 := BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
    if base + clNumCell M ≤ s && (slots.getD s cvpFalseSlot).op1 then
      some (BExpr.eqNat sW B s) else none)
  let op1Pos := BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
    if s != 1 && (slots.getD s cvpFalseSlot).op1 then some (BExpr.eqNat sW B s) else none)
  let op1Expr := BExpr.ite isT0 op1T0 op1Pos
  let uBranches := (List.range k).map fun b =>
    BExpr.and (BExpr.eqNat rW (k + 2) (2 + b)) (detCvpPredBitExpr M m b false)
  let vBranches := (List.range k).map fun b =>
    BExpr.and (BExpr.eqNat rW (k + 2) (2 + k + b)) (detCvpPredBitExpr M m b true)
  BExpr.orAll ([.and (BExpr.eqNat rW (k + 2) 0) op0Expr,
    .and (BExpr.eqNat rW (k + 2) 1) op1Expr] ++ uBranches ++ vBranches)

/-- Concrete deterministic exponential tableau `SuccCircuit` targeting `SuccinctCVP`. -/
def detTableauSuccinctCVP (M : PYNTM) (x : Word) (m : Nat) : SuccCircuit :=
  mkSuccBExpr (detCvpInputs M m) (detTableauExpr M x m)

/-- Machine-dependent constant factor for the polynomial size bound of `detTableauSuccinctCVP`. -/
def detCvpSizeConst (M : PYNTM) : Nat :=
  let B := cvpSlotBits M
  4 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000

private theorem detCvpSlice_length (M : PYNTM) (m off len : Nat)
    (h : off + len ≤ detCvpInputs M m) : (detCvpSlice M m off len).length = len := by
  unfold detCvpSlice; simp; omega

private theorem detCvpSlice_lt (M : PYNTM) (m off len z : Nat)
    (hz : z ∈ detCvpSlice M m off len) : z < detCvpInputs M m :=
  List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz))

private theorem detCvpSlice_getD_lt (M : PYNTM) (m off len j : Nat)
    (hj : j < len) (h : off + len ≤ detCvpInputs M m) :
    (detCvpSlice M m off len).getD j 0 < detCvpInputs M m := by
  have hlen := detCvpSlice_length M m off len h
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : j < (detCvpSlice M m off len).length)]
  exact detCvpSlice_lt M m off len _ (List.getElem_mem _)

private theorem cvpCellSlots_length (M : PYNTM) :
    (cvpCellSlots M).length = 2 ^ cvpSlotBits M := by
  have hB := cvpSlotBits_spec M
  dsimp only [cvpCellSlots, cvpAccPrefSlot, cvpAcc1Slot, cvpTagBase] at hB ⊢
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

private theorem detCvpPredBitExpr_valid (M : PYNTM) (m b : Nat) (hb : b < detCvpK M m)
    (isV : Bool) : (detCvpPredBitExpr M m b isV).Valid (detCvpInputs M m) := by
  set B := cvpSlotBits M; set k := detCvpK M m; set N := detCvpInputs M m
  have hB_eq : cvpSlotBits M = B := rfl
  have hk_eq : detCvpK M m = k := rfl
  have hkDef : k = B + 2 * m := rfl
  have hNDef : N = 2 * k + 2 := rfl
  have ls := detCvpSlice_length M m (k + 2) B (by omega)
  have lp := detCvpSlice_length M m (k + 2 + B) m (by omega)
  have lt := detCvpSlice_length M m (k + 2 + B + m) m (by omega)
  have hlt : ∀ off len z, z ∈ detCvpSlice M m off len → z < N := detCvpSlice_lt M m
  have hltIff (off len : Nat) : (∀ w ∈ detCvpSlice M m off len, w < N) ↔ True :=
    iff_true_intro (hlt off len)
  have hIncV (ws : List Nat) (j : Nat) (hlen : ws.length = m) (hws : ∀ z ∈ ws, z < N) (hj : j < m) :
      (bexprIncBit ws j).Valid N := by
    unfold bexprIncBit
    simp only [BExpr.valid_xor_iff, BExpr.Valid, List.length_take, List.length_replicate]
    refine ⟨?_, by omega, fun z hz => hws z (List.mem_of_mem_take hz)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < ws.length)]
    exact hws _ (List.getElem_mem _)
  have hDecV (ws : List Nat) (j : Nat) (hlen : ws.length = m) (hws : ∀ z ∈ ws, z < N) (hj : j < m) :
      (bexprDecBit ws j).Valid N := by
    unfold bexprDecBit
    simp only [BExpr.valid_xor_iff, BExpr.Valid, List.length_take, List.length_replicate]
    refine ⟨?_, by omega, fun z hz => hws z (List.mem_of_mem_take hz)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < ws.length)]
    exact hws _ (List.getElem_mem _)
  unfold detCvpPredBitExpr
  simp only [hB_eq, hk_eq]
  by_cases h1 : b < B
  · simp only [h1, ↓reduceIte, BExpr.valid_ite_iff, BExpr.valid_orAll_iff, BExpr.Valid,
      List.length_replicate, List.mem_filterMap, List.mem_range]
    refine ⟨⟨lt, hlt _ _⟩, ?_, ?_⟩ <;> (
      intro e he; rcases he with ⟨s, _, hif⟩
      generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
        else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at hif
      generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vSlot
        else ((cvpCellSlots M).getD s cvpFalseSlot).uSlot) = sl at hif
      split_ifs at hif; cases hif
      simp only [BExpr.Valid, BExpr.valid_eqNat_iff]
      refine ⟨⟨ls, hlt _ _⟩, ?_⟩
      cases r <;> simp [BExpr.Valid, List.length_replicate, lp, lt, hltIff])
  · by_cases h2 : b < B + m
    · simp only [h1, h2, ↓reduceIte, BExpr.valid_ite_iff, BExpr.valid_orAll_iff,
        List.mem_filterMap, List.mem_range]
      refine ⟨?_, hDecV _ (b - B) lp (hlt _ _) (by omega), ?_,
        hIncV _ (b - B) lp (hlt _ _) (by omega),
        detCvpSlice_getD_lt M m (k + 2 + B) m (b - B) (by omega) (by omega)⟩
      · intro e he; rcases he with ⟨s, _, hif⟩
        generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
          else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at hif
        cases r with
        | prevP =>
            split_ifs at hif <;>
              (cases hif; simp [BExpr.Valid, BExpr.valid_eqNat_iff, List.length_replicate, ls, lp, lt, hltIff])
        | prevTL =>
            by_cases hs1 : (s == 1) = true
            · simp [hs1] at hif
            · simp only [hs1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hif
              subst hif
              simp [BExpr.Valid, BExpr.valid_eqNat_iff, List.length_replicate, ls, lp, lt, hltIff]
        | _ => cases hif
      · intro e he; rcases he with ⟨s, _, hif⟩
        generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
          else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at hif
        cases r with
        | prevTR =>
            split_ifs at hif; cases hif
            simp [BExpr.Valid, BExpr.valid_eqNat_iff, List.length_replicate, ls, lp, lt, hltIff]
        | _ => cases hif
    · simp only [h1, h2, ↓reduceIte, BExpr.valid_ite_iff, BExpr.valid_orAll_iff,
        List.mem_filterMap, List.mem_range]
      refine ⟨?_, hDecV _ (b - (B + m)) lt (hlt _ _) (by omega),
        detCvpSlice_getD_lt M m (k + 2 + B + m) m (b - (B + m)) (by omega) (by omega)⟩
      intro e he; rcases he with ⟨s, _, hif⟩
      generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
        else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at hif
      cases r with
      | prevTL | prevTC | prevTR =>
          split_ifs at hif; cases hif
          simp [BExpr.Valid, BExpr.valid_eqNat_iff, List.length_replicate, ls, lp, lt, hltIff]
      | _ => cases hif

private theorem detTableauExpr_valid (M : PYNTM) (x : Word) (m : Nat) :
    (detTableauExpr M x m).Valid (detCvpInputs M m) := by
  set B := cvpSlotBits M; set k := detCvpK M m; set N := detCvpInputs M m
  have hB_eq : cvpSlotBits M = B := rfl
  have hk_eq : detCvpK M m = k := rfl
  have hkDef : k = B + 2 * m := rfl
  have hNDef : N = 2 * k + 2 := rfl
  have lr := detCvpSlice_length M m 0 (k + 2) (by omega)
  have ls := detCvpSlice_length M m (k + 2) B (by omega)
  have lp := detCvpSlice_length M m (k + 2 + B) m (by omega)
  have lt := detCvpSlice_length M m (k + 2 + B + m) m (by omega)
  have hlt : ∀ off len z, z ∈ detCvpSlice M m off len → z < N := detCvpSlice_lt M m
  have hB := cvpSlotBits_spec M
  rw [hB_eq] at hB
  have hInit : ∀ p ∈ detCvpInitPairs M x m, p.1 < 2 ^ m ∧ p.2 < 2 ^ B := by
    intro p hp; unfold detCvpInitPairs at hp
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    rcases hp with ⟨i, ⟨_, _, him⟩, rfl⟩
    have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD i false))
    dsimp only [cvpAcc1Slot, clTagSym, clNumCell] at hB ⊢; omega
  unfold detTableauExpr
  simp only [hB_eq, hk_eq, BExpr.valid_orAll_iff, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, List.mem_range]
  intro e he
  rcases he with ((rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · simp only [BExpr.Valid, BExpr.valid_eqNat_iff, BExpr.valid_ite_iff, BExpr.valid_orAll_iff,
      BExpr.valid_andAll_iff, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap,
      List.mem_range, List.length_replicate, lr, ls, lp, lt, hInit, true_and, and_true,
      forall_eq_or_imp, forall_eq]
    refine ⟨hlt _ _, hlt _ _, ⟨⟨hlt _ _, hlt _ _⟩, ⟨hlt _ _, hlt _ _, hInit⟩, ⟨hlt _ _, hlt _ _, hlt _ _⟩,
      ?_⟩, ⟨⟨hlt _ _, hlt _ _⟩, ?_⟩⟩ <;> (
        intro e' he'; rcases he' with ⟨s, _, hif⟩; split_ifs at hif; cases hif
        exact (BExpr.valid_eqNat_iff _ _ _ _).mpr ⟨ls, hlt _ _⟩)
  · simp only [BExpr.Valid, BExpr.valid_eqNat_iff, BExpr.valid_ite_iff, BExpr.valid_orAll_iff,
      List.mem_filterMap, List.mem_range, List.length_replicate, lr, ls, lt, true_and, and_true]
    refine ⟨hlt _ _, hlt _ _, ?_, ?_⟩ <;> (
      intro e' he'; rcases he' with ⟨s, _, hif⟩; split_ifs at hif; cases hif
      exact (BExpr.valid_eqNat_iff _ _ _ _).mpr ⟨ls, hlt _ _⟩)
  · exact ⟨(BExpr.valid_eqNat_iff _ _ _ _).mpr ⟨lr, hlt _ _⟩, detCvpPredBitExpr_valid M m b hb false⟩
  · exact ⟨(BExpr.valid_eqNat_iff _ _ _ _).mpr ⟨lr, hlt _ _⟩, detCvpPredBitExpr_valid M m b hb true⟩

private theorem py86_gb_filterMap_bound {α : Type} (l : List α) (f : α → Option BExpr) (C : Nat)
    (hf : ∀ a ∈ l, ∀ e, f a = some e → e.gateBound ≤ C) :
    (BExpr.orAll (l.filterMap f)).gateBound ≤ l.length * (C + 1) + 1 := by
  rw [py86_clGb_orAll]
  have hlen : (l.filterMap f).length ≤ l.length := List.length_filterMap_le f l
  have hsum : ((l.filterMap f).map BExpr.gateBound).sum ≤ (l.filterMap f).length * C := by
    have hall : ∀ e ∈ l.filterMap f, e.gateBound ≤ C := by
      intro e he; rcases List.mem_filterMap.mp he with ⟨a, ha, hfa⟩; exact hf a ha e hfa
    generalize l.filterMap f = es at hall ⊢
    induction es with
    | nil => simp
    | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hall e (List.mem_cons_self ..)
        have h2 := ih fun e' he' => hall e' (List.mem_cons_of_mem _ he')
        omega
  have hmul : (l.filterMap f).length * C ≤ l.length * C := Nat.mul_le_mul_right C hlen
  have : l.length * (C + 1) = l.length * C + l.length := by ring
  omega

private theorem detCvpPredBitExpr_gateBound (M : PYNTM) (m b : Nat) (hb : b < detCvpK M m)
    (isV : Bool) :
    (detCvpPredBitExpr M m b isV).gateBound ≤
      2 ^ cvpSlotBits M * (16 * m + 8 * cvpSlotBits M + 40) + 12 * m + 40 := by
  set B := cvpSlotBits M; set k := detCvpK M m
  have hB_eq : cvpSlotBits M = B := rfl
  have hk_eq : detCvpK M m = k := rfl
  have hkDef : k = B + 2 * m := rfl
  have hNDef : detCvpInputs M m = 2 * k + 2 := rfl
  have ls := detCvpSlice_length M m (k + 2) B (by omega)
  have lp := detCvpSlice_length M m (k + 2 + B) m (by omega)
  have lt := detCvpSlice_length M m (k + 2 + B + m) m (by omega)
  have hgb_ite (c t f : BExpr) :
      (BExpr.ite c t f).gateBound = 2 * c.gateBound + t.gateBound + f.gateBound + 4 := by
    simp [BExpr.ite, BExpr.gateBound]; omega
  have hgb_xor (a b : BExpr) :
      (BExpr.xor a b).gateBound = 2 * a.gateBound + 2 * b.gateBound + 5 := by
    simp [BExpr.xor, BExpr.gateBound]; omega
  have hIncB (ws : List Nat) (j : Nat) (hj : j ≤ m) :
      (bexprIncBit ws j).gateBound ≤ 4 * m + 7 := by
    unfold bexprIncBit; rw [hgb_xor]; simp only [BExpr.gateBound, List.length_take]; omega
  have hDecB (ws : List Nat) (j : Nat) (hj : j ≤ m) :
      (bexprDecBit ws j).gateBound ≤ 4 * m + 7 := by
    unfold bexprDecBit; rw [hgb_xor]; simp only [BExpr.gateBound, List.length_take]; omega
  unfold detCvpPredBitExpr
  simp only [hB_eq, hk_eq]
  by_cases h1 : b < B
  · simp only [h1, ↓reduceIte, hgb_ite, BExpr.gateBound, lt]
    have hbr (allowAll : Bool) :
        (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
          if (!allowAll && s < cvpTagBase M + clNumCell M) || (allowAll && s == 1) then none
          else
            let sl := (cvpCellSlots M).getD s cvpFalseSlot
            if ((if isV then sl.vSlot else sl.uSlot) / 2 ^ b) % 2 == 0 then none
            else
              let guard : BExpr := match (if isV then sl.vRel else sl.uRel) with
                | .same => .const true
                | .prevP => .not (.eqConst (detCvpSlice M m (k + 2 + B) m)
                    (List.replicate m false))
                | .prevTL =>
                    .and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                      (List.replicate m false)))
                      (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))
                | .prevTC => .not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                    (List.replicate m false))
                | .prevTR =>
                    .and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                      (List.replicate m false)))
                      (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))
              some (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s) guard))).gateBound ≤
        2 ^ B * (4 * m + 2 * B + 10) + 1 := by
      refine Nat.le_trans
        (py86_gb_filterMap_bound (List.range (2 ^ B)) _ (4 * m + 2 * B + 9) fun s _ e he => ?_)
        (by simp [List.length_range])
      dsimp only at he
      generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
        else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at he
      generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vSlot
        else ((cvpCellSlots M).getD s cvpFalseSlot).uSlot) = sl at he
      split_ifs at he; cases he
      cases r <;> (simp [BExpr.gateBound, BExpr.eqNat, ls, lp, lt]; omega)
    have hA := hbr false; have hB' := hbr true
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.or_false] at hA hB' ⊢
    have hm2 : 2 ^ B * (4 * m + 2 * B + 10) + 2 ^ B * (4 * m + 2 * B + 10) ≤
        2 ^ B * (16 * m + 8 * B + 40) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · by_cases h2 : b < B + m
    · simp only [h1, h2, ↓reduceIte, hgb_ite, BExpr.gateBound]
      have hP1 : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
          let sl := (cvpCellSlots M).getD s cvpFalseSlot
          match (if isV then sl.vRel else sl.uRel) with
          | .prevP =>
              if s < cvpTagBase M + clNumCell M then
                some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                    (List.replicate m false)))
                  (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                    (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
              else
                some (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                  (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false))))
          | .prevTL =>
              if s == 1 then none
              else some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false)))
                (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                  (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
          | _ => none)).gateBound ≤ 2 ^ B * (4 * m + 2 * B + 10) + 1 := by
        refine Nat.le_trans
          (py86_gb_filterMap_bound (List.range (2 ^ B)) _ (4 * m + 2 * B + 9) fun s _ e he => ?_)
          (by simp [List.length_range])
        dsimp only at he
        generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
          else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at he
        cases r with
        | prevP =>
            split_ifs at he <;> (cases he; simp [BExpr.gateBound, BExpr.eqNat, ls, lp, lt]; omega)
        | prevTL =>
            by_cases hs1 : (s == 1) = true
            · simp [hs1] at he
            · simp only [hs1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
              subst he; simp [BExpr.gateBound, BExpr.eqNat, ls, lp, lt]; omega
        | _ => cases he
      have hP2 : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
          let sl := (cvpCellSlots M).getD s cvpFalseSlot
          match (if isV then sl.vRel else sl.uRel) with
          | .prevTR =>
              if s == 1 then none
              else some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false)))
                (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                  (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))))
          | _ => none)).gateBound ≤ 2 ^ B * (4 * m + 2 * B + 10) + 1 := by
        refine Nat.le_trans
          (py86_gb_filterMap_bound (List.range (2 ^ B)) _ (4 * m + 2 * B + 9) fun s _ e he => ?_)
          (by simp [List.length_range])
        dsimp only at he
        generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
          else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at he
        cases r with
        | prevTR =>
            split_ifs at he; cases he; simp [BExpr.gateBound, BExpr.eqNat, ls, lp, lt]; omega
        | _ => cases he
      have hD := hDecB (detCvpSlice M m (k + 2 + B) m) (b - B) (by omega)
      have hI := hIncB (detCvpSlice M m (k + 2 + B) m) (b - B) (by omega)
      have hm4 : 4 * (2 ^ B * (4 * m + 2 * B + 10)) = 2 ^ B * (16 * m + 8 * B + 40) := by ring
      dsimp only at hP1 hP2 ⊢
      omega
    · simp only [h1, h2, ↓reduceIte, hgb_ite, BExpr.gateBound]
      have hT1 : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
          let sl := (cvpCellSlots M).getD s cvpFalseSlot
          match (if isV then sl.vRel else sl.uRel) with
          | .prevTL =>
              if s == 1 then none
              else some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false)))
                (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                  (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
          | .prevTC =>
              if s == 1 then none
              else some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false)))
                (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s))
          | .prevTR =>
              if s == 1 then none
              else some (.and (.not (.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false)))
                (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s)
                  (.not (.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))))
          | _ => none)).gateBound ≤ 2 ^ B * (4 * m + 2 * B + 10) + 1 := by
        refine Nat.le_trans
          (py86_gb_filterMap_bound (List.range (2 ^ B)) _ (4 * m + 2 * B + 9) fun s _ e he => ?_)
          (by simp [List.length_range])
        dsimp only at he
        generalize (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
          else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = r at he
        cases r with
        | prevTL | prevTC | prevTR =>
            split_ifs at he; cases he; simp [BExpr.gateBound, BExpr.eqNat, ls, lp, lt]; omega
        | _ => cases he
      have hD := hDecB (detCvpSlice M m (k + 2 + B + m) m) (b - (B + m)) (by omega)
      have hm2 : 2 * (2 ^ B * (4 * m + 2 * B + 10)) ≤ 2 ^ B * (16 * m + 8 * B + 40) := by
        have : 2 * (2 ^ B * (4 * m + 2 * B + 10)) = 2 ^ B * (8 * m + 4 * B + 20) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      dsimp only at hT1 ⊢
      omega

/-- Well-formedness and polynomial size bound of `detTableauSuccinctCVP M x m`. -/
theorem detTableauSuccinctCVP_wf_size (M : PYNTM) (x : Word) (m : Nat) :
    (detTableauSuccinctCVP M x m).WellFormed ∧
    (detTableauSuccinctCVP M x m).numInputs = detCvpInputs M m ∧
    (detTableauSuccinctCVP M x m).size ≤ detCvpSizeConst M * (m + x.length + 1) ^ 2 := by
  set B := cvpSlotBits M; set k := detCvpK M m; set N := detCvpInputs M m
  have hB_eq : cvpSlotBits M = B := rfl
  have hk_eq : detCvpK M m = k := rfl
  have hkDef : k = B + 2 * m := rfl
  have hNDef : N = 2 * k + 2 := rfl
  obtain ⟨hwf, hni, hsz, _⟩ := mkSuccBExpr_spec N (detTableauExpr M x m) (detTableauExpr_valid M x m)
  refine ⟨hwf, hni, ?_⟩
  have lr := detCvpSlice_length M m 0 (k + 2) (by omega)
  have ls := detCvpSlice_length M m (k + 2) B (by omega)
  have lp := detCvpSlice_length M m (k + 2 + B) m (by omega)
  have lt := detCvpSlice_length M m (k + 2 + B + m) m (by omega)
  have hgb_ite (c t f : BExpr) :
      (BExpr.ite c t f).gateBound = 2 * c.gateBound + t.gateBound + f.gateBound + 4 := by
    simp [BExpr.ite, BExpr.gateBound]; omega
  have hPredBound (b : Nat) (hb : b < k) (isV : Bool) :
      (detCvpPredBitExpr M m b isV).gateBound ≤ 2 ^ B * (16 * m + 8 * B + 40) + 12 * m + 40 :=
    detCvpPredBitExpr_gateBound M m b hb isV
  have hInitLen : (detCvpInitPairs M x m).length ≤ x.length := by
    unfold detCvpInitPairs; rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hOpSimple (p : Nat → Bool) :
      (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s =>
        if p s then some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s) else none)).gateBound ≤
      2 ^ B * (2 * B + 3) + 1 := by
    refine Nat.le_trans
      (py86_gb_filterMap_bound (List.range (2 ^ B)) _ (2 * B + 2) fun s _ e he => ?_)
      (by simp [List.length_range])
    split_ifs at he; cases he; simp [BExpr.gateBound, BExpr.eqNat, ls]
  set P := 2 ^ B * (16 * m + 8 * B + 40) + 12 * m + 2 * k + 50
  have hBrBound (isV : Bool) (off : Nat) :
      (((List.range k).map fun b =>
        BExpr.and (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) (off + b))
          (detCvpPredBitExpr M m b isV)).map BExpr.gateBound).sum ≤ k * P := by
    rw [List.map_map]
    have hle : ∀ b ∈ List.range k,
        (BExpr.and (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) (off + b))
          (detCvpPredBitExpr M m b isV)).gateBound ≤ P := fun b hb => by
      have hpb := hPredBound b (List.mem_range.mp hb) isV
      simp only [BExpr.gateBound, BExpr.eqNat, lr]; dsimp only [P]; omega
    have hsum : ∀ l : List Nat, (∀ b ∈ l,
        (BExpr.and (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) (off + b))
          (detCvpPredBitExpr M m b isV)).gateBound ≤ P) →
        (l.map fun b => (BExpr.and (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) (off + b))
          (detCvpPredBitExpr M m b isV)).gateBound).sum ≤ l.length * P := by
      intro l hl; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hl a (List.mem_cons_self ..)
          have h2 := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
          omega
    simpa [List.length_range, Function.comp_def] using hsum (List.range k) hle
  have hTotGB : (detTableauExpr M x m).gateBound ≤
      2 * k * P + 4 * (2 ^ B * (2 * B + 3)) + x.length * (2 * m + 2 * B + 4) +
      20 * m + 8 * k + 8 * B + 120 := by
    have hU := hBrBound false 2
    have hV := hBrBound true (2 + k)
    have hO1 := hOpSimple (fun s => decide (cvpTagBase M + clNumCell M ≤ s) &&
      ((cvpCellSlots M).getD s cvpFalseSlot).op0)
    have hO2 := hOpSimple (fun s => (s != 1) && ((cvpCellSlots M).getD s cvpFalseSlot).op0)
    have hO3 := hOpSimple (fun s => decide (cvpTagBase M + clNumCell M ≤ s) &&
      ((cvpCellSlots M).getD s cvpFalseSlot).op1)
    have hO4 := hOpSimple (fun s => (s != 1) && ((cvpCellSlots M).getD s cvpFalseSlot).op1)
    have hImul : (detCvpInitPairs M x m).length * (2 * m + 2 * B + 4) ≤
        x.length * (2 * m + 2 * B + 4) := Nat.mul_le_mul_right _ hInitLen
    have hEqNatGB (ws : List Nat) (w v : Nat) : (BExpr.eqNat ws w v).gateBound = 2 * ws.length + 1 :=
      rfl
    unfold detTableauExpr
    simp only [hB_eq, hk_eq]
    rw [py86_clGb_orAll]
    simp only [List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.length_map,
      List.length_range, BExpr.gateBound, hEqNatGB, hgb_ite, py86_clGb_orAll, py86_clGb_andAll,
      lr, ls, lp, lt]
    simp only [py86_clGb_orAll] at hO1 hO2 hO3 hO4
    have h2kP : 2 * k * P = k * P + k * P := by ring
    omega
  set M1 := m + x.length + 1
  set S := M1 ^ 2
  have hS_sq : S = M1 * M1 := Nat.pow_two _
  have h1le : 1 ≤ M1 := by omega
  have hmle : m ≤ M1 := by omega
  have hxle : x.length ≤ M1 := by omega
  have hS1 : 1 ≤ S := by rw [hS_sq]; exact Nat.mul_le_mul h1le h1le
  have hSm : m ≤ S := by rw [hS_sq]; simpa using Nat.mul_le_mul hmle h1le
  have hSx : x.length ≤ S := by rw [hS_sq]; simpa using Nat.mul_le_mul hxle h1le
  have hSxm : x.length * m ≤ S := by rw [hS_sq]; exact Nat.mul_le_mul hxle hmle
  have hk_le : k ≤ (B + 2) * M1 := by
    have : (B + 2) * M1 = B * m + B * x.length + B + 2 * m + 2 * x.length + 2 := by
      dsimp only [M1]; ring
    omega
  have hP_le : P ≤ ((2 ^ B + 1) * (16 * B + 60) + 200) * M1 := by
    have h1 : 2 ^ B * (16 * m + 8 * B + 40) ≤ 2 ^ B * (8 * B + 40) * M1 := by
      have hstep : 16 * m + 8 * B + 40 ≤ (8 * B + 40) * M1 := by
        have : (8 * B + 40) * M1 = (8 * B + 40) * m + (8 * B + 40) * x.length + (8 * B + 40) := by
          dsimp only [M1]; ring
        have : 16 * m ≤ (8 * B + 40) * m := Nat.mul_le_mul_right m (by omega)
        omega
      calc 2 ^ B * (16 * m + 8 * B + 40) ≤ 2 ^ B * ((8 * B + 40) * M1) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 ^ B * (8 * B + 40) * M1 := by ring
    have h2 : 12 * m + 2 * k + 50 ≤ (2 * B + 50) * M1 := by
      have : (2 * B + 50) * M1 = (2 * B + 50) * m + (2 * B + 50) * x.length + 2 * B + 50 := by
        dsimp only [M1]; ring
      have : 16 * m ≤ (2 * B + 50) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have h3 : 2 ^ B * (8 * B + 40) + (2 * B + 50) ≤ (2 ^ B + 1) * (16 * B + 60) + 200 := by
      have : (2 ^ B + 1) * (16 * B + 60) = 2 ^ B * (16 * B + 60) + (16 * B + 60) := by ring
      have : 2 ^ B * (8 * B + 40) ≤ 2 ^ B * (16 * B + 60) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h4 := Nat.mul_le_mul_right M1 h3
    have h5 : (2 ^ B * (8 * B + 40) + (2 * B + 50)) * M1 =
        2 ^ B * (8 * B + 40) * M1 + (2 * B + 50) * M1 := by ring
    dsimp only [P]; omega
  have hkP : 2 * k * P ≤ 2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) * S := by
    have h1 : 2 * k * P ≤ 2 * ((B + 2) * M1) * (((2 ^ B + 1) * (16 * B + 60) + 200) * M1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk_le) hP_le
    have h2 : 2 * ((B + 2) * M1) * (((2 ^ B + 1) * (16 * B + 60) + 200) * M1) =
        2 * (B + 2) * ((2 ^ B + 1) * (16 * B + 60) + 200) * S := by rw [hS_sq]; ring
    have h3 : (2 ^ B + 1) * (16 * B + 60) + 200 ≤ (2 ^ B + 10) * (20 * B + 100) + 500 := by
      have := Nat.mul_le_mul (by omega : 2 ^ B + 1 ≤ 2 ^ B + 10)
        (by omega : 16 * B + 60 ≤ 20 * B + 100)
      omega
    have h4 := Nat.mul_le_mul_right S (Nat.mul_le_mul_left (2 * (B + 2)) h3)
    omega
  have hRest : N + 4 * (2 ^ B * (2 * B + 3)) + x.length * (2 * m + 2 * B + 4) +
      20 * m + 8 * k + 8 * B + 120 ≤
      (2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000) * S := by
    have hxB : x.length * (2 * m + 2 * B + 4) ≤ (2 * B + 6) * S := by
      have hx1 : x.length * (2 * m + 2 * B + 4) = 2 * (x.length * m) + (2 * B + 4) * x.length := by
        ring
      rw [hx1]
      have h1 := Nat.mul_le_mul_left 2 hSxm
      have h2 := Nat.mul_le_mul_left (2 * B + 4) hSx
      have h3 : 2 * S + (2 * B + 4) * S = (2 * B + 6) * S := by ring
      omega
    have h4B : 4 * (2 ^ B * (2 * B + 3)) ≤ (8 * 2 ^ B * B + 12 * 2 ^ B) * S := by
      have h1 : 4 * (2 ^ B * (2 * B + 3)) = 8 * 2 ^ B * B + 12 * 2 ^ B := by ring
      rw [h1]; exact Nat.le_mul_of_pos_right _ hS1
    have hLin : N + 20 * m + 8 * k + 8 * B + 120 ≤ (20 * B + 200) * S := by
      have h1 : 40 * m ≤ 40 * S := Nat.mul_le_mul_left 40 hSm
      have h2 : 18 * B + 122 ≤ (18 * B + 122) * S := Nat.le_mul_of_pos_right _ hS1
      have h3 : 40 * S + (18 * B + 122) * S = (18 * B + 162) * S := by ring
      have h4 := Nat.mul_le_mul_right S (by omega : 18 * B + 162 ≤ 20 * B + 200)
      omega
    have hCoeff : (2 * B + 6) + (8 * 2 ^ B * B + 12 * 2 ^ B) + (20 * B + 200) ≤
        2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000 := by
      have h0 : 8 * 2 ^ B * B + 12 * 2 ^ B ≤ 2 ^ B * (20 * B + 100) := by
        have : 8 * 2 ^ B * B + 12 * 2 ^ B = 2 ^ B * (8 * B + 12) := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
      have h1 : 2 ^ B * (20 * B + 100) ≤ (2 ^ B + 10) * (20 * B + 100) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ B + 10) * (20 * B + 100) + 500 ≤
          2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h3 : 22 * B + 206 ≤ 2 * (B + 2) * 500 + 5000 := by omega
      have h4 : 2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) =
          2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100)) + 2 * (B + 2) * 500 := by ring
      have h5 : (2 ^ B + 10) * (20 * B + 100) ≤
          2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100)) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hDist : ((2 * B + 6) + (8 * 2 ^ B * B + 12 * 2 ^ B) + (20 * B + 200)) * S =
        (2 * B + 6) * S + (8 * 2 ^ B * B + 12 * 2 ^ B) * S + (20 * B + 200) * S := by ring
    have hMul := Nat.mul_le_mul_right S hCoeff
    omega
  have hFinal : N + (detTableauExpr M x m).gateBound ≤ detCvpSizeConst M * S := by
    have hconst : detCvpSizeConst M = 4 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000 :=
      rfl
    have hsplit : (4 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000) * S =
        2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) * S +
        (2 * (B + 2) * ((2 ^ B + 10) * (20 * B + 100) + 500) + 5000) * S := by ring
    rw [hconst, hsplit]; omega
  exact Nat.le_trans hsz hFinal

/-- Exact bit-slice extraction for gate-field address `(r, s, p, t)` in `detTableauSuccinctCVP`. -/
theorem detCvp_slice_eval (M : PYNTM) {m t p s r : Nat}
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hs : s < 2 ^ cvpSlotBits M)
    (hr : r < 2 ^ (detCvpK M m + 2)) :
    let B := cvpSlotBits M; let k := detCvpK M m; let N := detCvpInputs M m
    let g := s + 2 ^ B * (p + 2 ^ m * t)
    let val : Nat → Bool := fun z => (bitsOfNat N (r + g * 2 ^ (k + 2))).getD z false
    g < 2 ^ k ∧
    r + g * 2 ^ (k + 2) < 2 ^ N ∧
    (detCvpSlice M m 0 (k + 2)).map val = bitsOfNat (k + 2) r ∧
    (detCvpSlice M m (k + 2) B).map val = bitsOfNat B s ∧
    (detCvpSlice M m (k + 2 + B) m).map val = bitsOfNat m p ∧
    (detCvpSlice M m (k + 2 + B + m) m).map val = bitsOfNat m t := by
  intro B k N g val
  have hB_eq : cvpSlotBits M = B := rfl
  have hk_eq : detCvpK M m = k := rfl
  rw [hB_eq] at hs; rw [hk_eq] at hr
  have hkDef : k = B + 2 * m := rfl
  have hNDef : N = 2 * k + 2 := rfl
  have hpt : p + 2 ^ m * t < 2 ^ m * 2 ^ m := by
    have hmul : 2 ^ m * (t + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have hg : g < 2 ^ k := by
    have hpow : 2 ^ k = 2 ^ B * (2 ^ m * 2 ^ m) := by
      rw [hkDef, Nat.pow_add, show 2 * m = m + m by omega, Nat.pow_add]
    rw [hpow]
    have hmul : 2 ^ B * (p + 2 ^ m * t + 1) ≤ 2 ^ B * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_left _ hpt
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  have haddr : r + g * 2 ^ (k + 2) < 2 ^ N := by
    have hpow : 2 ^ N = 2 ^ (k + 2) * 2 ^ k := by
      rw [hNDef, ← Nat.pow_add, show k + 2 + k = 2 * k + 2 by omega]
    rw [hpow]
    have hmul : 2 ^ (k + 2) * (g + 1) ≤ 2 ^ (k + 2) * 2 ^ k := Nat.mul_le_mul_left _ hg
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (k + 2)) g] at hmul; omega
  have hrS : (detCvpSlice M m 0 (k + 2)).map val = bitsOfNat (k + 2) r := by
    have h1 := range_slice_map_bitsOfNat N 0 (k + 2) (r + g * 2 ^ (k + 2)) (by omega)
    rw [Nat.pow_zero, Nat.div_one, ← bitsOfNat_mod (k + 2), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hr] at h1
    exact h1
  have hdivR : (r + g * 2 ^ (k + 2)) / 2 ^ (k + 2) = g := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.zero_add]
  have hsS : (detCvpSlice M m (k + 2) B).map val = bitsOfNat B s := by
    have h1 := range_slice_map_bitsOfNat N (k + 2) B (r + g * 2 ^ (k + 2)) (by omega)
    rw [hdivR, ← bitsOfNat_mod B] at h1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs] at h1
    exact h1
  have hdivS : (r + g * 2 ^ (k + 2)) / 2 ^ (k + 2 + B) = p + 2 ^ m * t := by
    rw [Nat.pow_add 2 (k + 2) B, ← Nat.div_div_eq_div_mul, hdivR]
    dsimp only [g]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hs, Nat.zero_add]
  have hpS : (detCvpSlice M m (k + 2 + B) m).map val = bitsOfNat m p := by
    have h1 := range_slice_map_bitsOfNat N (k + 2 + B) m (r + g * 2 ^ (k + 2)) (by omega)
    rw [hdivS, ← bitsOfNat_mod m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp] at h1
    exact h1
  have htS : (detCvpSlice M m (k + 2 + B + m) m).map val = bitsOfNat m t := by
    have h1 := range_slice_map_bitsOfNat N (k + 2 + B + m) m (r + g * 2 ^ (k + 2)) (by omega)
    rw [Nat.pow_add 2 (k + 2 + B) m, ← Nat.div_div_eq_div_mul, hdivS,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hp, Nat.zero_add] at h1
    exact h1
  exact ⟨hg, haddr, hrS, hsS, hpS, htS⟩

private theorem cvpCellSlots_slots_lt (M : PYNTM) {s : Nat} (hs : s < 2 ^ cvpSlotBits M)
    (isV : Bool) :
    (let sl := (cvpCellSlots M).getD s cvpFalseSlot
     if isV then sl.vSlot else sl.uSlot) < 2 ^ cvpSlotBits M := by
  set B := cvpSlotBits M
  have hB_eq : cvpSlotBits M = B := rfl
  set sl := (cvpCellSlots M).getD s cvpFalseSlot
  set slIdx := if isV then sl.vSlot else sl.uSlot
  change slIdx < 2 ^ B
  have hB' := cvpSlotBits_spec M
  rw [hB_eq] at hB'
  have hwfBody := (cvpBuildBody_spec M).1
  have hltBody := (cvpBuildBody_spec M).2.2.1
  have hlenBody : (cvpBuildBody M).1.slots.length = cvpTagBase M := rfl
  unfold slIdx sl cvpCellSlots
  set body := cvpBuildBody M
  set base := body.1.slots.length
  set shifted := body.1.slots.map (CvpSlot.shiftPrevT base)
  set copyTags := (List.range (clNumCell M)).map fun c =>
    (⟨true, true, .same, body.2.getD c 0, .same, 0⟩ : CvpSlot)
  set acc0 : CvpSlot := if 1 < clStates M then
    ⟨true, true, .same, base + clTagHead 1 0, .same, base + clTagHead 1 1⟩ else cvpFalseSlot
  set acc1 : CvpSlot := if 1 < clStates M then
    ⟨true, true, .same, base + clNumCell M, .same, base + clTagHead 1 2⟩ else cvpFalseSlot
  set pref := shifted ++ copyTags ++ [acc0, acc1]
  set pad := List.replicate (cvpAccPrefSlot M - pref.length) cvpFalseSlot
  set accPref : CvpSlot := ⟨true, true, .prevP, cvpAccPrefSlot M, .same, cvpAcc1Slot M⟩
  have htag_def : cvpTagBase M = base := rfl
  have hacc1_def : cvpAcc1Slot M = base + clNumCell M + 1 := rfl
  have haccP_def : cvpAccPrefSlot M = 2 ^ B - 1 := rfl
  rw [hacc1_def] at hB'
  have hlenPref : pref.length = base + clNumCell M + 2 := by
    simp [pref, shifted, copyTags]; omega
  have hlenPad : (pref ++ pad).length = cvpAccPrefSlot M := by
    simp only [List.length_append, pad, List.length_replicate, hlenPref, haccP_def]; omega
  by_cases h1 : s < base
  · have hs' : s < shifted.length := by simp [shifted]; exact h1
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hlenPad, haccP_def]; omega),
      List.getElem?_append_left (by rw [hlenPref]; omega),
      List.getElem?_append_left (by simp [shifted, copyTags]; omega),
      List.getElem?_append_left hs', List.getElem?_eq_getElem hs', Option.getD_some]
    simp only [shifted, List.getElem_map, CvpSlot.shiftPrevT]
    have hwi := hwfBody.2.2.2.2 s h1
    have h0lt : 0 < 2 ^ B := Nat.two_pow_pos B
    cases isV
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrel : body.1.slots[s].uRel <;> dsimp only
      · by_cases hs0 : s = 0
        · subst hs0; have h0 := hwfBody.2.1
          have : body.1.slots[0] = cvpFalseSlot := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using h0
          simp [this, cvpFalseSlot, h0lt]
        · have := hwi.2.2.1 hrel (by omega); omega
      · exact False.elim (hwi.1 hrel)
      all_goals (have := hwi.2.2.2.2.1 (by simp [hrel]); omega)
    · simp only [↓reduceIte]
      cases hrel : body.1.slots[s].vRel <;> dsimp only
      · by_cases hs0 : s = 0
        · subst hs0; have h0 := hwfBody.2.1
          have : body.1.slots[0] = cvpFalseSlot := by
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using h0
          simp [this, cvpFalseSlot, h0lt]
        · have := hwi.2.2.2.1 hrel (by omega); omega
      · exact False.elim (hwi.2.1 hrel)
      all_goals (have := hwi.2.2.2.2.2 (by simp [hrel]); omega)
  · by_cases h2 : s < base + clNumCell M
    · have hs' : s < (shifted ++ copyTags).length := by simp [shifted, copyTags]; exact h2
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlenPad, haccP_def]; omega),
        List.getElem?_append_left (by rw [hlenPref]; omega),
        List.getElem?_append_left hs',
        List.getElem?_append_right (by simp [shifted]; exact Nat.le_of_not_lt h1),
        List.getElem?_eq_getElem (by simp [shifted, copyTags]; omega), Option.getD_some]
      simp only [copyTags, shifted, List.length_map, List.getElem_map, List.getElem_range]
      have hltC := hltBody (s - base) (by omega)
      have hsub : s - body.1.slots.length = s - base := rfl
      rw [hsub]
      cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · by_cases h3 : s = base + clNumCell M
      · subst h3
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlenPad, haccP_def]; omega),
          List.getElem?_append_left (by rw [hlenPref]; omega),
          List.getElem?_append_right (by simp [shifted, copyTags]; exact Nat.le_refl _)]
        simp only [shifted, copyTags, List.length_append, List.length_map, List.length_range,
          show base + clNumCell M - (body.1.slots.length + clNumCell M) = 0 by omega,
          List.getElem?_cons_zero, Option.getD_some, acc0]
        by_cases h1S : 1 < clStates M
        · simp only [h1S, ↓reduceIte]
          dsimp only [clTagHead, clNumCell] at hB' ⊢
          cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · simp only [h1S, ↓reduceIte]; cases isV <;> simp [cvpFalseSlot, Nat.two_pow_pos B]
      · by_cases h4 : s = base + clNumCell M + 1
        · subst h4
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlenPad, haccP_def]; omega),
            List.getElem?_append_left (by rw [hlenPref]; omega),
            List.getElem?_append_right (by simp [shifted, copyTags]; omega)]
          simp only [shifted, copyTags, List.length_append, List.length_map, List.length_range,
            show base + clNumCell M + 1 - (body.1.slots.length + clNumCell M) = 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, acc1]
          by_cases h1S : 1 < clStates M
          · simp only [h1S, ↓reduceIte]
            dsimp only [clTagHead, clNumCell] at hB' ⊢
            cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          · simp only [h1S, ↓reduceIte]; cases isV <;> simp [cvpFalseSlot, Nat.two_pow_pos B]
        · by_cases h5 : s < cvpAccPrefSlot M
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenPad]; exact h5),
              List.getElem?_append_right (by rw [hlenPref]; omega),
              List.getElem?_eq_getElem (by simp [pad, hlenPref]; omega), Option.getD_some]
            simp only [pad, List.getElem_replicate]
            cases isV <;> simp [cvpFalseSlot, Nat.two_pow_pos B]
          · have hsEq : s = cvpAccPrefSlot M := by rw [haccP_def]; omega
            subst hsEq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenPad]),
              hlenPad, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            dsimp only [accPref]; rw [haccP_def, hacc1_def]
            cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem cvpGateSpec_preds_lt (M : PYNTM) (x : Word) {m t p s : Nat}
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hs : s < 2 ^ cvpSlotBits M) (isV : Bool) :
    (let spec := cvpGateSpec M x m t p s
     if isV then spec.2.2.2 else spec.2.2.1) < 2 ^ detCvpK M m := by
  set B := cvpSlotBits M; set k := detCvpK M m
  have hB_eq : cvpSlotBits M = B := rfl
  have hcellLt (t' p' s' : Nat) (ht' : t' < 2 ^ m) (hp' : p' < 2 ^ m) (hs' : s' < 2 ^ B) :
      s' + 2 ^ B * (p' + 2 ^ m * t') < 2 ^ k :=
    (detCvp_slice_eval M ht' hp' hs' (Nat.two_pow_pos (k + 2))).1
  have hslotLt (r : CvpRel) (slIdx : Nat) (hsl : slIdx < 2 ^ B) :
      (match r with
       | .same => slIdx + 2 ^ B * (p + 2 ^ m * t)
       | .prevP => if p = 0 then 0 + 2 ^ B * (0 + 2 ^ m * t)
           else slIdx + 2 ^ B * ((p - 1) + 2 ^ m * t)
       | .prevTL => if t = 0 || p = 0 then 0 + 2 ^ B * (p + 2 ^ m * t)
           else slIdx + 2 ^ B * ((p - 1) + 2 ^ m * (t - 1))
       | .prevTC => if t = 0 then 0 + 2 ^ B * (p + 2 ^ m * t)
           else slIdx + 2 ^ B * (p + 2 ^ m * (t - 1))
       | .prevTR => if t = 0 || p + 1 = 2 ^ m then 0 + 2 ^ B * (p + 2 ^ m * t)
           else slIdx + 2 ^ B * ((p + 1) + 2 ^ m * (t - 1))) < 2 ^ k := by
    cases r
    · exact hcellLt t p slIdx ht hp hsl
    · by_cases hp0 : p = 0
      · simp only [hp0, ↓reduceIte]; exact hcellLt t 0 0 ht (Nat.two_pow_pos m) (Nat.two_pow_pos B)
      · simp only [hp0, ↓reduceIte]; exact hcellLt t (p - 1) slIdx ht (by omega) hsl
    · by_cases htp : t = 0 ∨ p = 0
      · simp only [show (t = 0 || p = 0) = true by rcases htp with h | h <;> simp [h], ↓reduceIte]
        exact hcellLt t p 0 ht hp (Nat.two_pow_pos B)
      · push Not at htp
        simp only [show (t = 0 || p = 0) = false by simp [htp.1, htp.2], Bool.false_eq_true, ↓reduceIte]
        exact hcellLt (t - 1) (p - 1) slIdx (by omega) (by omega) hsl
    · by_cases ht0 : t = 0
      · subst ht0; simp only [↓reduceIte]; exact hcellLt 0 p 0 (Nat.two_pow_pos m) hp (Nat.two_pow_pos B)
      · simp only [ht0, ↓reduceIte]; exact hcellLt (t - 1) p slIdx (by omega) hp hsl
    · by_cases htp : t = 0 ∨ p + 1 = 2 ^ m
      · simp only [show (t = 0 || p + 1 = 2 ^ m) = true by rcases htp with h | h <;> simp [h], ↓reduceIte]
        exact hcellLt t p 0 ht hp (Nat.two_pow_pos B)
      · push Not at htp
        simp only [show (t = 0 || p + 1 = 2 ^ m) = false by simp [htp.1, htp.2], Bool.false_eq_true, ↓reduceIte]
        exact hcellLt (t - 1) (p + 1) slIdx (by omega) (by omega) hsl
  have h0lt := hcellLt 0 p 0 (Nat.two_pow_pos m) hp (Nat.two_pow_pos B)
  have ht0lt := hcellLt t p 0 ht hp (Nat.two_pow_pos B)
  have hSlU : ((cvpCellSlots M).getD s cvpFalseSlot).uSlot < 2 ^ B :=
    cvpCellSlots_slots_lt M hs false
  have hSlV : ((cvpCellSlots M).getD s cvpFalseSlot).vSlot < 2 ^ B :=
    cvpCellSlots_slots_lt M hs true
  dsimp only; unfold cvpGateSpec; dsimp only; simp only [hB_eq]
  by_cases ht0 : t = 0
  · subst ht0
    by_cases h1 : cvpTagBase M ≤ s ∧ s < cvpTagBase M + clNumCell M
    · simp only [h1.1, h1.2, decide_true, Bool.and_true, ↓reduceIte]
      cases isV <;> exact h0lt
    · have h1f : (decide (cvpTagBase M ≤ s) && decide (s < cvpTagBase M + clNumCell M)) = false := by
        rw [Bool.and_eq_false_iff]; by_cases hlo : cvpTagBase M ≤ s
        · right; simp; omega
        · left; simp [hlo]
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : cvpTagBase M + clNumCell M ≤ s
      · simp only [h2, ↓reduceIte]
        cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hslotLt _ _ hSlU
        · exact hslotLt _ _ hSlV
      · simp only [h2, ↓reduceIte]; cases isV <;> exact h0lt
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0)]
    by_cases hs1 : s = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs1)]
      cases isV <;> exact ht0lt
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs1)]
      cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hslotLt _ _ hSlU
      · exact hslotLt _ _ hSlV

/-- Exact per-gate opcode and predecessor-index specification of `detTableauSuccinctCVP M x m`
matching `cvpGateSpec M x m t p s` at every tableau gate `(t, p, s)`. -/
theorem detTableauSuccinctCVP_gate_spec (M : PYNTM) (x : Word) {m t p s : Nat}
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hs : s < 2 ^ cvpSlotBits M) :
    let B := cvpSlotBits M; let k := detCvpK M m
    let T := expandTable (detTableauSuccinctCVP M x m)
    let g := s + 2 ^ B * (p + 2 ^ m * t)
    let spec := cvpGateSpec M x m t p s
    T.getD (g * 2 ^ (k + 2)) false = spec.1 ∧
    T.getD (g * 2 ^ (k + 2) + 1) false = spec.2.1 ∧
    cvpReadPred k T g 2 = spec.2.2.1 ∧
    cvpReadPred k T g (2 + k) = spec.2.2.2 := by
  intro B k T g spec
  have hB := cvpSlotBits_spec M
  have hB_eq : cvpSlotBits M = B := rfl
  rw [hB_eq] at hB hs
  have hkDef : k = B + 2 * m := rfl
  have hk2 : 2 ≤ k := by omega
  have hNDef : detCvpInputs M m = 2 * k + 2 := rfl
  have hEv := (mkSuccBExpr_spec (detCvpInputs M m) (detTableauExpr M x m)
    (detTableauExpr_valid M x m)).2.2.2
  have hni : (detTableauSuccinctCVP M x m).numInputs = detCvpInputs M m :=
    (detTableauSuccinctCVP_wf_size M x m).2.1
  have h2k2 : 2 + 2 * k ≤ 2 ^ (k + 2) := by
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    omega
  have hTabAt (r : Nat) (hr : r < 2 ^ (k + 2)) :
      T.getD (g * 2 ^ (k + 2) + r) false =
        (detTableauExpr M x m).eval
          (fun z => (bitsOfNat (detCvpInputs M m) (r + g * 2 ^ (k + 2))).getD z false) := by
    have hadd : g * 2 ^ (k + 2) + r = r + g * 2 ^ (k + 2) := Nat.add_comm _ _
    obtain ⟨_, haddr, _, _, _, _⟩ := detCvp_slice_eval M ht hp hs hr
    rw [hadd, expandTable_getD _ (by rw [hni]; exact haddr), hni]
    exact hEv _
  have hEqT0 (val : Nat → Bool) (htM : (detCvpSlice M m (k + 2 + B + m) m).map val = bitsOfNat m t) :
      (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)).eval val =
        (t == 0) := by
    simp only [BExpr.eval, htM, replicate_false_eq_bitsOfNat]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    exact py86_bitsOfNat_eq_iff ht (Nat.two_pow_pos m)
  have hEqP0 (val : Nat → Bool) (hpM : (detCvpSlice M m (k + 2 + B) m).map val = bitsOfNat m p) :
      (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)).eval val =
        (p == 0) := by
    simp only [BExpr.eval, hpM, replicate_false_eq_bitsOfNat]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    exact py86_bitsOfNat_eq_iff hp (Nat.two_pow_pos m)
  have hEqPMax (val : Nat → Bool) (hpM : (detCvpSlice M m (k + 2 + B) m).map val = bitsOfNat m p) :
      (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)).eval val =
        (p + 1 == 2 ^ m) := by
    simp only [BExpr.eval, hpM, replicate_true_eq_bitsOfNat]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
    have hmax : 2 ^ m - 1 < 2 ^ m := by have := @Nat.one_le_two_pow m; omega
    rw [py86_bitsOfNat_eq_iff hp hmax]; have := @Nat.one_le_two_pow m; omega
  have hEqS (val : Nat → Bool) (hsM : (detCvpSlice M m (k + 2) B).map val = bitsOfNat B s)
      (c : Nat) (hc : c < 2 ^ B) :
      (BExpr.eqNat (detCvpSlice M m (k + 2) B) B c).eval val = (s == c) := by
    rw [BExpr.eval_eqNat _ (detCvpSlice_length M m (k + 2) B (by omega)) hc, hsM,
      natOfBits_bitsOfNat_of_lt hs]
  have hEqR (val : Nat → Bool) {r c : Nat} (hr : r < 2 ^ (k + 2)) (hc : c < 2 ^ (k + 2))
      (hrM : (detCvpSlice M m 0 (k + 2)).map val = bitsOfNat (k + 2) r) :
      (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) c).eval val = (r == c) := by
    rw [BExpr.eval_eqNat _ (detCvpSlice_length M m 0 (k + 2) (by omega)) hc, hrM,
      natOfBits_bitsOfNat_of_lt hr]
  have hOrRange (val : Nat → Bool) (hsM : (detCvpSlice M m (k + 2) B).map val = bitsOfNat B s)
      (P : Nat → Bool) :
      (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
        if P s' then some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') else none)).eval val =
      P s := by
    rw [BExpr.eval_orAll]; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨e, ⟨s', hs', hif⟩, hev⟩
      split_ifs at hif with hP; cases hif
      rw [hEqS val hsM s' hs'] at hev; simp only [beq_iff_eq] at hev; rwa [hev]
    · intro hPs
      exact ⟨BExpr.eqNat (detCvpSlice M m (k + 2) B) B s, ⟨s, hs, by simp [hPs]⟩,
        by rw [hEqS val hsM s hs]; simp⟩
  have hBranchEval (r : Nat) (hr : r < 2 ^ (k + 2)) :
      let val : Nat → Bool := fun z => (bitsOfNat (detCvpInputs M m) (r + g * 2 ^ (k + 2))).getD z false
      (detTableauExpr M x m).eval val =
        if r = 0 then
          (BExpr.ite (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false))
            (BExpr.orAll [
              .and (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false))
                (BExpr.eqNat (detCvpSlice M m (k + 2) B) B (cvpTagBase M + clTagHead 0
                  (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0))),
              .initMatches (detCvpSlice M m (k + 2 + B) m) (detCvpSlice M m (k + 2) B) m B
                (detCvpInitPairs M x m),
              .andAll [.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)),
                .not (.ltConst (detCvpSlice M m (k + 2 + B) m) x.length),
                BExpr.eqNat (detCvpSlice M m (k + 2) B) B (cvpTagBase M + clTagSym 0)],
              BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
                if cvpTagBase M + clNumCell M ≤ s' && ((cvpCellSlots M).getD s' cvpFalseSlot).op0 then
                  some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') else none)])
            (BExpr.orAll [
              .and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B 1)
                (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)),
              BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
                if s' != 1 && ((cvpCellSlots M).getD s' cvpFalseSlot).op0 then
                  some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') else none)])).eval val
        else if r = 1 then
          (BExpr.ite (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false))
            (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
              if cvpTagBase M + clNumCell M ≤ s' && ((cvpCellSlots M).getD s' cvpFalseSlot).op1 then
                some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') else none))
            (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
              if s' != 1 && ((cvpCellSlots M).getD s' cvpFalseSlot).op1 then
                some (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') else none))).eval val
        else if 2 ≤ r ∧ r < 2 + k then (detCvpPredBitExpr M m (r - 2) false).eval val
        else if 2 + k ≤ r ∧ r < 2 + 2 * k then (detCvpPredBitExpr M m (r - (2 + k)) true).eval val
        else false := by
    intro val
    obtain ⟨_, _, hrM, _, _, _⟩ := detCvp_slice_eval M ht hp hs hr
    have hAndB (a b : BExpr) : (BExpr.and a b).eval val = (a.eval val && b.eval val) := rfl
    unfold detTableauExpr
    rw [BExpr.eval_orAll]
    simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, List.any_map,
      Function.comp_def, hAndB, hB_eq, show detCvpK M m = k from rfl]
    rw [hEqR val hr (by omega) hrM, hEqR val hr (by omega) hrM]
    have hMap (off : Nat) (isV : Bool) (hoff : off + k ≤ 2 ^ (k + 2)) :
        ((List.range k).any fun b =>
          (BExpr.eqNat (detCvpSlice M m 0 (k + 2)) (k + 2) (off + b)).eval val &&
          (detCvpPredBitExpr M m b isV).eval val) =
        if off ≤ r ∧ r < off + k then (detCvpPredBitExpr M m (r - off) isV).eval val else false := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      split_ifs with hrg
      · constructor
        · rintro ⟨b, hb, heq, hev⟩
          rw [hEqR val hr (by omega) hrM] at heq; simp only [beq_iff_eq] at heq
          rwa [show r - off = b by omega]
        · intro hev
          refine ⟨r - off, by omega, ?_, hev⟩
          rw [hEqR val hr (by omega) hrM]; simp [show off + (r - off) = r by omega]
      · simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
        intro b hb heq
        rw [hEqR val hr (by omega) hrM] at heq; simp only [beq_iff_eq] at heq; omega
    rw [hMap 2 false (by omega), hMap (2 + k) true (by omega)]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [beq_self_eq_true, Bool.true_and, show (0 == 1) = false by decide, Bool.false_and,
        show ¬ (2 ≤ 0 ∧ 0 < 2 + k) by omega, show ¬ (2 + k ≤ 0 ∧ 0 < 2 + k + k) by omega,
        ↓reduceIte, Bool.or_false]
    · by_cases hr1 : r = 1
      · subst hr1
        simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_and, Bool.true_and,
          show ¬ (2 ≤ 1 ∧ 1 < 2 + k) by omega, show ¬ (2 + k ≤ 1 ∧ 1 < 2 + k + k) by omega,
          show 1 ≠ 0 by decide, ↓reduceIte, Bool.false_or, Bool.or_false]
      · by_cases hru : 2 ≤ r ∧ r < 2 + k
        · simp only [show (r == 0) = false by simp [hr0], show (r == 1) = false by simp [hr1],
            hr0, hr1, hru, and_true, show ¬ (2 + k ≤ r ∧ r < 2 + k + k) by omega,
            ↓reduceIte, Bool.false_and, Bool.false_or, Bool.or_false]
        · by_cases hrv : 2 + k ≤ r ∧ r < 2 + 2 * k
          · simp only [show (r == 0) = false by simp [hr0], show (r == 1) = false by simp [hr1],
              hr0, hr1, hru, hrv, and_true, show 2 + k + k = 2 + 2 * k by omega,
              ↓reduceIte, Bool.false_and, Bool.false_or]
          · simp only [show (r == 0) = false by simp [hr0], show (r == 1) = false by simp [hr1],
              hr0, hr1, hru, hrv, show 2 + k + k = 2 + 2 * k by omega,
              ↓reduceIte, Bool.false_and, Bool.false_or]
  have hOp0 : T.getD (g * 2 ^ (k + 2)) false = spec.1 := by
    have h0 := hTabAt 0 (by omega); simp only [Nat.add_zero] at h0; rw [h0]
    rw [hBranchEval 0 (by omega)]; simp only [↓reduceIte]
    obtain ⟨_, _, _, hsM, hpM, htM⟩ := detCvp_slice_eval M ht hp hs (by omega : 0 < 2 ^ (k + 2))
    have hk_eq : detCvpK M m = k := rfl
    rw [hB_eq, hk_eq] at hsM hpM htM
    set val : Nat → Bool := fun z =>
      (bitsOfNat (detCvpInputs M m) (0 + g * 2 ^ (k + 2))).getD z false
    have hpM' : (detCvpSlice M m (k + 2 + B) m).map val = bitsOfNat m p := hpM
    have hsM' : (detCvpSlice M m (k + 2) B).map val = bitsOfNat B s := hsM
    rw [BExpr.eval_ite, hEqT0 val htM]
    unfold spec cvpGateSpec; dsimp only
    by_cases ht0 : t = 0
    · subst ht0; simp only [beq_self_eq_true, ↓reduceIte]
      have hAndE' (a b : BExpr) : (BExpr.and a b).eval val = (a.eval val && b.eval val) := rfl
      have hNotE' (a : BExpr) : (BExpr.not a).eval val = !(a.eval val) := rfl
      have hLtE' (ws : List Nat) (c : Nat) :
          (BExpr.ltConst ws c).eval val = decide (natOfBits (ws.map val) < c) := rfl
      have hInitEval :
          (BExpr.initMatches (detCvpSlice M m (k + 2 + B) m) (detCvpSlice M m (k + 2) B) m B
            (detCvpInitPairs M x m)).eval val =
          ((detCvpInitPairs M x m).any fun pr => (p == pr.1) && (s == pr.2)) := by
        simp only [BExpr.eval, hpM', hsM', natOfBits_bitsOfNat_of_lt hp, natOfBits_bitsOfNat_of_lt hs]
      rw [BExpr.eval_orAll]
      simp only [List.any_cons, List.any_nil, Bool.or_false, hAndE', hNotE', hLtE', hInitEval,
        BExpr.eval_andAll, List.all_cons, List.all_nil, Bool.and_true, hEqP0 val hpM', hpM', hsM',
        natOfBits_bitsOfNat_of_lt hp, natOfBits_bitsOfNat_of_lt hs, hOrRange val hsM']
      have ha0Lt : cvpTagBase M + clTagHead 0
          (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0) < 2 ^ B := by
        dsimp only [cvpAcc1Slot, clTagHead, clNumCell] at hB ⊢
        split_ifs
        · have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD 0 false)); omega
        · omega
      have hsym0Lt : cvpTagBase M + clTagSym 0 < 2 ^ B := by
        dsimp only [cvpAcc1Slot, clTagSym, clNumCell] at hB ⊢; omega
      rw [hEqS val hsM _ ha0Lt, hEqS val hsM _ hsym0Lt]
      have hPairs : ((detCvpInitPairs M x m).any fun pr => (p == pr.1) && (s == pr.2)) =
          (decide (1 ≤ p ∧ p < x.length) &&
            (s == cvpTagBase M + clTagSym (TapeSym.ofBool (x.getD p false)).toNat)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [detCvpInitPairs, List.any_eq_true, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨i, ⟨hiX, hi1, _⟩, rfl⟩, rfl, rfl⟩; exact ⟨⟨hi1, hiX⟩, rfl⟩
        · rintro ⟨⟨hp1, hpX⟩, rfl⟩; exact ⟨_, ⟨p, ⟨hpX, hp1, hp⟩, rfl⟩, rfl, rfl⟩
      rw [hPairs]
      by_cases hsHi : cvpTagBase M + clNumCell M ≤ s
      · have hs1 : s ≠ cvpTagBase M + clTagHead 0
            (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0) := by
          dsimp only [clTagHead, clNumCell, clStates] at hsHi ⊢
          split_ifs
          · have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD 0 false)); omega
          · omega
        have hs2 : s ≠ cvpTagBase M + clTagSym (TapeSym.ofBool (x.getD p false)).toNat := by
          have := tapeSym_toNat_lt (TapeSym.ofBool (x.getD p false))
          dsimp only [clTagSym, clNumCell, clStates] at hsHi ⊢; omega
        have hs3 : s ≠ cvpTagBase M + clTagSym 0 := by
          dsimp only [clTagSym, clNumCell, clStates] at hsHi ⊢; omega
        have hltHi : ¬ (s < cvpTagBase M + clNumCell M) := by omega
        simp only [hsHi, hltHi, decide_true, decide_false, Bool.and_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte,
          show (s == cvpTagBase M + clTagHead 0
            (if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0)) = false by
            simp only [beq_eq_false_iff_ne]; exact hs1,
          show (s == cvpTagBase M + clTagSym (TapeSym.ofBool (x.getD p false)).toNat) = false by
            simp only [beq_eq_false_iff_ne]; exact hs2,
          show (s == cvpTagBase M + clTagSym 0) = false by
            simp only [beq_eq_false_iff_ne]; exact hs3,
          Bool.and_false, Bool.false_or]
      · by_cases hsLo : cvpTagBase M ≤ s
        · simp only [hsHi, decide_false, Bool.false_and, Bool.or_false, hsLo,
            show s < cvpTagBase M + clNumCell M by omega, decide_true, Bool.and_true, ↓reduceIte]
          by_cases hp0 : p = 0
          · subst hp0
            have ht0' : ((PYNTM.initConfig x).tape 0).toNat =
                if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0 := by
              unfold PYNTM.initConfig; dsimp only; split_ifs with hlt
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
              · rfl
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_and,
              Bool.or_false, show ¬ (1 ≤ 0 ∧ 0 < x.length) by omega, decide_false,
              clExpectedTag, PYNTM.initConfig, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
            rw [show (if h : 0 < x.length then TapeSym.ofBool x[0] else TapeSym.blank).toNat =
                if 0 < x.length then (TapeSym.ofBool (x.getD 0 false)).toNat else 0 from ht0']
            constructor <;> (intro h; omega)
          · by_cases hpx : p < x.length
            · have htP : (PYNTM.initConfig x).tape p = TapeSym.ofBool (x.getD p false) := by
                unfold PYNTM.initConfig; dsimp only; simp only [hpx, ↓reduceDIte]
                congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpx]; rfl
              simp only [show (p == 0) = false by simp [hp0], hp0, show ¬ (0 = p) by omega,
                Bool.false_and, Bool.false_or, and_true,
                show 1 ≤ p ∧ p < x.length by omega, decide_true, Bool.true_and, hpx,
                Bool.not_true, Bool.and_false, Bool.or_false, clExpectedTag,
                show (PYNTM.initConfig x).head = 0 from rfl, ↓reduceIte, htP]
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;> (intro h; omega)
            · have htP : (PYNTM.initConfig x).tape p = .blank := by
                unfold PYNTM.initConfig; dsimp only; simp [hpx]
              simp only [show (p == 0) = false by simp [hp0], hp0, show ¬ (0 = p) by omega,
                Bool.false_and, Bool.false_or, Bool.or_false, and_false,
                show ¬ (1 ≤ p ∧ p < x.length) by omega, hpx, decide_false, Bool.not_false,
                Bool.true_and, clExpectedTag, show (PYNTM.initConfig x).head = 0 from rfl,
                ↓reduceIte, htP, TapeSym.toNat]
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;> (intro h; omega)
        · have hneBase (c : Nat) : (s == cvpTagBase M + c) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [hsLo, hsHi, decide_false, Bool.false_eq_true, Bool.false_and, Bool.or_false,
            ↓reduceIte, hneBase, Bool.and_false, Bool.false_or]
    · simp only [ht0, beq_iff_eq, decide_false, ↓reduceIte]
      have hAndE' (a b : BExpr) : (BExpr.and a b).eval val = (a.eval val && b.eval val) := rfl
      rw [BExpr.eval_orAll]
      simp only [List.any_cons, List.any_nil, Bool.or_false, hAndE',
        hEqS val hsM 1 (by have := hB.1; calc 1 < 2 ^ 2 := by decide
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB.1),
        hEqP0 val hpM, hOrRange val hsM]
      by_cases hs1 : s = 1
      · subst hs1; simp
      · simp [hs1, show (s == 1) = false by simp [hs1], show (s != 1) = true by simp [hs1]]
  have hOp1 : T.getD (g * 2 ^ (k + 2) + 1) false = spec.2.1 := by
    rw [hTabAt 1 (by omega), hBranchEval 1 (by omega)]; simp only [Nat.one_ne_zero, ↓reduceIte]
    obtain ⟨_, _, _, hsM, _, htM⟩ := detCvp_slice_eval M ht hp hs (by omega : 1 < 2 ^ (k + 2))
    set val : Nat → Bool := fun z =>
      (bitsOfNat (detCvpInputs M m) (1 + g * 2 ^ (k + 2))).getD z false
    rw [BExpr.eval_ite, hEqT0 val htM, hOrRange val hsM, hOrRange val hsM]
    unfold spec cvpGateSpec; dsimp only
    by_cases ht0 : t = 0
    · subst ht0; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsHi : cvpTagBase M + clNumCell M ≤ s
      · simp [hsHi, show ¬ (cvpTagBase M ≤ s ∧ s < cvpTagBase M + clNumCell M) by omega]
      · by_cases hsLo : cvpTagBase M ≤ s
        · simp [hsHi, hsLo, show cvpTagBase M ≤ s ∧ s < cvpTagBase M + clNumCell M by omega]
        · simp [hsHi, hsLo]
    · simp only [ht0, beq_iff_eq, ↓reduceIte]
      by_cases hs1 : s = 1
      · subst hs1; simp
      · simp [hs1, show (s == 1) = false by simp [hs1], show (s != 1) = true by simp [hs1]]
  -- Helper: evaluate `detCvpPredBitExpr M m b isV` on the exact address `(t, p, s)`!
  have hPredEval (isV : Bool) (b : Nat) (hb : b < k) (r : Nat) (hr : r < 2 ^ (k + 2)) :
      let val : Nat → Bool := fun z =>
        (bitsOfNat (detCvpInputs M m) (r + g * 2 ^ (k + 2))).getD z false
      (detCvpPredBitExpr M m b isV).eval val =
        (bitsOfNat k (if isV then spec.2.2.2 else spec.2.2.1)).getD b false := by
    intro val
    obtain ⟨_, _, _, hsM, hpM, htM⟩ := detCvp_slice_eval M ht hp hs hr
    set sl := (cvpCellSlots M).getD s cvpFalseSlot
    set rel := if isV then sl.vRel else sl.uRel
    set slIdx := if isV then sl.vSlot else sl.uSlot
    have hSlotLt : slIdx < 2 ^ B := cvpCellSlots_slots_lt M hs isV
    -- Identify the `(t', p', s')` coordinates of `if isV then spec.2.2.2 else spec.2.2.1`
    have hCellBit (t' p' s' : Nat) (ht' : t' < 2 ^ m) (hp' : p' < 2 ^ m) (hs' : s' < 2 ^ B) :
        (bitsOfNat k (s' + 2 ^ B * (p' + 2 ^ m * t'))).getD b false =
          if b < B then (s' / 2 ^ b) % 2 == 1
          else if b < B + m then (bitsOfNat m p').getD (b - B) false
          else (bitsOfNat m t').getD (b - (B + m)) false := by
      rw [bitsOfNat_getD_of_lt hb]
      by_cases h1 : b < B
      · simp only [h1, ↓reduceIte]
        have hdiv : (s' + 2 ^ B * (p' + 2 ^ m * t')) / 2 ^ b =
            s' / 2 ^ b + 2 ^ (B - b) * (p' + 2 ^ m * t') := by
          have hpow : 2 ^ B = 2 ^ b * 2 ^ (B - b) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (B - b) := ⟨2 ^ (B - b - 1), by
          rw [Nat.mul_comm, ← Nat.pow_succ, show (B - b - 1).succ = B - b by omega]⟩
        rcases heven with ⟨q2, hq2⟩
        rw [hq2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      · by_cases h2 : b < B + m
        · simp only [h1, h2, ↓reduceIte, bitsOfNat_getD_of_lt (by omega : b - B < m)]
          have hpow : 2 ^ b = 2 ^ B * 2 ^ (b - B) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos B),
            Nat.div_eq_of_lt hs', Nat.zero_add]
          have hpow2 : 2 ^ m = 2 ^ (b - B) * 2 ^ (m - (b - B)) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow2, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
          have heven : 2 ∣ 2 ^ (m - (b - B)) := ⟨2 ^ (m - (b - B) - 1), by
            rw [Nat.mul_comm, ← Nat.pow_succ, show (m - (b - B) - 1).succ = m - (b - B) by omega]⟩
          rcases heven with ⟨q2, hq2⟩
          rw [hq2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
        · simp only [h1, h2, ↓reduceIte, bitsOfNat_getD_of_lt (by omega : b - (B + m) < m)]
          have hpow : 2 ^ b = 2 ^ B * 2 ^ m * 2 ^ (b - (B + m)) := by
            rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hs', Nat.zero_add,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hp', Nat.zero_add]
    have hValGet (ws : List Nat) (a j : Nat) (hmap : ws.map val = bitsOfNat m a) (hj : j < m) :
        val (ws.getD j 0) = (bitsOfNat m a).getD j false := by
      have hlen : ws.length = m := by have := congrArg List.length hmap; simp at this; exact this
      have hjw : j < ws.length := by omega
      rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjw]
      rfl
    -- Compute active flag: is `(t, p, s)` using `cvpCellSlots M` or redirected to `(t, p, 0)`?
    have hActiveSpec : (if isV then spec.2.2.2 else spec.2.2.1) =
        if (t = 0 ∧ s < cvpTagBase M + clNumCell M) ∨ (t ≠ 0 ∧ s = 1) then
          0 + 2 ^ B * (p + 2 ^ m * t)
        else
          match rel with
          | .same => slIdx + 2 ^ B * (p + 2 ^ m * t)
          | .prevP => if p = 0 then 0 + 2 ^ B * (0 + 2 ^ m * t) else slIdx + 2 ^ B * ((p - 1) + 2 ^ m * t)
          | .prevTL =>
              if t = 0 ∨ p = 0 then 0 + 2 ^ B * (p + 2 ^ m * t)
              else slIdx + 2 ^ B * ((p - 1) + 2 ^ m * (t - 1))
          | .prevTC =>
              if t = 0 then 0 + 2 ^ B * (p + 2 ^ m * t) else slIdx + 2 ^ B * (p + 2 ^ m * (t - 1))
          | .prevTR =>
              if t = 0 ∨ p + 1 = 2 ^ m then 0 + 2 ^ B * (p + 2 ^ m * t)
              else slIdx + 2 ^ B * ((p + 1) + 2 ^ m * (t - 1)) := by
      unfold spec cvpGateSpec; dsimp only
      have hB_eq : cvpSlotBits M = B := rfl
      simp only [hB_eq]
      by_cases ht0 : t = 0
      · subst ht0
        by_cases hsHi : cvpTagBase M + clNumCell M ≤ s
        · have hnot : ¬ (s < cvpTagBase M + clNumCell M) := by omega
          have hnot2 : ¬ (0 = 0 ∧ s < cvpTagBase M + clNumCell M ∨ 0 ≠ 0 ∧ s = 1) := by omega
          simp only [↓reduceIte, hnot, decide_false, Bool.false_eq_true, Bool.and_false, hsHi,
            decide_true, hnot2]
          cases isV <;> dsimp only [rel, slIdx, sl] <;>
            cases ((cvpCellSlots M).getD s cvpFalseSlot).uRel <;>
            try cases ((cvpCellSlots M).getD s cvpFalseSlot).vRel <;> simp
        · by_cases hsLo : cvpTagBase M ≤ s <;> cases isV <;>
            simp [hsHi, hsLo, show s < cvpTagBase M + clNumCell M by omega]
      · by_cases hs1 : s = 1
        · subst hs1; cases isV <;> simp [ht0]
        · simp only [ht0, ↓reduceIte, hs1, false_and, or_self]
          cases isV <;> dsimp only [rel, slIdx, sl] <;>
            cases ((cvpCellSlots M).getD s cvpFalseSlot).uRel <;>
            try cases ((cvpCellSlots M).getD s cvpFalseSlot).vRel <;> simp [ht0]
    have hAndE (a b : BExpr) : (BExpr.and a b).eval val = (a.eval val && b.eval val) := rfl
    have hNotE (a : BExpr) : (BExpr.not a).eval val = !(a.eval val) := rfl
    have hConstE : (BExpr.const true).eval val = true := rfl
    rw [hActiveSpec]
    clear hActiveSpec
    unfold detCvpPredBitExpr; dsimp only
    by_cases h1 : b < B
    · simp only [show b < cvpSlotBits M from h1, h1, ↓reduceIte, BExpr.eval_ite]
      have hMatchEval (allowAll : Bool) :
          (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
            if (!allowAll && s' < cvpTagBase M + clNumCell M) || (allowAll && s' == 1) then none
            else
              let sl' := (cvpCellSlots M).getD s' cvpFalseSlot
              if ((if isV then sl'.vSlot else sl'.uSlot) / 2 ^ b) % 2 == 0 then none
              else
                let guard : BExpr := match (if isV then sl'.vRel else sl'.uRel) with
                  | .same => .const true
                  | .prevP => .not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false))
                  | .prevTL =>
                      .and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                        (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))
                  | .prevTC => .not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false))
                  | .prevTR =>
                      .and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                        (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))
                some (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s') guard))).eval val =
          if (!allowAll && s < cvpTagBase M + clNumCell M) || (allowAll && s == 1) then false
          else if (slIdx / 2 ^ b) % 2 == 0 then false
          else match rel with
            | .same => true | .prevP => !(p == 0)
            | .prevTL => !(t == 0) && !(p == 0)
            | .prevTC => !(t == 0)
            | .prevTR => !(t == 0) && !(p + 1 == 2 ^ m) := by
        rw [BExpr.eval_orAll]; apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filterMap, List.mem_range]
        constructor
        · rintro ⟨e, ⟨s', hs', hif⟩, hev⟩
          by_cases hc1 : ((!allowAll && decide (s' < cvpTagBase M + clNumCell M)) ||
              (allowAll && (s' == 1))) = true
          · simp only [hc1, ↓reduceIte] at hif; cases hif
          · simp only [hc1, ↓reduceIte] at hif
            by_cases hc2 : (((if isV then ((cvpCellSlots M).getD s' cvpFalseSlot).vSlot
                else ((cvpCellSlots M).getD s' cvpFalseSlot).uSlot) / 2 ^ b) % 2 == 0) = true
            · simp only [hc2, ↓reduceIte] at hif; cases hif
            · simp only [hc2, ↓reduceIte] at hif; cases hif
              simp only [hAndE, Bool.and_eq_true, hEqS val hsM s' hs', beq_iff_eq] at hev
              obtain ⟨rfl, hgrd⟩ := hev
              simp only [hc1, ↓reduceIte,
                show ((slIdx / 2 ^ b) % 2 == 0) = (((if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vSlot
                  else ((cvpCellSlots M).getD s cvpFalseSlot).uSlot) / 2 ^ b) % 2 == 0) from rfl, hc2]
              have hrelEq : (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                  else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = rel := rfl
              rw [hrelEq] at hgrd
              cases hrel : rel <;>
                (simp [hrel, hAndE, hNotE, hConstE,
                  hEqT0 val htM, hEqP0 val hpM, hEqPMax val hpM] at hgrd ⊢; try exact hgrd)
        · intro hR
          let mkGrd : CvpRel → BExpr
            | .same => .const true
            | .prevP =>
                .not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false))
            | .prevTL =>
                .and
                  (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                    (List.replicate m false)))
                  (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m)
                    (List.replicate m false)))
            | .prevTC =>
                .not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                  (List.replicate m false))
            | .prevTR =>
                .and
                  (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m)
                    (List.replicate m false)))
                  (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m)
                    (List.replicate m true)))
          by_cases hc1 : ((!allowAll && decide (s < cvpTagBase M + clNumCell M)) ||
              (allowAll && (s == 1))) = true
          · simp only [hc1, ↓reduceIte] at hR; cases hR
          · simp only [hc1, ↓reduceIte] at hR
            by_cases hc2 : ((slIdx / 2 ^ b) % 2 == 0) = true
            · simp only [hc2, ↓reduceIte] at hR; cases hR
            · simp only [hc2, ↓reduceIte] at hR
              refine ⟨.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s) (mkGrd rel),
                ⟨s, hs, ?_⟩, ?_⟩
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte,
                  show ((if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vSlot
                    else ((cvpCellSlots M).getD s cvpFalseSlot).uSlot) / 2 ^ b % 2 == 0) =
                    ((slIdx / 2 ^ b) % 2 == 0) from rfl, hc2]
                rfl
              · simp only [hAndE, Bool.and_eq_true, hEqS val hsM s hs, beq_self_eq_true, true_and]
                cases hrel : rel <;>
                  (rw [hrel] at hR; simp [mkGrd, hAndE, hNotE, hConstE,
                    hEqT0 val htM, hEqP0 val hpM, hEqPMax val hpM] at hR ⊢; try exact hR)
      dsimp only at hMatchEval ⊢
      rw [hEqT0 val htM, hMatchEval false, hMatchEval true]
      by_cases ht0 : t = 0
      · subst ht0
        by_cases hsLo : s < cvpTagBase M + clNumCell M
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨rfl, hsLo⟩)),
            hCellBit 0 p 0 ht hp (Nat.two_pow_pos B)]
          simp [hsLo, h1]
        · simp only [beq_self_eq_true, ↓reduceIte, hsLo, decide_false, Bool.false_and,
            Bool.and_false, Bool.false_or, Bool.or_false, true_and, ne_eq, not_true_eq_false,
            false_and, and_false, or_self]
          cases rel with
          | same =>
              dsimp only; rw [hCellBit 0 p slIdx ht hp hSlotLt]; simp only [h1, ↓reduceIte]
              rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
              · simp [h0]
              · simp [h1']
          | prevP =>
              dsimp only
              by_cases hp0 : p = 0
              · subst hp0; simp only [↓reduceIte, beq_self_eq_true, Bool.not_true]
                rw [hCellBit 0 0 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
              · simp only [hp0, ↓reduceIte, beq_iff_eq, Bool.not_false]
                rw [hCellBit 0 (p - 1) slIdx ht (by omega) hSlotLt]
                simp only [h1, ↓reduceIte]
                rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
                · simp [h0]
                · simp [h1', hp0]
          | prevTL =>
              dsimp only; simp only [true_or, ↓reduceIte, Bool.not_true, Bool.false_and]
              rw [hCellBit 0 p 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
          | prevTC =>
              dsimp only; simp only [↓reduceIte, Bool.not_true]
              rw [hCellBit 0 p 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
          | prevTR =>
              dsimp only; simp only [true_or, ↓reduceIte, Bool.not_true, Bool.false_and]
              rw [hCellBit 0 p 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
      · by_cases hs1 : s = 1
        · subst hs1
          rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨ht0, rfl⟩)),
            hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
          simp [ht0, h1]
        · simp only [show (t == 0) = false by simp [ht0], show (s == 1) = false by simp [hs1],
            Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or,
            Bool.or_false, ht0, hs1, false_and, and_false, or_self, ↓reduceIte]
          cases rel with
          | same =>
              dsimp only; rw [hCellBit t p slIdx ht hp hSlotLt]; simp only [h1, ↓reduceIte]
              rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
              · simp [h0]
              · simp [h1']
          | prevP =>
              dsimp only
              by_cases hp0 : p = 0
              · subst hp0; simp only [↓reduceIte, beq_self_eq_true, Bool.not_true]
                rw [hCellBit t 0 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
              · simp only [hp0, ↓reduceIte, beq_iff_eq, Bool.not_false]
                rw [hCellBit t (p - 1) slIdx ht (by omega) hSlotLt]
                simp only [h1, ↓reduceIte]
                rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
                · simp [h0]
                · simp [h1', hp0]
          | prevTL =>
              dsimp only
              by_cases hp0 : p = 0
              · subst hp0; simp only [or_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.and_false]
                rw [hCellBit t 0 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
              · simp only [hp0, or_self, ↓reduceIte, beq_iff_eq, Bool.not_false, Bool.and_self]
                rw [hCellBit (t - 1) (p - 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, ↓reduceIte]
                rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
                · simp [h0]
                · simp [h1', hp0]
          | prevTC =>
              dsimp only
              rw [hCellBit (t - 1) p slIdx (by omega) hp hSlotLt]
              simp only [h1, ↓reduceIte]
              rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
              · simp [h0]
              · simp [h1']
          | prevTR =>
              dsimp only
              by_cases hpM' : p + 1 = 2 ^ m
              · simp only [hpM', or_true, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.and_false]
                rw [hCellBit t p 0 ht hp (Nat.two_pow_pos B)]; simp [h1]
              · simp only [hpM', or_self, ↓reduceIte, beq_iff_eq, Bool.not_false, Bool.and_self]
                rw [hCellBit (t - 1) (p + 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, ↓reduceIte]
                rcases Nat.mod_two_eq_zero_or_one (slIdx / 2 ^ b) with h0 | h1'
                · simp [h0]
                · simp [h1', hpM']
    · by_cases h2 : b < B + m
      · simp only [show ¬ b < cvpSlotBits M from h1, show b < cvpSlotBits M + m from h2,
          h1, h2, ↓reduceIte, BExpr.eval_ite]
        have hUsePrev : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
            let sl' := (cvpCellSlots M).getD s' cvpFalseSlot
            match (if isV then sl'.vRel else sl'.uRel) with
            | .prevP =>
                if s' < cvpTagBase M + clNumCell M then
                  some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                    (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                      (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
                else
                  some (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                    (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false))))
            | .prevTL =>
                if s' == 1 then none
                else some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                  (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                    (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
            | _ => none)).eval val =
          decide ((rel = .prevP ∧ p ≠ 0 ∧ (t ≠ 0 ∨ cvpTagBase M + clNumCell M ≤ s)) ∨
                  (rel = .prevTL ∧ t ≠ 0 ∧ s ≠ 1 ∧ p ≠ 0)) := by
          rw [BExpr.eval_orAll]; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨e, ⟨s', hs', hif⟩, hev⟩
            cases hrel' : (if isV then ((cvpCellSlots M).getD s' cvpFalseSlot).vRel
              else ((cvpCellSlots M).getD s' cvpFalseSlot).uRel) <;>
              simp only [hrel', Option.some.injEq, reduceCtorEq] at hif
            · split_ifs at hif with hlo <;> cases hif
              · simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
                  hEqS val hsM s' hs', hEqP0 val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
                obtain ⟨ht0, rfl, hp0⟩ := hev; left; exact ⟨hrel', hp0, Or.inl ht0⟩
              · simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true',
                  hEqS val hsM s' hs', hEqP0 val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
                obtain ⟨rfl, hp0⟩ := hev; left; exact ⟨hrel', hp0, Or.inr (by omega)⟩
            · split_ifs at hif with hs1; cases hif
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
                hEqS val hsM s' hs', hEqP0 val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
              obtain ⟨ht0, rfl, hp0⟩ := hev
              right; exact ⟨hrel', ht0, by simpa using hs1, hp0⟩
          · rintro (⟨hrel, hp0, htlo⟩ | ⟨hrel, ht0, hs1, hp0⟩)
            · by_cases hlo : s < cvpTagBase M + clNumCell M
              · have ht0 : t ≠ 0 := by rcases htlo with h | h; exact h; omega
                refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                  else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevP from hrel, hlo, ↓reduceIte]; rfl⟩, ?_⟩
                simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
                rw [hEqT0 val htM, hEqS val hsM s hs, hEqP0 val hpM]; simp [ht0, hp0]
              · refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                  else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevP from hrel, hlo, ↓reduceIte]; rfl⟩, ?_⟩
                simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
                rw [hEqS val hsM s hs, hEqP0 val hpM]; simp [hp0]
            · refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevTL from hrel,
                show (s == 1) = false by simp [hs1], Bool.false_eq_true, ↓reduceIte]; rfl⟩, ?_⟩
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
              rw [hEqT0 val htM, hEqS val hsM s hs, hEqP0 val hpM]; simp [ht0, hp0]
        have hUseNext : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
            let sl' := (cvpCellSlots M).getD s' cvpFalseSlot
            match (if isV then sl'.vRel else sl'.uRel) with
            | .prevTR =>
                if s' == 1 then none
                else some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                  (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                    (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))))
            | _ => none)).eval val =
          decide (rel = .prevTR ∧ t ≠ 0 ∧ s ≠ 1 ∧ p + 1 ≠ 2 ^ m) := by
          rw [BExpr.eval_orAll]; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨e, ⟨s', hs', hif⟩, hev⟩
            cases hrel' : (if isV then ((cvpCellSlots M).getD s' cvpFalseSlot).vRel
              else ((cvpCellSlots M).getD s' cvpFalseSlot).uRel) <;>
              simp only [hrel', Option.some.injEq, reduceCtorEq] at hif
            split_ifs at hif with hs1; cases hif
            simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
              hEqS val hsM s' hs', hEqPMax val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
            obtain ⟨ht0, rfl, hpM'⟩ := hev; exact ⟨hrel', ht0, by simpa using hs1, hpM'⟩
          · rintro ⟨hrel, ht0, hs1, hpM'⟩
            refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
              else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevTR from hrel,
              show (s == 1) = false by simp [hs1], Bool.false_eq_true, ↓reduceIte]; rfl⟩, ?_⟩
            simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
            rw [hEqT0 val htM, hEqS val hsM s hs, hEqPMax val hpM]; simp [ht0, hpM']
        dsimp only at hUsePrev hUseNext ⊢
        rw [hUsePrev, hUseNext]
        by_cases hact : (t = 0 ∧ s < cvpTagBase M + clNumCell M) ∨ (t ≠ 0 ∧ s = 1)
        · have hno1 : ¬ ((rel = .prevP ∧ p ≠ 0 ∧ (t ≠ 0 ∨ cvpTagBase M + clNumCell M ≤ s)) ∨
              (rel = .prevTL ∧ t ≠ 0 ∧ s ≠ 1 ∧ p ≠ 0)) := by
            rcases hact with ⟨rfl, hlo⟩ | ⟨ht0, rfl⟩ <;> intro h
            · rcases h with ⟨_, _, ht0 | hhi⟩ | ⟨_, ht0, _, _⟩ <;> omega
            · rcases h with ⟨hrel, _, _⟩ | ⟨_, _, hs1, _⟩
              · have h1wf := (cvpBuildBody_spec M).1.2.2.1
                have hbase3 : 3 ≤ (cvpBuildBody M).1.slots.length := (cvpBuildBody_spec M).1.1
                have h1sl : sl = cvpFalseSlot := by
                  unfold sl cvpCellSlots
                  have h1lt : 1 < ((cvpBuildBody M).1.slots.map
                      (CvpSlot.shiftPrevT (cvpBuildBody M).1.slots.length)).length := by
                    simp; omega
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left h1lt,
                    List.getElem?_eq_getElem h1lt, Option.getD_some]
                  simp only [List.getElem_map]
                  have h1elem : (cvpBuildBody M).1.slots[1]'(by omega) = cvpFalseSlot := by
                    have h := h1wf
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h
                    exact h
                  rw [h1elem]; rfl
                cases isV <;> simp [rel, h1sl, cvpFalseSlot] at hrel
              · exact hs1 rfl
          have hno2 : ¬ (rel = .prevTR ∧ t ≠ 0 ∧ s ≠ 1 ∧ p + 1 ≠ 2 ^ m) := by
            rcases hact with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
          simp only [hact, ↓reduceIte, hno1, hno2, decide_false, BExpr.eval]
          rw [hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
          simp only [h1, h2, ↓reduceIte]
          exact hValGet _ p (b - B) hpM (by omega)
        · simp only [hact, ↓reduceIte]
          have hloOr : t ≠ 0 ∨ cvpTagBase M + clNumCell M ≤ s := by
            by_cases ht0 : t = 0
            · right; by_contra hlt; exact hact (Or.inl ⟨ht0, by omega⟩)
            · exact Or.inl ht0
          have hs1ne : t ≠ 0 → s ≠ 1 := fun ht0 hs1 => hact (Or.inr ⟨ht0, hs1⟩)
          cases hrel : rel with
          | same =>
              dsimp only; rw [hCellBit t p slIdx ht hp hSlotLt]
              simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_and, or_self, decide_false, BExpr.eval]
              exact hValGet _ p (b - B) hpM (by omega)
          | prevP =>
              dsimp only
              by_cases hp0 : p = 0
              · subst hp0; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hCellBit t 0 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, ↓reduceIte, not_true_eq_false, false_and, and_false, or_self,
                  reduceCtorEq, decide_false, BExpr.eval]
                exact hValGet _ 0 (b - B) hpM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hp0), hCellBit t (p - 1) slIdx ht (by omega) hSlotLt]
                simp only [h1, h2, hp0, hloOr, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
                  true_or, decide_true]
                exact bexprDecBit_eval hpM (by omega) (by omega)
          | prevTL =>
              dsimp only
              by_cases htp : t = 0 ∨ p = 0
              · rw [ite_eq_left_of_eq_true _ _ (eq_true htp), hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
                have hno1 : ¬ (t ≠ 0 ∧ s ≠ 1 ∧ p ≠ 0) := by rcases htp with rfl | rfl <;> simp
                simp only [h1, h2, htp, hno1, ↓reduceIte, reduceCtorEq, false_and, false_or,
                  true_and, decide_false, BExpr.eval]
                exact hValGet _ p (b - B) hpM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false htp)]; push Not at htp
                rw [hCellBit (t - 1) (p - 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, h2, htp.1, htp.2, hs1ne htp.1, or_self, ↓reduceIte, reduceCtorEq,
                  false_and, false_or, ne_eq, not_false_eq_true, and_self, decide_true]
                exact bexprDecBit_eval hpM (by omega) (by omega)
          | prevTC =>
              dsimp only
              by_cases ht0 : t = 0
              · rw [ite_eq_left_of_eq_true _ _ (eq_true ht0), hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, ht0, ↓reduceIte, reduceCtorEq, false_and, or_self, decide_false, BExpr.eval]
                exact hValGet _ p (b - B) hpM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0), hCellBit (t - 1) p slIdx (by omega) hp hSlotLt]
                simp only [h1, h2, ht0, ↓reduceIte, reduceCtorEq, false_and, or_self, decide_false, BExpr.eval]
                exact hValGet _ p (b - B) hpM (by omega)
          | prevTR =>
              dsimp only
              by_cases htp : t = 0 ∨ p + 1 = 2 ^ m
              · rw [ite_eq_left_of_eq_true _ _ (eq_true htp), hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
                have hno2 : ¬ (t ≠ 0 ∧ s ≠ 1 ∧ p + 1 ≠ 2 ^ m) := by
                  rcases htp with rfl | hpm
                  · simp
                  · simp [hpm]
                simp only [h1, h2, htp, hno2, ↓reduceIte, reduceCtorEq, false_and, or_self,
                  true_and, decide_false, BExpr.eval]
                exact hValGet _ p (b - B) hpM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false htp)]; push Not at htp
                rw [hCellBit (t - 1) (p + 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, h2, htp.1, htp.2, hs1ne htp.1, or_self, ↓reduceIte, reduceCtorEq,
                  false_and, or_self, ne_eq, not_false_eq_true, and_self, decide_false, decide_true]
                exact bexprIncBit_eval hpM (by omega)
      · simp only [show ¬ b < cvpSlotBits M from h1, show ¬ b < cvpSlotBits M + m from h2,
          h1, h2, ↓reduceIte, BExpr.eval_ite]
        have hUsePrevT : (BExpr.orAll ((List.range (2 ^ B)).filterMap fun s' =>
            let sl' := (cvpCellSlots M).getD s' cvpFalseSlot
            match (if isV then sl'.vRel else sl'.uRel) with
            | .prevTL =>
                if s' == 1 then none
                else some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                  (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                    (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m false)))))
            | .prevTC =>
                if s' == 1 then none
                else some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                  (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s'))
            | .prevTR =>
                if s' == 1 then none
                else some (.and (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B + m) m) (List.replicate m false)))
                  (.and (BExpr.eqNat (detCvpSlice M m (k + 2) B) B s')
                    (.not (BExpr.eqConst (detCvpSlice M m (k + 2 + B) m) (List.replicate m true)))))
            | _ => none)).eval val =
          decide (t ≠ 0 ∧ s ≠ 1 ∧
            ((rel = .prevTL ∧ p ≠ 0) ∨ rel = .prevTC ∨ (rel = .prevTR ∧ p + 1 ≠ 2 ^ m))) := by
          rw [BExpr.eval_orAll]; apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨e, ⟨s', hs', hif⟩, hev⟩
            cases hrel' : (if isV then ((cvpCellSlots M).getD s' cvpFalseSlot).vRel
              else ((cvpCellSlots M).getD s' cvpFalseSlot).uRel) <;>
              simp only [hrel', Option.some.injEq, reduceCtorEq] at hif
            · split_ifs at hif with hs1; cases hif
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
                hEqS val hsM s' hs', hEqP0 val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
              obtain ⟨ht0, rfl, hp0⟩ := hev
              exact ⟨ht0, by simpa using hs1, Or.inl ⟨hrel', hp0⟩⟩
            · split_ifs at hif with hs1; cases hif
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
                hEqS val hsM s' hs', beq_iff_eq, beq_eq_false_iff_ne] at hev
              obtain ⟨ht0, rfl⟩ := hev
              exact ⟨ht0, by simpa using hs1, Or.inr (Or.inl hrel')⟩
            · split_ifs at hif with hs1; cases hif
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true', hEqT0 val htM,
                hEqS val hsM s' hs', hEqPMax val hpM, beq_iff_eq, beq_eq_false_iff_ne] at hev
              obtain ⟨ht0, rfl, hpM'⟩ := hev
              exact ⟨ht0, by simpa using hs1, Or.inr (Or.inr ⟨hrel', hpM'⟩)⟩
          · rintro ⟨ht0, hs1, (⟨hrel, hp0⟩ | hrel | ⟨hrel, hpM'⟩)⟩
            · refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevTL from hrel,
                show (s == 1) = false by simp [hs1], Bool.false_eq_true, ↓reduceIte]; rfl⟩, ?_⟩
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
              rw [hEqT0 val htM, hEqS val hsM s hs, hEqP0 val hpM]; simp [ht0, hp0]
            · refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevTC from hrel,
                show (s == 1) = false by simp [hs1], Bool.false_eq_true, ↓reduceIte]; rfl⟩, ?_⟩
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
              rw [hEqT0 val htM, hEqS val hsM s hs]; simp [ht0]
            · refine ⟨_, ⟨s, hs, by simp only [show (if isV then ((cvpCellSlots M).getD s cvpFalseSlot).vRel
                else ((cvpCellSlots M).getD s cvpFalseSlot).uRel) = .prevTR from hrel,
                show (s == 1) = false by simp [hs1], Bool.false_eq_true, ↓reduceIte]; rfl⟩, ?_⟩
              simp only [hAndE, hNotE, Bool.and_eq_true, Bool.not_eq_true']
              rw [hEqT0 val htM, hEqS val hsM s hs, hEqPMax val hpM]; simp [ht0, hpM']
        dsimp only at hUsePrevT ⊢
        rw [hUsePrevT]
        by_cases hact : (t = 0 ∧ s < cvpTagBase M + clNumCell M) ∨ (t ≠ 0 ∧ s = 1)
        · have hno : ¬ (t ≠ 0 ∧ s ≠ 1 ∧
              ((rel = .prevTL ∧ p ≠ 0) ∨ rel = .prevTC ∨ (rel = .prevTR ∧ p + 1 ≠ 2 ^ m))) := by
            rcases hact with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
          simp only [hact, ↓reduceIte, hno, decide_false, BExpr.eval]
          rw [hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
          simp only [h1, h2, ↓reduceIte]
          exact hValGet _ t (b - (B + m)) htM (by omega)
        · simp only [hact, ↓reduceIte]
          have hs1ne : t ≠ 0 → s ≠ 1 := fun ht0 hs1 => hact (Or.inr ⟨ht0, hs1⟩)
          cases hrel : rel with
          | same =>
              dsimp only; rw [hCellBit t p slIdx ht hp hSlotLt]
              simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_and, or_self, and_false,
                decide_false, BExpr.eval]
              exact hValGet _ t (b - (B + m)) htM (by omega)
          | prevP =>
              dsimp only
              by_cases hp0 : p = 0
              · subst hp0; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hCellBit t 0 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_and, or_self, and_false,
                  decide_false, BExpr.eval]
                exact hValGet _ t (b - (B + m)) htM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hp0), hCellBit t (p - 1) slIdx ht (by omega) hSlotLt]
                simp only [h1, h2, hp0, ↓reduceIte, reduceCtorEq, false_and, or_self, and_false,
                  decide_false, BExpr.eval]
                exact hValGet _ t (b - (B + m)) htM (by omega)
          | prevTL =>
              dsimp only
              by_cases htp : t = 0 ∨ p = 0
              · rw [ite_eq_left_of_eq_true _ _ (eq_true htp), hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, htp, ↓reduceIte, reduceCtorEq, false_and, or_false, true_and]
                simp only [show ¬ (t ≠ 0 ∧ s ≠ 1 ∧ p ≠ 0) by rcases htp with rfl | rfl <;> simp,
                  decide_false, BExpr.eval]
                exact hValGet _ t (b - (B + m)) htM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false htp)]; push Not at htp
                rw [hCellBit (t - 1) (p - 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, h2, htp.1, htp.2, hs1ne htp.1, or_self, ↓reduceIte, ne_eq,
                  not_false_eq_true, and_self, true_or, decide_true]
                exact bexprDecBit_eval htM (by omega) (by omega)
          | prevTC =>
              dsimp only
              by_cases ht0 : t = 0
              · subst ht0; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hCellBit 0 p 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, ↓reduceIte, not_true_eq_false, false_and, decide_false, BExpr.eval]
                exact hValGet _ 0 (b - (B + m)) htM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0), hCellBit (t - 1) p slIdx (by omega) hp hSlotLt]
                simp only [h1, h2, ht0, hs1ne ht0, ↓reduceIte, ne_eq, not_false_eq_true,
                  true_or, or_true, and_self, decide_true]
                exact bexprDecBit_eval htM (by omega) (by omega)
          | prevTR =>
              dsimp only
              by_cases htp : t = 0 ∨ p + 1 = 2 ^ m
              · rw [ite_eq_left_of_eq_true _ _ (eq_true htp), hCellBit t p 0 ht hp (Nat.two_pow_pos B)]
                simp only [h1, h2, htp, ↓reduceIte, reduceCtorEq, false_and, false_or, true_and]
                simp only [show ¬ (t ≠ 0 ∧ s ≠ 1 ∧ p + 1 ≠ 2 ^ m) by
                  rcases htp with rfl | hpm
                  · simp
                  · simp [hpm], decide_false, BExpr.eval]
                exact hValGet _ t (b - (B + m)) htM (by omega)
              · rw [ite_eq_right_of_eq_false _ _ (eq_false htp)]; push Not at htp
                rw [hCellBit (t - 1) (p + 1) slIdx (by omega) (by omega) hSlotLt]
                simp only [h1, h2, htp.1, htp.2, hs1ne htp.1, or_self, ↓reduceIte, ne_eq,
                  not_false_eq_true, and_self, or_true, decide_true]
                exact bexprDecBit_eval htM (by omega) (by omega)
  have hReadPred (isV : Bool) (off : Nat) (hoff : off = if isV then 2 + k else 2) :
      cvpReadPred k T g off = if isV then spec.2.2.2 else spec.2.2.1 := by
    unfold cvpReadPred; dsimp only
    have hmap : ((List.range k).map fun b => T.getD (g * 2 ^ (k + 2) + off + b) false) =
        bitsOfNat k (if isV then spec.2.2.2 else spec.2.2.1) := by
      apply List.ext_getElem
      · simp
      · intro b hb1 hb2
        simp only [List.getElem_map, List.getElem_range]
        have hb : b < k := by simpa using hb1
        have hidx : g * 2 ^ (k + 2) + off + b = g * 2 ^ (k + 2) + (off + b) := by omega
        have hoffLt : off + b < 2 ^ (k + 2) := by
          subst hoff; cases isV <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        rw [hidx, hTabAt (off + b) hoffLt, hBranchEval (off + b) hoffLt]
        subst hoff
        cases isV
        · simp only [Bool.false_eq_true, ↓reduceIte, show 2 + b ≠ 0 by omega,
            show 2 + b ≠ 1 by omega, show 2 ≤ 2 + b ∧ 2 + b < 2 + k by omega,
            show 2 + b - 2 = b by omega]
          rw [hPredEval false b hb (2 + b) (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte] at hb2 ⊢
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2]
        · simp only [↓reduceIte, show 2 + k + b ≠ 0 by omega, show 2 + k + b ≠ 1 by omega,
            show ¬ (2 ≤ 2 + k + b ∧ 2 + k + b < 2 + k) by omega,
            show 2 + k ≤ 2 + k + b ∧ 2 + k + b < 2 + 2 * k by omega,
            show 2 + k + b - (2 + k) = b by omega]
          rw [hPredEval true b hb (2 + k + b) (by omega)]
          simp only [↓reduceIte] at hb2 ⊢
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb2]
    rw [hmap]
    exact natOfBits_bitsOfNat_of_lt (cvpGateSpec_preds_lt M x ht hp hs isV)
  exact ⟨hOp0, hOp1, hReadPred false 2 rfl, hReadPred true (2 + k) rfl⟩

end PNP.PY86DetCVPAndCompletenessCore
