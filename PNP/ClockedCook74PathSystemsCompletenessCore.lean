/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedCook74SpaceTimeTMRepairCore

/-!
# Clocked Cook (1974) Path-Systems Completeness, Closures, and Pebble Barriers

Establishes the uniform `Type 0` space–time Turing-machine completeness, closure, and
collapse theorems for Stephen Cook's (1974) `SOLVABLE PATH SYSTEMS` problem
(`doi:10.1016/s0022-0000(74)80046-2`) downstream of
`PNP.ClockedCook74SpaceTimeTMRepairCore`:

1. **`SOLVABLE PATH SYSTEMS ∈ ClockedInP_SpaceTime`:**
   Constructs a `5`-worktape `MultiTapeMachine` (`psMT`) deciding
   `Cook74PCompletenessAndTradeoffTheorem.solvablePathSystemsLang` in quadratic multi-tape time
   (`O(m²)` steps, compiled to `O(m³)` `ClockedSpaceTimeTM` steps) and linear work space `m + 1`.

*(Uniform transducer–decider composition `composeMT`, `ClockedLogSpaceRed` closures, Cook's
direct bit-sliced `O(log n)`-space path-system reduction `stToPathSystem`, and the re-anchored
`P`-completeness and marking-pebble flagships live downstream in `PNP.ClockedCook74ReductionCore`.)*
-/

set_option autoImplicit false

namespace PNP.ClockedCook74PathSystemsCompletenessCore

open PNP.ClockedCook74SpaceTimeTMRepairCore
open PNP.Cook74PathSystemCore
open PNP.Cook74PCompletenessAndTradeoffTheorem
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word LogSpaceFn InLogSpace LogSpaceRed
  pigeonhole_nat

private theorem applyWorkMove_stay (h : Nat) : applyWorkMove h .stay = h := rfl

private theorem applyWorkMove_right (h : Nat) : applyWorkMove h .right = h + 1 := rfl

private theorem applyWorkMove_left_pos {h : Nat} (_hh : 0 < h) :
    applyWorkMove h .left = h - 1 := rfl

private theorem applyMove_zero_right (m : Nat) : applyMove m 0 .right = 1 := by
  dsimp only [applyMove]; simp

private theorem applyMove_right_lt {m pos : Nat} (h : pos < m + 1) :
    applyMove m pos .right = pos + 1 := by
  dsimp only [applyMove]; simp [h]

private theorem applyMove_left_pos {m pos : Nat} (_h0 : 0 < pos) (_hm : pos ≤ m + 1) :
    applyMove m pos .left = pos - 1 := rfl

private theorem setCell_self {g : Nat} (t : Nat → Fin g) (pos : Nat) :
    (fun j => if j = pos then t pos else t j) = t := by
  funext j; split_ifs with h <;> simp [h]

private theorem readInput_left_ne {x : List Bool} {pos : Nat} (hpos : 0 < pos) :
    readInput x pos ≠ .leftEnd := by
  cases pos with
  | zero => omega
  | succ k => dsimp only [readInput]; cases x[k]? with | none => decide | some b => cases b <;> decide

private theorem readInput_succ_bit {x : List Bool} {k : Nat} (hk : k < x.length) :
    readInput x (k + 1) = .bit x[k] := by
  dsimp only [readInput]; rw [List.getElem?_eq_getElem hk]

private theorem readInput_succ_rightEnd {x : List Bool} {k : Nat} (hk : x.length ≤ k) :
    readInput x (k + 1) = .rightEnd := by
  dsimp only [readInput]; rw [List.getElem?_eq_none hk]

/-! ## Section 1: `SOLVABLE PATH SYSTEMS ∈ ClockedInP_SpaceTime` via `MultiTapeMachine` -/

section SolvablePathSystemsInP

private abbrev psT : Fin 5 := 0
private abbrev psN : Fin 5 := 1
private abbrev psU : Fin 5 := 2
private abbrev psV : Fin 5 := 3
private abbrev psR : Fin 5 := 4

private abbrev symB : Fin 4 := 0
private abbrev sym0 : Fin 4 := 1
private abbrev sym1 : Fin 4 := 2
private abbrev symL : Fin 4 := 3

private def symOfBool (b : Bool) : Fin 4 := if b then sym1 else sym0

private def vec5 {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4

@[simp] private theorem vec5_0 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 psT = a0 := rfl
@[simp] private theorem vec5_1 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 psN = a1 := rfl
@[simp] private theorem vec5_2 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 psU = a2 := rfl
@[simp] private theorem vec5_3 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 psV = a3 := rfl
@[simp] private theorem vec5_4 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 psR = a4 := rfl

private theorem vec5_ext {α : Type} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private def mkPS (q inH hT : Nat) (tT : Nat → Fin 4) (hN : Nat) (tN : Nat → Fin 4)
    (hU : Nat) (tU : Nat → Fin 4) (hV : Nat) (tV : Nat → Fin 4)
    (hR : Nat) (tR : Nat → Fin 4) : MultiTapeConfig 5 4 where
  state := q; inHead := inH
  workHeads := vec5 hT hN hU hV hR; workTapes := vec5 tT tN tU tV tR

private theorem mkPS_heads_le {q inH hT : Nat} {tT : Nat → Fin 4} {hN : Nat} {tN : Nat → Fin 4}
    {hU : Nat} {tU : Nat → Fin 4} {hV : Nat} {tV : Nat → Fin 4}
    {hR : Nat} {tR : Nat → Fin 4} {B : Nat}
    (h0 : hT ≤ B) (h1 : hN ≤ B) (h2 : hU ≤ B) (h3 : hV ≤ B) (h4 : hR ≤ B) :
    ∀ i : Fin 5, (mkPS q inH hT tT hN tN hU tU hV tV hR tR).workHeads i ≤ B := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private def psArr (n : Nat) (f : Fin n → Bool) : Nat → Fin 4
  | 0 => symL
  | j + 1 => if hj : j < n then symOfBool (f ⟨j, hj⟩) else symB

private def psNCnt (n k : Nat) : Nat → Fin 4
  | 0 => symL
  | j + 1 => if j < n then (if j < k then sym1 else sym0) else symB

private theorem psArr_zero (n : Nat) (f : Fin n → Bool) : psArr n f 0 = symL := rfl

private theorem psArr_succ_lt {n j : Nat} (hj : j < n) (f : Fin n → Bool) :
    psArr n f (j + 1) = symOfBool (f ⟨j, hj⟩) := by
  dsimp only [psArr]; simp only [hj, ↓reduceDIte]

private theorem psArr_succ_ge {n j : Nat} (hj : n ≤ j) (f : Fin n → Bool) :
    psArr n f (j + 1) = symB := by
  dsimp only [psArr]; simp only [show ¬ (j < n) by omega, ↓reduceDIte]

private theorem psArr_ne_symL {n j : Nat} (hj : j < n) (f : Fin n → Bool) :
    psArr n f (j + 1) ≠ symL := by
  rw [psArr_succ_lt hj]; cases f ⟨j, hj⟩ <;> decide

private theorem psArr_ne_symB {n j : Nat} (hj : j < n) (f : Fin n → Bool) :
    psArr n f (j + 1) ≠ symB := by
  rw [psArr_succ_lt hj]; cases f ⟨j, hj⟩ <;> decide

private theorem psArr_set {n j : Nat} (hj : j < n) (b : Bool) (f : Fin n → Bool) :
    (fun idx => if idx = j + 1 then symOfBool b else psArr n f idx) =
      psArr n (fun i => if i.val = j then b else f i) := by
  funext idx; cases idx with
  | zero => rfl
  | succ k =>
      dsimp only [psArr]; by_cases hk : k = j
      · subst hk; simp [hj]
      · by_cases hkn : k < n <;> simp [hkn, hk]

private theorem psArr_set_const {n k : Nat} (hk : k < n) (f : Fin n → Bool) :
    (fun idx => if idx = k + 1 then symOfBool (f ⟨k, hk⟩) else
      psArr n (fun i => if i.val < k then f i else false) idx) =
      psArr n (fun i => if i.val < k + 1 then f i else false) := by
  rw [psArr_set hk]; congr 1; funext i
  by_cases hik : i.val = k
  · subst hik; simp
  · simp [hik, show (i.val < k + 1) ↔ (i.val < k) by omega]

private theorem psNCnt_succ_lt {n k j : Nat} (hj : j < n) :
    psNCnt n k (j + 1) = (if j < k then sym1 else sym0) := by
  dsimp only [psNCnt]; simp only [hj, ↓reduceIte]

private theorem psNCnt_succ_ge {n k j : Nat} (hj : n ≤ j) :
    psNCnt n k (j + 1) = symB := by
  dsimp only [psNCnt]; simp only [show ¬ (j < n) by omega, ↓reduceIte]

private theorem psNCnt_set {n k : Nat} (hk : k < n) :
    (fun idx => if idx = k + 1 then sym1 else psNCnt n k idx) = psNCnt n (k + 1) := by
  funext idx; cases idx with
  | zero => rfl
  | succ j =>
      dsimp only [psNCnt]; by_cases hjk : j = k
      · subst hjk; simp [hk]
      · have hne : j + 1 ≠ k + 1 := by omega
        by_cases hjn : j < n
        · simp only [hne, ↓reduceIte, hjn, show (j < k + 1) ↔ (j < k) by omega]
        · simp only [hne, ↓reduceIte, hjn]

private def psStayAll (s : Fin 5 → Fin 4) : Fin 5 → Fin 4 × HeadMove :=
  vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay)

private def psWriteAll (a : Fin 4) (mv : HeadMove) : Fin 5 → Fin 4 × HeadMove :=
  vec5 (a, mv) (a, mv) (a, mv) (a, mv) (a, mv)

private def psMoveTUVR (s : Fin 5 → Fin 4) (mv : HeadMove) : Fin 5 → Fin 4 × HeadMove :=
  vec5 (s psT, mv) (s psN, .stay) (s psU, mv) (s psV, mv) (s psR, mv)

private def psStepFn (q : Fin 28) (ins : TapeSym) (s : Fin 5 → Fin 4) :
    Fin 28 × HeadMove × (Fin 5 → Fin 4 × HeadMove) × Option Bool :=
  match q.val with
  | 0 => if ins == .leftEnd then (⟨3, by decide⟩, .right, psWriteAll symL .right, none)
         else (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 3 => match ins with
      | .bit true => (⟨3, by decide⟩, .right, psWriteAll sym0 .right, none)
      | .bit false => (⟨4, by decide⟩, .right,
          vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 4 => if s psN == symL then (⟨2, by decide⟩, .stay, psStayAll s, none)
         else (⟨5, by decide⟩, .stay,
           vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none)
  | 5 => if s psN != symL then
        (⟨5, by decide⟩, .stay,
          vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none)
      else (⟨6, by decide⟩, .stay,
        vec5 (s psT, .right) (s psN, .right) (s psU, .right) (s psV, .right) (s psR, .right), none)
  | 6 => if s psT == symB then (⟨7, by decide⟩, .stay, psMoveTUVR s .left, none)
      else match ins with
      | .bit b => let sb := symOfBool b; (⟨6, by decide⟩, .right,
          vec5 (sb, .right) (s psN, .stay) (sb, .right) (sb, .right) (sym0, .right), none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 7 => if s psT != symL then (⟨7, by decide⟩, .stay, psMoveTUVR s .left, none)
      else (⟨8, by decide⟩, .stay, psMoveTUVR s .right, none)
  | 8 => if s psR == symB then
        (⟨9, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
      else match ins with
      | .bit _ => (⟨8, by decide⟩, .right,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .right), none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 9 => if s psR != symL then
        (⟨9, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
      else (⟨10, by decide⟩, .stay,
        vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .right), none)
  | 10 => if s psN == symB then (⟨20, by decide⟩, .left, psStayAll s, none)
      else (⟨11, by decide⟩, .stay, psStayAll s, none)
  | 11 => if s psR == symB then
        (⟨12, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
      else match ins with
      | .bit b => let nr := if b && (s psU == sym1) && (s psV == sym1) then sym1 else s psR
          (⟨11, by decide⟩, .right,
            vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (nr, .right), none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 12 => if s psR != symL then
        (⟨12, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
      else (⟨13, by decide⟩, .stay,
        vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .right) (s psR, .right), none)
  | 13 => if s psV == symB then
        (⟨14, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .left) (s psR, .stay), none)
      else (⟨11, by decide⟩, .stay, psStayAll s, none)
  | 14 => if s psV != symL then
        (⟨14, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .left) (s psR, .stay), none)
      else (⟨15, by decide⟩, .stay,
        vec5 (s psT, .stay) (s psN, .stay) (s psU, .right) (s psV, .right) (s psR, .stay), none)
  | 15 => if s psU == symB then
        if ins == .rightEnd then
          (⟨16, by decide⟩, .stay,
            vec5 (s psT, .stay) (s psN, .stay) (s psU, .left) (s psV, .stay) (s psR, .stay), none)
        else (⟨2, by decide⟩, .stay, psStayAll s, none)
      else (⟨11, by decide⟩, .stay, psStayAll s, none)
  | 16 => if s psU != symL then
        (⟨16, by decide⟩, .stay,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .left) (s psV, .stay) (s psR, .stay), none)
      else (⟨17, by decide⟩, .stay,
        vec5 (s psT, .stay) (s psN, .stay) (s psU, .right) (s psV, .stay) (s psR, .stay), none)
  | 17 => if s psT == symB then
        (⟨18, by decide⟩, .stay,
          vec5 (s psT, .left) (sym1, .right) (s psU, .left) (s psV, .left) (s psR, .left), none)
      else let ub := if (s psT == sym1) || (s psR == sym1) then sym1 else sym0
        (⟨17, by decide⟩, .stay,
          vec5 (ub, .right) (s psN, .stay) (ub, .right) (ub, .right) (sym0, .right), none)
  | 18 => if s psT != symL then (⟨18, by decide⟩, .stay, psMoveTUVR s .left, none)
      else if s psN == symB then (⟨20, by decide⟩, .left, psMoveTUVR s .right, none)
      else (⟨19, by decide⟩, .left, psMoveTUVR s .right, none)
  | 19 => if ins != .leftEnd then (⟨19, by decide⟩, .left, psStayAll s, none)
      else (⟨25, by decide⟩, .right, psStayAll s, none)
  | 20 => if ins != .leftEnd then (⟨20, by decide⟩, .left, psStayAll s, none)
      else (⟨21, by decide⟩, .right, psStayAll s, none)
  | 21 => match ins with
      | .bit true => (⟨21, by decide⟩, .right, psStayAll s, none)
      | .bit false => (⟨22, by decide⟩, .right, psStayAll s, none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 22 => if s psT != symB then
        (⟨22, by decide⟩, .right,
          vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      else (⟨23, by decide⟩, .stay,
        vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
  | 23 => if s psT != symL then
        (⟨23, by decide⟩, .stay,
          vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      else (⟨24, by decide⟩, .stay,
        vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
  | 24 => if s psT == symB then (⟨2, by decide⟩, .stay, psStayAll s, none)
      else match ins with
      | .bit true => if s psT == sym1 then (⟨1, by decide⟩, .stay, psStayAll s, none)
          else (⟨24, by decide⟩, .right,
            vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      | .bit false => (⟨24, by decide⟩, .right,
          vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 25 => match ins with
      | .bit true => (⟨25, by decide⟩, .right, psStayAll s, none)
      | .bit false => (⟨26, by decide⟩, .right, psStayAll s, none)
      | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)
  | 26 => if s psT != symB then
        (⟨26, by decide⟩, .right,
          vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      else (⟨27, by decide⟩, .stay,
        vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
  | 27 => if s psT != symL then
        (⟨27, by decide⟩, .right,
          vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
      else (⟨11, by decide⟩, .stay,
        vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
  | _ => (⟨2, by decide⟩, .stay, psStayAll s, none)

private theorem psStep_0 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨0, by decide⟩ ins s =
    if ins == .leftEnd then (⟨3, by decide⟩, .right, psWriteAll symL .right, none)
    else (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_3 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨3, by decide⟩ ins s = match ins with
    | .bit true => (⟨3, by decide⟩, .right, psWriteAll sym0 .right, none)
    | .bit false => (⟨4, by decide⟩, .right,
        vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_4 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨4, by decide⟩ ins s =
    if s psN == symL then (⟨2, by decide⟩, .stay, psStayAll s, none)
    else (⟨5, by decide⟩, .stay,
      vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none) := rfl
private theorem psStep_5 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨5, by decide⟩ ins s =
    if s psN != symL then
      (⟨5, by decide⟩, .stay,
        vec5 (s psT, .left) (s psN, .left) (s psU, .left) (s psV, .left) (s psR, .left), none)
    else (⟨6, by decide⟩, .stay,
      vec5 (s psT, .right) (s psN, .right) (s psU, .right) (s psV, .right) (s psR, .right), none) := rfl
private theorem psStep_6 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨6, by decide⟩ ins s =
    if s psT == symB then (⟨7, by decide⟩, .stay, psMoveTUVR s .left, none)
    else match ins with
    | .bit b => let sb := symOfBool b; (⟨6, by decide⟩, .right,
        vec5 (sb, .right) (s psN, .stay) (sb, .right) (sb, .right) (sym0, .right), none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_7 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨7, by decide⟩ ins s =
    if s psT != symL then (⟨7, by decide⟩, .stay, psMoveTUVR s .left, none)
    else (⟨8, by decide⟩, .stay, psMoveTUVR s .right, none) := rfl
private theorem psStep_8 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨8, by decide⟩ ins s =
    if s psR == symB then
      (⟨9, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
    else match ins with
    | .bit _ => (⟨8, by decide⟩, .right,
        vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .right), none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_9 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨9, by decide⟩ ins s =
    if s psR != symL then
      (⟨9, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
    else (⟨10, by decide⟩, .stay,
      vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .right), none) := rfl
private theorem psStep_10 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨10, by decide⟩ ins s =
    if s psN == symB then (⟨20, by decide⟩, .left, psStayAll s, none)
    else (⟨11, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_11 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨11, by decide⟩ ins s =
    if s psR == symB then
      (⟨12, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
    else match ins with
    | .bit b => let nr := if b && (s psU == sym1) && (s psV == sym1) then sym1 else s psR
        (⟨11, by decide⟩, .right,
          vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (nr, .right), none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_12 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨12, by decide⟩ ins s =
    if s psR != symL then
      (⟨12, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .left), none)
    else (⟨13, by decide⟩, .stay,
      vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .right) (s psR, .right), none) := rfl
private theorem psStep_13 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨13, by decide⟩ ins s =
    if s psV == symB then
      (⟨14, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .left) (s psR, .stay), none)
    else (⟨11, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_14 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨14, by decide⟩ ins s =
    if s psV != symL then
      (⟨14, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .stay) (s psV, .left) (s psR, .stay), none)
    else (⟨15, by decide⟩, .stay,
      vec5 (s psT, .stay) (s psN, .stay) (s psU, .right) (s psV, .right) (s psR, .stay), none) := rfl
private theorem psStep_15 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨15, by decide⟩ ins s =
    if s psU == symB then
      if ins == .rightEnd then
        (⟨16, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .left) (s psV, .stay) (s psR, .stay), none)
      else (⟨2, by decide⟩, .stay, psStayAll s, none)
    else (⟨11, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_16 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨16, by decide⟩ ins s =
    if s psU != symL then
      (⟨16, by decide⟩, .stay, vec5 (s psT, .stay) (s psN, .stay) (s psU, .left) (s psV, .stay) (s psR, .stay), none)
    else (⟨17, by decide⟩, .stay,
      vec5 (s psT, .stay) (s psN, .stay) (s psU, .right) (s psV, .stay) (s psR, .stay), none) := rfl
private theorem psStep_17 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨17, by decide⟩ ins s =
    if s psT == symB then
      (⟨18, by decide⟩, .stay, vec5 (s psT, .left) (sym1, .right) (s psU, .left) (s psV, .left) (s psR, .left), none)
    else let ub := if (s psT == sym1) || (s psR == sym1) then sym1 else sym0
      (⟨17, by decide⟩, .stay, vec5 (ub, .right) (s psN, .stay) (ub, .right) (ub, .right) (sym0, .right), none) := rfl
private theorem psStep_18 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨18, by decide⟩ ins s =
    if s psT != symL then (⟨18, by decide⟩, .stay, psMoveTUVR s .left, none)
    else if s psN == symB then (⟨20, by decide⟩, .left, psMoveTUVR s .right, none)
    else (⟨19, by decide⟩, .left, psMoveTUVR s .right, none) := rfl
private theorem psStep_19 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨19, by decide⟩ ins s =
    if ins != .leftEnd then (⟨19, by decide⟩, .left, psStayAll s, none)
    else (⟨25, by decide⟩, .right, psStayAll s, none) := rfl
private theorem psStep_20 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨20, by decide⟩ ins s =
    if ins != .leftEnd then (⟨20, by decide⟩, .left, psStayAll s, none)
    else (⟨21, by decide⟩, .right, psStayAll s, none) := rfl
private theorem psStep_21 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨21, by decide⟩ ins s = match ins with
    | .bit true => (⟨21, by decide⟩, .right, psStayAll s, none)
    | .bit false => (⟨22, by decide⟩, .right, psStayAll s, none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_22 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨22, by decide⟩ ins s =
    if s psT != symB then
      (⟨22, by decide⟩, .right, vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    else (⟨23, by decide⟩, .stay,
      vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none) := rfl
private theorem psStep_23 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨23, by decide⟩ ins s =
    if s psT != symL then
      (⟨23, by decide⟩, .stay, vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    else (⟨24, by decide⟩, .stay,
      vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none) := rfl
private theorem psStep_24 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨24, by decide⟩ ins s =
    if s psT == symB then (⟨2, by decide⟩, .stay, psStayAll s, none)
    else match ins with
    | .bit true => if s psT == sym1 then (⟨1, by decide⟩, .stay, psStayAll s, none)
        else (⟨24, by decide⟩, .right,
          vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    | .bit false => (⟨24, by decide⟩, .right,
        vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_25 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨25, by decide⟩ ins s = match ins with
    | .bit true => (⟨25, by decide⟩, .right, psStayAll s, none)
    | .bit false => (⟨26, by decide⟩, .right, psStayAll s, none)
    | _ => (⟨2, by decide⟩, .stay, psStayAll s, none) := rfl
private theorem psStep_26 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨26, by decide⟩ ins s =
    if s psT != symB then
      (⟨26, by decide⟩, .right, vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    else (⟨27, by decide⟩, .stay,
      vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none) := rfl
private theorem psStep_27 (ins : TapeSym) (s : Fin 5 → Fin 4) : psStepFn ⟨27, by decide⟩ ins s =
    if s psT != symL then
      (⟨27, by decide⟩, .right, vec5 (s psT, .left) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none)
    else (⟨11, by decide⟩, .stay,
      vec5 (s psT, .right) (s psN, .stay) (s psU, .stay) (s psV, .stay) (s psR, .stay), none) := rfl

private def psMT : MultiTapeMachine 5 4 where
  hK := by decide
  hg := by decide
  numStates := 28
  hQ := by decide
  delta := psStepFn

private theorem psMT_initCfg_eq :
    psMT.initCfg = mkPS 0 0 0 (fun _ => symB) 0 (fun _ => symB)
      0 (fun _ => symB) 0 (fun _ => symB) 0 (fun _ => symB) := by
  have hH : (fun _ : Fin 5 => (0 : Nat)) = vec5 0 0 0 0 0 := vec5_ext rfl rfl rfl rfl rfl
  have hT : (fun (_ : Fin 5) (_ : Nat) => (⟨0, psMT.hg⟩ : Fin 4)) =
      vec5 (fun _ => symB) (fun _ => symB) (fun _ => symB) (fun _ => symB) (fun _ => symB) :=
    vec5_ext rfl rfl rfl rfl rfl
  unfold MultiTapeMachine.initCfg mkPS; rw [hH, hT]

private theorem ps_step_to (x : List Bool) (maxH : Nat)
    {q : Nat} (hq : q < 28) (hnh : ¬ (q = 1 ∨ q = 2))
    {inH : Nat} {hT : Nat} {tT : Nat → Fin 4} {hN : Nat} {tN : Nat → Fin 4}
    {hU : Nat} {tU : Nat → Fin 4} {hV : Nat} {tV : Nat → Fin 4}
    {hR : Nat} {tR : Nat → Fin 4}
    {q' : Nat} {hq' : q' < 28} {inMv : HeadMove} {a0 a1 a2 a3 a4 : Fin 4}
    {m0 m1 m2 m3 m4 : HeadMove}
    {hT' : Nat} {tT' : Nat → Fin 4} {hN' : Nat} {tN' : Nat → Fin 4}
    {hU' : Nat} {tU' : Nat → Fin 4} {hV' : Nat} {tV' : Nat → Fin 4}
    {hR' : Nat} {tR' : Nat → Fin 4} {inH' : Nat}
    (hd : psStepFn ⟨q, hq⟩ (readInput x inH) (vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)) =
      (⟨q', hq'⟩, inMv, vec5 (a0, m0) (a1, m1) (a2, m2) (a3, m3) (a4, m4), none))
    (hm : hT ≤ maxH ∧ hN ≤ maxH ∧ hU ≤ maxH ∧ hV ≤ maxH ∧ hR ≤ maxH)
    (hm' : hT' ≤ maxH ∧ hN' ≤ maxH ∧ hU' ≤ maxH ∧ hV' ≤ maxH ∧ hR' ≤ maxH)
    (hi : applyMove x.length inH inMv = inH')
    (hh0 : applyWorkMove hT m0 = hT') (hh1 : applyWorkMove hN m1 = hN')
    (hh2 : applyWorkMove hU m2 = hU') (hh3 : applyWorkMove hV m3 = hV')
    (hh4 : applyWorkMove hR m4 = hR')
    (ht0 : (fun j => if j = hT then a0 else tT j) = tT')
    (ht1 : (fun j => if j = hN then a1 else tN j) = tN')
    (ht2 : (fun j => if j = hU then a2 else tU j) = tU')
    (ht3 : (fun j => if j = hV then a3 else tV j) = tV')
    (ht4 : (fun j => if j = hR then a4 else tR j) = tR') :
    (∀ s ≤ 1, ∀ i, (psMT.runSteps x s (mkPS q inH hT tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ maxH) ∧
      (psMT.runSteps x 1 (mkPS q inH hT tT hN tN hU tU hV tV hR tR)).1 =
        mkPS q' inH' hT' tT' hN' tN' hU' tU' hV' tV' hR' tR' := by
  have hsVec : (fun i : Fin 5 =>
      (mkPS q inH hT tT hN tN hU tU hV tV hR tR).workTapes i
        ((mkPS q inH hT tT hN tN hU tU hV tV hR tR).workHeads i)) =
      vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR) := vec5_ext rfl rfl rfl rfl rfl
  refine mt_step_run psMT x _ _ maxH ⟨q', hq'⟩ inMv (vec5 (a0, m0) (a1, m1) (a2, m2) (a3, m3) (a4, m4))
    none hq hnh (by change psStepFn ⟨q, hq⟩ _ _ = _; rw [hsVec]; exact hd)
    (mkPS_heads_le hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2)
    (mkPS_heads_le hm'.1 hm'.2.1 hm'.2.2.1 hm'.2.2.2.1 hm'.2.2.2.2) ?_
  have hwH : (fun i => applyWorkMove ((mkPS q inH hT tT hN tN hU tU hV tV hR tR).workHeads i)
      ((vec5 (a0, m0) (a1, m1) (a2, m2) (a3, m3) (a4, m4) i).2)) =
      vec5 hT' hN' hU' hV' hR' := vec5_ext hh0 hh1 hh2 hh3 hh4
  have hwT : (fun i j => if j = (mkPS q inH hT tT hN tN hU tU hV tV hR tR).workHeads i then
      (vec5 (a0, m0) (a1, m1) (a2, m2) (a3, m3) (a4, m4) i).1
      else (mkPS q inH hT tT hN tN hU tU hV tV hR tR).workTapes i j) =
      vec5 tT' tN' tU' tV' tR' := vec5_ext ht0 ht1 ht2 ht3 ht4
  change MultiTapeConfig.mk (⟨q', hq'⟩ : Fin 28).val (applyMove x.length inH inMv) _ _ =
    mkPS q' inH' hT' tT' hN' tN' hU' tU' hV' tV' hR' tR'
  rw [hi, hwH, hwT]; rfl

private theorem ps_stay_to {x : List Bool} {maxH q q' inH inH' hT hN hU hV hR : Nat}
    {tT tN tU tV tR : Nat → Fin 4} (hq : q < 28) (hnh : ¬ (q = 1 ∨ q = 2)) (hq' : q' < 28)
    {inMv : HeadMove}
    (hd : psStepFn ⟨q, hq⟩ (readInput x inH) (vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)) =
      (⟨q', hq'⟩, inMv, psStayAll (vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)), none))
    (hm : hT ≤ maxH ∧ hN ≤ maxH ∧ hU ≤ maxH ∧ hV ≤ maxH ∧ hR ≤ maxH)
    (hi : applyMove x.length inH inMv = inH') :
    (∀ s ≤ 1, ∀ i, (psMT.runSteps x s (mkPS q inH hT tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ maxH) ∧
      (psMT.runSteps x 1 (mkPS q inH hT tT hN tN hU tU hV tV hR tR)).1 =
        mkPS q' inH' hT tT hN tN hU tU hV tV hR tR :=
  ps_step_to x maxH hq hnh hd hm hm hi
    (applyWorkMove_stay hT) (applyWorkMove_stay hN) (applyWorkMove_stay hU)
    (applyWorkMove_stay hV) (applyWorkMove_stay hR)
    (setCell_self _ hT) (setCell_self _ hN) (setCell_self _ hU)
    (setCell_self _ hV) (setCell_self _ hR)

private theorem ps_runSteps_seq {x : List Bool} {c₀ c₁ c₂ : MultiTapeConfig 5 4}
    {t₁ t₂ maxH : Nat}
    (h1 : (∀ s ≤ t₁, ∀ i, (psMT.runSteps x s c₀).1.workHeads i ≤ maxH) ∧ (psMT.runSteps x t₁ c₀).1 = c₁)
    (h2 : (∀ s ≤ t₂, ∀ i, (psMT.runSteps x s c₁).1.workHeads i ≤ maxH) ∧ (psMT.runSteps x t₂ c₁).1 = c₂) :
    (∀ s ≤ t₁ + t₂, ∀ i, (psMT.runSteps x s c₀).1.workHeads i ≤ maxH) ∧
      (psMT.runSteps x (t₁ + t₂) c₀).1 = c₂ := mt_runSteps_seq h1 h2

private theorem ps_rew_inH {x : List Bool} (qSt qNext : Nat)
    (hq : (qSt = 19 ∧ qNext = 25) ∨ (qSt = 20 ∧ qNext = 21))
    {inH hT hN hU hV hR : Nat} {tT tN tU tV tR : Nat → Fin 4}
    (hmax : hT ≤ x.length + 1 ∧ hN ≤ x.length + 1 ∧ hU ≤ x.length + 1 ∧ hV ≤ x.length + 1 ∧ hR ≤ x.length + 1)
    (hin : inH ≤ x.length + 1) :
    ∃ t ≤ inH + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt inH hT tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt inH hT tT hN tN hU tU hV tV hR tR)).1 =
        mkPS qNext 1 hT tT hN tN hU tU hV tV hR tR := by
  have hq_lt : qSt < 28 := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hqn_lt : qNext < 28 := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnh : ¬ (qSt = 1 ∨ qSt = 2) := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hw := mt_while_run psMT x (x.length + 1) 1
    (fun r c => r ≤ inH ∧ c = mkPS qSt r hT tT hN tN hU tU hV tV hR tR)
    (fun c => c = mkPS qSt 0 hT tT hN tN hU tU hV tV hR tR)
    (fun _ c hc => by rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le hmax.1 hmax.2.1 hmax.2.2.1 hmax.2.2.2.1 hmax.2.2.2.2)
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (readInput x (r + 1) != .leftEnd) = true := bne_iff_ne.mpr (readInput_left_ne (Nat.succ_pos r))
      let s0 := vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)
      have hd : psStepFn ⟨qSt, hq_lt⟩ (readInput x (r + 1)) s0 =
          (⟨qSt, hq_lt⟩, .left, psStayAll s0, none) := by
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [psStep_19]; simp [hne, s0]
        · rw [psStep_20]; simp [hne, s0]
      have h1 := ps_stay_to hq_lt hnh hq_lt hd hmax (applyMove_left_pos (Nat.succ_pos r) (by omega))
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    inH (mkPS qSt inH hT tT hN tN hU tU hV tV hR tR) ⟨le_rfl, rfl⟩
  rcases hw with ⟨_, tL, htL, hspL, heqL, rfl⟩
  let s1 := vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)
  have hde : psStepFn ⟨qSt, hq_lt⟩ (readInput x 0) s1 =
      (⟨qNext, hqn_lt⟩, .right, psStayAll s1, none) := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [psStep_19]; simp [readInput, s1]
    · rw [psStep_20]; simp [readInput, s1]
  have he := ps_stay_to hq_lt hnh hqn_lt hde hmax (applyMove_zero_right x.length)
  have hs := ps_runSteps_seq ⟨hspL, heqL⟩ he
  exact ⟨tL + 1, by omega, hs.1, hs.2⟩

private theorem ps_skip_prefix {x : List Bool} {n : Nat} (_hn : 1 ≤ n) (qSt qNext : Nat)
    (hq : (qSt = 21 ∧ qNext = 22) ∨ (qSt = 25 ∧ qNext = 26))
    (hlen : n + 1 ≤ x.length) (ht : ∀ j < n, x[j]? = some true) (hf : x[n]? = some false)
    {hT hN hU hV hR : Nat} {tT tN tU tV tR : Nat → Fin 4}
    (hmax : hT ≤ x.length + 1 ∧ hN ≤ x.length + 1 ∧ hU ≤ x.length + 1 ∧ hV ≤ x.length + 1 ∧ hR ≤ x.length + 1) :
    ∃ t ≤ n + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt 1 hT tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt 1 hT tT hN tN hU tU hV tV hR tR)).1 =
        mkPS qNext (n + 2) hT tT hN tN hU tU hV tV hR tR := by
  have hq_lt : qSt < 28 := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hqn_lt : qNext < 28 := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnh : ¬ (qSt = 1 ∨ qSt = 2) := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hw := mt_while_run psMT x (x.length + 1) 1
    (fun r c => r ≤ n ∧ let j := n - r; c = mkPS qSt (j + 1) hT tT hN tN hU tU hV tV hR tR)
    (fun c => c = mkPS qSt (n + 1) hT tT hN tN hU tU hV tV hR tR)
    (fun _ c hc => by rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le hmax.1 hmax.2.1 hmax.2.2.1 hmax.2.2.2.1 hmax.2.2.2.2)
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set j := n - (r + 1)
      have hjn : j < n := by omega
      have hj_eq : n - r = j + 1 := by omega
      have hread : readInput x (j + 1) = .bit true := by dsimp only [readInput]; rw [ht j hjn]
      let s0 := vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)
      have hd : psStepFn ⟨qSt, hq_lt⟩ (readInput x (j + 1)) s0 =
          (⟨qSt, hq_lt⟩, .right, psStayAll s0, none) := by
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [psStep_21]; simp [hread, s0]
        · rw [psStep_25]; simp [hread, s0]
      have h1 := ps_stay_to hq_lt hnh hq_lt hd hmax
        (show applyMove x.length (j + 1) .right = (j + 1) + 1 by rw [applyMove_right_lt (by omega)])
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hj_eq]⟩⟩)
    n (mkPS qSt 1 hT tT hN tN hU tU hV tV hR tR) ⟨le_rfl, by simp⟩
  rcases hw with ⟨_, tL, htL, hspL, heqL, rfl⟩
  have hread_f : readInput x (n + 1) = .bit false := by dsimp only [readInput]; rw [hf]
  let s1 := vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR hR)
  have hde : psStepFn ⟨qSt, hq_lt⟩ (readInput x (n + 1)) s1 =
      (⟨qNext, hqn_lt⟩, .right, psStayAll s1, none) := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [psStep_21]; simp [hread_f, s1]
    · rw [psStep_25]; simp [hread_f, s1]
  have he := ps_stay_to hq_lt hnh hqn_lt hde hmax (applyMove_right_lt (by omega))
  have hs := ps_runSteps_seq ⟨hspL, heqL⟩ he
  exact ⟨tL + 1, by omega, hs.1, hs.2⟩

private theorem ps_rew_T {x : List Bool} (qSt qNext : Nat) (hq : qSt = 23 ∧ qNext = 24)
    {inH n hN hU hV hR : Nat} (_hn : 1 ≤ n)
    (hmax : n ≤ x.length + 1 ∧ hN ≤ x.length + 1 ∧ hU ≤ x.length + 1 ∧ hV ≤ x.length + 1 ∧ hR ≤ x.length + 1)
    {tT tN tU tV tR : Nat → Fin 4} (htT0 : tT 0 = symL) (htT_ne : ∀ j, j < n → tT (j + 1) ≠ symL) :
    ∃ t ≤ n + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt inH n tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt inH n tT hN tN hU tU hV tV hR tR)).1 =
        mkPS qNext inH 1 tT hN tN hU tU hV tV hR tR := by
  rcases hq with ⟨rfl, rfl⟩
  have hw := mt_while_run psMT x (x.length + 1) 1
    (fun r c => r ≤ n ∧ c = mkPS 23 inH r tT hN tN hU tU hV tV hR tR)
    (fun c => c = mkPS 23 inH 0 tT hN tN hU tU hV tV hR tR)
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) hmax.2.1 hmax.2.2.1 hmax.2.2.2.1 hmax.2.2.2.2)
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (tT (r + 1) != symL) = true := bne_iff_ne.mpr (htT_ne r (by omega))
      have hd : psStepFn ⟨23, by decide⟩ (readInput x inH)
          (vec5 (tT (r + 1)) (tN hN) (tU hU) (tV hV) (tR hR)) =
          (⟨23, by decide⟩, .stay,
            vec5 (tT (r + 1), .left) (tN hN, .stay) (tU hU, .stay) (tV hV, .stay) (tR hR, .stay), none) := by
        rw [psStep_23]; simp [vec5, hne]
      have h1 := ps_step_to x (x.length + 1) (by decide) (by decide) hd
        ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
        ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
        (applyMove_stay_eq x inH) (applyWorkMove_left_pos (Nat.succ_pos r))
        (applyWorkMove_stay hN) (applyWorkMove_stay hU) (applyWorkMove_stay hV) (applyWorkMove_stay hR)
        (setCell_self _ (r + 1)) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ hR)
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    n (mkPS 23 inH n tT hN tN hU tU hV tV hR tR) ⟨le_rfl, rfl⟩
  rcases hw with ⟨_, tL, htL, hspL, heqL, rfl⟩
  have hde : psStepFn ⟨23, by decide⟩ (readInput x inH)
      (vec5 (tT 0) (tN hN) (tU hU) (tV hV) (tR hR)) =
      (⟨24, by decide⟩, .stay,
        vec5 (tT 0, .right) (tN hN, .stay) (tU hU, .stay) (tV hV, .stay) (tR hR, .stay), none) := by
    rw [psStep_23]; simp [vec5, htT0]
  have he := ps_step_to x (x.length + 1) (by decide) (by decide) hde
    ⟨Nat.zero_le _, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
    ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
    (applyMove_stay_eq x inH) (applyWorkMove_right 0)
    (applyWorkMove_stay hN) (applyWorkMove_stay hU) (applyWorkMove_stay hV) (applyWorkMove_stay hR)
    (setCell_self _ 0) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ hR)
  have hs := ps_runSteps_seq ⟨hspL, heqL⟩ he
  exact ⟨tL + 1, by omega, hs.1, hs.2⟩

private theorem ps_rew_R {x : List Bool} (qSt qNext : Nat) (hq : qSt = 9 ∧ qNext = 10 ∨ qSt = 12 ∧ qNext = 13)
    {inH n hT hN hU hV : Nat} (_hn : 1 ≤ n)
    (hmax : hT ≤ x.length + 1 ∧ hN ≤ x.length + 1 ∧ hU ≤ x.length + 1 ∧ hV + 1 ≤ x.length + 1 ∧ n ≤ x.length + 1)
    {tT tN tU tV tR : Nat → Fin 4} (htR0 : tR 0 = symL) (htR_ne : ∀ j, j < n → tR (j + 1) ≠ symL) :
    ∃ t ≤ n + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt inH hT tT hN tN hU tU hV tV n tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt inH hT tT hN tN hU tU hV tV n tR)).1 =
        mkPS qNext inH hT tT hN tN hU tU (if qSt = 9 then hV else hV + 1) tV 1 tR := by
  have hq_lt : qSt < 28 := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hqn_lt : qNext < 28 := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnh : ¬ (qSt = 1 ∨ qSt = 2) := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hw := mt_while_run psMT x (x.length + 1) 1
    (fun r c => r ≤ n ∧ c = mkPS qSt inH hT tT hN tN hU tU hV tV r tR)
    (fun c => c = mkPS qSt inH hT tT hN tN hU tU hV tV 0 tR)
    (fun _ c hc => by rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le hmax.1 hmax.2.1 hmax.2.2.1 (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (tR (r + 1) != symL) = true := bne_iff_ne.mpr (htR_ne r (by omega))
      have hd : psStepFn ⟨qSt, hq_lt⟩ (readInput x inH)
          (vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR (r + 1))) =
          (⟨qSt, hq_lt⟩, .stay,
            vec5 (tT hT, .stay) (tN hN, .stay) (tU hU, .stay) (tV hV, .stay) (tR (r + 1), .left), none) := by
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [psStep_9]; simp [vec5, hne]
        · rw [psStep_12]; simp [vec5, hne]
      have h1 := ps_step_to x (x.length + 1) hq_lt hnh hd
        ⟨hmax.1, hmax.2.1, hmax.2.2.1, by omega, by omega⟩
        ⟨hmax.1, hmax.2.1, hmax.2.2.1, by omega, by omega⟩
        (applyMove_stay_eq x inH) (applyWorkMove_stay hT) (applyWorkMove_stay hN) (applyWorkMove_stay hU)
        (applyWorkMove_stay hV) (applyWorkMove_left_pos (Nat.succ_pos r))
        (setCell_self _ hT) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ (r + 1))
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    n (mkPS qSt inH hT tT hN tN hU tU hV tV n tR) ⟨le_rfl, rfl⟩
  rcases hw with ⟨_, tL, htL, hspL, heqL, rfl⟩
  have hde : psStepFn ⟨qSt, hq_lt⟩ (readInput x inH)
      (vec5 (tT hT) (tN hN) (tU hU) (tV hV) (tR 0)) =
      (⟨qNext, hqn_lt⟩, .stay,
        vec5 (tT hT, .stay) (tN hN, .stay) (tU hU, .stay)
          (tV hV, if qSt = 9 then .stay else .right) (tR 0, .right), none) := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [psStep_9]; simp [vec5, htR0]
    · rw [psStep_12]; simp [vec5, htR0]
  have hmvV : applyWorkMove hV (if qSt = 9 then HeadMove.stay else HeadMove.right) =
      if qSt = 9 then hV else hV + 1 := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have he := ps_step_to x (x.length + 1) hq_lt hnh hde
    ⟨hmax.1, hmax.2.1, hmax.2.2.1, by omega, Nat.zero_le _⟩
    ⟨hmax.1, hmax.2.1, hmax.2.2.1, by split_ifs <;> omega, by omega⟩
    (applyMove_stay_eq x inH) (applyWorkMove_stay hT) (applyWorkMove_stay hN) (applyWorkMove_stay hU)
    hmvV (applyWorkMove_right 0)
    (setCell_self _ hT) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ 0)
  have hs := ps_runSteps_seq ⟨hspL, heqL⟩ he
  exact ⟨tL + 1, by omega, hs.1, hs.2⟩

private theorem ps_skip_T_pass {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (qSt qNext : Nat) (hq : (qSt = 22 ∧ qNext = 23) ∨ (qSt = 26 ∧ qNext = 27))
    (in0 : Nat) (hin0 : in0 + n ≤ x.length)
    {hN hU hV hR : Nat} {tT tN tU tV tR : Nat → Fin 4}
    (hmax : n + 1 ≤ x.length + 1 ∧ hN ≤ x.length + 1 ∧ hU ≤ x.length + 1 ∧ hV ≤ x.length + 1 ∧ hR ≤ x.length + 1)
    (htT_ne : ∀ j, j < n → tT (j + 1) ≠ symB) (htT_end : tT (n + 1) = symB) :
    ∃ t ≤ n + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt in0 1 tT hN tN hU tU hV tV hR tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt in0 1 tT hN tN hU tU hV tV hR tR)).1 =
        mkPS qNext (in0 + n) n tT hN tN hU tU hV tV hR tR := by
  have hq_lt : qSt < 28 := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hqn_lt : qNext < 28 := by rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hnh : ¬ (qSt = 1 ∨ qSt = 2) := by rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hw := mt_while_run psMT x (x.length + 1) 1
    (fun r c => r ≤ n ∧ let j := n - r; c = mkPS qSt (in0 + j) (j + 1) tT hN tN hU tU hV tV hR tR)
    (fun c => c = mkPS qSt (in0 + n) (n + 1) tT hN tN hU tU hV tV hR tR)
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) hmax.2.1 hmax.2.2.1 hmax.2.2.2.1 hmax.2.2.2.2)
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set j := n - (r + 1)
      have hjn : j < n := by omega
      have hj_eq : n - r = j + 1 := by omega
      have hne : (tT (j + 1) != symB) = true := bne_iff_ne.mpr (htT_ne j hjn)
      have hd : psStepFn ⟨qSt, hq_lt⟩ (readInput x (in0 + j))
          (vec5 (tT (j + 1)) (tN hN) (tU hU) (tV hV) (tR hR)) =
          (⟨qSt, hq_lt⟩, .right,
            vec5 (tT (j + 1), .right) (tN hN, .stay) (tU hU, .stay) (tV hV, .stay) (tR hR, .stay), none) := by
        rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [psStep_22]; simp [hne]
        · rw [psStep_26]; simp [hne]
      have h1 := ps_step_to x (x.length + 1) hq_lt hnh hd
        ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
        ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
        (show applyMove x.length (in0 + j) .right = in0 + (j + 1) by rw [applyMove_right_lt (by omega)]; omega)
        (applyWorkMove_right (j + 1)) (applyWorkMove_stay hN) (applyWorkMove_stay hU)
        (applyWorkMove_stay hV) (applyWorkMove_stay hR)
        (setCell_self _ (j + 1)) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ hR)
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hj_eq]⟩⟩)
    n (mkPS qSt in0 1 tT hN tN hU tU hV tV hR tR) ⟨le_rfl, by simp⟩
  rcases hw with ⟨_, tL, htL, hspL, heqL, rfl⟩
  have hde : psStepFn ⟨qSt, hq_lt⟩ (readInput x (in0 + n))
      (vec5 (tT (n + 1)) (tN hN) (tU hU) (tV hV) (tR hR)) =
      (⟨qNext, hqn_lt⟩, .stay,
        vec5 (tT (n + 1), .left) (tN hN, .stay) (tU hU, .stay) (tV hV, .stay) (tR hR, .stay), none) := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [psStep_22]; simp [htT_end]
    · rw [psStep_26]; simp [htT_end]
  have he := ps_step_to x (x.length + 1) hq_lt hnh hde
    ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
    ⟨by omega, hmax.2.1, hmax.2.2.1, hmax.2.2.2.1, hmax.2.2.2.2⟩
    (applyMove_stay_eq x (in0 + n)) (applyWorkMove_left_pos (Nat.succ_pos n))
    (applyWorkMove_stay hN) (applyWorkMove_stay hU) (applyWorkMove_stay hV) (applyWorkMove_stay hR)
    (setCell_self _ (n + 1)) (setCell_self _ hN) (setCell_self _ hU) (setCell_self _ hV) (setCell_self _ hR)
  have hs := ps_runSteps_seq ⟨hspL, heqL⟩ he
  exact ⟨tL + 1, by omega, hs.1, hs.2⟩

private theorem ps_rewind_TUVR {x : List Bool} {qSt qNext : Nat} (hqSt : qSt = 7 ∨ qSt = 18)
    (hqNext : (qSt = 7 ∧ qNext = 8) ∨ (qSt = 18 ∧ (qNext = 19 ∨ qNext = 20)))
    {inH n hN : Nat} (_hn : 1 ≤ n) (hNm : hN ≤ x.length + 1) (hnm : n ≤ x.length)
    (hin : qSt = 18 → 0 < inH ∧ inH ≤ x.length + 1)
    {tT tU tV tR tN : Nat → Fin 4}
    (htT0 : tT 0 = symL) (htT_ne : ∀ j, j < n → tT (j + 1) ≠ symL)
    (htN_eq : (qSt = 18 ∧ qNext = 20 → tN hN = symB) ∧ (qSt = 18 ∧ qNext = 19 → tN hN ≠ symB)) :
    ∃ t ≤ n + 1,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS qSt inH n tT hN tN n tU n tV n tR)).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS qSt inH n tT hN tN n tU n tV n tR)).1 =
        mkPS qNext (if qSt = 7 then inH else inH - 1) 1 tT hN tN 1 tU 1 tV 1 tR := by
  let m := x.length + 1
  have hqSt_lt : qSt < 28 := by rcases hqSt with rfl | rfl <;> decide
  have hqSt_nh : ¬ (qSt = 1 ∨ qSt = 2) := by rcases hqSt with rfl | rfl <;> omega
  have hqNext_lt : qNext < 28 := by rcases hqNext with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> decide
  have hw := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ c = mkPS qSt inH r tT hN tN r tU r tV r tR)
    (fun c => c = mkPS qSt inH 0 tT hN tN 0 tU 0 tV 0 tR)
    (fun _ c hc => by rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) hNm (by omega) (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (tT (r + 1) != symL) = true := bne_iff_ne.mpr (htT_ne r (by omega))
      let s0 := vec5 (tT (r + 1)) (tN hN) (tU (r + 1)) (tV (r + 1)) (tR (r + 1))
      have hd : psStepFn ⟨qSt, hqSt_lt⟩ (readInput x inH) s0 =
          (⟨qSt, hqSt_lt⟩, .stay, psMoveTUVR s0 .left, none) := by
        rcases hqSt with rfl | rfl
        · rw [psStep_7]; simp [psMoveTUVR, hne, s0]
        · rw [psStep_18]; simp [psMoveTUVR, hne, s0]
      have hmv := applyWorkMove_left_pos (Nat.succ_pos r)
      have h1 := ps_step_to x m hqSt_lt hqSt_nh hd
        ⟨by omega, hNm, by omega, by omega, by omega⟩ ⟨by omega, hNm, by omega, by omega, by omega⟩
        (applyMove_stay_eq x inH) hmv (applyWorkMove_stay hN) hmv hmv hmv
        (setCell_self _ (r + 1)) (setCell_self _ hN) (setCell_self _ (r + 1))
        (setCell_self _ (r + 1)) (setCell_self _ (r + 1))
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    n (mkPS qSt inH n tT hN tN n tU n tV n tR) ⟨le_rfl, rfl⟩
  rcases hw with ⟨_, tl, htl, hspl, heql, rfl⟩
  let s1 := vec5 (tT 0) (tN hN) (tU 0) (tV 0) (tR 0)
  have hd : psStepFn ⟨qSt, hqSt_lt⟩ (readInput x inH) s1 =
      (⟨qNext, hqNext_lt⟩, if qSt = 7 then .stay else .left, psMoveTUVR s1 .right, none) := by
    rcases hqNext with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [psStep_7]; simp [psMoveTUVR, htT0, s1]
    · have hb : (tN hN == symB) = false := beq_false_of_ne (htN_eq.2 ⟨rfl, rfl⟩)
      rw [psStep_18]; simp [psMoveTUVR, htT0, hb, s1]
    · have hb : tN hN = symB := htN_eq.1 ⟨rfl, rfl⟩
      rw [psStep_18]; simp [psMoveTUVR, htT0, hb, s1]
  have hin' : applyMove x.length inH (if qSt = 7 then .stay else .left) =
      (if qSt = 7 then inH else inH - 1) := by
    rcases hqSt with rfl | rfl
    · exact applyMove_stay_eq x inH
    · have h := hin rfl; exact applyMove_left_pos h.1 h.2
  have h1 := ps_step_to x m hqSt_lt hqSt_nh hd
    ⟨Nat.zero_le _, hNm, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    ⟨by omega, hNm, by omega, by omega, by omega⟩
    hin' (applyWorkMove_right 0) (applyWorkMove_stay hN) (applyWorkMove_right 0)
    (applyWorkMove_right 0) (applyWorkMove_right 0)
    (setCell_self _ 0) (setCell_self _ hN) (setCell_self _ 0) (setCell_self _ 0) (setCell_self _ 0)
  have hall := ps_runSteps_seq ⟨hspl, heql⟩ h1
  exact ⟨tl + 1, by omega, hall.1, hall.2⟩

private theorem countLeadingTrues_prefix_eq :
    ∀ (x : List Bool) (n : Nat), Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x = n →
      (∀ j < n, x[j]? = some true) ∧ x[n]? ≠ some true
  | [], n, hz => by simp [Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues] at hz; subst hz; simp
  | false :: xs, n, hz => by simp [Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues] at hz; subst hz; simp
  | true :: xs, n, hz => by
      simp [Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues] at hz
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have ih := countLeadingTrues_prefix_eq xs k (by omega)
      refine ⟨fun j hj => ?_, by simpa using ih.2⟩
      cases j with | zero => simp | succ j' => exact ih.1 j' (by omega)

private theorem ps_parse_valid {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (ht : ∀ j < n, x[j]? = some true) (hf : x[n]? = some false) :
    ∃ t ≤ 2 * n + 4,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t psMT.initCfg).1 =
        mkPS 6 (n + 2) 1 (psArr n (fun _ => false)) 1 (psNCnt n 0)
          1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false)) := by
  have hnx : n < x.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hf; cases hf
  let m := x.length + 1
  let blankT : Nat → Fin 4 := fun _ => symB
  let prefT (k : Nat) : Nat → Fin 4 := fun j => if j = 0 then symL else if j ≤ k then sym0 else symB
  have hp0 : (fun j => if j = 0 then symL else blankT j) = prefT 0 := by funext j; cases j <;> simp [prefT, blankT]
  have hd0 : psStepFn ⟨0, by decide⟩ (readInput x 0)
      (vec5 (blankT 0) (blankT 0) (blankT 0) (blankT 0) (blankT 0)) =
      (⟨3, by decide⟩, .right, psWriteAll symL .right, none) := by rw [psStep_0]; rfl
  have hstep0 := ps_step_to x m (by decide) (by decide) hd0
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_zero_right x.length)
    (applyWorkMove_right 0) (applyWorkMove_right 0) (applyWorkMove_right 0)
    (applyWorkMove_right 0) (applyWorkMove_right 0) hp0 hp0 hp0 hp0 hp0
  have hw3 := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ let k := n - r; c = mkPS 3 (k + 1) (k + 1) (prefT k) (k + 1) (prefT k)
      (k + 1) (prefT k) (k + 1) (prefT k) (k + 1) (prefT k))
    (fun c => c = mkPS 3 (n + 1) (n + 1) (prefT n) (n + 1) (prefT n) (n + 1) (prefT n)
      (n + 1) (prefT n) (n + 1) (prefT n))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun c hc => by rcases hc with ⟨_, h⟩; simpa using h)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set k := n - (r + 1)
      have hkn : k < n := by omega
      have hk_eq : n - r = k + 1 := by omega
      have hread : readInput x (k + 1) = .bit true := by dsimp only [readInput]; rw [ht k hkn]
      have hd3 : psStepFn ⟨3, by decide⟩ (readInput x (k + 1))
          (vec5 (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1))) =
          (⟨3, by decide⟩, .right, psWriteAll sym0 .right, none) := by rw [psStep_3, hread]
      have hset : (fun j => if j = k + 1 then sym0 else prefT k j) = prefT (k + 1) := by
        funext j; cases j with | zero => simp [prefT] | succ u =>
          dsimp only [prefT]; by_cases huk : u = k; · subst huk; simp
          · have hne : u + 1 ≠ k + 1 := by omega
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hne,
              show (u + 1 ≤ k + 1) ↔ (u + 1 ≤ k) by omega]
      have h1 := ps_step_to x m (by decide) (by decide) hd3
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (applyMove_right_lt (by omega)) (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1))
        (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1))
        hset hset hset hset hset
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hk_eq]⟩⟩)
    n (mkPS 3 1 1 (prefT 0) 1 (prefT 0) 1 (prefT 0) 1 (prefT 0) 1 (prefT 0)) ⟨le_rfl, by simp⟩
  rcases hw3 with ⟨_, t3, ht3, hp3_sp, hp3_eq, rfl⟩
  have hread_f : readInput x (n + 1) = .bit false := by dsimp only [readInput]; rw [hf]
  have hp_f : prefT n (n + 1) = symB := by simp [prefT]
  have hd_f : psStepFn ⟨3, by decide⟩ (readInput x (n + 1))
      (vec5 (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1))) =
      (⟨4, by decide⟩, .right,
        vec5 (symB, .left) (symB, .left) (symB, .left) (symB, .left) (symB, .left), none) := by
    rw [psStep_3, hread_f, hp_f]; rfl
  have hlf : applyWorkMove (n + 1) .left = n := rfl
  have hsf := ps_step_to x m (by decide) (by decide) hd_f
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_right_lt (by omega)) hlf hlf hlf hlf hlf
    (hp_f ▸ setCell_self (prefT n) (n + 1)) (hp_f ▸ setCell_self (prefT n) (n + 1))
    (hp_f ▸ setCell_self (prefT n) (n + 1)) (hp_f ▸ setCell_self (prefT n) (n + 1))
    (hp_f ▸ setCell_self (prefT n) (n + 1))
  have hpn_n : prefT n n = sym0 := by simp [prefT, show n ≠ 0 by omega]
  have hd4 : psStepFn ⟨4, by decide⟩ (readInput x (n + 2))
      (vec5 (prefT n n) (prefT n n) (prefT n n) (prefT n n) (prefT n n)) =
      (⟨5, by decide⟩, .stay, vec5 (sym0, .left) (sym0, .left) (sym0, .left) (sym0, .left) (sym0, .left), none) := by
    rw [psStep_4, hpn_n]; rfl
  have h4 := ps_step_to x m (by decide) (by decide) hd4
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x (n + 2)) (applyWorkMove_left_pos hn) (applyWorkMove_left_pos hn)
    (applyWorkMove_left_pos hn) (applyWorkMove_left_pos hn) (applyWorkMove_left_pos hn)
    (hpn_n ▸ setCell_self (prefT n) n) (hpn_n ▸ setCell_self (prefT n) n)
    (hpn_n ▸ setCell_self (prefT n) n) (hpn_n ▸ setCell_self (prefT n) n) (hpn_n ▸ setCell_self (prefT n) n)
  have hw5 := mt_while_run psMT x m 1
    (fun r c => r ≤ n - 1 ∧ c = mkPS 5 (n + 2) r (prefT n) r (prefT n) r (prefT n) r (prefT n) r (prefT n))
    (fun c => c = mkPS 5 (n + 2) 0 (prefT n) 0 (prefT n) 0 (prefT n) 0 (prefT n) 0 (prefT n))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hpr : prefT n (r + 1) = sym0 := by simp [prefT]; omega
      have hd5 : psStepFn ⟨5, by decide⟩ (readInput x (n + 2))
          (vec5 (prefT n (r + 1)) (prefT n (r + 1)) (prefT n (r + 1)) (prefT n (r + 1)) (prefT n (r + 1))) =
          (⟨5, by decide⟩, .stay,
            vec5 (sym0, .left) (sym0, .left) (sym0, .left) (sym0, .left) (sym0, .left), none) := by
        rw [psStep_5, hpr]; rfl
      have hmv := applyWorkMove_left_pos (Nat.succ_pos r)
      have h1 := ps_step_to x m (by decide) (by decide) hd5
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (applyMove_stay_eq x (n + 2)) hmv hmv hmv hmv hmv
        (hpr ▸ setCell_self (prefT n) (r + 1)) (hpr ▸ setCell_self (prefT n) (r + 1))
        (hpr ▸ setCell_self (prefT n) (r + 1)) (hpr ▸ setCell_self (prefT n) (r + 1))
        (hpr ▸ setCell_self (prefT n) (r + 1))
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    (n - 1) (mkPS 5 (n + 2) (n - 1) (prefT n) (n - 1) (prefT n) (n - 1) (prefT n) (n - 1) (prefT n)
      (n - 1) (prefT n)) ⟨le_rfl, rfl⟩
  rcases hw5 with ⟨_, t5, ht5, hp5_sp, hp5_eq, rfl⟩
  have hp0' : prefT n 0 = symL := rfl
  have hd5_end : psStepFn ⟨5, by decide⟩ (readInput x (n + 2))
      (vec5 (prefT n 0) (prefT n 0) (prefT n 0) (prefT n 0) (prefT n 0)) =
      (⟨6, by decide⟩, .stay,
        vec5 (symL, .right) (symL, .right) (symL, .right) (symL, .right) (symL, .right), none) := by
    rw [psStep_5, hp0']; rfl
  have h5_end := ps_step_to x m (by decide) (by decide) hd5_end
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x (n + 2)) (applyWorkMove_right 0) (applyWorkMove_right 0) (applyWorkMove_right 0)
    (applyWorkMove_right 0) (applyWorkMove_right 0)
    (hp0' ▸ setCell_self (prefT n) 0) (hp0' ▸ setCell_self (prefT n) 0) (hp0' ▸ setCell_self (prefT n) 0)
    (hp0' ▸ setCell_self (prefT n) 0) (hp0' ▸ setCell_self (prefT n) 0)
  have hpre_eq_arr : prefT n = psArr n (fun _ => false) := by
    funext j; cases j with | zero => rfl | succ k =>
      dsimp only [prefT, psArr]; by_cases hk : k < n <;> simp [hk, show (k + 1 ≤ n) ↔ (k < n) by omega, symOfBool]
  have hpre_eq_cnt : prefT n = psNCnt n 0 := by
    funext j; cases j with | zero => rfl | succ k =>
      dsimp only [prefT, psNCnt]; by_cases hk : k < n <;> simp [hk, show (k + 1 ≤ n) ↔ (k < n) by omega]
  have hinit_eq := psMT_initCfg_eq
  change psMT.initCfg = mkPS 0 0 0 blankT 0 blankT 0 blankT 0 blankT 0 blankT at hinit_eq
  have hall := ps_runSteps_seq hstep0 (ps_runSteps_seq ⟨hp3_sp, hp3_eq⟩
    (ps_runSteps_seq hsf (ps_runSteps_seq h4 (ps_runSteps_seq ⟨hp5_sp, hp5_eq⟩ h5_end))))
  refine ⟨1 + (t3 + (1 + (1 + (t5 + 1)))), by omega, by rw [hinit_eq]; exact hall.1, ?_⟩
  have heqPS : mkPS 6 (n + 2) (0 + 1) (prefT n) (0 + 1) (prefT n) (0 + 1) (prefT n)
      (0 + 1) (prefT n) (0 + 1) (prefT n) =
      mkPS 6 (n + 2) 1 (psArr n (fun _ => false)) 1 (psNCnt n 0) 1 (psArr n (fun _ => false))
        1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false)) := by
    unfold mkPS; congr 1
    exact vec5_ext hpre_eq_arr hpre_eq_cnt hpre_eq_arr hpre_eq_arr hpre_eq_arr
  rw [hinit_eq, hall.2, heqPS]

private theorem ps_copyS_prefix {x : List Bool} {n : Nat} (hn : 1 ≤ n) (mS : Nat) (hmS : mS ≤ n)
    (hlen : (n + 1) + mS ≤ x.length) (Sfn : Fin n → Bool)
    (hS : ∀ i : Fin n, i.val < mS → x[(n + 1) + i.val]? = some (Sfn i)) :
    ∃ t ≤ mS,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS 6 (n + 2) 1 (psArr n (fun _ => false))
        1 (psNCnt n 0) 1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false))
        1 (psArr n (fun _ => false)))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS 6 (n + 2) 1 (psArr n (fun _ => false))
        1 (psNCnt n 0) 1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false))
        1 (psArr n (fun _ => false)))).1 =
        mkPS 6 (n + 2 + mS) (mS + 1) (psArr n (fun i => if i.val < mS then Sfn i else false))
          1 (psNCnt n 0) (mS + 1) (psArr n (fun i => if i.val < mS then Sfn i else false))
          (mS + 1) (psArr n (fun i => if i.val < mS then Sfn i else false))
          (mS + 1) (psArr n (fun _ => false)) := by
  let m := x.length + 1; let f0 : Fin n → Bool := fun _ => false
  let ak (k : Nat) := fun i : Fin n => if i.val < k then Sfn i else false
  have hw := mt_while_run psMT x m 1
    (fun r c => r ≤ mS ∧ let k := mS - r;
      c = mkPS 6 (n + 2 + k) (k + 1) (psArr n (ak k)) 1 (psNCnt n 0) (k + 1) (psArr n (ak k))
        (k + 1) (psArr n (ak k)) (k + 1) (psArr n f0))
    (fun c => c = mkPS 6 (n + 2 + mS) (mS + 1) (psArr n (ak mS)) 1 (psNCnt n 0) (mS + 1) (psArr n (ak mS))
      (mS + 1) (psArr n (ak mS)) (mS + 1) (psArr n f0))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set k := mS - (r + 1)
      have hkn : k < n := by omega
      have hkm : k < mS := by omega
      have hk_eq : mS - r = k + 1 := by omega
      have hread : readInput x (n + 2 + k) = .bit (Sfn ⟨k, hkn⟩) := by
        rw [show n + 2 + k = ((n + 1) + k) + 1 by omega]; dsimp only [readInput]; rw [hS ⟨k, hkn⟩ hkm]
      have hak : psArr n (ak k) (k + 1) = sym0 := by rw [psArr_succ_lt hkn]; simp [ak, symOfBool]
      have hd : psStepFn ⟨6, by decide⟩ (readInput x (n + 2 + k))
          (vec5 (psArr n (ak k) (k + 1)) (psNCnt n 0 1) (psArr n (ak k) (k + 1))
            (psArr n (ak k) (k + 1)) (psArr n f0 (k + 1))) =
          (⟨6, by decide⟩, .right, vec5 (symOfBool (Sfn ⟨k, hkn⟩), .right) (psNCnt n 0 1, .stay)
            (symOfBool (Sfn ⟨k, hkn⟩), .right) (symOfBool (Sfn ⟨k, hkn⟩), .right) (sym0, .right), none) := by
        rw [psStep_6, hread, hak]; rfl
      have hf0_set : (fun idx => if idx = k + 1 then sym0 else psArr n f0 idx) = psArr n f0 := by
        rw [show sym0 = symOfBool false by rfl, psArr_set hkn]; congr 1; funext i; split_ifs <;> rfl
      have hset_ak := psArr_set_const hkn Sfn
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (show applyMove x.length (n + 2 + k) .right = n + 2 + (k + 1) by rw [applyMove_right_lt (by omega)]; omega)
        (applyWorkMove_right (k + 1)) (applyWorkMove_stay 1) (applyWorkMove_right (k + 1))
        (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1))
        hset_ak (setCell_self _ 1) hset_ak hset_ak hf0_set
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hk_eq]⟩⟩)
    mS (mkPS 6 (n + 2) 1 (psArr n f0) 1 (psNCnt n 0) 1 (psArr n f0) 1 (psArr n f0) 1 (psArr n f0))
    ⟨le_rfl, by have h0 : ak 0 = f0 := by funext i; simp [ak, f0]
                simp [h0]⟩
  rcases hw with ⟨_, t, ht, hsp, heq, rfl⟩; exact ⟨t, by omega, hsp, heq⟩

private theorem ps_skipT_prefix {x : List Bool} {n : Nat} (hn : 1 ≤ n) (mT : Nat) (hmT : mT ≤ n)
    (hlen : (n + 1) + n + mT ≤ x.length) (Sfn : Fin n → Bool) :
    ∃ t ≤ mT,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS 8 (2 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
        1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n (fun _ => false)))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS 8 (2 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
        1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n (fun _ => false)))).1 =
        mkPS 8 (2 * n + 2 + mT) 1 (psArr n Sfn) 1 (psNCnt n 0) 1 (psArr n Sfn)
          1 (psArr n Sfn) (mT + 1) (psArr n (fun _ => false)) := by
  let m := x.length + 1; let f0 : Fin n → Bool := fun _ => false
  have hw := mt_while_run psMT x m 1
    (fun r c => r ≤ mT ∧ let k := mT - r; c = mkPS 8 (2 * n + 2 + k) 1 (psArr n Sfn) 1 (psNCnt n 0)
      1 (psArr n Sfn) 1 (psArr n Sfn) (k + 1) (psArr n f0))
    (fun c => c = mkPS 8 (2 * n + 2 + mT) 1 (psArr n Sfn) 1 (psNCnt n 0) 1 (psArr n Sfn)
      1 (psArr n Sfn) (mT + 1) (psArr n f0))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set k := mT - (r + 1)
      have hkn : k < n := by omega
      have hk_eq : mT - r = k + 1 := by omega
      have hlt_x : 2 * n + 1 + k < x.length := by dsimp only [k]; omega
      have hread : readInput x (2 * n + 2 + k) = .bit x[2 * n + 1 + k] := by
        rw [show 2 * n + 2 + k = (2 * n + 1 + k) + 1 by omega]; exact readInput_succ_bit hlt_x
      have hf0k := psArr_succ_lt hkn f0
      have hd : psStepFn ⟨8, by decide⟩ (readInput x (2 * n + 2 + k))
          (vec5 (psArr n Sfn 1) (psNCnt n 0 1) (psArr n Sfn 1) (psArr n Sfn 1) (psArr n f0 (k + 1))) =
          (⟨8, by decide⟩, .right,
            vec5 (psArr n Sfn 1, .stay) (psNCnt n 0 1, .stay) (psArr n Sfn 1, .stay)
              (psArr n Sfn 1, .stay) (sym0, .right), none) := by
        rw [psStep_8, hread, hf0k]; cases x[2 * n + 1 + k] <;> rfl
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (show applyMove x.length (2 * n + 2 + k) .right = 2 * n + 2 + (k + 1) by
          rw [applyMove_right_lt (by omega)]; omega)
        (applyWorkMove_stay 1) (applyWorkMove_stay 1) (applyWorkMove_stay 1)
        (applyWorkMove_stay 1) (applyWorkMove_right (k + 1))
        (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
        (hf0k ▸ setCell_self (psArr n f0) (k + 1))
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hk_eq]⟩⟩)
    mT (mkPS 8 (2 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0) 1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n f0))
    ⟨le_rfl, by simp⟩
  rcases hw with ⟨_, t, ht, hsp, heq, rfl⟩; exact ⟨t, by omega, hsp, heq⟩

private theorem ps_copyS_skipT {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (hlen : (n + 1) + n + n ≤ x.length) (Sfn : Fin n → Bool)
    (hS : ∀ i : Fin n, x[(n + 1) + i.val]? = some (Sfn i)) :
    ∃ t ≤ 4 * n + 4,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s (mkPS 6 (n + 2) 1 (psArr n (fun _ => false))
        1 (psNCnt n 0) 1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false))
        1 (psArr n (fun _ => false)))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t (mkPS 6 (n + 2) 1 (psArr n (fun _ => false))
        1 (psNCnt n 0) 1 (psArr n (fun _ => false)) 1 (psArr n (fun _ => false))
        1 (psArr n (fun _ => false)))).1 =
        mkPS 10 (3 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0) 1 (psArr n Sfn) 1 (psArr n Sfn)
          1 (psArr n (fun _ => false)) := by
  let m := x.length + 1; let f0 : Fin n → Bool := fun _ => false
  obtain ⟨t6L, ht6L, hsp6L, heq6L⟩ := ps_copyS_prefix hn n le_rfl (by omega) Sfn (fun i _ => hS i)
  have hS_full : (fun i : Fin n => if i.val < n then Sfn i else false) = Sfn := by funext i; simp [i.isLt]
  rw [hS_full, show n + 2 + n = 2 * n + 2 by omega] at heq6L
  have hB6 := psArr_succ_ge (le_refl n) Sfn
  let s6 := vec5 (psArr n Sfn (n + 1)) (psNCnt n 0 1) (psArr n Sfn (n + 1)) (psArr n Sfn (n + 1)) (psArr n f0 (n + 1))
  have hd6_end : psStepFn ⟨6, by decide⟩ (readInput x (2 * n + 2)) s6 =
      (⟨7, by decide⟩, .stay, psMoveTUVR s6 .left, none) := by
    rw [psStep_6]; simp only [s6, vec5_0, hB6, beq_self_eq_true, ↓reduceIte]
  have hm6 := applyWorkMove_left_pos (Nat.succ_pos n)
  have h6_end := ps_step_to x m (by decide) (by decide) hd6_end
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x (2 * n + 2)) hm6 (applyWorkMove_stay 1) hm6 hm6 hm6
    (setCell_self _ (n + 1)) (setCell_self _ 1) (setCell_self _ (n + 1))
    (setCell_self _ (n + 1)) (setCell_self _ (n + 1))
  obtain ⟨t7, ht7, hsp7, heq7⟩ := ps_rewind_TUVR (x := x) (qSt := 7) (qNext := 8) (Or.inl rfl)
    (Or.inl ⟨rfl, rfl⟩) (inH := 2 * n + 2) (hN := 1)
    (tT := psArr n Sfn) (tU := psArr n Sfn) (tV := psArr n Sfn) (tR := psArr n f0) (tN := psNCnt n 0)
    hn (by omega) (by omega) (fun h => by cases h)
    (psArr_zero n Sfn) (fun j hj => psArr_ne_symL hj Sfn)
    ⟨(fun ⟨h, _⟩ => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
  simp only [↓reduceIte] at heq7
  obtain ⟨t8L, ht8L, hsp8L, heq8L⟩ := ps_skipT_prefix hn n le_rfl hlen Sfn
  rw [show 2 * n + 2 + n = 3 * n + 2 by omega] at heq8L
  have hB8 := psArr_succ_ge (le_refl n) f0
  have hd8_end : psStepFn ⟨8, by decide⟩ (readInput x (3 * n + 2))
      (vec5 (psArr n Sfn 1) (psNCnt n 0 1) (psArr n Sfn 1) (psArr n Sfn 1) (psArr n f0 (n + 1))) =
      (⟨9, by decide⟩, .stay, vec5 (psArr n Sfn 1, .stay) (psNCnt n 0 1, .stay) (psArr n Sfn 1, .stay)
        (psArr n Sfn 1, .stay) (symB, .left), none) := by rw [psStep_8, hB8]; rfl
  have h8_end := ps_step_to x m (by decide) (by decide) hd8_end
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x (3 * n + 2)) (applyWorkMove_stay 1) (applyWorkMove_stay 1) (applyWorkMove_stay 1)
    (applyWorkMove_stay 1) (applyWorkMove_left_pos (Nat.succ_pos n))
    (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
    (hB8 ▸ setCell_self (psArr n f0) (n + 1))
  obtain ⟨t9, ht9, hsp9, heq9⟩ := ps_rew_R (x := x) 9 10 (Or.inl ⟨rfl, rfl⟩)
    (inH := 3 * n + 2) (hT := 1) (hN := 1) (hU := 1) (hV := 1)
    (tT := psArr n Sfn) (tN := psNCnt n 0) (tU := psArr n Sfn) (tV := psArr n Sfn) (tR := psArr n f0)
    hn ⟨by omega, by omega, by omega, by omega, by omega⟩ (psArr_zero n f0) (fun j hj => psArr_ne_symL hj f0)
  simp only [↓reduceIte] at heq9
  have hall := ps_runSteps_seq ⟨hsp6L, heq6L⟩ (ps_runSteps_seq h6_end
    (ps_runSteps_seq ⟨hsp7, heq7⟩ (ps_runSteps_seq ⟨hsp8L, heq8L⟩ (ps_runSteps_seq h8_end ⟨hsp9, heq9⟩))))
  exact ⟨t6L + (1 + (t7 + (t8L + (1 + t9)))), by omega, hall.1, hall.2⟩

private theorem ps_wLoop_prefix {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (Rfn : Fin n → Fin n → Fin n → Bool) (u v : Fin n) (k : Nat) (hk : k < n) (mW : Nat) (hmW : mW ≤ n)
    (hlen : (n + 1) + n + n + (u.val * (n * n) + v.val * n + mW) ≤ x.length)
    (hR_read : ∀ w : Fin n, w.val < mW →
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w))
    (A : Finset (Fin n)) (acc : Fin n → Bool) :
    ∃ t ≤ mW,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 1) (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 1) (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1 =
        mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n + mW)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 1) (psArr n (fun i => decide (i ∈ A))) (mW + 1)
          (psArr n (fun w => if w.val < mW then acc w || (decide (u ∈ A) && decide (v ∈ A) && Rfn u v w)
            else acc w)) := by
  let m := x.length + 1; let Afn := fun i : Fin n => decide (i ∈ A)
  let base := (n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)
  let acc' := fun w : Fin n => acc w || (decide (u ∈ A) && decide (v ∈ A) && Rfn u v w)
  let fw (r : Nat) (w : Fin n) := if w.val < r then acc' w else acc w
  have hnm : n + 1 ≤ m := by have : 0 < n := hn; omega
  have hw := mt_while_run psMT x m 1
    (fun r c => r ≤ mW ∧ let j := mW - r; c = mkPS 11 (base + j) 1 (psArr n Afn) (k + 1) (psNCnt n k)
      (u.val + 1) (psArr n Afn) (v.val + 1) (psArr n Afn) (j + 1) (psArr n (fw j)))
    (fun c => c = mkPS 11 (base + mW) 1 (psArr n Afn) (k + 1) (psNCnt n k)
      (u.val + 1) (psArr n Afn) (v.val + 1) (psArr n Afn) (mW + 1) (psArr n (fw mW)))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩
      exact mkPS_heads_le (by omega) (by omega) (by have := u.isLt; omega) (by have := v.isLt; omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set j := mW - (r + 1)
      have hjn : j < n := by omega
      have hjm : j < mW := by omega
      have hj_eq : mW - r = j + 1 := by omega
      let wFin : Fin n := ⟨j, hjn⟩
      have hread : readInput x (base + j) = .bit (Rfn u v wFin) := by
        rw [show base + j = ((n + 1) + n + n + (u.val * (n * n) + v.val * n + wFin.val)) + 1 by
          dsimp only [base, wFin]; omega]
        dsimp only [readInput]; rw [hR_read wFin hjm]
      have huS : psArr n Afn (u.val + 1) = symOfBool (Afn u) := by simpa using psArr_succ_lt u.isLt Afn
      have hvS : psArr n Afn (v.val + 1) = symOfBool (Afn v) := by simpa using psArr_succ_lt v.isLt Afn
      have hwR : psArr n (fw j) (j + 1) = symOfBool (acc wFin) := by
        rw [psArr_succ_lt hjn]; simp [fw, wFin]
      have hneB : (psArr n (fw j) (j + 1) == symB) = false := by rw [hwR]; cases acc wFin <;> decide
      have hnr : (if Rfn u v wFin && (psArr n Afn (u.val + 1) == sym1) &&
          (psArr n Afn (v.val + 1) == sym1) then sym1 else psArr n (fw j) (j + 1)) =
          symOfBool (acc' wFin) := by
        rw [huS, hvS, hwR]; dsimp only [acc', symOfBool, Afn]
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
          by_cases hrv : Rfn u v wFin = true <;> by_cases ha : acc wFin = true <;>
          simp [huA, hvA, hrv, ha] <;> decide
      have hd : psStepFn ⟨11, by decide⟩ (readInput x (base + j))
          (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
            (psArr n Afn (v.val + 1)) (psArr n (fw j) (j + 1))) =
          (⟨11, by decide⟩, .right,
            vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
              (psArr n Afn (u.val + 1), .stay) (psArr n Afn (v.val + 1), .stay)
              (symOfBool (acc' wFin), .right), none) := by
        rw [psStep_11, hread]
        simp only [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, hneB, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun sym : Fin 4 =>
          ((⟨11, by decide⟩ : Fin 28), HeadMove.right,
            vec5 (psArr n Afn 1, HeadMove.stay) (psNCnt n k (k + 1), HeadMove.stay)
              (psArr n Afn (u.val + 1), HeadMove.stay) (psArr n Afn (v.val + 1), HeadMove.stay)
              (sym, HeadMove.right), (none : Option Bool))) hnr
      have hset : (fun idx => if idx = j + 1 then symOfBool (acc' wFin) else psArr n (fw j) idx) =
          psArr n (fw (j + 1)) := by
        rw [psArr_set hjn]; congr 1; funext w; by_cases hwj : w.val = j
        · have heq : w = wFin := Fin.ext hwj; rw [heq]; simp [fw, wFin]
        · simp [fw, hwj, show (w.val < j + 1) ↔ (w.val < j) by omega]
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by have := u.isLt; omega, by have := v.isLt; omega, by omega⟩
        ⟨by omega, by omega, by have := u.isLt; omega, by have := v.isLt; omega, by omega⟩
        (show applyMove x.length (base + j) .right = base + (j + 1) by
          rw [applyMove_right_lt (by dsimp only [base]; omega)]; omega)
        (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1)) (applyWorkMove_stay (u.val + 1))
        (applyWorkMove_stay (v.val + 1)) (applyWorkMove_right (j + 1))
        (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (u.val + 1))
        (setCell_self _ (v.val + 1)) hset
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hj_eq]⟩⟩)
    mW (mkPS 11 base 1 (psArr n Afn) (k + 1) (psNCnt n k) (u.val + 1) (psArr n Afn)
      (v.val + 1) (psArr n Afn) 1 (psArr n (fw 0))) ⟨le_rfl, by simp [fw]⟩
  rcases hw with ⟨_, t, ht, hsp, heq, rfl⟩
  have hfw0 : fw 0 = acc := by funext w; simp [fw]
  rw [hfw0] at heq; dsimp only [base, fw, acc', Afn] at heq
  refine ⟨t, by omega, hsp, ?_⟩
  rw [heq, Nat.add_assoc ((n + 1) + n + n + 1)]

private theorem ps_wLoop_run {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (Rfn : Fin n → Fin n → Fin n → Bool) (u v : Fin n) (k : Nat) (hk : k < n)
    (hlen : (n + 1) + n + n + (u.val * (n * n) + (v.val + 1) * n) ≤ x.length)
    (hR_read : ∀ w : Fin n,
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w))
    (A : Finset (Fin n)) (acc : Fin n → Bool) :
    ∃ t ≤ 2 * n + 3,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 1) (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 1) (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1 =
        mkPS 13 ((n + 1) + n + n + 1 + (u.val * (n * n) + (v.val + 1) * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (v.val + 2) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun w => acc w || (decide (u ∈ A) && decide (v ∈ A) && Rfn u v w))) := by
  let m := x.length + 1; let Afn := fun i : Fin n => decide (i ∈ A)
  let base := (n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n)
  let acc' := fun w : Fin n => acc w || (decide (u ∈ A) && decide (v ∈ A) && Rfn u v w)
  have hnm : n + 1 ≤ m := by have : 1 ≤ (v.val + 1) * n := Nat.mul_pos (Nat.succ_pos _) hn; omega
  have hbase_le : (n + 1) + n + n + (u.val * (n * n) + v.val * n + n) ≤ x.length := by
    rw [Nat.add_assoc (u.val * (n * n)), ← Nat.succ_mul]; exact hlen
  obtain ⟨t11, ht11, hsp11, heq11⟩ := ps_wLoop_prefix hn Rfn u v k hk n le_rfl hbase_le (fun w _ => hR_read w) A acc
  have hacc'_eq : (fun w : Fin n => if w.val < n then acc' w else acc w) = acc' := by funext w; simp [w.isLt]
  have hbase_n : (n + 1) + n + n + 1 + (u.val * (n * n) + v.val * n + n) =
      (n + 1) + n + n + 1 + (u.val * (n * n) + (v.val + 1) * n) := by ring
  simp only [acc', hacc'_eq, hbase_n] at heq11
  have hB11 := psArr_succ_ge (le_refl n) acc'
  have hd11 : psStepFn ⟨11, by decide⟩ (readInput x (base + n))
      (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
        (psArr n Afn (v.val + 1)) (psArr n acc' (n + 1))) =
      (⟨12, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
        (psArr n Afn (u.val + 1), .stay) (psArr n Afn (v.val + 1), .stay) (symB, .left), none) := by
    rw [psStep_11]; dsimp only [vec5_4]; rw [hB11]; rfl
  have h11_end := ps_step_to x m (by decide) (by decide) hd11
    ⟨by omega, by omega, by have := u.isLt; omega, by have := v.isLt; omega, by omega⟩
    ⟨by omega, by omega, by have := u.isLt; omega, by have := v.isLt; omega, by omega⟩
    (applyMove_stay_eq x (base + n)) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
    (applyWorkMove_stay (u.val + 1)) (applyWorkMove_stay (v.val + 1)) (applyWorkMove_left_pos (Nat.succ_pos n))
    (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (u.val + 1))
    (setCell_self _ (v.val + 1)) (hB11 ▸ setCell_self (psArr n acc') (n + 1))
  obtain ⟨t12, ht12, hsp12, heq12⟩ := ps_rew_R (x := x) 12 13 (Or.inr ⟨rfl, rfl⟩)
    (inH := base + n) (hT := 1) (hN := k + 1) (hU := u.val + 1) (hV := v.val + 1)
    (tT := psArr n Afn) (tN := psNCnt n k) (tU := psArr n Afn) (tV := psArr n Afn) (tR := psArr n acc')
    hn ⟨by omega, by omega, by have := u.isLt; omega, by have := v.isLt; omega, by omega⟩
    (psArr_zero n acc') (fun j hj => psArr_ne_symL hj acc')
  rw [ite_eq_right_iff.mpr (fun h => by cases h)] at heq12
  have h11_eq : (n + 1) + n + n + 1 + (u.val * (n * n) + (v.val + 1) * n) = base + n := by
    dsimp only [base]; ring
  rw [h11_eq] at heq11
  have hall := ps_runSteps_seq ⟨hsp11, heq11⟩ (ps_runSteps_seq h11_end ⟨hsp12, heq12⟩)
  exact ⟨_, by omega, hall.1, by rw [hall.2, h11_eq]⟩

private theorem ps_vLoop_prefix {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (Rfn : Fin n → Fin n → Fin n → Bool) (u : Fin n) (k : Nat) (hk : k < n) (mV : Nat) (hmV : mV < n)
    (hlen : (n + 1) + n + n + (u.val * (n * n) + mV * n) ≤ x.length)
    (hR_read : ∀ v : Fin n, v.val < mV → ∀ w : Fin n,
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w))
    (A : Finset (Fin n)) (acc : Fin n → Bool) :
    ∃ t ≤ mV * (2 * n + 4),
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1 + u.val * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1 + u.val * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1 =
        mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + mV * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          (mV + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun w => acc w || decide (∃ v : Fin n, v.val < mV ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w))) := by
  let m := x.length + 1; let Afn := fun i : Fin n => decide (i ∈ A)
  induction mV with
  | zero =>
      have hnm : n + 1 ≤ m := by omega
      have hacc0 : (fun w : Fin n => acc w || decide (∃ v : Fin n, v.val < 0 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) = acc := by
        funext w; simp
      refine ⟨0, Nat.zero_le _, fun s hs => ?_, ?_⟩
      · have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
        exact mkPS_heads_le (B := m) (by omega) (by omega) (by have := u.isLt; omega) (by omega) (by omega)
      · rw [Nat.zero_mul, Nat.add_zero, hacc0]; rfl
  | succ mV ih =>
      have hle_v : (n + 1) + n + n + (u.val * (n * n) + mV * n) ≤ x.length := by
        have : mV * n ≤ (mV + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ mV); omega
      obtain ⟨t₁, ht₁, hsp₁, heq₁⟩ := ih (by omega) hle_v (fun v hv w => hR_read v (Nat.lt_succ_of_lt hv) w)
      let vFin : Fin n := ⟨mV, by omega⟩
      obtain ⟨t₂, ht₂, hsp₂, heq₂⟩ := ps_wLoop_run hn Rfn u vFin k hk (by simpa [vFin] using hlen)
        (hR_read vFin (Nat.lt_succ_self _)) A
        (fun w => acc w || decide (∃ v : Fin n, v.val < mV ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w))
      have h13b : (psArr n Afn (mV + 2) == symB) = false :=
        beq_false_of_ne (psArr_ne_symB (by omega) Afn)
      let s13 := vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
        (psArr n Afn (mV + 2)) (psArr n (fun w =>
          (acc w || decide (∃ v : Fin n, v.val < mV ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) ||
          (decide (u ∈ A) && decide (vFin ∈ A) && Rfn u vFin w)) 1)
      have hd13 : psStepFn ⟨13, by decide⟩
          (readInput x ((n + 1) + n + n + 1 + (u.val * (n * n) + (mV + 1) * n))) s13 =
          (⟨11, by decide⟩, .stay, psStayAll s13, none) := by
        rw [psStep_13]; simp only [s13, vec5_3, h13b, Bool.false_eq_true, ↓reduceIte]
      have hnm : n + 1 ≤ m := by have := Nat.mul_pos (Nat.succ_pos mV) hn; omega
      have h13 := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd13
        ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩ (applyMove_stay_eq x _)
      dsimp only [vFin] at hsp₂ heq₂
      have hall := ps_runSteps_seq ⟨hsp₁, heq₁⟩ (ps_runSteps_seq ⟨hsp₂, heq₂⟩ h13)
      refine ⟨t₁ + (t₂ + 1), by rw [Nat.succ_mul]; omega, hall.1, ?_⟩
      rw [hall.2]
      have hacc_eq : (fun w : Fin n => (acc w || decide (∃ v : Fin n, v.val < mV ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) ||
          (decide (u ∈ A) && decide (vFin ∈ A) && Rfn u vFin w)) =
          fun w => acc w || decide (∃ v : Fin n, v.val < mV + 1 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w) := by
        funext w; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨h | ⟨v, hv, huA, hvA, hrv⟩⟩ | ⟨⟨huA, hvA⟩, hrv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨v, by omega, huA, hvA, hrv⟩
          · exact Or.inr ⟨vFin, Nat.lt_succ_self _, huA, hvA, hrv⟩
        · rintro (h | ⟨v, hv, huA, hvA, hrv⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hvm : v.val < mV
            · exact Or.inl (Or.inr ⟨v, hvm, huA, hvA, hrv⟩)
            · have : v = vFin := Fin.ext (by dsimp only [vFin]; omega)
              subst this; exact Or.inr ⟨⟨huA, hvA⟩, hrv⟩
      dsimp only [vFin] at hacc_eq
      simpa only [show mV + 1 + 1 = mV + 2 by omega, Afn, Nat.succ_eq_add_one] using congrArg
        (fun fn => mkPS 11 ((n + 1) + n + n + 1 + (u.val * (n * n) + (mV + 1) * n)) 1 (psArr n Afn)
          (k + 1) (psNCnt n k) (u.val + 1) (psArr n Afn) (mV + 2) (psArr n Afn) 1 (psArr n fn)) hacc_eq

private theorem ps_vLoop_full {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (Rfn : Fin n → Fin n → Fin n → Bool) (u : Fin n) (k : Nat) (hk : k < n)
    (hlen : (n + 1) + n + n + (u.val * (n * n) + n * n) ≤ x.length)
    (hR_read : ∀ v w : Fin n, x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w))
    (A : Finset (Fin n)) (acc : Fin n → Bool) :
    ∃ t ≤ 2 * n ^ 2 + 5 * n + 2,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1 + u.val * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1 + u.val * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1 =
        mkPS 15 ((n + 1) + n + n + 1 + (u.val + 1) * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (u.val + 2) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun w => acc w || decide (∃ v : Fin n, u ∈ A ∧ v ∈ A ∧ Rfn u v w))) := by
  let m := x.length + 1; let Afn := fun i : Fin n => decide (i ∈ A)
  have hnm : n + 1 ≤ m := by have : 1 ≤ n * n := Nat.mul_pos hn hn; omega
  obtain ⟨t₁, ht₁, hsp₁, heq₁⟩ := ps_vLoop_prefix hn Rfn u k hk (n - 1) (by omega)
    (le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right n (by omega)) _) _) hlen)
    (fun v _ w => hR_read v w) A acc
  let vLast : Fin n := ⟨n - 1, by omega⟩
  have hvLast1 : vLast.val + 1 = n := by dsimp only [vLast]; omega
  obtain ⟨t₂, ht₂, hsp₂, heq₂⟩ := ps_wLoop_run hn Rfn u vLast k hk (by simpa [hvLast1] using hlen)
    (fun w => hR_read vLast w) A
    (fun w => acc w || decide (∃ v : Fin n, v.val < n - 1 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w))
  have hB13 := psArr_succ_ge (le_refl n) Afn
  let accFin := fun w : Fin n => (acc w || decide (∃ v : Fin n, v.val < n - 1 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) ||
    (decide (u ∈ A) && decide (vLast ∈ A) && Rfn u vLast w)
  have haccFin_eq : accFin = fun w => acc w || decide (∃ v : Fin n, u ∈ A ∧ v ∈ A ∧ Rfn u v w) := by
    funext w; apply Bool.eq_iff_iff.mpr; simp only [accFin, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h | ⟨v, _, huA, hvA, hrv⟩⟩ | ⟨⟨huA, hvA⟩, hrv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, huA, hvA, hrv⟩
      · exact Or.inr ⟨vLast, huA, hvA, hrv⟩
    · rintro (h | ⟨v, huA, hvA, hrv⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hv : v.val < n - 1
        · exact Or.inl (Or.inr ⟨v, hv, huA, hvA, hrv⟩)
        · have : v = vLast := Fin.ext (by have := v.isLt; dsimp only [vLast]; omega); subst this
          exact Or.inr ⟨⟨huA, hvA⟩, hrv⟩
  have hbase_eq : (n + 1) + n + n + 1 + (u.val * (n * n) + n * n) =
      (n + 1) + n + n + 1 + (u.val + 1) * (n * n) := by ring
  let endIn := (n + 1) + n + n + 1 + (u.val + 1) * (n * n)
  have hd13 : psStepFn ⟨13, by decide⟩ (readInput x endIn)
      (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
        (psArr n Afn (n + 1)) (psArr n accFin 1)) =
      (⟨14, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
        (psArr n Afn (u.val + 1), .stay) (symB, .left) (psArr n accFin 1, .stay), none) := by
    rw [psStep_13]; dsimp only [vec5_3]; rw [hB13]; rfl
  have h13 := ps_step_to x m (by decide) (by decide) hd13
    ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩
    ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩
    (applyMove_stay_eq x endIn) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
    (applyWorkMove_stay (u.val + 1)) (applyWorkMove_left_pos (Nat.succ_pos n)) (applyWorkMove_stay 1)
    (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (u.val + 1))
    (hB13 ▸ setCell_self (psArr n Afn) (n + 1)) (setCell_self _ 1)
  have hbd14 : ∀ r c, (r ≤ n ∧ c = mkPS 14 endIn 1 (psArr n Afn) (k + 1) (psNCnt n k)
      (u.val + 1) (psArr n Afn) r (psArr n Afn) 1 (psArr n accFin)) →
      ∀ i, c.workHeads i ≤ m := fun _ c hc => by
    rcases hc with ⟨_, rfl⟩
    exact mkPS_heads_le (B := m) (by omega) (by omega) (by have := u.isLt; omega) (by omega) (by omega)
  have hw14 := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ c = mkPS 14 endIn 1 (psArr n Afn) (k + 1) (psNCnt n k)
      (u.val + 1) (psArr n Afn) r (psArr n Afn) 1 (psArr n accFin))
    (fun c => c = mkPS 14 endIn 1 (psArr n Afn) (k + 1) (psNCnt n k)
      (u.val + 1) (psArr n Afn) 0 (psArr n Afn) 1 (psArr n accFin))
    hbd14
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (psArr n Afn (r + 1) != symL) = true := bne_iff_ne.mpr (psArr_ne_symL (by omega) Afn)
      have hd : psStepFn ⟨14, by decide⟩ (readInput x endIn)
          (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
            (psArr n Afn (r + 1)) (psArr n accFin 1)) =
          (⟨14, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
            (psArr n Afn (u.val + 1), .stay) (psArr n Afn (r + 1), .left) (psArr n accFin 1, .stay), none) := by
        rw [psStep_14]; simp [vec5, hne]
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩
        ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩
        (applyMove_stay_eq x endIn) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
        (applyWorkMove_stay (u.val + 1)) (applyWorkMove_left_pos (Nat.succ_pos r)) (applyWorkMove_stay 1)
        (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (u.val + 1))
        (setCell_self _ (r + 1)) (setCell_self _ 1)
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    n (mkPS 14 endIn 1 (psArr n Afn) (k + 1) (psNCnt n k) (u.val + 1) (psArr n Afn) n (psArr n Afn) 1 (psArr n accFin))
    ⟨le_rfl, rfl⟩
  rcases hw14 with ⟨_, t14, ht14, hsp14, heq14, rfl⟩
  have h14L : psArr n Afn 0 = symL := psArr_zero n Afn
  have hd14_end : psStepFn ⟨14, by decide⟩ (readInput x endIn)
      (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (u.val + 1))
        (psArr n Afn 0) (psArr n accFin 1)) =
      (⟨15, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
        (psArr n Afn (u.val + 1), .right) (symL, .right) (psArr n accFin 1, .stay), none) := by
    rw [psStep_14, h14L]; rfl
  have h14_end := ps_step_to x m (by decide) (by decide) hd14_end
    ⟨by omega, by omega, by have := u.isLt; omega, Nat.zero_le _, by omega⟩
    ⟨by omega, by omega, by have := u.isLt; omega, by omega, by omega⟩
    (applyMove_stay_eq x endIn) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
    (applyWorkMove_right (u.val + 1)) (applyWorkMove_right 0) (applyWorkMove_stay 1)
    (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (u.val + 1))
    (setCell_self _ 0) (setCell_self _ 1)
  dsimp only [vLast] at hsp₂ heq₂
  rw [show ((n - 1) + 1) * n = n * n by rw [show n - 1 + 1 = n by omega], hbase_eq,
    show (n - 1) + 2 = n + 1 by omega] at heq₂
  have hall := ps_runSteps_seq ⟨hsp₁, heq₁⟩ (ps_runSteps_seq ⟨hsp₂, heq₂⟩
    (ps_runSteps_seq h13 (ps_runSteps_seq ⟨hsp14, heq14⟩ h14_end)))
  have hbd : t₁ + (t₂ + (1 + (t14 + 1))) ≤ 2 * n ^ 2 + 5 * n + 2 := by
    have hmul2 : n * (2 * n + 4) = 2 * n ^ 2 + 4 * n := by ring
    have hnn : (n - 1) + 1 = n := by omega
    have hp_mul : (n - 1) * (2 * n + 4) + (2 * n + 4) = n * (2 * n + 4) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, hnn]
    omega
  refine ⟨_, hbd, hall.1, ?_⟩
  rw [hall.2, haccFin_eq, show u.val + 1 + 1 = u.val + 2 by omega]

private theorem ps_uLoop_prefix {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (Rfn : Fin n → Fin n → Fin n → Bool) (k : Nat) (hk : k < n) (mU : Nat) (hmU : mU < n)
    (hlen : (n + 1) + n + n + mU * (n * n) ≤ x.length)
    (hR_read : ∀ u : Fin n, u.val < mU → ∀ v w : Fin n,
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w))
    (A : Finset (Fin n)) (acc : Fin n → Bool) :
    ∃ t ≤ mU * (2 * n ^ 2 + 5 * n + 3),
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n acc))).1 =
        mkPS 11 ((n + 1) + n + n + 1 + mU * (n * n)) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (mU + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun w => acc w || decide (∃ u v : Fin n, u.val < mU ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w))) := by
  let m := x.length + 1; let Afn := fun i : Fin n => decide (i ∈ A)
  induction mU with
  | zero =>
      have hnm : n + 1 ≤ m := by omega
      have hacc0 : (fun w : Fin n => acc w || decide (∃ u v : Fin n, u.val < 0 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) = acc := by
        funext w; simp
      refine ⟨0, Nat.zero_le _, fun s hs => ?_, ?_⟩
      · have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
        exact mkPS_heads_le (B := m) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [Nat.zero_mul, Nat.add_zero, hacc0]; rfl
  | succ mU ih =>
      have hle_u : (n + 1) + n + n + mU * (n * n) ≤ x.length := by
        have : mU * (n * n) ≤ (mU + 1) * (n * n) := Nat.mul_le_mul_right (n * n) (Nat.le_succ mU); omega
      obtain ⟨t₁, ht₁, hsp₁, heq₁⟩ := ih (by omega) hle_u (fun u hu v w => hR_read u (Nat.lt_succ_of_lt hu) v w)
      let uFin : Fin n := ⟨mU, by omega⟩
      have hlen_uf : (n + 1) + n + n + (uFin.val * (n * n) + n * n) ≤ x.length := by
        have hm1 : uFin.val * (n * n) + n * n = (mU + 1) * (n * n) := by dsimp only [uFin]; ring
        rw [hm1]; exact hlen
      obtain ⟨t₂, ht₂, hsp₂, heq₂⟩ := ps_vLoop_full hn Rfn uFin k hk hlen_uf
        (hR_read uFin (Nat.lt_succ_self _)) A
        (fun w => acc w || decide (∃ u v : Fin n, u.val < mU ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w))
      have h15b : (psArr n Afn (mU + 2) == symB) = false := beq_false_of_ne (psArr_ne_symB (by omega) Afn)
      let s15 := vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (mU + 2))
        (psArr n Afn 1) (psArr n (fun w => (acc w || decide (∃ u v : Fin n, u.val < mU ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) ||
          decide (∃ v : Fin n, uFin ∈ A ∧ v ∈ A ∧ Rfn uFin v w)) 1)
      have hd15 : psStepFn ⟨15, by decide⟩
          (readInput x ((n + 1) + n + n + 1 + (mU + 1) * (n * n))) s15 =
          (⟨11, by decide⟩, .stay, psStayAll s15, none) := by
        rw [psStep_15]; simp only [s15, vec5_2, h15b, Bool.false_eq_true, ↓reduceIte]
      have hnm : n + 1 ≤ m := by have := Nat.mul_pos (Nat.succ_pos mU) (Nat.mul_pos hn hn); omega
      have h15 := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd15
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x _)
      dsimp only [uFin] at hsp₂ heq₂
      have hall := ps_runSteps_seq ⟨hsp₁, heq₁⟩ (ps_runSteps_seq ⟨hsp₂, heq₂⟩ h15)
      refine ⟨t₁ + (t₂ + 1), by rw [Nat.succ_mul]; omega, hall.1, ?_⟩
      rw [hall.2]
      have hacc_eq : (fun w : Fin n =>
          (acc w || decide (∃ u v : Fin n, u.val < mU ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w)) ||
          decide (∃ v : Fin n, uFin ∈ A ∧ v ∈ A ∧ Rfn uFin v w)) =
          fun w => acc w || decide (∃ u v : Fin n, u.val < mU + 1 ∧ u ∈ A ∧ v ∈ A ∧ Rfn u v w) := by
        funext w; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨h | ⟨u, v, hu, huA, hvA, hruv⟩⟩ | ⟨v, huA, hvA, hruv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, v, by omega, huA, hvA, hruv⟩
          · exact Or.inr ⟨uFin, v, Nat.lt_succ_self _, huA, hvA, hruv⟩
        · rintro (h | ⟨u, v, hu, huA, hvA, hruv⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hum : u.val < mU
            · exact Or.inl (Or.inr ⟨u, v, hum, huA, hvA, hruv⟩)
            · have : u = uFin := Fin.ext (by dsimp only [uFin]; omega)
              subst this; exact Or.inr ⟨v, huA, hvA, hruv⟩
      dsimp only [uFin] at hacc_eq
      simpa only [show mU + 1 + 1 = mU + 2 by omega, Afn, Nat.succ_eq_add_one] using congrArg
        (fun fn => mkPS 11 ((n + 1) + n + n + 1 + (mU + 1) * (n * n)) 1 (psArr n Afn)
          (k + 1) (psNCnt n k) (mU + 2) (psArr n Afn) 1 (psArr n Afn) 1 (psArr n fn)) hacc_eq

private theorem ps_uLoop_full {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (P : PathSystem n) (k : Nat) (hk : k < n) (hlen : encPathSystemLen n ≤ x.length)
    (hR_read : ∀ u v w : Fin n,
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (P.R u v w))
    (A : Finset (Fin n)) :
    ∃ t ≤ n * (2 * n ^ 2 + 5 * n + 3),
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n (fun _ => false)))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n (fun _ => false)))).1 =
        mkPS 15 (encPathSystemLen n + 1) 1
          (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          (n + 1) (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun w => decide (∃ u ∈ A, ∃ v ∈ A, P.R u v w = true))) := by
  obtain ⟨t₁, ht₁, hsp₁, heq₁⟩ := ps_uLoop_prefix hn P.R k hk (n - 1) (by omega)
    (by unfold encPathSystemLen at hlen
        have : (n - 1) * (n * n) ≤ n * n * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        omega) (fun u _ v w => hR_read u v w) A (fun _ => false)
  let uLast : Fin n := ⟨n - 1, by omega⟩
  have huLast1 : uLast.val + 1 = n := by dsimp only [uLast]; omega
  have hle_last : (n + 1) + n + n + (uLast.val * (n * n) + n * n) ≤ x.length := by
    have : uLast.val * (n * n) + n * n = (uLast.val + 1) * (n * n) := by ring
    rw [this, huLast1]; unfold encPathSystemLen at hlen; rw [← Nat.mul_assoc]; exact hlen
  obtain ⟨t₂, ht₂, hsp₂, heq₂⟩ := ps_vLoop_full hn P.R uLast k hk hle_last
    (hR_read uLast) A
    (fun w => false || decide (∃ u v : Fin n, u.val < n - 1 ∧ u ∈ A ∧ v ∈ A ∧ P.R u v w = true))
  have hall := ps_runSteps_seq ⟨hsp₁, heq₁⟩ ⟨hsp₂, heq₂⟩
  have hbd : t₁ + t₂ ≤ n * (2 * n ^ 2 + 5 * n + 3) := by
    have : (n - 1) * (2 * n ^ 2 + 5 * n + 3) + (2 * n ^ 2 + 5 * n + 3) = n * (2 * n ^ 2 + 5 * n + 3) := by
      have h1 : (n - 1) + 1 = n := by omega
      calc (n - 1) * (2 * n ^ 2 + 5 * n + 3) + (2 * n ^ 2 + 5 * n + 3)
          = ((n - 1) + 1) * (2 * n ^ 2 + 5 * n + 3) := by ring
        _ = n * (2 * n ^ 2 + 5 * n + 3) := by rw [h1]
    omega
  have hlen_eq : (n + 1) + n + n + 1 + n * (n * n) = encPathSystemLen n + 1 := by unfold encPathSystemLen; ring
  have hacc_eq : (fun w : Fin n =>
      (false || decide (∃ u v : Fin n, u.val < n - 1 ∧ u ∈ A ∧ v ∈ A ∧ P.R u v w = true)) ||
      decide (∃ v : Fin n, uLast ∈ A ∧ v ∈ A ∧ P.R uLast v w)) =
      fun w => decide (∃ u ∈ A, ∃ v ∈ A, P.R u v w = true) := by
    funext w; apply Bool.eq_iff_iff.mpr; simp only [Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨u, v, _, huA, hvA, hruv⟩ | ⟨v, huA, hvA, hruv⟩)
      · exact ⟨u, huA, v, hvA, hruv⟩
      · exact ⟨uLast, huA, v, hvA, hruv⟩
    · rintro ⟨u, huA, v, hvA, hruv⟩
      by_cases hum : u.val < n - 1
      · exact Or.inl ⟨u, v, hum, huA, hvA, hruv⟩
      · have : u = uLast := Fin.ext (by have := u.isLt; dsimp only [uLast]; omega)
        subst this; exact Or.inr ⟨v, huA, hvA, hruv⟩
  refine ⟨t₁ + t₂, hbd, hall.1, ?_⟩
  have huLast2 : uLast.val + 2 = n + 1 := by omega
  rw [hall.2, huLast2, huLast1, hlen_eq, hacc_eq]

private theorem ps_round_union_and_seek {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (P : PathSystem n) (k : Nat) (hk : k < n) (hx_eq : x = encodePathSystem P) (A : Finset (Fin n)) :
    ∃ t ≤ 2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun _ => false)))).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t
        (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ A))) (k + 1) (psNCnt n k)
          1 (psArr n (fun i => decide (i ∈ A))) 1 (psArr n (fun i => decide (i ∈ A)))
          1 (psArr n (fun _ => false)))).1 =
        (if k + 1 < n then
          mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ stepSet P A)))
            (k + 2) (psNCnt n (k + 1)) 1 (psArr n (fun i => decide (i ∈ stepSet P A)))
            1 (psArr n (fun i => decide (i ∈ stepSet P A))) 1 (psArr n (fun _ => false))
        else
          mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ stepSet P A)))
            (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ stepSet P A)))
            1 (psArr n (fun i => decide (i ∈ stepSet P A))) 1 (psArr n (fun _ => false))) := by
  subst hx_eq
  let x := encodePathSystem P; let m := x.length + 1
  have hlen_eq : x.length = encPathSystemLen n := encodePathSystem_length P
  have hm_n : n + 1 ≤ m := by dsimp only [m]; rw [hlen_eq]; unfold encPathSystemLen; omega
  have hR_read : ∀ u v w : Fin n,
      x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (P.R u v w) := by
    intro u v w; rw [encodePathSystem_getElem?]; unfold encodePathSystemBit
    have hidx : u.val * (n * n) + v.val * n + w.val < n * n * n := by
      have := u.isLt; have := v.isLt; have := w.isLt; nlinarith
    set j := (n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)
    have h1 : ¬ (j < n) := by dsimp only [j]; omega
    have h2 : ¬ (j = n) := by dsimp only [j]; omega
    have h3 : ¬ (j < (n + 1) + n) := by dsimp only [j]; omega
    have h4 : ¬ (j < (n + 1) + n + n) := by dsimp only [j]; omega
    have h5 : j < encPathSystemLen n := by dsimp only [j, encPathSystemLen]; omega
    simp only [h1, h2, h3, h4, h5, show 0 < n from hn, ↓reduceDIte]
    have hsub : j - ((n + 1) + n + n) = u.val * (n * n) + v.val * n + w.val := by dsimp only [j]; omega
    have hvw_lt : v.val * n + w.val < n * n := by have := v.isLt; have := w.isLt; nlinarith
    have hdiv1 : (u.val * (n * n) + v.val * n + w.val) / (n * n) = u.val := by
      have : u.val * (n * n) + v.val * n + w.val = (n * n) * u.val + (v.val * n + w.val) := by ring
      rw [this, Nat.mul_add_div (Nat.mul_pos hn hn), Nat.div_eq_of_lt hvw_lt, Nat.add_zero]
    have hmod1 : (u.val * (n * n) + v.val * n + w.val) % (n * n) = v.val * n + w.val := by
      have : u.val * (n * n) + v.val * n + w.val = (n * n) * u.val + (v.val * n + w.val) := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hvw_lt]
    have hdiv2 : (v.val * n + w.val) / n = v.val := by
      rw [Nat.mul_comm v.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
    have hmod2 : (v.val * n + w.val) % n = w.val := by
      rw [Nat.mul_comm v.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
    have hu_eq : (⟨(j - ((n + 1) + n + n)) / (n * n), by rw [hsub, hdiv1]; exact u.isLt⟩ : Fin n) = u :=
      Fin.ext (by dsimp only; rw [hsub, hdiv1])
    have hv_eq : (⟨((j - ((n + 1) + n + n)) % (n * n)) / n, by rw [hsub, hmod1, hdiv2]; exact v.isLt⟩ : Fin n) = v :=
      Fin.ext (by dsimp only; rw [hsub, hmod1, hdiv2])
    have hw_eq : (⟨((j - ((n + 1) + n + n)) % (n * n)) % n, by rw [hsub, hmod1, hmod2]; exact w.isLt⟩ : Fin n) = w :=
      Fin.ext (by dsimp only; rw [hsub, hmod1, hmod2])
    simp only [hu_eq, hv_eq, hw_eq]
  obtain ⟨tU, htU, hspU, heqU⟩ := ps_uLoop_full hn P k hk (le_of_eq hlen_eq.symm) hR_read A
  let Afn := fun i : Fin n => decide (i ∈ A)
  let Rfn := fun w : Fin n => decide (∃ u ∈ A, ∃ v ∈ A, P.R u v w = true)
  let A'fn := fun i : Fin n => decide (i ∈ stepSet P A)
  have hA'_spec : ∀ i : Fin n, (Afn i || Rfn i) = A'fn i := fun i => by
    apply Bool.eq_iff_iff.mpr; simp only [Afn, Rfn, A'fn, stepSet, Bool.or_eq_true, decide_eq_true_eq,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hB15 := psArr_succ_ge (le_refl n) Afn
  have hright15 := readInput_succ_rightEnd (le_of_eq hlen_eq)
  have hd15 : psStepFn ⟨15, by decide⟩ (readInput x (encPathSystemLen n + 1))
      (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (n + 1))
        (psArr n Afn 1) (psArr n Rfn 1)) =
      (⟨16, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay) (symB, .left)
        (psArr n Afn 1, .stay) (psArr n Rfn 1, .stay), none) := by
    rw [psStep_15]; dsimp only [vec5_2]; rw [hB15, hright15]; rfl
  have h15 := ps_step_to x m (by decide) (by decide) hd15
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x _) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
    (applyWorkMove_left_pos (Nat.succ_pos n))
    (applyWorkMove_stay 1) (applyWorkMove_stay 1)
    (setCell_self _ 1) (setCell_self _ (k + 1)) (hB15 ▸ setCell_self (psArr n Afn) (n + 1))
    (setCell_self _ 1) (setCell_self _ 1)
  have hw16 := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ c = mkPS 16 (encPathSystemLen n + 1) 1 (psArr n Afn)
      (k + 1) (psNCnt n k) r (psArr n Afn) 1 (psArr n Afn) 1 (psArr n Rfn))
    (fun c => c = mkPS 16 (encPathSystemLen n + 1) 1 (psArr n Afn)
      (k + 1) (psNCnt n k) 0 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n Rfn))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun _ hc => hc.2)
    (fun r c hc => by
      rcases hc with ⟨_, rfl⟩; right
      have hne : (psArr n Afn (r + 1) != symL) = true := bne_iff_ne.mpr (psArr_ne_symL (by omega) Afn)
      have hd : psStepFn ⟨16, by decide⟩ (readInput x (encPathSystemLen n + 1))
          (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn (r + 1))
            (psArr n Afn 1) (psArr n Rfn 1)) =
          (⟨16, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
            (psArr n Afn (r + 1), .left) (psArr n Afn 1, .stay) (psArr n Rfn 1, .stay), none) := by
        rw [psStep_16]; simp [vec5, hne]
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (applyMove_stay_eq x _) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1))
        (applyWorkMove_left_pos (Nat.succ_pos r)) (applyWorkMove_stay 1) (applyWorkMove_stay 1)
        (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ (r + 1)) (setCell_self _ 1) (setCell_self _ 1)
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
    n (mkPS 16 (encPathSystemLen n + 1) 1 (psArr n Afn) (k + 1) (psNCnt n k) n (psArr n Afn)
      1 (psArr n Afn) 1 (psArr n Rfn)) ⟨le_rfl, rfl⟩
  rcases hw16 with ⟨_, t16L, ht16L, hsp16L, heq16L, rfl⟩
  have h16L0 : psArr n Afn 0 = symL := psArr_zero n Afn
  have hd16e : psStepFn ⟨16, by decide⟩ (readInput x (encPathSystemLen n + 1))
      (vec5 (psArr n Afn 1) (psNCnt n k (k + 1)) (psArr n Afn 0)
        (psArr n Afn 1) (psArr n Rfn 1)) =
      (⟨17, by decide⟩, .stay, vec5 (psArr n Afn 1, .stay) (psNCnt n k (k + 1), .stay)
        (symL, .right) (psArr n Afn 1, .stay) (psArr n Rfn 1, .stay), none) := by
    rw [psStep_16, h16L0]; rfl
  have h16_end := ps_step_to x m (by decide) (by decide) hd16e
    ⟨by omega, by omega, Nat.zero_le _, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x _) (applyWorkMove_stay 1) (applyWorkMove_stay (k + 1)) (applyWorkMove_right 0)
    (applyWorkMove_stay 1) (applyWorkMove_stay 1)
    (setCell_self _ 1) (setCell_self _ (k + 1)) (setCell_self _ 0) (setCell_self _ 1) (setCell_self _ 1)
  let f0 : Fin n → Bool := fun _ => false
  let midArr (r : Nat) : Fin n → Bool := fun i => if i.val < r then A'fn i else Afn i
  let midR (r : Nat) : Fin n → Bool := fun i => if i.val < r then false else Rfn i
  have hw17 := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ let j := n - r; c = mkPS 17 (encPathSystemLen n + 1) (j + 1) (psArr n (midArr j))
      (k + 1) (psNCnt n k) (j + 1) (psArr n (midArr j)) (j + 1) (psArr n (midArr j)) (j + 1) (psArr n (midR j)))
    (fun c => c = mkPS 17 (encPathSystemLen n + 1) (n + 1) (psArr n A'fn)
      (k + 1) (psNCnt n k) (n + 1) (psArr n A'fn) (n + 1) (psArr n A'fn) (n + 1) (psArr n f0))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun c hc => by
      rcases hc with ⟨_, hc⟩
      have hma : midArr n = A'fn := by funext i; simp [midArr, i.isLt]
      have hmr : midR n = f0 := by funext i; simp [midR, f0, i.isLt]
      simpa [hma, hmr] using hc)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set j := n - (r + 1)
      have hjn : j < n := by omega
      have hj_eq : n - r = j + 1 := by omega
      let jFin : Fin n := ⟨j, hjn⟩
      have htj : psArr n (midArr j) (j + 1) = symOfBool (Afn jFin) := by rw [psArr_succ_lt hjn]; simp [midArr, jFin]
      have hrj : psArr n (midR j) (j + 1) = symOfBool (Rfn jFin) := by rw [psArr_succ_lt hjn]; simp [midR, jFin]
      have hneB : (psArr n (midArr j) (j + 1) == symB) = false := by rw [htj]; cases Afn jFin <;> decide
      have hub : (if (psArr n (midArr j) (j + 1) == sym1) || (psArr n (midR j) (j + 1) == sym1)
          then sym1 else sym0) = symOfBool (A'fn jFin) := by
        rw [htj, hrj, ← hA'_spec jFin]; cases Afn jFin <;> cases Rfn jFin <;> rfl
      have hd : psStepFn ⟨17, by decide⟩ (readInput x (encPathSystemLen n + 1))
          (vec5 (psArr n (midArr j) (j + 1)) (psNCnt n k (k + 1))
            (psArr n (midArr j) (j + 1)) (psArr n (midArr j) (j + 1)) (psArr n (midR j) (j + 1))) =
          (⟨17, by decide⟩, .stay, vec5 (symOfBool (A'fn jFin), .right) (psNCnt n k (k + 1), .stay)
            (symOfBool (A'fn jFin), .right) (symOfBool (A'fn jFin), .right) (sym0, .right), none) := by
        rw [psStep_17]; simp only [vec5_0, vec5_4, hneB, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (fun sym : Fin 4 =>
          ((⟨17, by decide⟩ : Fin 28), HeadMove.stay,
            vec5 (sym, HeadMove.right) (psNCnt n k (k + 1), HeadMove.stay)
              (sym, HeadMove.right) (sym, HeadMove.right) (sym0, HeadMove.right),
            (none : Option Bool))) hub
      have hsetA : (fun idx => if idx = j + 1 then symOfBool (A'fn jFin) else psArr n (midArr j) idx) =
          psArr n (midArr (j + 1)) := by
        rw [psArr_set hjn]; congr 1; funext i; by_cases hij : i.val = j
        · have heq : i = jFin := Fin.ext hij; rw [heq]; simp [midArr, jFin]
        · simp [midArr, hij, show (i.val < j + 1) ↔ (i.val < j) by omega]
      have hsetR : (fun idx => if idx = j + 1 then sym0 else psArr n (midR j) idx) = psArr n (midR (j + 1)) := by
        rw [show sym0 = symOfBool false by rfl, psArr_set hjn]; congr 1; funext i; by_cases hij : i.val = j
        · have heq : i = jFin := Fin.ext hij; rw [heq]; simp [midR, jFin]
        · simp [midR, hij, show (i.val < j + 1) ↔ (i.val < j) by omega]
      have h1 := ps_step_to x m (by decide) (by decide) hd
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (applyMove_stay_eq x _) (applyWorkMove_right (j + 1)) (applyWorkMove_stay (k + 1))
        (applyWorkMove_right (j + 1)) (applyWorkMove_right (j + 1)) (applyWorkMove_right (j + 1))
        hsetA (setCell_self _ (k + 1)) hsetA hsetA hsetR
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hj_eq]⟩⟩)
    n (mkPS 17 (encPathSystemLen n + 1) 1 (psArr n Afn) (k + 1) (psNCnt n k) 1 (psArr n Afn) 1 (psArr n Afn)
      1 (psArr n Rfn)) ⟨le_rfl, by
        have h0a : midArr 0 = Afn := by funext i; simp [midArr]
        have h0r : midR 0 = Rfn := by funext i; simp [midR]
        simp [h0a, h0r]⟩
  rcases hw17 with ⟨_, t17L, ht17L, hsp17L, heq17L, rfl⟩
  have hB17 := psArr_succ_ge (le_refl n) A'fn
  have hd17_end : psStepFn ⟨17, by decide⟩ (readInput x (encPathSystemLen n + 1))
      (vec5 (psArr n A'fn (n + 1)) (psNCnt n k (k + 1)) (psArr n A'fn (n + 1))
        (psArr n A'fn (n + 1)) (psArr n f0 (n + 1))) =
      (⟨18, by decide⟩, .stay, vec5 (psArr n A'fn (n + 1), .left) (sym1, .right)
        (psArr n A'fn (n + 1), .left) (psArr n A'fn (n + 1), .left) (psArr n f0 (n + 1), .left), none) := by
    rw [psStep_17]; dsimp only [vec5_0]; rw [hB17]; rfl
  have hm17 := applyWorkMove_left_pos (Nat.succ_pos n)
  have h17_end := ps_step_to x m (by decide) (by decide) hd17_end
    ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
    (applyMove_stay_eq x _) hm17 (applyWorkMove_right (k + 1)) hm17 hm17 hm17
    (setCell_self _ (n + 1)) (psNCnt_set hk) (setCell_self _ (n + 1)) (setCell_self _ (n + 1)) (setCell_self _ (n + 1))
  have hpreSeq := ps_runSteps_seq ⟨hspU, heqU⟩ (ps_runSteps_seq h15
    (ps_runSteps_seq ⟨hsp16L, heq16L⟩ (ps_runSteps_seq h16_end (ps_runSteps_seq ⟨hsp17L, heq17L⟩ h17_end))))
  by_cases hk1 : k + 1 < n
  · obtain ⟨t18, ht18, hsp18, heq18⟩ := ps_rewind_TUVR (x := x) (qSt := 18) (qNext := 19) (Or.inr rfl)
      (Or.inr ⟨rfl, Or.inl rfl⟩) (inH := encPathSystemLen n + 1) (hN := k + 2)
      (tT := psArr n A'fn) (tU := psArr n A'fn) (tV := psArr n A'fn) (tR := psArr n f0) (tN := psNCnt n (k + 1))
      hn (by rw [hlen_eq]; unfold encPathSystemLen; omega)
      (by rw [hlen_eq]; unfold encPathSystemLen; omega) (fun _ => ⟨Nat.succ_pos _, by rw [hlen_eq]⟩)
      (psArr_zero n A'fn) (fun j hj => psArr_ne_symL hj A'fn)
      ⟨(fun ⟨_, h⟩ => by cases h), (fun _ => by
        rw [show k + 2 = (k + 1) + 1 by rfl, psNCnt_succ_lt hk1]
        simp only [show ¬ (k + 1 < k + 1) from Nat.lt_irrefl _, ↓reduceIte]; decide)⟩
    rw [ite_eq_right_iff.mpr (fun h => by cases h)] at heq18
    rw [show encPathSystemLen n + 1 - 1 = encPathSystemLen n by omega] at heq18
    obtain ⟨t19, ht19, hsp19, heq19⟩ := ps_rew_inH 19 25 (Or.inl ⟨rfl, rfl⟩)
      (inH := encPathSystemLen n) (hT := 1) (hN := k + 2) (hU := 1) (hV := 1) (hR := 1)
      (tT := psArr n A'fn) (tN := psNCnt n (k + 1)) (tU := psArr n A'fn) (tV := psArr n A'fn) (tR := psArr n f0)
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (le_of_eq hlen_eq.symm |>.trans (Nat.le_succ _))
    obtain ⟨t25, ht25, hsp25, heq25⟩ := ps_skip_prefix hn 25 26 (Or.inr ⟨rfl, rfl⟩)
      (by rw [hlen_eq]; unfold encPathSystemLen; omega)
      (fun j hj => by rw [encodePathSystem_getElem?]; simp [encodePathSystemBit, hj])
      (by rw [encodePathSystem_getElem?]; simp [encodePathSystemBit])
      (hT := 1) (hN := k + 2) (hU := 1) (hV := 1) (hR := 1)
      (tT := psArr n A'fn) (tN := psNCnt n (k + 1)) (tU := psArr n A'fn) (tV := psArr n A'fn) (tR := psArr n f0)
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨t26, ht26, hsp26, heq26⟩ := ps_skip_T_pass hn 26 27 (Or.inr ⟨rfl, rfl⟩) (n + 2)
      (by rw [hlen_eq]; unfold encPathSystemLen; omega)
      (hN := k + 2) (hU := 1) (hV := 1) (hR := 1)
      (tT := psArr n A'fn) (tN := psNCnt n (k + 1)) (tU := psArr n A'fn) (tV := psArr n A'fn) (tR := psArr n f0)
      ⟨by omega, by omega, by omega, by omega, by omega⟩
      (fun j hj => psArr_ne_symB hj A'fn) (psArr_succ_ge (le_refl n) A'fn)
    rw [show n + 2 + n = 2 * n + 2 by omega] at heq26
    have hw27 := mt_while_run psMT x m 1
      (fun r c => r ≤ n ∧ c = mkPS 27 (2 * n + 2 + (n - r)) r (psArr n A'fn)
        (k + 2) (psNCnt n (k + 1)) 1 (psArr n A'fn) 1 (psArr n A'fn) 1 (psArr n f0))
      (fun c => c = mkPS 27 (3 * n + 2) 0 (psArr n A'fn)
        (k + 2) (psNCnt n (k + 1)) 1 (psArr n A'fn) 1 (psArr n A'fn) 1 (psArr n f0))
      (fun _ c hc => by
        rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun c hc => by rcases hc with ⟨_, hc⟩; simpa [show 2 * n + 2 + n = 3 * n + 2 by omega] using hc)
      (fun r c hc => by
        rcases hc with ⟨hr, rfl⟩; right
        have hne : (psArr n A'fn (r + 1) != symL) = true := bne_iff_ne.mpr (psArr_ne_symL (by omega) A'fn)
        have hd : psStepFn ⟨27, by decide⟩ (readInput x (2 * n + 2 + (n - (r + 1))))
            (vec5 (psArr n A'fn (r + 1)) (psNCnt n (k + 1) (k + 2))
              (psArr n A'fn 1) (psArr n A'fn 1) (psArr n f0 1)) =
            (⟨27, by decide⟩, .right, vec5 (psArr n A'fn (r + 1), .left) (psNCnt n (k + 1) (k + 2), .stay)
              (psArr n A'fn 1, .stay) (psArr n A'fn 1, .stay) (psArr n f0 1, .stay), none) := by
          rw [psStep_27]; simp [vec5, hne]
        have h1 := ps_step_to x m (by decide) (by decide) hd
          ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
          (show applyMove x.length (2 * n + 2 + (n - (r + 1))) .right = 2 * n + 2 + (n - r) by
            rw [applyMove_right_lt (by rw [hlen_eq]; unfold encPathSystemLen; omega)]; omega)
          (applyWorkMove_left_pos (Nat.succ_pos r)) (applyWorkMove_stay (k + 2)) (applyWorkMove_stay 1)
          (applyWorkMove_stay 1) (applyWorkMove_stay 1)
          (setCell_self _ (r + 1)) (setCell_self _ (k + 2)) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
        exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, rfl⟩⟩)
      n (mkPS 27 (2 * n + 2) n (psArr n A'fn) (k + 2) (psNCnt n (k + 1)) 1 (psArr n A'fn)
        1 (psArr n A'fn) 1 (psArr n f0)) ⟨le_rfl, by simp⟩
    rcases hw27 with ⟨_, t27L, ht27L, hsp27L, heq27L, rfl⟩
    have h27L0 : psArr n A'fn 0 = symL := psArr_zero n A'fn
    have hd27e : psStepFn ⟨27, by decide⟩ (readInput x (3 * n + 2))
        (vec5 (psArr n A'fn 0) (psNCnt n (k + 1) (k + 2))
          (psArr n A'fn 1) (psArr n A'fn 1) (psArr n f0 1)) =
        (⟨11, by decide⟩, .stay, vec5 (psArr n A'fn 0, .right) (psNCnt n (k + 1) (k + 2), .stay)
          (psArr n A'fn 1, .stay) (psArr n A'fn 1, .stay) (psArr n f0 1, .stay), none) := by
      rw [psStep_27, h27L0]; rfl
    have h27e := ps_step_to x m (by decide) (by decide) hd27e
      ⟨Nat.zero_le _, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
      (applyMove_stay_eq x (3 * n + 2)) (applyWorkMove_right 0) (applyWorkMove_stay (k + 2))
      (applyWorkMove_stay 1) (applyWorkMove_stay 1) (applyWorkMove_stay 1)
      (setCell_self _ 0) (setCell_self _ (k + 2)) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
    have h27eq : (mkPS 11 (3 * n + 2) 1 (psArr n A'fn) (k + 2) (psNCnt n (k + 1)) 1 (psArr n A'fn)
        1 (psArr n A'fn) 1 (psArr n f0)) =
        mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n A'fn) (k + 2) (psNCnt n (k + 1)) 1 (psArr n A'fn)
          1 (psArr n A'fn) 1 (psArr n f0) := by rw [show (n + 1) + n + n + 1 = 3 * n + 2 by omega]
    have hall := ps_runSteps_seq hpreSeq (ps_runSteps_seq ⟨hsp18, heq18⟩
      (ps_runSteps_seq ⟨hsp19, heq19⟩ (ps_runSteps_seq ⟨hsp25, heq25⟩
        (ps_runSteps_seq ⟨hsp26, heq26⟩ (ps_runSteps_seq ⟨hsp27L, heq27L⟩ h27e)))))
    have hbd : tU + (1 + (t16L + (1 + (t17L + 1)))) + (t18 + (t19 + (t25 + (t26 + (t27L + 1))))) ≤
        2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12 := by
      have hsq : n * (2 * n ^ 2 + 5 * n + 3) = 2 * n ^ 3 + 5 * n ^ 2 + 3 * n := by ring
      omega
    exact ⟨_, hbd, hall.1, by simp only [hk1, ↓reduceIte]; rw [hall.2, h27eq]⟩
  · have hk_eq : k + 1 = n := by omega
    obtain ⟨t18, ht18, hsp18, heq18⟩ := ps_rewind_TUVR (x := x) (qSt := 18) (qNext := 20) (Or.inr rfl)
      (Or.inr ⟨rfl, Or.inr rfl⟩) (inH := encPathSystemLen n + 1) (hN := n + 1)
      (tT := psArr n A'fn) (tU := psArr n A'fn) (tV := psArr n A'fn) (tR := psArr n f0) (tN := psNCnt n (k + 1))
      hn (by rw [hlen_eq]; unfold encPathSystemLen; omega)
      (by rw [hlen_eq]; unfold encPathSystemLen; omega) (fun _ => ⟨Nat.succ_pos _, by rw [hlen_eq]⟩)
      (psArr_zero n A'fn) (fun j hj => psArr_ne_symL hj A'fn)
      ⟨(fun _ => by rw [hk_eq, psNCnt_succ_ge le_rfl]), (fun ⟨_, h⟩ => by cases h)⟩
    rw [ite_eq_right_iff.mpr (fun h => by cases h)] at heq18
    rw [show encPathSystemLen n + 1 - 1 = encPathSystemLen n by omega] at heq18
    have hsp18' : ∀ s ≤ t18, ∀ i, (psMT.runSteps x s (mkPS 18 (encPathSystemLen n + 1) (n.succ - 1) (psArr n A'fn)
        (k + 1 + 1) (psNCnt n (k + 1)) (n.succ - 1) (psArr n A'fn) (n.succ - 1) (psArr n A'fn)
        (n.succ - 1) (psArr n f0))).1.workHeads i ≤ m := by
      simpa only [hk_eq, show n.succ - 1 = n from rfl] using hsp18
    have heq18' : (psMT.runSteps x t18 (mkPS 18 (encPathSystemLen n + 1) (n.succ - 1) (psArr n A'fn)
        (k + 1 + 1) (psNCnt n (k + 1)) (n.succ - 1) (psArr n A'fn) (n.succ - 1) (psArr n A'fn)
        (n.succ - 1) (psArr n f0))).1 =
        mkPS 20 (encPathSystemLen n) 1 (psArr n A'fn) (n + 1) (psNCnt n n) 1 (psArr n A'fn)
          1 (psArr n A'fn) 1 (psArr n f0) := by
      simpa only [hk_eq, show n.succ - 1 = n from rfl] using heq18
    have hall := ps_runSteps_seq hpreSeq ⟨hsp18', heq18'⟩
    have hbd : tU + (1 + (t16L + (1 + (t17L + 1)))) + t18 ≤
        2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12 := by
      have hsq : n * (2 * n ^ 2 + 5 * n + 3) = 2 * n ^ 2 + 3 * n + (2 * n ^ 3 + 3 * n ^ 2) := by ring
      omega
    exact ⟨_, hbd, hall.1, by simp only [hk1, ↓reduceIte]; exact hall.2⟩

private theorem ps_rounds_loop {x : List Bool} {n : Nat} (hn : 1 ≤ n) (P : PathSystem n)
    (hx_eq : x = encodePathSystem P) :
    ∀ k : Nat, k < n →
      ∃ t ≤ (n - k) * (2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12),
        (∀ s ≤ t, ∀ i, (psMT.runSteps x s
          (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            (k + 1) (psNCnt n k) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            1 (psArr n (fun i => decide (i ∈ reachIter P k))) 1 (psArr n (fun _ => false)))).1.workHeads i ≤
          x.length + 1) ∧
        (psMT.runSteps x t
          (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            (k + 1) (psNCnt n k) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            1 (psArr n (fun i => decide (i ∈ reachIter P k))) 1 (psArr n (fun _ => false)))).1 =
          mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
            (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
            1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)) := by
  let Rbd := 2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12
  suffices h : ∀ r k : Nat, r + k = n → 1 ≤ r →
      ∃ t ≤ r * Rbd,
        (∀ s ≤ t, ∀ i, (psMT.runSteps x s
          (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            (k + 1) (psNCnt n k) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            1 (psArr n (fun i => decide (i ∈ reachIter P k))) 1 (psArr n (fun _ => false)))).1.workHeads i ≤
          x.length + 1) ∧
        (psMT.runSteps x t
          (mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            (k + 1) (psNCnt n k) 1 (psArr n (fun i => decide (i ∈ reachIter P k)))
            1 (psArr n (fun i => decide (i ∈ reachIter P k))) 1 (psArr n (fun _ => false)))).1 =
          mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
            (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
            1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)) by
    intro k hk; simpa [Rbd] using h (n - k) k (by omega) (by omega)
  intro r; induction r with
  | zero => intro _ _ hr; omega
  | succ r ih =>
      intro k hrk _
      have hk : k < n := by omega
      obtain ⟨t₁, ht₁, hsp₁, heq₁⟩ := ps_round_union_and_seek hn P k hk hx_eq (reachIter P k)
      cases r with
      | zero =>
          have hk1 : ¬ (k + 1 < n) := by omega
          have hkn : k + 1 = n := by omega
          simp only [hk1, ↓reduceIte] at heq₁
          refine ⟨t₁, by simpa using ht₁, hsp₁, ?_⟩
          have hstep : stepSet P (reachIter P k) = reachIter P n :=
            congrArg (reachIter P) hkn
          rw [heq₁, hstep]
      | succ r' =>
          have hk1 : k + 1 < n := by omega
          simp only [hk1, ↓reduceIte] at heq₁
          obtain ⟨t₂, ht₂, hsp₂, heq₂⟩ := ih (k + 1) (by omega) (Nat.succ_pos _)
          have hall := ps_runSteps_seq ⟨hsp₁, heq₁⟩ ⟨hsp₂, heq₂⟩
          exact ⟨t₁ + t₂, by rw [Nat.succ_mul]; omega, hall.1, hall.2⟩

private theorem ps_checkT_run {x : List Bool} {n : Nat} (hn : 1 ≤ n) (P : PathSystem n)
    (hx_eq : x = encodePathSystem P) :
    ∃ t ≤ encPathSystemLen n + 5 * n + 10,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s
        (mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)))).1.workHeads i ≤
        x.length + 1) ∧
      ((psMT.runSteps x t
        (mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)))).1.state = 1 ∨
       (psMT.runSteps x t
        (mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)))).1.state = 2) ∧
      ((psMT.runSteps x t
        (mkPS 20 (encPathSystemLen n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          (n + 1) (psNCnt n n) 1 (psArr n (fun i => decide (i ∈ reachIter P n)))
          1 (psArr n (fun i => decide (i ∈ reachIter P n))) 1 (psArr n (fun _ => false)))).1.state == 1) =
        decidePathSystem P := by
  subst hx_eq
  let x := encodePathSystem P; let m := x.length + 1
  let Afn := fun i : Fin n => decide (i ∈ reachIter P n); let f0 : Fin n → Bool := fun _ => false
  have hlen_eq : x.length = encPathSystemLen n := encodePathSystem_length P
  have hm_n : n + 1 ≤ m := by dsimp only [m]; rw [hlen_eq]; unfold encPathSystemLen; omega
  obtain ⟨t20, ht20, hsp20, heq20⟩ := ps_rew_inH 20 21 (Or.inr ⟨rfl, rfl⟩)
    (inH := encPathSystemLen n) (hT := 1) (hN := n + 1) (hU := 1) (hV := 1) (hR := 1)
    (tT := psArr n Afn) (tN := psNCnt n n) (tU := psArr n Afn) (tV := psArr n Afn) (tR := psArr n f0)
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (le_of_eq hlen_eq.symm |>.trans (Nat.le_succ _))
  obtain ⟨t21, ht21, hsp21, heq21⟩ := ps_skip_prefix hn 21 22 (Or.inl ⟨rfl, rfl⟩)
    (by rw [hlen_eq]; unfold encPathSystemLen; omega)
    (fun j hj => by rw [encodePathSystem_getElem?]; simp [encodePathSystemBit, hj])
    (by rw [encodePathSystem_getElem?]; simp [encodePathSystemBit])
    (hT := 1) (hN := n + 1) (hU := 1) (hV := 1) (hR := 1)
    (tT := psArr n Afn) (tN := psNCnt n n) (tU := psArr n Afn) (tV := psArr n Afn) (tR := psArr n f0)
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨t22, ht22, hsp22, heq22⟩ := ps_skip_T_pass hn 22 23 (Or.inl ⟨rfl, rfl⟩) (n + 2)
    (by rw [hlen_eq]; unfold encPathSystemLen; omega)
    (hN := n + 1) (hU := 1) (hV := 1) (hR := 1)
    (tT := psArr n Afn) (tN := psNCnt n n) (tU := psArr n Afn) (tV := psArr n Afn) (tR := psArr n f0)
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    (fun j hj => psArr_ne_symB hj Afn) (psArr_succ_ge (le_refl n) Afn)
  rw [show n + 2 + n = 2 * n + 2 by omega] at heq22
  obtain ⟨t23, ht23, hsp23, heq23⟩ := ps_rew_T (x := x) 23 24 ⟨rfl, rfl⟩
    (inH := 2 * n + 2) (hN := n + 1) (hU := 1) (hV := 1) (hR := 1)
    (tT := psArr n Afn) (tN := psNCnt n n) (tU := psArr n Afn) (tV := psArr n Afn) (tR := psArr n f0)
    hn ⟨by omega, by omega, by omega, by omega, by omega⟩ (psArr_zero n Afn) (fun j hj => psArr_ne_symL hj Afn)
  have hpre := ps_runSteps_seq ⟨hsp20, heq20⟩ (ps_runSteps_seq ⟨hsp21, heq21⟩
    (ps_runSteps_seq ⟨hsp22, heq22⟩ ⟨hsp23, heq23⟩))
  have hreadT : ∀ i : Fin n, readInput x (2 * n + 2 + i.val) = .bit (decide (i ∈ P.T)) := fun i => by
    rw [show 2 * n + 2 + i.val = ((n + 1) + n + i.val) + 1 by omega]
    dsimp only [readInput]; rw [encodePathSystem_getElem?]; unfold encodePathSystemBit
    have h1 : ¬ ((n + 1) + n + i.val < n) := by omega
    have h2 : ¬ ((n + 1) + n + i.val = n) := by omega
    have h3 : ¬ ((n + 1) + n + i.val < (n + 1) + n) := by omega
    have h4 : (n + 1) + n + i.val < (n + 1) + n + n := by have := i.isLt; omega
    simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel_left]
  have h24_step_no : ∀ j : Fin n, ¬ (j ∈ P.T ∧ j ∈ reachIter P n) →
      (∀ s ≤ 1, ∀ i, (psMT.runSteps x s (mkPS 24 (2 * n + 2 + j.val) (j.val + 1) (psArr n Afn)
        (n + 1) (psNCnt n n) 1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))).1.workHeads i ≤ m) ∧
      (psMT.runSteps x 1 (mkPS 24 (2 * n + 2 + j.val) (j.val + 1) (psArr n Afn)
        (n + 1) (psNCnt n n) 1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))).1 =
        mkPS 24 (2 * n + 2 + (j.val + 1)) (j.val + 2) (psArr n Afn) (n + 1) (psNCnt n n)
          1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0) := fun j hno => by
    have hsym := psArr_succ_lt j.isLt Afn
    have hneB : (psArr n Afn (j.val + 1) == symB) = false := by rw [hsym]; cases Afn j <;> decide
    have hnd : (decide (j ∈ P.T) && decide (j ∈ reachIter P n)) = false :=
      Bool.eq_false_iff.mpr fun h => hno (by simpa using h)
    have hd : psStepFn ⟨24, by decide⟩ (readInput x (2 * n + 2 + j.val))
        (vec5 (psArr n Afn (j.val + 1)) (psNCnt n n (n + 1))
          (psArr n Afn 1) (psArr n Afn 1) (psArr n f0 1)) =
        (⟨24, by decide⟩, .right, vec5 (psArr n Afn (j.val + 1), .right) (psNCnt n n (n + 1), .stay)
          (psArr n Afn 1, .stay) (psArr n Afn 1, .stay) (psArr n f0 1, .stay), none) := by
      simp only [psStep_24, hreadT j, vec5_0, hneB, Bool.false_eq_true, ↓reduceIte]
      cases hTj : decide (j ∈ P.T) <;> cases hAj : decide (j ∈ reachIter P n)
      · rfl
      · rfl
      · rw [hsym]; dsimp only [Afn, symOfBool]; simp [hAj]; decide
      · simp [hTj, hAj] at hnd
    exact ps_step_to x m (by decide) (by decide) hd
      ⟨by have := j.isLt; omega, by omega, by omega, by omega, by omega⟩
      ⟨by have := j.isLt; omega, by omega, by omega, by omega, by omega⟩
      (show applyMove x.length (2 * n + 2 + j.val) .right = 2 * n + 2 + (j.val + 1) by
        rw [applyMove_right_lt (by rw [hlen_eq]; unfold encPathSystemLen; have := j.isLt; omega)]; omega)
      (applyWorkMove_right (j.val + 1)) (applyWorkMove_stay (n + 1)) (applyWorkMove_stay 1)
      (applyWorkMove_stay 1) (applyWorkMove_stay 1)
      (setCell_self _ (j.val + 1)) (setCell_self _ (n + 1)) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
  by_cases hDec : decidePathSystem P = true
  · have hEx : ∃ k : Nat, ∃ hk : k < n, ⟨k, hk⟩ ∈ P.T ∧ ⟨k, hk⟩ ∈ reachIter P n := by
      have hh : ∃ t ∈ P.T, t ∈ reachIter P n := by simpa [decidePathSystem] using hDec
      rcases hh with ⟨t, ht, ha⟩; exact ⟨t.val, t.isLt, ht, ha⟩
    let j0 := Nat.find hEx
    rcases Nat.find_spec hEx with ⟨hj0_lt, hj0T, hj0A⟩
    have hj0_min : ∀ k < j0, ∀ hk : k < n, ¬ (⟨k, hk⟩ ∈ P.T ∧ ⟨k, hk⟩ ∈ reachIter P n) :=
      fun k hklt hk h => Nat.find_min hEx hklt ⟨hk, h⟩
    have hw := mt_while_run psMT x m 1
      (fun r c => r ≤ j0 ∧ let u := j0 - r; c = mkPS 24 (2 * n + 2 + u) (u + 1) (psArr n Afn)
        (n + 1) (psNCnt n n) 1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))
      (fun c => c = mkPS 24 (2 * n + 2 + j0) (j0 + 1) (psArr n Afn) (n + 1) (psNCnt n n)
        1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))
      (fun _ c hc => by
        rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ hc => hc.2)
      (fun r c hc => by
        rcases hc with ⟨hr, rfl⟩; right
        set u := j0 - (r + 1)
        have hun : u < n := by omega
        have hu_eq : j0 - r = u + 1 := by omega
        have hstep := h24_step_no ⟨u, hun⟩ (hj0_min u (by omega) hun)
        exact ⟨_, 1, le_rfl, hstep.1, hstep.2, Or.inl ⟨by omega, by rw [hu_eq]⟩⟩)
      j0 (mkPS 24 (2 * n + 2) 1 (psArr n Afn) (n + 1) (psNCnt n n) 1 (psArr n Afn)
        1 (psArr n Afn) 1 (psArr n f0)) ⟨le_rfl, by simp⟩
    rcases hw with ⟨_, tw, htw, hspw, heqw, rfl⟩
    let jFin : Fin n := ⟨j0, hj0_lt⟩
    have hsym := psArr_succ_lt hj0_lt Afn
    have hread_j0 : readInput x (2 * n + 2 + j0) = .bit true := by
      have ht := hreadT jFin
      rw [show (jFin : Nat) = j0 from rfl, show decide (jFin ∈ P.T) = true from decide_eq_true hj0T] at ht
      exact ht
    have hsym_j0 : psArr n Afn (j0 + 1) = sym1 := by
      have ha : Afn ⟨Nat.find hEx, hj0_lt⟩ = true := decide_eq_true hj0A
      change psArr n Afn (j0 + 1) = symOfBool (Afn ⟨Nat.find hEx, hj0_lt⟩) at hsym
      rw [hsym, ha]; rfl
    let sAcc := vec5 (psArr n Afn (j0 + 1)) (psNCnt n n (n + 1)) (psArr n Afn 1) (psArr n Afn 1) (psArr n f0 1)
    have hd_acc : psStepFn ⟨24, by decide⟩ (readInput x (2 * n + 2 + j0)) sAcc =
        (⟨1, by decide⟩, .stay, psStayAll sAcc, none) := by
      dsimp only [sAcc]
      simp only [psStep_24, hread_j0, vec5_0, hsym_j0,
        show (sym1 == symB) = false by decide, show (sym1 == sym1) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
    have hacc := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd_acc
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (2 * n + 2 + j0))
    have hall := ps_runSteps_seq hpre (ps_runSteps_seq ⟨hspw, heqw⟩ hacc)
    refine ⟨_, by omega, hall.1, Or.inl (by rw [hall.2]; rfl), by rw [hall.2, hDec]; rfl⟩
  · have hNo : ∀ j : Fin n, ¬ (j ∈ P.T ∧ j ∈ reachIter P n) := fun j hj =>
      hDec (by simpa [decidePathSystem] using ⟨j, hj.1, hj.2⟩)
    have hw := mt_while_run psMT x m 1
      (fun r c => r ≤ n ∧ let u := n - r; c = mkPS 24 (2 * n + 2 + u) (u + 1) (psArr n Afn)
        (n + 1) (psNCnt n n) 1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))
      (fun c => c = mkPS 24 (3 * n + 2) (n + 1) (psArr n Afn) (n + 1) (psNCnt n n)
        1 (psArr n Afn) 1 (psArr n Afn) 1 (psArr n f0))
      (fun _ c hc => by
        rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun c hc => by rcases hc with ⟨_, hc⟩; simpa [show 2 * n + 2 + n = 3 * n + 2 by omega] using hc)
      (fun r c hc => by
        rcases hc with ⟨hr, rfl⟩; right
        set u := n - (r + 1)
        have hun : u < n := by omega
        have hu_eq : n - r = u + 1 := by omega
        have hstep := h24_step_no ⟨u, hun⟩ (hNo ⟨u, hun⟩)
        exact ⟨_, 1, le_rfl, hstep.1, hstep.2, Or.inl ⟨by omega, by rw [hu_eq]⟩⟩)
      n (mkPS 24 (2 * n + 2) 1 (psArr n Afn) (n + 1) (psNCnt n n) 1 (psArr n Afn)
        1 (psArr n Afn) 1 (psArr n f0)) ⟨le_rfl, by simp⟩
    rcases hw with ⟨_, tw, htw, hspw, heqw, rfl⟩
    have hB24 := psArr_succ_ge (le_refl n) Afn
    let sRej := vec5 (psArr n Afn (n + 1)) (psNCnt n n (n + 1)) (psArr n Afn 1) (psArr n Afn 1) (psArr n f0 1)
    have hd_rej : psStepFn ⟨24, by decide⟩ (readInput x (3 * n + 2)) sRej =
        (⟨2, by decide⟩, .stay, psStayAll sRej, none) := by
      dsimp only [sRej]; rw [psStep_24]
      simp only [vec5_0, hB24, beq_self_eq_true, ↓reduceIte]
    have hrej := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd_rej
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (3 * n + 2))
    have hall := ps_runSteps_seq hpre (ps_runSteps_seq ⟨hspw, heqw⟩ hrej)
    have hDf : decidePathSystem P = false := Bool.eq_false_iff.mpr hDec
    refine ⟨_, by omega, hall.1, Or.inr (by rw [hall.2]; rfl), by rw [hall.2, hDf]; rfl⟩

private theorem ps_parse_fail_zero {x : List Bool}
    (hz : Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x = 0) :
    ∃ t ≤ 4, (∀ s ≤ t, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t psMT.initCfg).1.state = 2 := by
  let m := x.length + 1; let blankT : Nat → Fin 4 := fun _ => symB
  let pref0 : Nat → Fin 4 := fun j => if j = 0 then symL else symB
  have hinit_eq := psMT_initCfg_eq
  change psMT.initCfg = mkPS 0 0 0 blankT 0 blankT 0 blankT 0 blankT 0 blankT at hinit_eq
  have hp0 : (fun j => if j = 0 then symL else blankT j) = pref0 := by funext j; cases j <;> simp [pref0, blankT]
  have hd0 : psStepFn ⟨0, by decide⟩ (readInput x 0)
      (vec5 (blankT 0) (blankT 0) (blankT 0) (blankT 0) (blankT 0)) =
      (⟨3, by decide⟩, .right, psWriteAll symL .right, none) := by rw [psStep_0]; rfl
  have h0 := ps_step_to x m (by decide) (by decide) hd0
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_zero_right x.length)
    (applyWorkMove_right 0) (applyWorkMove_right 0) (applyWorkMove_right 0)
    (applyWorkMove_right 0) (applyWorkMove_right 0) hp0 hp0 hp0 hp0 hp0
  cases x with
  | nil =>
      let sNil := vec5 (pref0 1) (pref0 1) (pref0 1) (pref0 1) (pref0 1)
      have hd3 : psStepFn ⟨3, by decide⟩ (readInput [] 1) sNil = (⟨2, by decide⟩, .stay, psStayAll sNil, none) := by
        rw [psStep_3]; rfl
      have h3 := ps_stay_to (by decide) (by decide) (by decide) hd3
        ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ (applyMove_stay_eq [] 1)
      have hall := ps_runSteps_seq h0 h3
      exact ⟨2, by decide, by rw [hinit_eq]; exact hall.1, by rw [hinit_eq, hall.2]; rfl⟩
  | cons b xs =>
      cases b
      · have hd3 : psStepFn ⟨3, by decide⟩ (readInput (false :: xs) 1)
            (vec5 (pref0 1) (pref0 1) (pref0 1) (pref0 1) (pref0 1)) =
            (⟨4, by decide⟩, .right, vec5 (pref0 1, .left) (pref0 1, .left) (pref0 1, .left)
              (pref0 1, .left) (pref0 1, .left), none) := by rw [psStep_3]; rfl
        have h3 := ps_step_to (false :: xs) m (by decide) (by decide) hd3
          ⟨by omega, by omega, by omega, by omega, by omega⟩
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
          (applyMove_right_lt (by dsimp only [List.length_cons]; omega))
          (applyWorkMove_left_pos (by decide)) (applyWorkMove_left_pos (by decide))
          (applyWorkMove_left_pos (by decide)) (applyWorkMove_left_pos (by decide))
          (applyWorkMove_left_pos (by decide))
          (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1) (setCell_self _ 1)
        let s4 := vec5 (pref0 0) (pref0 0) (pref0 0) (pref0 0) (pref0 0)
        have hd4 : psStepFn ⟨4, by decide⟩ (readInput (false :: xs) 2) s4 =
            (⟨2, by decide⟩, .stay, psStayAll s4, none) := by rw [psStep_4]; rfl
        have h4 := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd4
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ (applyMove_stay_eq _ 2)
        have hall := ps_runSteps_seq h0 (ps_runSteps_seq h3 h4)
        exact ⟨3, by decide, by rw [hinit_eq]; exact hall.1, by rw [hinit_eq, hall.2]; rfl⟩
      · simp [Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues] at hz

private theorem ps_parse_fail_no_delim {x : List Bool} {n : Nat} (hn : 1 ≤ n)
    (ht : ∀ j < n, x[j]? = some true) (hnone : x[n]? = none) :
    ∃ t ≤ n + 3, (∀ s ≤ t, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t psMT.initCfg).1.state = 2 := by
  let m := x.length + 1
  have hlen_n : n = x.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getElem?_eq_getElem hlt] at hnone; cases hnone
    · have := ht x.length (by omega); rw [List.getElem?_eq_none le_rfl] at this; cases this
  let blankT : Nat → Fin 4 := fun _ => symB
  let prefT (k : Nat) : Nat → Fin 4 := fun j => if j = 0 then symL else if j ≤ k then sym0 else symB
  have hinit_eq := psMT_initCfg_eq
  change psMT.initCfg = mkPS 0 0 0 blankT 0 blankT 0 blankT 0 blankT 0 blankT at hinit_eq
  have hp0 : (fun j => if j = 0 then symL else blankT j) = prefT 0 := by funext j; cases j <;> simp [prefT, blankT]
  have hd0 : psStepFn ⟨0, by decide⟩ (readInput x 0)
      (vec5 (blankT 0) (blankT 0) (blankT 0) (blankT 0) (blankT 0)) =
      (⟨3, by decide⟩, .right, psWriteAll symL .right, none) := by rw [psStep_0]; rfl
  have h0 := ps_step_to x m (by decide) (by decide) hd0
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_zero_right x.length)
    (applyWorkMove_right 0) (applyWorkMove_right 0) (applyWorkMove_right 0)
    (applyWorkMove_right 0) (applyWorkMove_right 0) hp0 hp0 hp0 hp0 hp0
  have hw := mt_while_run psMT x m 1
    (fun r c => r ≤ n ∧ let k := n - r; c = mkPS 3 (k + 1) (k + 1) (prefT k) (k + 1) (prefT k)
      (k + 1) (prefT k) (k + 1) (prefT k) (k + 1) (prefT k))
    (fun c => c = mkPS 3 (n + 1) (n + 1) (prefT n) (n + 1) (prefT n) (n + 1) (prefT n)
      (n + 1) (prefT n) (n + 1) (prefT n))
    (fun _ c hc => by
      rcases hc with ⟨_, rfl⟩; exact mkPS_heads_le (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun c hc => by rcases hc with ⟨_, h⟩; simpa using h)
    (fun r c hc => by
      rcases hc with ⟨hr, rfl⟩; right
      set k := n - (r + 1)
      have hkn : k < n := by omega
      have hk_eq : n - r = k + 1 := by omega
      have hread : readInput x (k + 1) = .bit true := by dsimp only [readInput]; rw [ht k hkn]
      have hd3 : psStepFn ⟨3, by decide⟩ (readInput x (k + 1))
          (vec5 (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1)) (prefT k (k + 1))) =
          (⟨3, by decide⟩, .right, psWriteAll sym0 .right, none) := by rw [psStep_3, hread]
      have hset : (fun j => if j = k + 1 then sym0 else prefT k j) = prefT (k + 1) := by
        funext j; cases j with | zero => simp [prefT] | succ u =>
          dsimp only [prefT]; by_cases huk : u = k; · subst huk; simp
          · have hne : u + 1 ≠ k + 1 := by omega
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hne,
              show (u + 1 ≤ k + 1) ↔ (u + 1 ≤ k) by omega]
      have h1 := ps_step_to x m (by decide) (by decide) hd3
        ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
        (applyMove_right_lt (by omega)) (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1))
        (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1)) (applyWorkMove_right (k + 1))
        hset hset hset hset hset
      exact ⟨_, 1, le_rfl, h1.1, h1.2, Or.inl ⟨by omega, by rw [hk_eq]⟩⟩)
    n (mkPS 3 1 1 (prefT 0) 1 (prefT 0) 1 (prefT 0) 1 (prefT 0) 1 (prefT 0)) ⟨le_rfl, by simp⟩
  rcases hw with ⟨_, t3, ht3, hsp3, heq3, rfl⟩
  have hread_r : readInput x (n + 1) = .rightEnd := by dsimp only [readInput]; rw [hnone]
  let sr := vec5 (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1)) (prefT n (n + 1))
  have hd_r : psStepFn ⟨3, by decide⟩ (readInput x (n + 1)) sr = (⟨2, by decide⟩, .stay, psStayAll sr, none) := by
    rw [psStep_3, hread_r]
  have hsr := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd_r
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (n + 1))
  have hall := ps_runSteps_seq h0 (ps_runSteps_seq ⟨hsp3, heq3⟩ hsr)
  exact ⟨1 + (t3 + 1), by omega, by rw [hinit_eq]; exact hall.1, by rw [hinit_eq, hall.2]; rfl⟩

private theorem ps_reject_invalid {x : List Bool} (hdec : decodePathSystem x = none) :
    ∃ t ≤ 12 * (x.length + 2) ^ 2,
      (∀ s ≤ t, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ x.length + 1) ∧
      (psMT.runSteps x t psMT.initCfg).1.state = 2 := by
  let n := Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x
  by_cases hn0 : n = 0
  · obtain ⟨t, ht, hsp, hst⟩ := ps_parse_fail_zero hn0
    have ht_le : t ≤ 12 * (x.length + 2) ^ 2 := by
      have : 1 ≤ (x.length + 2) ^ 2 := Nat.one_le_pow 2 (x.length + 2) (by omega)
      omega
    exact ⟨t, ht_le, hsp, hst⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨ht_pref, hf_ne⟩ := countLeadingTrues_prefix_eq x n rfl
  by_cases hf : x[n]? = some false
  · have hnx : n < x.length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hf; cases hf
    obtain ⟨tP, htP, hspP, heqP⟩ := ps_parse_valid hn ht_pref hf
    let m := x.length + 1; let f0 : Fin n → Bool := fun _ => false
    by_cases hlenS : x.length < (n + 1) + n
    · let rLim := x.length - (n + 1)
      have hrLim : rLim < n := by dsimp only [rLim]; omega
      have hlen_rLim : (n + 1) + rLim ≤ x.length := by dsimp only [rLim]; omega
      let Sfn : Fin n → Bool := fun i => (x[(n + 1) + i.val]?).getD false
      obtain ⟨t6, ht6, hsp6, heq6⟩ := ps_copyS_prefix hn rLim (le_of_lt hrLim) hlen_rLim Sfn
        (fun i hi => by have hxk : (n + 1) + i.val < x.length := by omega
                        dsimp only [Sfn]; rw [List.getElem?_eq_getElem hxk]; rfl)
      have hB6 : (psArr n (fun i => if i.val < rLim then Sfn i else false) (rLim + 1) == symB) = false :=
        beq_false_of_ne (psArr_ne_symB hrLim _)
      have hread6 := readInput_succ_rightEnd (show x.length ≤ (n + 1) + rLim by dsimp only [rLim]; omega)
      rw [show (n + 1) + rLim + 1 = n + 2 + rLim by omega] at hread6
      let s6r := vec5 (psArr n (fun i => if i.val < rLim then Sfn i else false) (rLim + 1))
        (psNCnt n 0 1) (psArr n (fun i => if i.val < rLim then Sfn i else false) (rLim + 1))
        (psArr n (fun i => if i.val < rLim then Sfn i else false) (rLim + 1)) (psArr n f0 (rLim + 1))
      have hd6r : psStepFn ⟨6, by decide⟩ (readInput x (n + 2 + rLim)) s6r =
          (⟨2, by decide⟩, .stay, psStayAll s6r, none) := by
        rw [psStep_6, hread6]; simp only [s6r, vec5_0, hB6, Bool.false_eq_true, ↓reduceIte]
      have hrLim_le : rLim ≤ x.length := by dsimp only [rLim]; omega
      have h6r := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd6r
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (n + 2 + rLim))
      have hall := ps_runSteps_seq ⟨hspP, heqP⟩ (ps_runSteps_seq ⟨hsp6, heq6⟩ h6r)
      exact ⟨_, by nlinarith, hall.1, by rw [hall.2]; rfl⟩
    · have hlen2 : (n + 1) + n ≤ x.length := by omega
      let Sfn : Fin n → Bool := fun i => x[(n + 1) + i.val]'(by have := i.isLt; omega)
      have hS_read : ∀ i : Fin n, x[(n + 1) + i.val]? = some (Sfn i) := fun i =>
        List.getElem?_eq_getElem (by have := i.isLt; omega)
      by_cases hlenT : x.length < (n + 1) + n + n
      · obtain ⟨t6L, ht6L, hsp6L, heq6L⟩ := ps_copyS_prefix hn n le_rfl hlen2 Sfn (fun i _ => hS_read i)
        have hS_full : (fun i : Fin n => if i.val < n then Sfn i else false) = Sfn := by funext i; simp [i.isLt]
        rw [hS_full, show n + 2 + n = 2 * n + 2 by omega] at heq6L
        have hB6 := psArr_succ_ge (le_refl n) Sfn
        let s6e := vec5 (psArr n Sfn (n + 1)) (psNCnt n 0 1) (psArr n Sfn (n + 1))
          (psArr n Sfn (n + 1)) (psArr n f0 (n + 1))
        have hd6e : psStepFn ⟨6, by decide⟩ (readInput x (2 * n + 2)) s6e =
            (⟨7, by decide⟩, .stay, psMoveTUVR s6e .left, none) := by
          rw [psStep_6]; simp only [s6e, vec5_0, hB6, beq_self_eq_true, ↓reduceIte]
        have hm6 := applyWorkMove_left_pos (Nat.succ_pos n)
        have h6e := ps_step_to x m (by decide) (by decide) hd6e
          ⟨by omega, by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega, by omega⟩
          (applyMove_stay_eq x _) hm6 (applyWorkMove_stay 1) hm6 hm6 hm6
          (setCell_self _ (n + 1)) (setCell_self _ 1) (setCell_self _ (n + 1))
          (setCell_self _ (n + 1)) (setCell_self _ (n + 1))
        obtain ⟨t7, ht7, hsp7, heq7⟩ := ps_rewind_TUVR (x := x) (qSt := 7) (qNext := 8) (Or.inl rfl)
          (Or.inl ⟨rfl, rfl⟩) (inH := 2 * n + 2) (hN := 1)
          (tT := psArr n Sfn) (tU := psArr n Sfn) (tV := psArr n Sfn) (tR := psArr n f0) (tN := psNCnt n 0)
          hn (by omega) (by omega) (fun h => by cases h)
          (psArr_zero n Sfn) (fun j hj => psArr_ne_symL hj Sfn)
          ⟨(fun ⟨h, _⟩ => by cases h), (fun ⟨h, _⟩ => by cases h)⟩
        simp only [↓reduceIte] at heq7
        let rLim := x.length - ((n + 1) + n)
        have hrLim : rLim < n := by dsimp only [rLim]; omega
        have hlen_rLim : (n + 1) + n + rLim ≤ x.length := by dsimp only [rLim]; omega
        obtain ⟨t8, ht8, hsp8, heq8⟩ := ps_skipT_prefix hn rLim (le_of_lt hrLim) hlen_rLim Sfn
        have hB8f : (psArr n f0 (rLim + 1) == symB) = false := beq_false_of_ne (psArr_ne_symB hrLim f0)
        have hread8 := readInput_succ_rightEnd (show x.length ≤ 2 * n + 1 + rLim by dsimp only [rLim]; omega)
        rw [show 2 * n + 1 + rLim + 1 = 2 * n + 2 + rLim by omega] at hread8
        let s8r := vec5 (psArr n Sfn 1) (psNCnt n 0 1) (psArr n Sfn 1) (psArr n Sfn 1) (psArr n f0 (rLim + 1))
        have hd8r : psStepFn ⟨8, by decide⟩ (readInput x (2 * n + 2 + rLim)) s8r =
            (⟨2, by decide⟩, .stay, psStayAll s8r, none) := by
          dsimp only [s8r]
          simp only [psStep_8, hread8, vec5_4, hB8f, Bool.false_eq_true, ↓reduceIte]
        have h8r := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd8r
          ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (2 * n + 2 + rLim))
        have hall := ps_runSteps_seq ⟨hspP, heqP⟩ (ps_runSteps_seq ⟨hsp6L, heq6L⟩
          (ps_runSteps_seq h6e (ps_runSteps_seq ⟨hsp7, heq7⟩ (ps_runSteps_seq ⟨hsp8, heq8⟩ h8r))))
        exact ⟨_, by nlinarith, hall.1, by rw [hall.2]; rfl⟩
      · have hlen3 : (n + 1) + n + n ≤ x.length := by omega
        obtain ⟨tCS, htCS, hspCS, heqCS⟩ := ps_copyS_skipT hn hlen3 Sfn hS_read
        let P_S : Finset (Fin n) := Finset.univ.filter (fun i => Sfn i = true)
        have hSfn_eq : psArr n Sfn = psArr n (fun i => decide (i ∈ P_S)) := by congr 1; funext i; simp [P_S]
        let Rfn : Fin n → Fin n → Fin n → Bool := fun u v w =>
          (x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]?).getD false
        have hN0 : (psNCnt n 0 1 == symB) = false := by rw [psNCnt_succ_lt hn]; decide
        let s10 := vec5 (psArr n Sfn 1) (psNCnt n 0 1) (psArr n Sfn 1) (psArr n Sfn 1) (psArr n f0 1)
        have hd10 : psStepFn ⟨10, by decide⟩ (readInput x (3 * n + 2)) s10 =
            (⟨11, by decide⟩, .stay, psStayAll s10, none) := by
          rw [psStep_10]; simp only [s10, vec5_1, hN0, Bool.false_eq_true, ↓reduceIte]
        have h10' := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd10
          ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (3 * n + 2))
        have h10 : (∀ s ≤ 1, ∀ i, (psMT.runSteps x s (mkPS 10 (3 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
            1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n f0))).1.workHeads i ≤ m) ∧
            (psMT.runSteps x 1 (mkPS 10 (3 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
            1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n f0))).1 =
            mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ P_S))) 1 (psNCnt n 0)
              1 (psArr n (fun i => decide (i ∈ P_S))) 1 (psArr n (fun i => decide (i ∈ P_S))) 1 (psArr n f0) := by
          refine ⟨h10'.1, ?_⟩; rw [h10'.2, hSfn_eq, show (n + 1) + n + n + 1 = 3 * n + 2 by omega]
        by_cases hlenShort : x.length < encPathSystemLen n
        · let rem := x.length - ((n + 1) + n + n)
          have hrem_lt : rem < n * n * n := by unfold encPathSystemLen at hlenShort; omega
          let u0 := rem / (n * n); let rem1 := rem % (n * n); let v0 := rem1 / n; let w0 := rem1 % n
          have hnn : 0 < n * n := Nat.mul_pos hn hn
          have hu0_lt : u0 < n := Nat.div_lt_of_lt_mul hrem_lt
          have hv0_lt : v0 < n := Nat.div_lt_of_lt_mul (Nat.mod_lt rem hnn)
          have hw0_lt : w0 < n := Nat.mod_lt rem1 hn
          have hrem_eq : u0 * (n * n) + v0 * n + w0 = rem := calc
            u0 * (n * n) + v0 * n + w0
              = (n * n) * (rem / (n * n)) + (n * ((rem % (n * n)) / n) + (rem % (n * n)) % n) := by
                  dsimp only [u0, rem1, v0, w0]; ring
            _ = rem := by rw [Nat.div_add_mod (rem % (n * n)) n, Nat.div_add_mod rem (n * n)]
          have hR_u : ∀ u : Fin n, u.val < u0 → ∀ v w : Fin n,
              x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (Rfn u v w) := fun u hu v w => by
            have hidx : (n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val) < x.length := by
              have h1 : u.val + 1 ≤ u0 := hu
              have h2 : v.val * n + w.val < n * n := by have := v.isLt; have := w.isLt; nlinarith
              have : u.val * (n * n) + v.val * n + w.val < u0 * (n * n) := by nlinarith
              omega
            dsimp only [Rfn]; rw [List.getElem?_eq_getElem hidx]; rfl
          obtain ⟨tU, htU, hspU, heqU⟩ := ps_uLoop_prefix hn Rfn 0 hn u0 hu0_lt (by omega) hR_u P_S f0
          let uFin0 : Fin n := ⟨u0, hu0_lt⟩
          have hR_v : ∀ v : Fin n, v.val < v0 → ∀ w : Fin n,
              x[(n + 1) + n + n + (uFin0.val * (n * n) + v.val * n + w.val)]? = some (Rfn uFin0 v w) := fun v hv w => by
            have hidx : (n + 1) + n + n + (uFin0.val * (n * n) + v.val * n + w.val) < x.length := by
              have h1 : v.val + 1 ≤ v0 := hv; have : v.val * n + w.val < v0 * n := by have := w.isLt; nlinarith
              dsimp only [uFin0]; omega
            dsimp only [Rfn]; rw [List.getElem?_eq_getElem hidx]; rfl
          let accU0 := fun w : Fin n => f0 w || decide (∃ u v : Fin n, u.val < u0 ∧ u ∈ P_S ∧ v ∈ P_S ∧ Rfn u v w)
          obtain ⟨tV, htV, hspV, heqV⟩ := ps_vLoop_prefix hn Rfn uFin0 0 hn v0 hv0_lt
            (by dsimp only [uFin0]; omega) hR_v P_S accU0
          let vFin0 : Fin n := ⟨v0, hv0_lt⟩
          have hR_w : ∀ w : Fin n, w.val < w0 →
              x[(n + 1) + n + n + (uFin0.val * (n * n) + vFin0.val * n + w.val)]? = some (Rfn uFin0 vFin0 w) :=
            fun w hw => by
              have hidx : (n + 1) + n + n + (uFin0.val * (n * n) + vFin0.val * n + w.val) < x.length := by
                dsimp only [uFin0, vFin0]; omega
              dsimp only [Rfn]; rw [List.getElem?_eq_getElem hidx]; rfl
          let accV0 := fun w : Fin n => accU0 w ||
            decide (∃ v : Fin n, v.val < v0 ∧ uFin0 ∈ P_S ∧ v ∈ P_S ∧ Rfn uFin0 v w)
          obtain ⟨tW, htW, hspW, heqW⟩ := ps_wLoop_prefix hn Rfn uFin0 vFin0 0 hn w0 (by omega)
            (by dsimp only [uFin0, vFin0]; omega) hR_w P_S accV0
          have hbw_eq : (n + 1) + n + n + 1 + (uFin0.val * (n * n) + vFin0.val * n + w0) = x.length + 1 := by
            dsimp only [uFin0, vFin0]; omega
          rw [hbw_eq] at heqW
          let accW0 := fun w : Fin n => if w.val < w0 then accV0 w ||
            (decide (uFin0 ∈ P_S) && decide (vFin0 ∈ P_S) && Rfn uFin0 vFin0 w) else accV0 w
          have hB11f : (psArr n accW0 (w0 + 1) == symB) = false :=
            beq_false_of_ne (psArr_ne_symB hw0_lt accW0)
          have hread11 := readInput_succ_rightEnd (le_refl x.length)
          let s11r := vec5 (psArr n (fun i => decide (i ∈ P_S)) 1) (psNCnt n 0 1)
            (psArr n (fun i => decide (i ∈ P_S)) (u0 + 1))
            (psArr n (fun i => decide (i ∈ P_S)) (v0 + 1)) (psArr n accW0 (w0 + 1))
          have hd11r : psStepFn ⟨11, by decide⟩ (readInput x (x.length + 1)) s11r =
              (⟨2, by decide⟩, .stay, psStayAll s11r, none) := by
            rw [psStep_11, hread11]; simp only [s11r, vec5_4, hB11f, Bool.false_eq_true, ↓reduceIte]
          have h11r := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd11r
            ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (x.length + 1))
          have hall := ps_runSteps_seq ⟨hspP, heqP⟩ (ps_runSteps_seq ⟨hspCS, heqCS⟩
            (ps_runSteps_seq h10 (ps_runSteps_seq ⟨hspU, heqU⟩
              (ps_runSteps_seq ⟨hspV, heqV⟩ (ps_runSteps_seq ⟨hspW, heqW⟩ h11r)))))
          have hbd : tP + (tCS + (1 + (tU + (tV + (tW + 1))))) ≤ 12 * (x.length + 2) ^ 2 := by
            have hrem_x : rem ≤ x.length := Nat.sub_le _ _
            have hrem1_x : rem1 ≤ x.length := le_trans (Nat.mod_le _ _) hrem_x
            have hu_n2 : u0 * (n * n) ≤ x.length := by omega
            have hu_n : u0 * n ≤ x.length :=
              le_trans (Nat.mul_le_mul_left u0 (Nat.le_mul_of_pos_right n hn)) hu_n2
            have hu_1 : u0 ≤ x.length :=
              le_trans (Nat.le_mul_of_pos_right u0 hn) hu_n
            have hn2_eq : n ^ 2 = n * n := Nat.pow_two n
            have hu_bd : tU ≤ 2 * x.length + 5 * x.length + 3 * x.length := by
              have hmul : u0 * (2 * n ^ 2 + 5 * n + 3) =
                  2 * (u0 * (n * n)) + 5 * (u0 * n) + 3 * u0 := by rw [hn2_eq]; ring
              omega
            have hv_n : v0 * n ≤ x.length := by omega
            have hv_1 : v0 ≤ x.length :=
              le_trans (Nat.le_mul_of_pos_right v0 hn) hv_n
            have hv_bd : tV ≤ 2 * x.length + 4 * x.length := by
              have hmul : v0 * (2 * n + 4) = 2 * (v0 * n) + 4 * v0 := by ring
              omega
            have hnx' : n ≤ x.length := by omega
            have hx_lin : 4 * x.length + 4 ≤ (x.length + 2) ^ 2 := by
              have : (x.length + 2) ^ 2 = x.length * x.length + 4 * x.length + 4 := by ring
              omega
            omega
          exact ⟨_, hbd, hall.1, by rw [hall.2]; rfl⟩
        · have hlenLong : encPathSystemLen n < x.length := by
            by_contra hle; have heq : x.length = encPathSystemLen n := by omega
            dsimp only [decodePathSystem] at hdec
            have hc2 : x.length = encPathSystemLen (Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x) ∧
                x[Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x]? = some false := ⟨heq, hf⟩
            simp only [hc2] at hdec; cases hdec
          let P : PathSystem n := { S := P_S, T := Finset.univ, R := Rfn }
          have hR_read : ∀ u v w : Fin n,
              x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? = some (P.R u v w) :=
            fun u v w => by
              have hidx : (n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val) < x.length := by
                have hvn : (v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n v.isLt
                rw [Nat.succ_mul] at hvn
                have hun : (u.val + 1) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) u.isLt
                rw [Nat.succ_mul] at hun
                have h3 : n * (n * n) = n * n * n := by ring
                have := w.isLt; unfold encPathSystemLen at hlenLong; omega
              dsimp only [P, Rfn]; rw [List.getElem?_eq_getElem hidx]; rfl
          obtain ⟨tU, htU, hspU, heqU⟩ := ps_uLoop_full hn P 0 hn (by omega) hR_read P_S
          have hB15 := psArr_succ_ge (le_refl n) (fun i => decide (i ∈ P_S))
          have hbit15 := readInput_succ_bit hlenLong
          have hne_end : (readInput x (encPathSystemLen n + 1) == .rightEnd) = false := by
            rw [hbit15]; cases x[encPathSystemLen n] <;> decide
          let accFull := fun w : Fin n => decide (∃ u ∈ P_S, ∃ v ∈ P_S, P.R u v w = true)
          let s15r := vec5 (psArr n (fun i => decide (i ∈ P_S)) 1) (psNCnt n 0 1)
            (psArr n (fun i => decide (i ∈ P_S)) (n + 1)) (psArr n (fun i => decide (i ∈ P_S)) 1) (psArr n accFull 1)
          have hd15r : psStepFn ⟨15, by decide⟩ (readInput x (encPathSystemLen n + 1)) s15r =
              (⟨2, by decide⟩, .stay, psStayAll s15r, none) := by
            rw [psStep_15]; simp only [s15r, vec5_2, hB15, beq_self_eq_true, ↓reduceIte, hne_end, Bool.false_eq_true]
          have h15r := ps_stay_to (maxH := m) (by decide) (by decide) (by decide) hd15r
            ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x _)
          have hall := ps_runSteps_seq ⟨hspP, heqP⟩ (ps_runSteps_seq ⟨hspCS, heqCS⟩
            (ps_runSteps_seq h10 (ps_runSteps_seq ⟨hspU, heqU⟩ h15r)))
          have hbd : tP + (tCS + (1 + (tU + 1))) ≤ 12 * (x.length + 2) ^ 2 := by
            have hn3 : n * n * n ≤ x.length := by unfold encPathSystemLen at hlenLong; omega
            have hn1 : n ≤ x.length := by unfold encPathSystemLen at hlenLong; omega
            have hn2 : n ^ 2 ≤ x.length := by
              have hle : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
              rw [Nat.pow_two]; omega
            have hn3' : n ^ 3 ≤ x.length := by
              have : n ^ 3 = n * n * n := by ring
              omega
            have hcube : n * (2 * n ^ 2 + 5 * n + 3) ≤ 10 * x.length + 3 * n := by
              have hm : n * (2 * n ^ 2 + 5 * n + 3) = 2 * n ^ 3 + 5 * n ^ 2 + 3 * n := by ring
              omega
            have hx2 : 4 * x.length + 4 ≤ (x.length + 2) ^ 2 := by
              have : (x.length + 2) ^ 2 = x.length * x.length + 4 * x.length + 4 := by ring
              omega
            omega
          exact ⟨_, hbd, hall.1, by rw [hall.2]; rfl⟩
  · have hnone : x[n]? = none := by
      cases hx : x[n]? with | none => rfl | some b => cases b <;> [exact absurd hx hf; exact absurd hx hf_ne]
    obtain ⟨t, ht, hsp, hst⟩ := ps_parse_fail_no_delim hn ht_pref hnone
    have hlen_n : n ≤ x.length := by
      by_contra hgt; have := ht_pref x.length (by omega); rw [List.getElem?_eq_none le_rfl] at this; cases this
    have hx2 : 4 * x.length + 4 ≤ (x.length + 2) ^ 2 := by
      have : (x.length + 2) ^ 2 = x.length * x.length + 4 * x.length + 4 := by ring
      omega
    exact ⟨t, by omega, hsp, hst⟩

private theorem decodePathSystem_eq_some_spec {x : List Bool} {n : Nat} {P : PathSystem n}
    (hdec : decodePathSystem x = some ⟨n, P⟩) :
    Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x = n ∧
    x.length = encPathSystemLen n ∧ x[n]? = some false ∧ x = encodePathSystem P := by
  have hlead : Cook74PCompletenessAndTradeoffTheorem.countLeadingTrues x = n := by
    dsimp only [decodePathSystem] at hdec; split_ifs at hdec; cases hdec; rfl
  have hcond : x.length = encPathSystemLen n ∧ x[n]? = some false := by
    dsimp only [decodePathSystem] at hdec; split_ifs at hdec with hc; rw [hlead] at hc; exact hc
  have hP_fields : (∀ i : Fin n, i ∈ P.S ↔ x[(n + 1) + i.val]? = some true) ∧
      (∀ i : Fin n, i ∈ P.T ↔ x[(n + 1) + n + i.val]? = some true) ∧
      (∀ u v w : Fin n, P.R u v w = (x[(n + 1) + n + n + (u.val * (n * n) + v.val * n + w.val)]? == some true)) := by
    dsimp only [decodePathSystem] at hdec; split_ifs at hdec
    have hsig := Option.some.inj hdec; rw [hlead] at hsig
    have hPeq := eq_of_heq (Sigma.ext_iff.mp hsig).2
    subst hPeq
    exact ⟨fun i => by simp, fun i => by simp, fun _ _ _ => rfl⟩
  refine ⟨hlead, hcond.1, hcond.2, List.ext_getElem (by rw [hcond.1, encodePathSystem_length]) fun j hj1 hj2 => ?_⟩
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj1, ← List.getElem?_eq_getElem hj2, encodePathSystem_getElem?]
  unfold encodePathSystemBit
  have ht_pref := (countLeadingTrues_prefix_eq x n hlead).1
  by_cases hj1' : j < n
  · simp only [hj1', ↓reduceDIte]; exact ht_pref j hj1'
  · by_cases hj2' : j = n
    · subst hj2'; simp only [lt_irrefl, ↓reduceDIte]; exact hcond.2
    · by_cases hjS : j < (n + 1) + n
      · simp only [hj1', hj2', hjS, ↓reduceDIte]
        rw [List.getElem?_eq_getElem hj1, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq,
          hP_fields.1, show (n + 1) + (j - (n + 1)) = j by omega, List.getElem?_eq_getElem hj1]
        simp
      · by_cases hjT : j < (n + 1) + n + n
        · simp only [hj1', hj2', hjS, hjT, ↓reduceDIte]
          rw [List.getElem?_eq_getElem hj1, Option.some.injEq, Bool.eq_iff_iff, decide_eq_true_eq,
            hP_fields.2.1, show (n + 1) + n + (j - ((n + 1) + n)) = j by omega,
            List.getElem?_eq_getElem hj1]
          simp
        · have hjR : j < encPathSystemLen n := by rw [← hcond.1]; exact hj1
          have hn0 : 0 < n := by
            by_contra h0; have : n = 0 := by omega
            subst this; unfold encPathSystemLen at hjR; omega
          simp only [hj1', hj2', hjS, hjT, hjR, hn0, ↓reduceDIte]
          set idx := j - ((n + 1) + n + n)
          have hidx_lt : idx < n * n * n := by unfold encPathSystemLen at hjR; omega
          have hR := hP_fields.2.2 ⟨idx / (n * n), Nat.div_lt_of_lt_mul hidx_lt⟩
            ⟨idx % (n * n) / n, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hn0 hn0))⟩
            ⟨idx % (n * n) % n, Nat.mod_lt _ hn0⟩
          have hidx_eq : idx / (n * n) * (n * n) + idx % (n * n) / n * n + idx % (n * n) % n = idx := by
            have h1 := Nat.div_add_mod idx (n * n); have h2 := Nat.div_add_mod (idx % (n * n)) n
            nlinarith
          rw [hidx_eq, show (n + 1) + n + n + idx = j by omega, List.getElem?_eq_getElem hj1] at hR
          rw [List.getElem?_eq_getElem hj1, Option.some.injEq, hR]
          cases x[j] <;> rfl

private theorem psMT_decides_eq_of_halted {x : List Bool} {T S t : Nat} {b : Bool}
    (ht : t ≤ T) (hsp : ∀ s ≤ t, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ S)
    (hh : (psMT.runSteps x t psMT.initCfg).1.state = if b then 1 else 2)
    (hL : solvablePathSystemsLang x = b) :
    (∀ s ≤ T, ∀ i, (psMT.runSteps x s psMT.initCfg).1.workHeads i ≤ S) ∧
    ((psMT.runSteps x T psMT.initCfg).1.state = 1 ∨
     (psMT.runSteps x T psMT.initCfg).1.state = 2) ∧
    ((psMT.runSteps x T psMT.initCfg).1.state == 1) = solvablePathSystemsLang x := by
  have h12 : (psMT.runSteps x t psMT.initCfg).1.state = 1 ∨
      (psMT.runSteps x t psMT.initCfg).1.state = 2 := by
    cases b <;> [exact Or.inr hh; exact Or.inl hh]
  obtain ⟨h1, h2, h3⟩ := mt_finish_at_bound psMT x T S ht hsp h12
  refine ⟨h1, h2, ?_⟩
  rw [h3, hh, hL]; cases b <;> rfl

private theorem psMT_decides :
    psMT.Decides (fun m => 12 * (m + 2) ^ 2) (fun m => m + 1) solvablePathSystemsLang := by
  unfold MultiTapeMachine.Decides
  intro x
  cases hdec : decodePathSystem x with
  | none =>
      have hsol : solvablePathSystemsLang x = false := by simp [solvablePathSystemsLang, hdec]
      obtain ⟨t, ht, hsp, hst⟩ := ps_reject_invalid hdec
      exact psMT_decides_eq_of_halted (b := false) ht hsp (by simpa using hst) hsol
  | some pkg =>
      rcases pkg with ⟨n, P⟩
      have hsol : solvablePathSystemsLang x = decidePathSystem P := by simp [solvablePathSystemsLang, hdec]
      obtain ⟨hlead, hlen_eq, hf, hx_eq⟩ := decodePathSystem_eq_some_spec hdec
      by_cases hn0 : n = 0
      · subst hn0
        obtain ⟨t, ht, hsp, hst⟩ := ps_parse_fail_zero hlead
        have ht_le : t ≤ 12 * (x.length + 2) ^ 2 := by
          have : 1 ≤ (x.length + 2) ^ 2 := Nat.one_le_pow 2 (x.length + 2) (by omega)
          omega
        exact psMT_decides_eq_of_halted (b := false) ht_le hsp (by simpa using hst)
          (by rw [hsol]; simp [decidePathSystem])
      have hn : 1 ≤ n := by omega
      have ht_pref := (countLeadingTrues_prefix_eq x n hlead).1
      obtain ⟨tP, htP, hspP, heqP⟩ := ps_parse_valid hn ht_pref hf
      let Sfn : Fin n → Bool := fun i => decide (i ∈ P.S)
      have hS_read : ∀ i : Fin n, x[(n + 1) + i.val]? = some (Sfn i) := fun i => by
        rw [hx_eq, encodePathSystem_getElem?]; unfold encodePathSystemBit
        have h1 : ¬ ((n + 1) + i.val < n) := by omega
        have h2 : ¬ ((n + 1) + i.val = n) := by omega
        have h3 : (n + 1) + i.val < (n + 1) + n := by have := i.isLt; omega
        simp only [h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
      obtain ⟨tCS, htCS, hspCS, heqCS⟩ := ps_copyS_skipT hn
        (by rw [hlen_eq]; unfold encPathSystemLen; omega) Sfn hS_read
      let f0 : Fin n → Bool := fun _ => false
      have hN0 : (psNCnt n 0 1 == symB) = false := by rw [psNCnt_succ_lt hn]; decide
      let s10 := vec5 (psArr n Sfn 1) (psNCnt n 0 1) (psArr n Sfn 1) (psArr n Sfn 1) (psArr n f0 1)
      have hd10 : psStepFn ⟨10, by decide⟩ (readInput x (3 * n + 2)) s10 =
          (⟨11, by decide⟩, .stay, psStayAll s10, none) := by
        rw [psStep_10]; simp only [s10, vec5_1, hN0, Bool.false_eq_true, ↓reduceIte]
      have hnm : n + 1 ≤ x.length + 1 := by rw [hlen_eq]; unfold encPathSystemLen; omega
      have h10' := ps_stay_to (maxH := x.length + 1) (by decide) (by decide) (by decide) hd10
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (applyMove_stay_eq x (3 * n + 2))
      have h10 : (∀ s ≤ 1, ∀ i, (psMT.runSteps x s (mkPS 10 (3 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
          1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n f0))).1.workHeads i ≤ x.length + 1) ∧
          (psMT.runSteps x 1 (mkPS 10 (3 * n + 2) 1 (psArr n Sfn) 1 (psNCnt n 0)
          1 (psArr n Sfn) 1 (psArr n Sfn) 1 (psArr n f0))).1 =
          mkPS 11 ((n + 1) + n + n + 1) 1 (psArr n (fun i => decide (i ∈ reachIter P 0))) 1 (psNCnt n 0)
            1 (psArr n (fun i => decide (i ∈ reachIter P 0)))
            1 (psArr n (fun i => decide (i ∈ reachIter P 0))) 1 (psArr n f0) := by
        refine ⟨h10'.1, ?_⟩; rw [h10'.2, show (n + 1) + n + n + 1 = 3 * n + 2 by omega]; rfl
      obtain ⟨tRL, htRL, hspRL, heqRL⟩ := ps_rounds_loop hn P hx_eq 0 hn
      obtain ⟨tCT, htCT, hspCT, hstCT, hdecCT⟩ := ps_checkT_run hn P hx_eq
      have hall := ps_runSteps_seq ⟨hspP, heqP⟩ (ps_runSteps_seq ⟨hspCS, heqCS⟩
        (ps_runSteps_seq h10 (ps_runSteps_seq ⟨hspRL, heqRL⟩ ⟨hspCT, rfl⟩)))
      have hbd : tP + (tCS + (1 + (tRL + tCT))) ≤ 12 * (x.length + 2) ^ 2 := by
        have hns : n ≤ x.length := by rw [hlen_eq]; unfold encPathSystemLen; omega
        have hnc : n * n * n ≤ x.length := by rw [hlen_eq]; unfold encPathSystemLen; omega
        have hnsq : n ^ 2 ≤ x.length := by rw [Nat.pow_two]; nlinarith
        have hnc3 : n ^ 3 = n * n * n := by ring
        have h23 : n ^ 2 ≤ n ^ 3 := by
          have hnn : n ^ 2 = n * n := Nat.pow_two n
          nlinarith
        have hlen_x : encPathSystemLen n = x.length := hlen_eq.symm
        have hx_form : x.length = 3 * n + 1 + n ^ 3 := by
          rw [hlen_eq]; unfold encPathSystemLen; omega
        have hr1 : 2 * n ^ 3 + 5 * n ^ 2 + 12 * n + encPathSystemLen n + 12 ≤
            11 * x.length + 12 := by omega
        have hmul : tRL ≤ 11 * (n * x.length) + 12 * n := by
          have : tRL ≤ n * (11 * x.length + 12) := by
            rw [Nat.sub_zero] at htRL
            exact le_trans htRL (Nat.mul_le_mul_left n hr1)
          linarith
        have hnx : n * x.length ≤ x.length * x.length := Nat.mul_le_mul_right _ hns
        have hx2 : (x.length + 2) ^ 2 = x.length * x.length + 4 * x.length + 4 := by ring
        omega
      have hfin : (psMT.runSteps x (tP + (tCS + (1 + (tRL + tCT)))) psMT.initCfg).1.state =
          if decidePathSystem P then 1 else 2 := by
        rw [hall.2]
        cases hdp : decidePathSystem P
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdp] at hdecCT
          rcases hstCT with h1 | h2
          · simp [h1] at hdecCT
          · exact h2
        · simp only [↓reduceIte]; rw [hdp] at hdecCT
          exact beq_iff_eq.mp hdecCT
      exact psMT_decides_eq_of_halted (b := decidePathSystem P) hbd hall.1 hfin (by rw [hsol])

/-- **`SOLVABLE PATH SYSTEMS ∈ ClockedInP_SpaceTime`:**
The uniform `5`-worktape machine `psMT` compiled to a single-worktape `ClockedSpaceTimeTM`
decides `Cook74PCompletenessAndTradeoffTheorem.solvablePathSystemsLang` in simultaneous polynomial
time and polynomial space `100 * (m + 2) ^ 3`. -/
theorem clocked_solvablePathSystems_in_P_SpaceTime :
    ClockedInP_SpaceTime solvablePathSystemsLang := by
  have hdec := compileMultiTape_decides psMT_decides
  refine ⟨100, 3, clocked_dtime_space_mono (fun m => ?_) (fun m => ?_) hdec⟩
  · have : 4 * (m + 1) + 4 ≤ 4 * (m + 2) := by omega
    nlinarith
  · have hm1 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 (m + 2) (by omega)
    nlinarith

end SolvablePathSystemsInP

end PNP.ClockedCook74PathSystemsCompletenessCore
