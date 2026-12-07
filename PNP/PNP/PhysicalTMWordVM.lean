/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMPrimitives

/-!
# Structured `WProg R` Two-Tape `OracleTapeMachine` Compiler in `Peano`

This module defines the `R`-stack binary-word structured programming language `WProg R`, compiles it
into physical two-tape oracle Turing machines (`PNP.OracleTapeMachine.Program`) using the relocatable
`OBlock` combinators and five physical primitives from `PNP.PhysicalTMPrimitives`, and establishes a
compositional big-step execution calculus (`WExecV`) inside `Peano`.

## Architecture

1. **Structured `WProg R` Language & Slot Layout:**
   - Programs operate on `R` blank-delimited binary-word stacks on the physical work tape using
     `nop`, `push`, `popBranch`, `seq`, `whilePop`, `queryBranch`, `haltAccept`, and `haltReject`.
   - `compileWProg` produces a strictly positive-length `OBlock 3` (`exit 0` = continue,
     `exit 1` = accept with witness `regs 0`, `exit 2` = reject); `compileWProgTop` prepends
     `initSlotsBlock R` and appends the three final acceptance/rejection/halting states.

2. **Slot-Manipulation Proofs & Compositional `WExecV` Semantics:**
   - Proves exact step bounds in `Peano` for `pushBlock`, `popHeadBlock`, `querySlotBlock`, and
     `initSlotsBlock`.
   - Exposes the relocatable big-step relation `WExecV` with structural rules (`nop`, `haltAccept`,
     `haltReject`, `push`, `popBranch_empty`, `popBranch_bit`, `seq_cont`, `seq_halt`,
     `queryBranch`, `whilePop_empty`, `whilePop_one_iter_cont`, `whilePop_one_iter_halt`,
     `whilePop_step_cont`) and top-level lifts (`to_accept`, `to_reject`, `to_seq_entry`) to
     `evalWordCodeV` and `evalOracle`.

3. **Transcript-Erased `WRunV`, `Peano` Loop Induction, and Core Word Library:**
   - Defines `WRunV`, register-vector packing (`packRegs`/`unpackRegs`/`vecSetDef`), the
     fixed-arity `ℒₒᵣ` reachability formula `wReachDef`, and the generic `Peano` loop-induction
     combinator `WRunV.whilePop_ind` with top-level lifts `WRunV.to_accept` and `WRunV.to_reject`.
   - Defines `unaryWord`, `revWord`, `wUnit`, and core normalized binary
     word lemmas (`word_ext`, `concatWord_*`, `revWord_revWord`, `word_slice_peel`).

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`execOracle`, `evalOracle`, `evalWordCodeV`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMWordVM

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure PNP.ArithmeticOracleSchedule
open PNP.BitLengthTFNPBridge PNP.PhysicalTMPrimitives
open PNP.TFNPUniversalQ4 (pa_ind_param)

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length

local macro "tm_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

/-! ## Section 1D: Structured `WProg R` Compiler & `Peano` Execution Semantics -/

section WProgCompiler

/-- Structured `R`-stack binary-word virtual machine program (`WProg R`).
Each register `r : Fin R` stores a normalized binary word (`Word`) as a right-growing stack
(push appends a bit `w ⁀' b`; pop inspects and removes the last bit). `queryBranch r` queries the
physical oracle on the full word in register `r`; `haltAccept` halts with output `some true` and
witness `regs 0`; `haltReject` halts with output `some false`. -/
inductive WProg (R : Nat) : Type where
  | nop : WProg R
  | push : Fin R → Bool → WProg R
  | popBranch : Fin R → WProg R → WProg R → WProg R → WProg R
  | seq : WProg R → WProg R → WProg R
  | whilePop : Fin R → WProg R → WProg R → WProg R
  | queryBranch : Fin R → WProg R → WProg R → WProg R
  | haltAccept : WProg R
  | haltReject : WProg R

/-- Physical `OBlock 1` implementing `push r b` across `R` blank-delimited work-tape slots:
scans to slot `R`, shifts slots `R-1..r+1` onto the query tape, appends bit `b`, restores
slots `r+1..R-1`, and rewinds to slot `0`. -/
def pushBlock (R : Nat) (r : Fin R) (b : Bool) : OBlock 1 :=
  (oRepSeq R skipRight1).seq <|
  (oRepSeq (R - 1 - r.val) shiftSlotToQ1).seq <|
  (OBlock.atom (if b then 5 else 4)).seq <|
  (OBlock.atom 2).seq <|
  (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq <|
  (oRepSeq R skipLeft1)

/-- Physical `OBlock 3` implementing the pop head on register `r`:
`exit 0` = register empty (unchanged), `exit 1` = popped `0`, `exit 2` = popped `1`. -/
def popHeadBlock (R : Nat) (r : Fin R) : OBlock 3 :=
  let restoreTail := (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)
  (oRepSeq R skipRight1).seq <|
  (oRepSeq (R - 1 - r.val) shiftSlotToQ1).seq <|
  (OBlock.atom 1).seq <|
  (OBlock.branchW 2 3 3).seq3
    (restoreTail.retarget (fun _ => ⟨0, by decide⟩))
    (restoreTail.retarget (fun _ => ⟨1, by decide⟩))
    (restoreTail.retarget (fun _ => ⟨2, by decide⟩))

private theorem popHeadBlock_len_pos (R : Nat) (r : Fin R) : 0 < (popHeadBlock R r).len := by
  simp only [popHeadBlock, OBlock.seq, OBlock.seq3, OBlock.atom, OBlock.branchW]
  omega

/-- Physical `OBlock 2` querying the oracle on register `r` and returning the head to slot `0`:
`exit 0` = oracle answered `0`, `exit 1` = oracle answered `1`. -/
def querySlotBlock (R : Nat) (r : Fin R) : OBlock 2 :=
  if r.val = 0 then queryWord1 else
  (oRepSeq r.val skipRight1).seq <|
  queryWord1.seq2
    ((oRepSeq r.val skipLeft1).retarget (fun _ => ⟨0, by decide⟩))
    ((oRepSeq r.val skipLeft1).retarget (fun _ => ⟨1, by decide⟩))

/-- Compile a structured `WProg R` into a relocatable 3-exit `OBlock 3`
(`exit 0` = continue, `exit 1` = `haltAccept`, `exit 2` = `haltReject`).
Every compiled block has strictly positive state length (`0 < (compileWProg P).len`). -/
def compileWProg {R : Nat} : WProg R → OBlock 3
  | .nop => (OBlock.atom 3).retarget (fun _ => ⟨0, by decide⟩)
  | .push r b => (pushBlock R r b).lift13
  | .popBranch r onE on0 on1 =>
      (popHeadBlock R r).seq3 (compileWProg onE) (compileWProg on0) (compileWProg on1)
  | .seq p1 p2 => (compileWProg p1).seq3Pass (compileWProg p2)
  | .whilePop r on0 on1 => OBlock.loop3 (popHeadBlock R r) (compileWProg on0) (compileWProg on1)
  | .queryBranch r on0 on1 =>
      (querySlotBlock R r).seq2 (compileWProg on0) (compileWProg on1)
  | .haltAccept => (OBlock.atom 3).retarget (fun _ => ⟨1, by decide⟩)
  | .haltReject => (OBlock.atom 3).retarget (fun _ => ⟨2, by decide⟩)

/-- Every compiled `WProg R` block has strictly positive state count. -/
theorem compileWProg_len_pos {R : Nat} (P : WProg R) : 0 < (compileWProg P).len := by
  cases P with
  | nop | haltAccept | haltReject => simp [compileWProg, OBlock.retarget]
  | push r b =>
      simp only [compileWProg, OBlock.lift13, OBlock.retarget, pushBlock, OBlock.seq, OBlock.atom_len]
      omega
  | popBranch r _ _ _ =>
      have := popHeadBlock_len_pos R r
      simp only [compileWProg, OBlock.seq3]; omega
  | seq p1 p2 =>
      have := compileWProg_len_pos p1
      simp only [compileWProg, OBlock.seq3Pass]; omega
  | whilePop r _ _ =>
      have := popHeadBlock_len_pos R r
      simp only [compileWProg, OBlock.loop3]; omega
  | queryBranch r _ _ =>
      by_cases hr : r.val = 0
      · simp [compileWProg, querySlotBlock, hr, OBlock.seq2, queryWord1, copyToQ, OBlock.seq]
      · simp only [compileWProg, querySlotBlock, hr, ↓reduceIte, OBlock.seq2, OBlock.seq]
        have : 0 < queryWord1.len := by simp [queryWord1, copyToQ, OBlock.seq]
        omega

/-- Initialization prefix for `R` slots: moves left of `x`, scans across `x`, allocates `R` blank
separators on the right, and rewinds to the blank immediately before slot `0`. -/
def initSlotsBlock (R : Nat) : OBlock 1 :=
  (OBlock.atom 1).seq <|
  skipRight1.seq <|
  (oRepSeq R (OBlock.atom 2)).seq <|
  (oRepSeq R (OBlock.atom 1)).seq <|
  skipLeft1

/-- Top-level physical two-tape `OracleTapeMachine.Program` compiled from `P : WProg R`.
State `0` initializes `R` blank-delimited slots with `regs 0 = x` and `regs (j + 1) = 0`, executes
`compileWProg P`, and routes `haltAccept` / `haltReject` (or fallthrough) to halting states
`qAcc` / `qRej` → `qHalt`. -/
def compileWProgTop {R : Nat} (P : WProg R) : OracleTapeMachine.Program :=
  let B := (initSlotsBlock R).seq (compileWProg P)
  let qAcc := B.len
  let qRej := B.len + 1
  let qHalt := B.len + 2
  B.rows 0 (oExits3 qRej qAcc qRej) ++
    [rowAll (qHalt, qHalt, 5), rowAll (qHalt, qHalt, 4), rowAll (0, 0, 0)]

/-- Gödel code (`Encodable.encode`) of `compileWProgTop P`. -/
def compileWProgCode {R : Nat} (P : WProg R) : Nat :=
  Encodable.encode (compileWProgTop P)

/-- State count of `compileWProgTop P` (`B.len + 3` for the accept, reject, and halt states). -/
theorem compileWProgTop_length {R : Nat} (P : WProg R) :
    (compileWProgTop P).length = ((initSlotsBlock R).seq (compileWProg P)).len + 3 := by
  simp [compileWProgTop, OBlock.rows_length]

section WProgEvalV
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every slot in `regs : Fin R → V` is a normalized HFS binary `Word`. -/
def AllWords {R : Nat} (regs : Fin R → V) : Prop :=
  ∀ j : Fin R, Word (regs j)

/-- Update slot `r` of register vector `regs` to `w`. -/
def slotSet {R : Nat} (regs : Fin R → V) (r : Fin R) (w : V) : Fin R → V :=
  fun j => if j = r then w else regs j

/-- Updating a slot with a normalized binary `Word` preserves `AllWords`. -/
theorem allWords_slotSet {R : Nat} {regs : Fin R → V} (hW : AllWords regs)
    {r : Fin R} {w : V} (hw : Word w) : AllWords (slotSet regs r w) := by
  intro j; by_cases hj : j = r <;> simp [slotSet, hj, hw, hW j]

/-- Initial `R`-slot register assignment on input word `x` (`regs 0 = x`, others `0`). -/
def initRegs (R : Nat) (x : V) : Fin R → V :=
  fun j => if j.val = 0 then x else 0

/-- Initial register vector `initRegs R x` satisfies `AllWords` whenever `Word x`. -/
theorem allWords_initRegs {R : Nat} {x : V} (hx : Word x) : AllWords (initRegs R x) := by
  intro j; by_cases hj : j.val = 0 <;> simp [initRegs, hj, hx, word_zero]

/-- Right-side cons-list encoding of slots `i, i+1, ..., R-1` separated by blanks (`0`) and
terminated by `tail`. -/
noncomputable def encodeSlotsFrom (R : Nat) (regs : Fin R → V) (tail : V) (i : Nat) : V :=
  if h : i < R then encodeSyms (regs ⟨i, h⟩) (0 ∷ encodeSlotsFrom R regs tail (i + 1)) else tail
termination_by R - i

/-- Left-side reversed cons-list encoding of slots `0, ..., i-1` separated by blanks (`0`) above `wl`. -/
noncomputable def leftSlots (R : Nat) (regs : Fin R → V) (wl : V) : Nat → V
  | 0 => wl
  | i + 1 =>
      if h : i < R then revSyms (regs ⟨i, h⟩) (0 ∷ leftSlots R regs wl i)
      else leftSlots R regs wl i

/-- Query-tape left-stack encoding of slots `i+n-1, ..., i` shifted onto `ql` by `n` applications
of `shiftSlotToQ1`. -/
noncomputable def encodeSlotsQFrom (R : Nat) (regs : Fin R → V) (ql : V) : Nat → Nat → V
  | _, 0 => ql
  | i, n + 1 =>
      if h : i < R then encodeSyms (regs ⟨i, h⟩) (0 ∷ encodeSlotsQFrom R regs ql (i + 1) n)
      else encodeSlotsQFrom R regs ql (i + 1) n

/-- Sum of bit-lengths of slots `i, i+1, ..., i+n-1`. -/
noncomputable def slotSum (R : Nat) (regs : Fin R → V) : Nat → Nat → V
  | _, 0 => 0
  | i, n + 1 =>
      (if h : i < R then lh (regs ⟨i, h⟩) else 0) + slotSum R regs (i + 1) n

/-- Total bit-length across all `R` slots. -/
noncomputable def totLen {R : Nat} (regs : Fin R → V) : V :=
  slotSum R regs 0 R

private theorem slotSum_add (R : Nat) (regs : Fin R → V) (i a b : Nat) :
    slotSum R regs i (a + b) = slotSum R regs i a + slotSum R regs (i + a) b := by
  induction a generalizing i with
  | zero => simp [slotSum]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, slotSum, slotSum, ih (i + 1), ← add_assoc,
      show i + (a + 1) = i + 1 + a by omega]

private theorem slotSum_le_totLen {R : Nat} (regs : Fin R → V) {i n : Nat} (hn : i + n ≤ R) :
    slotSum R regs i n ≤ totLen regs := by
  have h1 := slotSum_add R regs 0 i n
  have h2 := slotSum_add R regs 0 (i + n) (R - (i + n))
  rw [Nat.add_sub_cancel' hn, zero_add] at h2
  rw [zero_add] at h1
  unfold totLen
  rw [h2, h1]
  exact le_trans le_add_self le_self_add

private theorem leftSlots_eq_of_eq {R : Nat} {regs₁ regs₂ : Fin R → V} (wl : V) (k : Nat)
    (h : ∀ j : Fin R, j.val < k → regs₁ j = regs₂ j) :
    leftSlots R regs₁ wl k = leftSlots R regs₂ wl k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leftSlots]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

private theorem encodeSlotsQFrom_eq_of_eq {R : Nat} {regs₁ regs₂ : Fin R → V} (ql : V) (i n : Nat)
    (h : ∀ j : Fin R, i ≤ j.val → j.val < i + n → regs₁ j = regs₂ j) :
    encodeSlotsQFrom R regs₁ ql i n = encodeSlotsQFrom R regs₂ ql i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [encodeSlotsQFrom]
    split_ifs with hi
    · rw [h ⟨i, hi⟩ (Nat.le_refl _) (by simp),
        ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]
    · exact ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))

private theorem slotSum_eq_of_eq {R : Nat} {regs₁ regs₂ : Fin R → V} (i n : Nat)
    (h : ∀ j : Fin R, i ≤ j.val → j.val < i + n → regs₁ j = regs₂ j) :
    slotSum R regs₁ i n = slotSum R regs₂ i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [slotSum]
    rw [ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]
    split_ifs with hi
    · rw [h ⟨i, hi⟩ (Nat.le_refl _) (by simp)]
    · rfl

private theorem totLen_split_slot {R : Nat} (regs : Fin R → V) (r : Fin R) :
    totLen regs = slotSum R regs 0 r.val + (lh (regs r) + slotSum R regs (r.val + 1) (R - 1 - r.val)) := by
  have h1 := slotSum_add R regs 0 r.val (R - r.val)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt r.isLt), zero_add] at h1
  have hR_eq : R - r.val = (R - 1 - r.val) + 1 := by omega
  unfold totLen
  rw [h1, hR_eq, slotSum]
  simp only [r.isLt, ↓reduceDIte]

private theorem totLen_slotSet_snoc {R : Nat} {regs : Fin R → V} {r : Fin R} {b : V} (hr : Seq (regs r)) :
    totLen (slotSet regs r (regs r ⁀' b)) = totLen regs + 1 := by
  rw [totLen_split_slot _ r, totLen_split_slot regs r]
  have hL : slotSum R (slotSet regs r (regs r ⁀' b)) 0 r.val = slotSum R regs 0 r.val :=
    slotSum_eq_of_eq 0 r.val fun j _ hj => by simp [slotSet, show j ≠ r from fun he => by subst he; omega]
  have hTail : slotSum R (slotSet regs r (regs r ⁀' b)) (r.val + 1) (R - 1 - r.val) =
      slotSum R regs (r.val + 1) (R - 1 - r.val) :=
    slotSum_eq_of_eq (r.val + 1) (R - 1 - r.val) fun j hj _ => by
      simp [slotSet, show j ≠ r from fun he => by subst he; omega]
  rw [hL, hTail, show slotSet regs r (regs r ⁀' b) r = regs r ⁀' b by simp [slotSet], hr.lh_seqCons]
  ac_rfl

private theorem totLen_slotSet_le {R : Nat} {regs : Fin R → V} {r : Fin R} {w : V}
    (hw : lh w ≤ lh (regs r)) :
    totLen (slotSet regs r w) ≤ totLen regs := by
  rw [totLen_split_slot _ r, totLen_split_slot regs r]
  have hL : slotSum R (slotSet regs r w) 0 r.val = slotSum R regs 0 r.val :=
    slotSum_eq_of_eq 0 r.val fun j _ hj => by simp [slotSet, show j ≠ r from fun he => by subst he; omega]
  have hTail : slotSum R (slotSet regs r w) (r.val + 1) (R - 1 - r.val) =
      slotSum R regs (r.val + 1) (R - 1 - r.val) :=
    slotSum_eq_of_eq (r.val + 1) (R - 1 - r.val) fun j hj _ => by
      simp [slotSet, show j ≠ r from fun he => by subst he; omega]
  rw [hL, hTail, show slotSet regs r w r = w by simp [slotSet]]
  exact add_le_add_right (add_le_add_left hw _) _

/-- Standard binary-word decomposition into either empty (`0`) or `w' ⁀' b` with `b ∈ {0, 1}`. -/
theorem word_zero_or_snoc {w : V} (hw : Word w) :
    w = 0 ∨ ∃ w' b : V, Word w' ∧ (b = 0 ∨ b = 1) ∧ w = w' ⁀' b := by
  rcases zero_or_succ (lh w) with h0 | ⟨m, hm⟩
  · left; have := sliceWord_self hw.1; rw [h0, sliceWord_zero] at this; exact this.symm
  · right
    have hmle : 0 + m ≤ lh w := by rw [zero_add, hm]; exact le_of_lt (lt_add_one m)
    refine ⟨sliceWord w 0 m, znth w m, sliceWord_word hw hmle, ?_, ?_⟩
    · have hlt : znth w m < 2 := hw.2 m (by rw [hm]; exact lt_add_one m)
      rcases zero_or_succ (znth w m) with h0 | ⟨k, hk⟩
      · exact Or.inl h0
      · rcases zero_or_succ k with rfl | ⟨j, rfl⟩
        · exact Or.inr (by simpa using hk)
        · exfalso; rw [hk] at hlt
          exact not_le_of_gt hlt (by
            rw [show (2 : V) = 0 + 1 + 1 by norm_num]
            exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j) 1) 1)
    · have := sliceWord_self hw.1
      rw [hm, sliceWord_succ, zero_add] at this
      exact this.symm

private theorem oRepSeq_len (n : Nat) (B : OBlock 1) : (oRepSeq n B).len = n * B.len := by
  induction n with
  | zero => simp [oRepSeq]
  | succ n ih => simp [oRepSeq, OBlock.seq, ih, Nat.succ_mul, Nat.add_comm]

private theorem slot_10_bound {R : Nat} (regs regs' : Fin R → V) (r : Fin R) {d : V}
    (h1 : totLen regs' ≤ totLen regs + d) (hd : d ≤ 4)
    (hEq : ∀ j : Fin R, r.val + 1 ≤ j.val → regs' j = regs j) :
    (slotSum R regs 0 R + 2 * (R : V)) +
      (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) + 2 +
      (4 * slotSum R regs' (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) +
      (slotSum R regs' 0 R + 2 * (R : V)) ≤ 10 * totLen regs + 10 * (R : V) + 6 := by
  have hS2 : slotSum R regs (r.val + 1) (R - 1 - r.val) ≤ totLen regs := slotSum_le_totLen regs (by omega)
  have hS3 : slotSum R regs' (r.val + 1) (R - 1 - r.val) = slotSum R regs (r.val + 1) (R - 1 - r.val) :=
    slotSum_eq_of_eq (r.val + 1) (R - 1 - r.val) fun j hj _ => hEq j hj
  have hRle : ((R - 1 - r.val : Nat) : V) ≤ (R : V) := Nat.cast_le.mpr (by omega)
  have h10T : totLen regs + 4 * slotSum R regs (r.val + 1) (R - 1 - r.val) +
      4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + totLen regs' ≤ 10 * totLen regs + d := by
    have h8 := add_le_add (Arithmetic.mul_le_mul_left (a := (4 : V)) hS2)
      (Arithmetic.mul_le_mul_left (a := (4 : V)) hS2)
    have h10 : (10 : V) = 1 + 4 + 4 + 1 := by norm_num
    rw [h10, add_mul, add_mul, add_mul, one_mul]
    calc totLen regs + 4 * slotSum R regs (r.val + 1) (R - 1 - r.val) +
          4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + totLen regs'
        = totLen regs + (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) +
            4 * slotSum R regs (r.val + 1) (R - 1 - r.val)) + totLen regs' := by ac_rfl
      _ ≤ totLen regs + (4 * totLen regs + 4 * totLen regs) + (totLen regs + d) :=
          add_le_add (add_le_add_right h8 _) h1
      _ = totLen regs + 4 * totLen regs + 4 * totLen regs + totLen regs + d := by ac_rfl
  have h10R : 2 * (R : V) + 3 * ((R - 1 - r.val : Nat) : V) +
      3 * ((R - 1 - r.val : Nat) : V) + 2 * (R : V) ≤ 10 * (R : V) := by
    have h6 := add_le_add (Arithmetic.mul_le_mul_left (a := (3 : V)) hRle)
      (Arithmetic.mul_le_mul_left (a := (3 : V)) hRle)
    have h10 : (10 : V) = 2 + 3 + 3 + 2 := by norm_num
    rw [h10, add_mul, add_mul, add_mul]
    calc 2 * (R : V) + 3 * ((R - 1 - r.val : Nat) : V) +
          3 * ((R - 1 - r.val : Nat) : V) + 2 * (R : V)
        = 2 * (R : V) + (3 * ((R - 1 - r.val : Nat) : V) +
            3 * ((R - 1 - r.val : Nat) : V)) + 2 * (R : V) := by ac_rfl
      _ ≤ 2 * (R : V) + (3 * (R : V) + 3 * (R : V)) + 2 * (R : V) :=
          add_le_add_left (add_le_add_right h6 _) _
      _ = 2 * (R : V) + 3 * (R : V) + 3 * (R : V) + 2 * (R : V) := by ac_rfl
  have hd6 : 2 + d ≤ 6 := by
    calc 2 + d ≤ 2 + 4 := add_le_add_right hd 2
      _ = 6 := by norm_num
  change (totLen regs + 2 * (R : V)) +
      (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) + 2 +
      (4 * slotSum R regs' (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) +
      (totLen regs' + 2 * (R : V)) ≤ 10 * totLen regs + 10 * (R : V) + 6
  rw [hS3]
  calc (totLen regs + 2 * (R : V)) +
        (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) + 2 +
        (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) +
        (totLen regs' + 2 * (R : V))
      = (totLen regs + 4 * slotSum R regs (r.val + 1) (R - 1 - r.val) +
          4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + totLen regs') +
        (2 * (R : V) + 3 * ((R - 1 - r.val : Nat) : V) +
          3 * ((R - 1 - r.val : Nat) : V) + 2 * (R : V)) + 2 := by ac_rfl
    _ ≤ (10 * totLen regs + d) + 10 * (R : V) + 2 := add_le_add_left (add_le_add h10T h10R) 2
    _ = 10 * totLen regs + 10 * (R : V) + (2 + d) := by ac_rfl
    _ ≤ 10 * totLen regs + 10 * (R : V) + 6 := add_le_add_right hd6 _

private theorem repSkipRight_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n i : Nat) (hn : i + n ≤ R)
    (hInst : OInstalled (oRepSeq n skipRight1) p base exits)
    (param wl : V) (regs : Fin R → V) (tail qt tr : V)
    (hW : AllWords regs) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (oEntry (oRepSeq n skipRight1) base exits : V)
        (pack (leftSlots R regs wl i) 0 (encodeSlotsFrom R regs tail i)) qt, tr⟫
      (slotSum R regs i n + 2 * (n : V)) =
      ⟪pack (exits 0 : V)
        (pack (leftSlots R regs wl (i + n)) 0 (encodeSlotsFrom R regs tail (i + n))) qt, tr⟫ := by
  induction n generalizing base i with
  | zero =>
    simp [oRepSeq, oEntry, slotSum, runOracle_zero]
  | succ n ih =>
    have hiR : i < R := by omega
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) skipRight1) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, skipRight1, OBlock.atom]) _ _
    rw [hePos]
    have hSum : slotSum R regs i (n + 1) + 2 * ((n + 1 : Nat) : V) =
        (lh (regs ⟨i, hiR⟩) + 2) + (slotSum R regs (i + 1) n + 2 * (n : V)) := by
      simp only [slotSum, hiR, ↓reduceDIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      ac_rfl
    rw [hSum, runOracle_add]
    have hEnc : encodeSlotsFrom R regs tail i =
        encodeSyms (regs ⟨i, hiR⟩) (0 ∷ encodeSlotsFrom R regs tail (i + 1)) := by
      rw [encodeSlotsFrom]; simp only [hiR, ↓reduceDIte]
    rw [hEnc]
    have hs1 := skipRight1_execV hO h1 param (leftSlots R regs wl i) (regs ⟨i, hiR⟩)
      (encodeSlotsFrom R regs tail (i + 1)) qt tr (hW ⟨i, hiR⟩) hqH
    simp only [oExits1_0] at hs1
    rw [hs1]
    have hLeft : revSyms (regs ⟨i, hiR⟩) (0 ∷ leftSlots R regs wl i) = leftSlots R regs wl (i + 1) := by
      simp [leftSlots, hiR]
    rw [hLeft]
    simpa [show i + 1 + n = i + (n + 1) by omega] using ih (i + 1) (by omega) h2

private theorem repSkipLeft_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n i : Nat) (hn : i + n ≤ R)
    (hInst : OInstalled (oRepSeq n skipLeft1) p base exits)
    (param wl : V) (regs : Fin R → V) (tail qt tr : V)
    (hW : AllWords regs) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (oEntry (oRepSeq n skipLeft1) base exits : V)
        (pack (leftSlots R regs wl (i + n)) 0 (encodeSlotsFrom R regs tail (i + n))) qt, tr⟫
      (slotSum R regs i n + 2 * (n : V)) =
      ⟪pack (exits 0 : V)
        (pack (leftSlots R regs wl i) 0 (encodeSlotsFrom R regs tail i)) qt, tr⟫ := by
  induction n generalizing base i with
  | zero =>
    simp [oRepSeq, oEntry, slotSum, runOracle_zero]
  | succ n ih =>
    have hlast : i + n < R := by omega
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) skipLeft1) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, skipLeft1, OBlock.atom]) _ _
    rw [hePos]
    have hSplit : slotSum R regs i (n + 1) = slotSum R regs i n + lh (regs ⟨i + n, hlast⟩) := by
      have := slotSum_add R regs i n 1
      simpa [slotSum, hlast] using this
    have hSum : slotSum R regs i (n + 1) + 2 * ((n + 1 : Nat) : V) =
        (lh (regs ⟨i + n, hlast⟩) + 2) + (slotSum R regs i n + 2 * (n : V)) := by
      rw [hSplit]; simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ac_rfl
    rw [hSum, runOracle_add]
    have hL : leftSlots R regs wl (i + (n + 1)) =
        revSyms (regs ⟨i + n, hlast⟩) (0 ∷ leftSlots R regs wl (i + n)) := by
      rw [show i + (n + 1) = (i + n) + 1 by omega, leftSlots]; simp only [hlast, ↓reduceDIte]
    rw [hL]
    have hs1 := skipLeft1_execV hO h1 param (leftSlots R regs wl (i + n)) (regs ⟨i + n, hlast⟩)
      (encodeSlotsFrom R regs tail (i + (n + 1))) qt tr (hW ⟨i + n, hlast⟩) hqH
    simp only [oExits1_0] at hs1
    rw [hs1]
    have hEnc : encodeSyms (regs ⟨i + n, hlast⟩) (0 ∷ encodeSlotsFrom R regs tail (i + (n + 1))) =
        encodeSlotsFrom R regs tail (i + n) := by
      conv_rhs => rw [encodeSlotsFrom]
      simp only [hlast, ↓reduceDIte, show i + n + 1 = i + (n + 1) by omega]
    rw [hEnc]
    exact ih i (by omega) h2

end WProgEvalV

section WProgPeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem encodeSlotsQFrom_snoc {R : Nat} (regs : Fin R → V) (ql : V) (i n : Nat)
    (hlast : i + n < R) :
    encodeSlotsQFrom R regs (encodeSyms (regs ⟨i + n, hlast⟩) (0 ∷ ql)) i n =
      encodeSlotsQFrom R regs ql i (n + 1) := by
  induction n generalizing i with
  | zero =>
    have hi : i < R := by omega
    simp only [encodeSlotsQFrom, hi, ↓reduceDIte]
    rfl
  | succ m ihm =>
    have hi : i < R := by omega
    have hlm : (i + 1) + m < R := by omega
    conv_lhs => rw [encodeSlotsQFrom]
    conv_rhs => rw [encodeSlotsQFrom]
    simp only [hi, ↓reduceDIte]
    rw [show (⟨i + (m + 1), hlast⟩ : Fin R) = ⟨(i + 1) + m, hlm⟩ from Fin.ext (by dsimp; omega)]
    rw [ihm (i + 1) hlm]

private theorem repShiftToQ_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n i : Nat) (hn : i + n ≤ R)
    (hInst : OInstalled (oRepSeq n shiftSlotToQ1) p base exits)
    (param wl : V) (regs : Fin R → V) (tailW ql qr tr : V)
    (hW : AllWords regs) (htW : AllBlank tailW) (hqr : AllBlank qr) :
    ∃ tailW' qr' : V, AllBlank tailW' ∧ AllBlank qr' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (oEntry (oRepSeq n shiftSlotToQ1) base exits : V)
          (pack (leftSlots R regs wl (i + n)) 0 tailW) (pack ql 0 qr), tr⟫
        (4 * slotSum R regs i n + 3 * (n : V)) =
        ⟪pack (exits 0 : V)
          (pack (leftSlots R regs wl i) 0 tailW')
          (pack (encodeSlotsQFrom R regs ql i n) 0 qr'), tr⟫ := by
  tm_fast_pa V
  induction n generalizing base i tailW ql qr with
  | zero =>
    exact ⟨tailW, qr, htW, hqr, by simp [oRepSeq, oEntry, slotSum, encodeSlotsQFrom, runOracle_zero]⟩
  | succ n ih =>
    have hlast : i + n < R := by omega
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) shiftSlotToQ1) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, shiftSlotToQ1, OBlock.atom]) _ _
    have hSplit : slotSum R regs i (n + 1) = slotSum R regs i n + lh (regs ⟨i + n, hlast⟩) := by
      have := slotSum_add R regs i n 1
      simpa [slotSum, hlast] using this
    have hSum : 4 * slotSum R regs i (n + 1) + 3 * ((n + 1 : Nat) : V) =
        (4 * lh (regs ⟨i + n, hlast⟩) + 3) + (4 * slotSum R regs i n + 3 * (n : V)) := by
      rw [hSplit, mul_add]; simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ac_rfl
    have hL : leftSlots R regs wl (i + (n + 1)) =
        revSyms (regs ⟨i + n, hlast⟩) (0 ∷ leftSlots R regs wl (i + n)) := by
      rw [show i + (n + 1) = (i + n) + 1 by omega, leftSlots]; simp only [hlast, ↓reduceDIte]
    obtain ⟨t1, q1, ht1, hq1, hs1⟩ := shiftSlotToQ1_execV hO h1 param
      (leftSlots R regs wl (i + n)) (regs ⟨i + n, hlast⟩) tailW ql qr tr (hW ⟨i + n, hlast⟩) htW hqr
    simp only [oExits1_0] at hs1
    obtain ⟨t2, q2, ht2, hq2, hs2⟩ := ih i (by omega) h2 t1
      (encodeSyms (regs ⟨i + n, hlast⟩) (0 ∷ ql)) q1 ht1 hq1
    refine ⟨t2, q2, ht2, hq2, ?_⟩
    rw [hePos, hSum, runOracle_add, hL, hs1, hs2, encodeSlotsQFrom_snoc regs ql i n hlast]

private theorem repRestoreFromQ_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n i : Nat) (hn : i + n ≤ R)
    (hInst : OInstalled (oRepSeq n restoreSlotFromQ1) p base exits)
    (param wl : V) (regs : Fin R → V) (tailW ql qr tr : V)
    (hW : AllWords regs) (htW : AllBlank tailW) (hqr : AllBlank qr) :
    ∃ tailW' qr' : V, AllBlank tailW' ∧ AllBlank qr' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (oEntry (oRepSeq n restoreSlotFromQ1) base exits : V)
          (pack (leftSlots R regs wl i) 0 tailW)
          (pack (encodeSlotsQFrom R regs ql i n) 0 qr), tr⟫
        (4 * slotSum R regs i n + 3 * (n : V)) =
        ⟪pack (exits 0 : V)
          (pack (leftSlots R regs wl (i + n)) 0 tailW') (pack ql 0 qr'), tr⟫ := by
  tm_fast_pa V
  induction n generalizing base i tailW qr with
  | zero =>
    exact ⟨tailW, qr, htW, hqr, by simp [oRepSeq, oEntry, slotSum, encodeSlotsQFrom, runOracle_zero]⟩
  | succ n ih =>
    have hiR : i < R := by omega
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) restoreSlotFromQ1) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, restoreSlotFromQ1, OBlock.atom]) _ _
    have hSum : 4 * slotSum R regs i (n + 1) + 3 * ((n + 1 : Nat) : V) =
        (4 * lh (regs ⟨i, hiR⟩) + 3) + (4 * slotSum R regs (i + 1) n + 3 * (n : V)) := by
      simp only [slotSum, hiR, ↓reduceDIte, mul_add, Nat.cast_add, Nat.cast_one, mul_one]; ac_rfl
    obtain ⟨t1, q1, ht1, hq1, hs1⟩ := restoreSlotFromQ1_execV hO h1 param
      (leftSlots R regs wl i) (regs ⟨i, hiR⟩) tailW
      (encodeSlotsQFrom R regs ql (i + 1) n) qr tr (hW ⟨i, hiR⟩) htW hqr
    simp only [oExits1_0] at hs1
    have hLeft : revSyms (regs ⟨i, hiR⟩) (0 ∷ leftSlots R regs wl i) = leftSlots R regs wl (i + 1) := by
      simp [leftSlots, hiR]
    obtain ⟨t2, q2, ht2, hq2, hs2⟩ := ih (i + 1) (by omega) h2 t1 q1 ht1 hq1
    refine ⟨t2, q2, ht2, hq2, ?_⟩
    rw [hePos, hSum, runOracle_add]
    simp only [encodeSlotsQFrom, hiR, ↓reduceDIte]
    rw [hs1, hLeft]
    simpa [show i + 1 + n = i + (n + 1) by omega] using hs2

/-- Canonical work+query tape state for `WProg R` at control state `q` with register words `regs`. -/
noncomputable def WState {R : Nat} (q : V) (regs : Fin R → V) (wl tailW ql qr tr : V) : V :=
  ⟪pack q (pack wl 0 (encodeSlotsFrom R regs tailW 0)) (pack ql 0 qr), tr⟫

/-- Exact execution of `pushBlock R r b` in `Peano`: appends bit `b` to `regs r` while preserving
all other registers and blank tape margins, in `≤ 10 * totLen regs + 10 * R + 6` transitions. -/
theorem pushBlock_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (r : Fin R) (b : Bool)
    (hInst : OInstalled (pushBlock R r b) p base exits)
    (param : V) (regs : Fin R → V) (wl tailW ql qr tr : V)
    (hW : AllWords regs) (hB : AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr) :
    ∃ tailW' qr' dt : V, AllBlank tailW' ∧ AllBlank qr' ∧
      1 ≤ dt ∧ dt ≤ 10 * totLen regs + 10 * (R : V) + 6 ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        (WState (base : V) regs wl tailW ql qr tr) dt =
        WState (exits 0 : V) (slotSet regs r (regs r ⁀' (if b then 1 else 0))) wl tailW' ql qr' tr := by
  tm_fast_pa V
  let bV : V := if b then 1 else 0
  let regs' : Fin R → V := slotSet regs r (regs r ⁀' bV)
  have hW' : AllWords regs' := allWords_slotSet hW ((hW r).append (by cases b <;> simp [bV]))
  have hSR := hInst.seq_left (Or.inl (by decide))
  have h1 := hInst.seq_right
  have hSh := h1.seq_left (Or.inl (by decide))
  have h2 := h1.seq_right
  have hWr := h2.seq_left (Or.inl (by decide))
  have h3 := h2.seq_right
  have hMv := h3.seq_left (Or.inl (by decide))
  have h4 := h3.seq_right
  have hRe := h4.seq_left (Or.inl (by decide))
  have hSL := h4.seq_right
  have hEntry0 : oEntry (oRepSeq R skipRight1) base
      (oExits1 (oEntry ((oRepSeq (R - 1 - r.val) shiftSlotToQ1).seq
        ((OBlock.atom (if b then 5 else 4)).seq ((OBlock.atom 2).seq
          ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)))))
        (base + (oRepSeq R skipRight1).len) exits)) = base :=
    oEntry_pos (by rw [oRepSeq_len, show skipRight1.len = 2 from rfl]; have := r.isLt; omega) _ _
  have hRun1 := repSkipRight_execV hO R 0 (by omega) hSR param wl regs tailW (pack ql 0 qr) tr hW (by simp)
  rw [hEntry0, zero_add] at hRun1
  have hEncR : encodeSlotsFrom R regs tailW R = tailW := by rw [encodeSlotsFrom]; simp
  rw [hEncR] at hRun1
  obtain ⟨t1, q1, ht1, hq1, hRun2⟩ := repShiftToQ_execV hO (R - 1 - r.val) (r.val + 1) (by omega)
    hSh param wl regs tailW ql qr tr hW hB.2.1 hB.2.2.2
  rw [show r.val + 1 + (R - 1 - r.val) = R by omega] at hRun2
  have hStepWr : stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (oEntry ((OBlock.atom (if b then 5 else 4)).seq ((OBlock.atom 2).seq
        ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len) exits : V)
        (pack (leftSlots R regs wl (r.val + 1)) 0 t1)
        (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1), tr⟫ =
      ⟪pack (oEntry ((OBlock.atom 2).seq
          ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1) exits : V)
        (pack (leftSlots R regs wl (r.val + 1)) (bV + 1) t1)
        (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1), tr⟫ := by
    have hop : 1 ≤ (if b then 5 else 4) ∧ (if b then 5 else 4) ≤ 10 := by cases b <;> simp
    have hs := installed_atom_step (OVal := OVal) hop hWr param
      (pack (leftSlots R regs wl (r.val + 1)) 0 t1)
      (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr (by simp) (by simp)
    have he1 : oEntry ((OBlock.atom (if b then 5 else 4)).seq ((OBlock.atom 2).seq
        ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len) exits =
        base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len :=
      oEntry_pos (by simp [OBlock.seq, OBlock.atom]) _ _
    rw [he1]; simp only [oExits1_0] at hs; rw [hs]
    cases b <;> simp [bV, tm_ord_op4, tm_ord_op5, OBlock.atom, one_add_one_eq_two]
  have hStepMv : stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (oEntry ((OBlock.atom 2).seq
          ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1) exits : V)
        (pack (leftSlots R regs wl (r.val + 1)) (bV + 1) t1)
        (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1), tr⟫ =
      ⟪pack (oEntry ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 + 1) exits : V)
        (pack (leftSlots R regs' wl (r.val + 1)) 0 (sndIdx t1))
        (pack (encodeSlotsQFrom R regs' ql (r.val + 1) (R - 1 - r.val)) 0 q1), tr⟫ := by
    have hb3 : bV + 1 < 3 := by
      cases b
      · simp [bV]
      · dsimp only [bV]; simp only [↓reduceIte, one_add_one_eq_two]; norm_num
    have hs := installed_atom_step (OVal := OVal) (by omega) hMv param
      (pack (leftSlots R regs wl (r.val + 1)) (bV + 1) t1)
      (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr
      (by simpa using hb3) (by simp)
    have he2 : oEntry ((OBlock.atom 2).seq
        ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)))
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1) exits =
        base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 :=
      oEntry_pos (by simp [OBlock.seq, OBlock.atom]) _ _
    rw [he2]; simp only [oExits1_0, Nat.cast_ofNat, OBlock.atom] at hs; rw [hs, tm_ord_op2, allBlank_fst ht1]
    have hL' : (bV + 1) ∷ leftSlots R regs wl (r.val + 1) = leftSlots R regs' wl (r.val + 1) := by
      simp only [leftSlots, r.isLt, ↓reduceDIte]
      have hpre : leftSlots R regs wl r.val = leftSlots R regs' wl r.val :=
        leftSlots_eq_of_eq wl r.val fun j hj => by
          simp [regs', slotSet, show j ≠ r from fun he => by subst he; omega]
      have hset : regs' ⟨r.val, r.isLt⟩ = regs r ⁀' bV := by simp [regs', slotSet]
      rw [hpre, hset, revSyms_seqCons (hW r).1]
    have hQ' : encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val) =
        encodeSlotsQFrom R regs' ql (r.val + 1) (R - 1 - r.val) :=
      encodeSlotsQFrom_eq_of_eq ql (r.val + 1) (R - 1 - r.val) fun j hj _ => by
        simp [regs', slotSet, show j ≠ r from fun he => by subst he; omega]
    rw [hL', hQ']
  obtain ⟨t2, q2, ht2, hq2, hRun3⟩ := repRestoreFromQ_execV hO (R - 1 - r.val) (r.val + 1) (by omega)
    hRe param wl regs' (sndIdx t1) ql q1 tr hW' (allBlank_snd ht1) hq1
  rw [show r.val + 1 + (R - 1 - r.val) = R by omega] at hRun3
  have hRun4 := repSkipLeft_execV hO R 0 (by omega) hSL param wl regs' t2 (pack ql 0 q2) tr hW' (by simp)
  rw [zero_add, show encodeSlotsFrom R regs' t2 R = t2 by rw [encodeSlotsFrom]; simp] at hRun4
  have heRe : oEntry ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
      (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 + 1) exits =
      oEntry (oRepSeq (R - 1 - r.val) restoreSlotFromQ1)
        (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 + 1)
        (oExits1 (oEntry (oRepSeq R skipLeft1)
          (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 + 1 +
            (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).len) exits)) := by
    by_cases h0 : (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).len = 0 <;> simp [oEntry, OBlock.seq, h0]
  have heSh : oEntry ((oRepSeq (R - 1 - r.val) shiftSlotToQ1).seq
      ((OBlock.atom (if b then 5 else 4)).seq ((OBlock.atom 2).seq
        ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)))))
      (base + (oRepSeq R skipRight1).len) exits =
      oEntry (oRepSeq (R - 1 - r.val) shiftSlotToQ1) (base + (oRepSeq R skipRight1).len)
        (oExits1 (oEntry ((OBlock.atom (if b then 5 else 4)).seq ((OBlock.atom 2).seq
          ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))))
          (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len) exits)) := by
    by_cases h0 : (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len = 0 <;> simp [oEntry, OBlock.seq, h0]
  let d1 := slotSum R regs 0 R + 2 * (R : V)
  let d2 := 4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)
  let d3 := 4 * slotSum R regs' (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)
  let d4 := slotSum R regs' 0 R + 2 * (R : V)
  refine ⟨t2, q2, d1 + d2 + 2 + d3 + d4, ht2, hq2,
    le_trans (by norm_num : (1 : V) ≤ 2) (le_trans le_add_self (le_trans le_self_add le_self_add)), ?_, ?_⟩
  · exact slot_10_bound regs regs' r (by rw [totLen_slotSet_snoc (hW r).1]) (by norm_num)
      fun j hj => by simp [regs', slotSet, show j ≠ r from fun he => by subst he; omega]
  · unfold WState
    rw [runOracle_add (u := d1 + d2 + 2 + d3), runOracle_add (u := d1 + d2 + 2),
      runOracle_add (u := d1 + d2), runOracle_add (u := d1)]
    dsimp only [d1, d2, d3, d4]
    simp only [oExits1_0, OBlock.atom_len] at hRun1 hRun2 hRun3 hRun4
    rw [show leftSlots R regs wl 0 = wl from rfl] at hRun1
    rw [show leftSlots R regs' wl 0 = wl from rfl] at hRun4
    rw [hRun1, heSh, hRun2, runOracle_two, hStepWr, hStepMv, heRe, hRun3, hRun4]

private theorem comp_const_fin1 {k : Nat} (exits : Fin k → Nat) (i : Fin k) :
    exits ∘ (fun _ : Fin 1 => i) = oExits1 (exits i) :=
  funext fun _ => rfl

/-- Exact execution of `popHeadBlock R r` in `Peano`: branches to `exits 0` if `regs r = 0`,
`exits 1` with last bit `0` popped if `regs r = w' ⁀' 0`, or `exits 2` with last bit `1` popped
if `regs r = w' ⁀' 1`, in `≤ 10 * totLen regs + 10 * R + 6` transitions. -/
theorem popHeadBlock_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 3 → Nat} (r : Fin R)
    (hInst : OInstalled (popHeadBlock R r) p base exits)
    (param : V) (regs : Fin R → V) (wl tailW ql qr tr : V)
    (hW : AllWords regs) (hB : AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr) :
    (regs r = 0 → ∃ tailW' qr' dt : V, AllBlank tailW' ∧ AllBlank qr' ∧
      1 ≤ dt ∧ dt ≤ 10 * totLen regs + 10 * (R : V) + 6 ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        (WState (base : V) regs wl tailW ql qr tr) dt =
        WState (exits 0 : V) regs wl tailW' ql qr' tr) ∧
    (∀ w' b : V, Word w' → (b = 0 ∨ b = 1) → regs r = w' ⁀' b →
      ∃ tailW' qr' dt : V, AllBlank tailW' ∧ AllBlank qr' ∧
        1 ≤ dt ∧ dt ≤ 10 * totLen regs + 10 * (R : V) + 6 ∧
        runOracle OVal hO param ((Encodable.encode p : Nat) : V)
          (WState (base : V) regs wl tailW ql qr tr) dt =
          WState (if b = 0 then (exits 1 : V) else (exits 2 : V))
            (slotSet regs r w') wl tailW' ql qr' tr) := by
  tm_fast_pa V
  let restoreTail : OBlock 1 := (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1)
  let bBr : OBlock 3 := (OBlock.branchW 2 3 3).seq3
    (restoreTail.retarget (fun _ => ⟨0, by decide⟩))
    (restoreTail.retarget (fun _ => ⟨1, by decide⟩))
    (restoreTail.retarget (fun _ => ⟨2, by decide⟩))
  let bMv : OBlock 3 := (OBlock.atom 1).seq bBr
  let bSh : OBlock 3 := (oRepSeq (R - 1 - r.val) shiftSlotToQ1).seq bMv
  have hSR := hInst.seq_left (Or.inl (by decide))
  have h1 := hInst.seq_right
  have hSh := h1.seq_left (Or.inl (by decide))
  have h2 := h1.seq_right
  have hMv := h2.seq_left (Or.inl (by decide))
  have h3 := h2.seq_right
  obtain ⟨hBr, hC0, hC1, hC2⟩ := h3.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have hEntry0 : oEntry (oRepSeq R skipRight1) base
      (oExits1 (oEntry bSh (base + (oRepSeq R skipRight1).len) exits)) = base :=
    oEntry_pos (by rw [oRepSeq_len, show skipRight1.len = 2 from rfl]; have := r.isLt; omega) _ _
  have hRun1 := repSkipRight_execV hO R 0 (by omega) hSR param wl regs tailW (pack ql 0 qr) tr hW (by simp)
  rw [hEntry0, zero_add, show encodeSlotsFrom R regs tailW R = tailW by rw [encodeSlotsFrom]; simp] at hRun1
  obtain ⟨t1, q1, ht1, hq1, hRun2⟩ := repShiftToQ_execV hO (R - 1 - r.val) (r.val + 1) (by omega)
    hSh param wl regs tailW ql qr tr hW hB.2.1 hB.2.2.2
  rw [show r.val + 1 + (R - 1 - r.val) = R by omega] at hRun2
  have heSh : oEntry bSh (base + (oRepSeq R skipRight1).len) exits =
      oEntry (oRepSeq (R - 1 - r.val) shiftSlotToQ1) (base + (oRepSeq R skipRight1).len)
        (oExits1 (oEntry bMv
          (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len) exits)) := by
    by_cases h0 : (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len = 0 <;> simp [bSh, oEntry, OBlock.seq, h0]
  have heMv : oEntry bMv
      (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len) exits =
      base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len :=
    oEntry_pos (by simp [bMv, OBlock.seq, OBlock.atom]) _ _
  have hStepMv := installed_atom_step (OVal := OVal) (by omega) hMv param
    (pack (leftSlots R regs wl (r.val + 1)) 0 t1)
    (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_one, OBlock.atom_len] at hStepMv
  have hRetPos : 0 < restoreTail.len := by
    have : 0 < (oRepSeq R skipLeft1).len := by
      rw [oRepSeq_len, show skipLeft1.len = 2 from rfl]; have := r.isLt; omega
    simp only [restoreTail, OBlock.seq]; omega
  have heBr : oEntry bBr
      (base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1) exits =
      base + (oRepSeq R skipRight1).len + (oRepSeq (R - 1 - r.val) shiftSlotToQ1).len + 1 :=
    oEntry_pos (by simp [bBr, OBlock.seq3, OBlock.branchW]) _ _
  dsimp only [bBr, restoreTail] at heBr
  dsimp only [bSh, bMv, bBr, restoreTail] at heSh heMv
  simp only [OBlock.atom_len] at hBr hC0 hC1 hC2
  have hRunRestore : ∀ (regs' : Fin R → V) (bPos : Nat) (eOut : Nat)
      (hTail : OInstalled ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
        p bPos (oExits1 eOut))
      (tIn : V), AllWords regs' → AllBlank tIn →
      (∀ j : Fin R, r.val + 1 ≤ j.val → regs' j = regs j) →
      ∃ tOut qOut : V, AllBlank tOut ∧ AllBlank qOut ∧
        runOracle OVal hO param ((Encodable.encode p : Nat) : V)
          ⟪pack (oEntry ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
              bPos (oExits1 eOut) : V)
            (pack (leftSlots R regs' wl (r.val + 1)) 0 tIn)
            (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1), tr⟫
          ((4 * slotSum R regs' (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) +
            (slotSum R regs' 0 R + 2 * (R : V))) =
          WState (eOut : V) regs' wl tOut ql qOut tr := by
    intro regs' bPos eOut hTail tIn hW' htIn hEqTail
    have hRe := hTail.seq_left (Or.inl (by decide))
    have hSL := hTail.seq_right
    obtain ⟨t2, q2, ht2, hq2, hr3⟩ := repRestoreFromQ_execV hO (R - 1 - r.val) (r.val + 1) (by omega)
      hRe param wl regs' tIn ql q1 tr hW' htIn hq1
    rw [show r.val + 1 + (R - 1 - r.val) = R by omega] at hr3
    have hr4 := repSkipLeft_execV hO R 0 (by omega) hSL param wl regs' t2 (pack ql 0 q2) tr hW' (by simp)
    rw [zero_add, show encodeSlotsFrom R regs' t2 R = t2 by rw [encodeSlotsFrom]; simp] at hr4
    have hQeq : encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val) =
        encodeSlotsQFrom R regs' ql (r.val + 1) (R - 1 - r.val) :=
      encodeSlotsQFrom_eq_of_eq ql (r.val + 1) (R - 1 - r.val) fun j hj _ => (hEqTail j hj).symm
    have heTail : oEntry ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
        bPos (oExits1 eOut) =
        oEntry (oRepSeq (R - 1 - r.val) restoreSlotFromQ1) bPos
          (oExits1 (oEntry (oRepSeq R skipLeft1)
            (bPos + (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).len) (oExits1 eOut))) := by
      by_cases h0 : (oRepSeq (R - 1 - r.val) restoreSlotFromQ1).len = 0 <;> simp [oEntry, OBlock.seq, h0]
    refine ⟨t2, q2, ht2, hq2, ?_⟩
    rw [runOracle_add, heTail, hQeq, hr3]
    simpa [WState, leftSlots, oExits1_0] using hr4
  have hBound : ∀ (regs' : Fin R → V), totLen regs' ≤ totLen regs →
      (∀ j : Fin R, r.val + 1 ≤ j.val → regs' j = regs j) →
      (slotSum R regs 0 R + 2 * (R : V)) +
        (4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) + 2 +
        ((4 * slotSum R regs' (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)) +
          (slotSum R regs' 0 R + 2 * (R : V))) ≤ 10 * totLen regs + 10 * (R : V) + 6 := by
    intro regs' hLe hEqTail
    rw [← add_assoc]
    exact slot_10_bound regs regs' r (d := 0) (by simpa using hLe) (by norm_num) hEqTail
  let d1 := slotSum R regs 0 R + 2 * (R : V)
  let d2 := 4 * slotSum R regs (r.val + 1) (R - 1 - r.val) + 3 * ((R - 1 - r.val : Nat) : V)
  simp only [oExits1_0] at hRun1 hRun2
  rw [show leftSlots R regs wl 0 = wl from rfl] at hRun1
  constructor
  · intro hr0
    have hL0 : leftSlots R regs wl (r.val + 1) = 0 ∷ leftSlots R regs wl r.val := by
      simp [leftSlots, r.isLt, hr0, revSyms]
    have hC0' : OInstalled ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
        p _ (oExits1 (exits 0)) := hC0.retarget
    obtain ⟨tOut, qOut, htOut, hqOut, hTailRun⟩ := hRunRestore regs _ (exits 0) hC0' t1 hW ht1 (fun _ _ => rfl)
    refine ⟨tOut, qOut, d1 + d2 + 2 + _, htOut, hqOut,
      le_trans (by norm_num : (1 : V) ≤ 2) (le_trans le_add_self le_self_add),
      hBound regs (le_refl _) (fun _ _ => rfl), ?_⟩
    unfold WState
    rw [runOracle_add (u := d1 + d2 + 2), runOracle_add (u := d1 + d2), runOracle_add (u := d1)]
    dsimp only [d1, d2]
    rw [hRun1, heSh, hRun2, runOracle_two, heMv, hStepMv, tm_ord_op1, hL0, fstIdx_adjoin, sndIdx_adjoin, heBr]
    have hbr0 := (installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
      (pack (leftSlots R regs wl r.val) 0 (0 ∷ t1))
      (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr
      (by simp) (by simp)).1 (by simp)
    simp only [oExits3_0, Nat.cast_ofNat] at hbr0
    rw [hbr0, tm_ord_op2, fstIdx_adjoin, sndIdx_adjoin, ← hL0, oEntry_retarget hRetPos, comp_const_fin1]
    simp only [OBlock.branchW_len] at hTailRun ⊢
    exact hTailRun
  · intro w' b hw' hb hEq
    let regs' := slotSet regs r w'
    have hW' : AllWords regs' := allWords_slotSet hW hw'
    have hLe : totLen regs' ≤ totLen regs :=
      totLen_slotSet_le (by rw [hEq, hw'.1.lh_seqCons]; exact le_self_add)
    have hEqTail : ∀ j : Fin R, r.val + 1 ≤ j.val → regs' j = regs j := fun j hj => by
      simp [regs', slotSet, show j ≠ r from fun he => by subst he; omega]
    have hLpre : leftSlots R regs wl (r.val + 1) = (b + 1) ∷ leftSlots R regs' wl (r.val + 1) := by
      simp only [leftSlots, r.isLt, ↓reduceDIte]
      have hp : leftSlots R regs wl r.val = leftSlots R regs' wl r.val :=
        leftSlots_eq_of_eq wl r.val fun j hj => by
          simp [regs', slotSet, show j ≠ r from fun he => by subst he; omega]
      have hset : regs' ⟨r.val, r.isLt⟩ = w' := by simp [regs', slotSet]
      rw [hp, hset, show regs ⟨r.val, r.isLt⟩ = w' ⁀' b from hEq, revSyms_seqCons hw'.1]
    rcases hb with rfl | rfl
    · simp only [↓reduceIte]
      have hC1' : OInstalled ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
          p _ (oExits1 (exits 1)) := hC1.retarget
      obtain ⟨tOut, qOut, htOut, hqOut, hTailRun⟩ :=
        hRunRestore regs' _ (exits 1) hC1' (0 ∷ t1) hW' (allBlank_adjoin ht1) hEqTail
      refine ⟨tOut, qOut, d1 + d2 + 2 + _, htOut, hqOut,
        le_trans (by norm_num : (1 : V) ≤ 2) (le_trans le_add_self le_self_add),
        hBound regs' hLe hEqTail, ?_⟩
      unfold WState
      rw [runOracle_add (u := d1 + d2 + 2), runOracle_add (u := d1 + d2), runOracle_add (u := d1)]
      dsimp only [d1, d2]
      rw [hRun1, heSh, hRun2, runOracle_two, heMv, hStepMv, tm_ord_op1, hLpre, zero_add,
        fstIdx_adjoin, sndIdx_adjoin, heBr]
      have hbr1 := (installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
        (pack (leftSlots R regs' wl (r.val + 1)) 1 (0 ∷ t1))
        (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr
        (by simp) (by simp)).2.1 (by simp)
      simp only [oExits3_1, Nat.cast_ofNat] at hbr1
      rw [hbr1, tm_ord_op3, oEntry_retarget hRetPos, comp_const_fin1]
      simp only [OBlock.branchW_len] at hTailRun ⊢
      exact hTailRun
    · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
      simp only [h10, ↓reduceIte]
      have hC2' : OInstalled ((oRepSeq (R - 1 - r.val) restoreSlotFromQ1).seq (oRepSeq R skipLeft1))
          p _ (oExits1 (exits 2)) := hC2.retarget
      obtain ⟨tOut, qOut, htOut, hqOut, hTailRun⟩ :=
        hRunRestore regs' _ (exits 2) hC2' (0 ∷ t1) hW' (allBlank_adjoin ht1) hEqTail
      refine ⟨tOut, qOut, d1 + d2 + 2 + _, htOut, hqOut,
        le_trans (by norm_num : (1 : V) ≤ 2) (le_trans le_add_self le_self_add),
        hBound regs' hLe hEqTail, ?_⟩
      unfold WState
      rw [runOracle_add (u := d1 + d2 + 2), runOracle_add (u := d1 + d2), runOracle_add (u := d1)]
      dsimp only [d1, d2]
      rw [hRun1, heSh, hRun2, runOracle_two, heMv, hStepMv, tm_ord_op1, hLpre, one_add_one_eq_two,
        fstIdx_adjoin, sndIdx_adjoin, heBr]
      have hbr2 := (installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
        (pack (leftSlots R regs' wl (r.val + 1)) 2 (0 ∷ t1))
        (pack (encodeSlotsQFrom R regs ql (r.val + 1) (R - 1 - r.val)) 0 q1) tr
        (by simp; norm_num) (by simp)).2.2 (by simp)
      simp only [oExits3_2, Nat.cast_ofNat] at hbr2
      rw [hbr2, tm_ord_op3, oEntry_retarget hRetPos, comp_const_fin1 exits ⟨2, by decide⟩]
      simp only [OBlock.branchW_len] at hTailRun ⊢
      exact hTailRun

/-- Exact execution of `querySlotBlock R r` in `Peano`: queries `OVal param (regs r)`, preserves
all registers, appends `regs r` to the query transcript, and branches to `exits 1` iff
`OVal param (regs r) = 1` (else `exits 0`) in `≤ 9 * totLen regs + 4 * R + 9` transitions. -/
theorem querySlotBlock_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 2 → Nat} (r : Fin R)
    (hInst : OInstalled (querySlotBlock R r) p base exits)
    (param : V) (regs : Fin R → V) (wl tailW ql qr tr : V)
    (hW : AllWords regs) (hB : AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr) :
    ∃ ql' qr' dt : V, AllBlank ql' ∧ AllBlank qr' ∧
      1 ≤ dt ∧ dt ≤ 9 * totLen regs + 4 * (R : V) + 9 ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        (WState (base : V) regs wl tailW ql qr tr) dt =
        WState (if OVal param (regs r) = 1 then (exits 1 : V) else (exits 0 : V))
          regs wl tailW ql' qr' (tr ⁀' regs r) := by
  tm_fast_pa V
  have hEncR : encodeSlotsFrom R regs tailW r.val =
      encodeSyms (regs r) (0 ∷ encodeSlotsFrom R regs tailW (r.val + 1)) := by
    rw [encodeSlotsFrom]; simp only [r.isLt, ↓reduceDIte]
  have hSR_le : lh (regs r) ≤ totLen regs := by
    have h1 := slotSum_le_totLen regs (i := r.val) (n := 1) (by omega)
    simpa [slotSum, r.isLt] using h1
  by_cases hr0 : r.val = 0
  · simp only [querySlotBlock, hr0, ↓reduceIte] at hInst
    obtain ⟨ql', qr', hql', hqr', hQrun⟩ := queryWord1_execV hO hInst param wl
      (regs r) (encodeSlotsFrom R regs tailW 1) ql qr tr (hW r) hB.2.2.1 hB.2.2.2
    have hDtLe : 7 * lh (regs r) + 9 ≤ 9 * totLen regs + 4 * (R : V) + 9 := by
      have h79 : 7 * lh (regs r) ≤ 9 * totLen regs :=
        (Arithmetic.mul_le_mul_left hSR_le).trans (Arithmetic.mul_le_mul_right (by norm_num))
      exact add_le_add_left (h79.trans le_self_add) 9
    have hEnc0 : encodeSlotsFrom R regs tailW 0 =
        encodeSyms (regs r) (0 ∷ encodeSlotsFrom R regs tailW 1) := by
      simpa [hr0] using hEncR
    refine ⟨ql', qr', 7 * lh (regs r) + 9, hql', hqr',
      le_trans (by norm_num : (1 : V) ≤ 9) le_add_self, hDtLe, ?_⟩
    unfold WState
    rw [hEnc0, hQrun, ← hEnc0]
  · simp only [querySlotBlock, hr0, ↓reduceIte] at hInst
    let bQ2 : OBlock 2 := queryWord1.seq2
      ((oRepSeq r.val skipLeft1).retarget (fun _ => ⟨0, by decide⟩))
      ((oRepSeq r.val skipLeft1).retarget (fun _ => ⟨1, by decide⟩))
    have hSLPos : 0 < (oRepSeq r.val skipLeft1).len := by
      rw [oRepSeq_len, show skipLeft1.len = 2 from rfl]; omega
    have hSR := hInst.seq_left (Or.inl (by decide))
    have hR1 := hInst.seq_right
    obtain ⟨hQ, hL0Raw, hL1Raw⟩ := hR1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hRun1 := repSkipRight_execV hO r.val 0 (by omega) hSR param wl regs tailW (pack ql 0 qr) tr hW (by simp)
    rw [zero_add] at hRun1
    have heQ : oEntry bQ2 (base + (oRepSeq r.val skipRight1).len) exits =
        base + (oRepSeq r.val skipRight1).len :=
      oEntry_pos (by simp [bQ2, OBlock.seq2, queryWord1, copyToQ, OBlock.seq, OBlock.atom_len]) _ _
    have he0 : oEntry ((oRepSeq r.val skipRight1).seq bQ2) base exits =
        oEntry (oRepSeq r.val skipRight1) base
          (oExits1 (oEntry bQ2 (base + (oRepSeq r.val skipRight1).len) exits)) := by
      by_cases h0 : (oRepSeq r.val skipRight1).len = 0 <;> simp [bQ2, oEntry, OBlock.seq, h0]
    have hePosQ : oEntry ((oRepSeq r.val skipRight1).seq bQ2) base exits = base :=
      oEntry_pos (by simp [bQ2, OBlock.seq, OBlock.seq2, queryWord1, copyToQ, OBlock.atom_len]) _ _
    obtain ⟨ql', qr', hql', hqr', hQrun⟩ := queryWord1_execV hO hQ param (leftSlots R regs wl r.val)
      (regs r) (encodeSlotsFrom R regs tailW (r.val + 1)) ql qr tr (hW r) hB.2.2.1 hB.2.2.2
    have hSPre : slotSum R regs 0 r.val ≤ totLen regs := slotSum_le_totLen regs (by omega)
    have hDtLe : (slotSum R regs 0 r.val + 2 * (r.val : V)) + (7 * lh (regs r) + 9) +
        (slotSum R regs 0 r.val + 2 * (r.val : V)) ≤ 9 * totLen regs + 4 * (R : V) + 9 := by
      have hrLe : (r.val : V) ≤ (R : V) := Nat.cast_le.mpr (Nat.le_of_lt r.isLt)
      have h9 : (9 : V) = 1 + 7 + 1 := by norm_num
      have h4 : (4 : V) = 2 + 2 := by norm_num
      calc (slotSum R regs 0 r.val + 2 * (r.val : V)) + (7 * lh (regs r) + 9) +
            (slotSum R regs 0 r.val + 2 * (r.val : V))
          = (slotSum R regs 0 r.val + 7 * lh (regs r) + slotSum R regs 0 r.val) +
            (2 * (r.val : V) + 2 * (r.val : V)) + 9 := by ac_rfl
        _ ≤ (totLen regs + 7 * totLen regs + totLen regs) + (2 * (R : V) + 2 * (R : V)) + 9 :=
            add_le_add_left (add_le_add
              (add_le_add (add_le_add hSPre (Arithmetic.mul_le_mul_left hSR_le)) hSPre)
              (add_le_add (Arithmetic.mul_le_mul_left hrLe) (Arithmetic.mul_le_mul_left hrLe))) 9
        _ = 9 * totLen regs + 4 * (R : V) + 9 := by rw [h9, h4, add_mul, add_mul, add_mul, one_mul]
    refine ⟨ql', qr', (slotSum R regs 0 r.val + 2 * (r.val : V)) + (7 * lh (regs r) + 9) +
      (slotSum R regs 0 r.val + 2 * (r.val : V)), hql', hqr',
      le_trans (by norm_num : (1 : V) ≤ 9) (le_trans le_add_self (le_trans le_add_self le_self_add)),
      hDtLe, ?_⟩
    unfold WState
    rw [runOracle_add (u := (slotSum R regs 0 r.val + 2 * (r.val : V)) + (7 * lh (regs r) + 9)),
      runOracle_add (u := slotSum R regs 0 r.val + 2 * (r.val : V)),
      ← hePosQ, he0]
    simp only [leftSlots, oExits1_0] at hRun1
    rw [hRun1, heQ, hEncR, hQrun, ← hEncR]
    by_cases hAns : OVal param (regs r) = 1
    · simp only [hAns, ↓reduceIte, oExits2_1]
      have hL1 : OInstalled (oRepSeq r.val skipLeft1) p _ (oExits1 (exits 1)) := hL1Raw.retarget
      have hRun3 := repSkipLeft_execV hO r.val 0 (by omega) hL1 param wl regs tailW (pack ql' 0 qr')
        (tr ⁀' regs r) hW (by simp)
      rw [oEntry_retarget hSLPos, comp_const_fin1 exits ⟨1, by decide⟩]
      simpa [leftSlots, oExits1_0] using hRun3
    · simp only [hAns, ↓reduceIte, oExits2_0]
      have hL0 : OInstalled (oRepSeq r.val skipLeft1) p _ (oExits1 (exits 0)) := hL0Raw.retarget
      have hRun3 := repSkipLeft_execV hO r.val 0 (by omega) hL0 param wl regs tailW (pack ql' 0 qr')
        (tr ⁀' regs r) hW (by simp)
      rw [oEntry_retarget hSLPos, comp_const_fin1 exits ⟨0, by decide⟩]
      simpa [leftSlots, oExits1_0] using hRun3

private theorem repAtom2_blank_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n : Nat)
    (hInst : OInstalled (oRepSeq n (OBlock.atom 2)) p base exits)
    (param wl tail qt tr : V) (ht : AllBlank tail) (hqH : coefficient qt < 3) :
    ∃ tail' : V, AllBlank tail' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (oEntry (oRepSeq n (OBlock.atom 2)) base exits : V) (pack wl 0 tail) qt, tr⟫ (n : V) =
        ⟪pack (exits 0 : V) (pack (Nat.iterate (fun s => 0 ∷ s) n wl) 0 tail') qt, tr⟫ := by
  induction n generalizing base wl tail with
  | zero => exact ⟨tail, ht, by simp [oRepSeq, oEntry, runOracle_zero]⟩
  | succ n ih =>
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) (OBlock.atom 2)) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, OBlock.atom]) _ _
    have hs1 := installed_atom_step (OVal := OVal) (by omega) h1 param (pack wl 0 tail) qt tr (by simp) hqH
    simp only [oExits1_0, Nat.cast_ofNat] at hs1
    obtain ⟨t', ht', hr⟩ := ih h2 (0 ∷ wl) (sndIdx tail) (allBlank_snd ht)
    refine ⟨t', ht', ?_⟩
    rw [hePos, Nat.cast_add, Nat.cast_one, runOracle_succ_front, hs1, tm_ord_op2, allBlank_fst ht]
    simpa [Function.iterate_succ_apply] using hr

private theorem repAtom1_zeros_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (n : Nat)
    (hInst : OInstalled (oRepSeq n (OBlock.atom 1)) p base exits)
    (param wl wr qt tr : V) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (oEntry (oRepSeq n (OBlock.atom 1)) base exits : V)
        (pack (Nat.iterate (fun s => 0 ∷ s) n wl) 0 wr) qt, tr⟫ (n : V) =
      ⟪pack (exits 0 : V) (pack wl 0 (Nat.iterate (fun s => 0 ∷ s) n wr)) qt, tr⟫ := by
  induction n generalizing base wr with
  | zero => simp [oRepSeq, oEntry, runOracle_zero]
  | succ n ih =>
    have h1 := hInst.seq_left (Or.inl (by decide))
    have h2 := hInst.seq_right
    have hePos : oEntry (oRepSeq (n + 1) (OBlock.atom 1)) base exits = base :=
      oEntry_pos (by simp [oRepSeq, OBlock.seq, OBlock.atom]) _ _
    have hIter : Nat.iterate (fun s => 0 ∷ s) (n + 1) wl = 0 ∷ Nat.iterate (fun s => 0 ∷ s) n wl :=
      Function.iterate_succ_apply' _ n wl
    rw [hePos, hIter, Nat.cast_add, Nat.cast_one, runOracle_succ_front]
    have hs1 := installed_atom_step (OVal := OVal) (by omega) h1 param
      (pack (0 ∷ Nat.iterate (fun s => 0 ∷ s) n wl) 0 wr) qt tr (by simp) hqH
    simp only [oExits1_0, Nat.cast_one] at hs1
    rw [hs1, tm_ord_op1, fstIdx_adjoin, sndIdx_adjoin]
    simpa [Function.iterate_succ_apply] using ih h2 (0 ∷ wr)

private theorem encodeSlotsFrom_initRegs_tail {R : Nat} (x tail : V) (k : Nat) (hk : 1 ≤ k) (hkR : k ≤ R) :
    encodeSlotsFrom R (initRegs R x) tail k = Nat.iterate (fun s => 0 ∷ s) (R - k) tail := by
  have h : ∀ d : Nat, k + d = R →
      encodeSlotsFrom R (initRegs R x) tail k = Nat.iterate (fun s => 0 ∷ s) d tail := by
    intro d
    induction d generalizing k with
    | zero =>
      intro hd; rw [encodeSlotsFrom]; simp [show ¬(k < R) by omega]
    | succ d ih =>
      intro hd
      rw [encodeSlotsFrom]; simp only [show k < R by omega, ↓reduceDIte]
      have h0 : initRegs R x ⟨k, by omega⟩ = 0 := by simp [initRegs, show k ≠ 0 by omega]
      rw [h0, encodeSyms_zero, ih (k + 1) (by omega) (by omega) (by omega), Function.iterate_succ_apply']
  exact h (R - k) (by omega)

/-- Exact execution of `initSlotsBlock R` from `initOracle x` in `2 * lh x + 2 * R + 5` transitions,
producing the canonical `WState` for `initRegs R x` with all tape margins blank. -/
theorem initSlotsBlock_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (hR : 0 < R) {p : OracleTapeMachine.Program}
    {exits : Fin 1 → Nat} (hInst : OInstalled (initSlotsBlock R) p 0 exits)
    (param x : V) (hx : Word x) :
    ∃ tailW : V, AllBlank tailW ∧
      execOracle OVal hO param ((Encodable.encode p : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
        WState (exits 0 : V) (initRegs R x) 0 tailW 0 0 0 := by
  tm_fast_pa V
  have hAt1 := hInst.seq_left (Or.inl (by decide))
  have h1 := hInst.seq_right
  have hSR := h1.seq_left (Or.inl (by decide))
  have h2 := h1.seq_right
  have hR2 := h2.seq_left (Or.inl (by decide))
  have h3 := h2.seq_right
  have hR1 := h3.seq_left (Or.inl (by decide))
  have hSL := h3.seq_right
  have hInit : initOracle x = pack 0 (pack 0 (fstIdx (encodeSyms x 0)) (sndIdx (encodeSyms x 0))) (pack 0 0 0) := by
    simp [initOracle, PNP.ArithmeticEvaluator.init, PNP.ArithmeticExecution.state, encodeSyms_eq_input hx, pack]
  have hHlt : fstIdx (encodeSyms x 0) < 3 := by
    rcases zero_or_succ (lh x) with h0 | ⟨m, hm⟩
    · have hx0 : x = 0 := by have := sliceWord_self hx.1; rw [h0, sliceWord_zero] at this; exact this.symm
      subst hx0; simp
    · have h0lt : (0 : V) < lh x := by rw [hm]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
      have hstep := encodeSymsIter_step_sub (tail := (0 : V)) h0lt
      rw [Arithmetic.sub_zero] at hstep
      unfold encodeSyms; rw [hstep, fstIdx_adjoin]
      exact word_bit_plus_one_lt3 hx h0lt
  have hStep0 := installed_atom_step (OVal := OVal) (by omega) hAt1 param
    (pack 0 (fstIdx (encodeSyms x 0)) (sndIdx (encodeSyms x 0))) (pack 0 0 0) 0
    (by simpa using hHlt) (by simp)
  simp only [oExits1_0, Nat.cast_zero, Nat.cast_one] at hStep0
  have hA1 : ∃ t0 : V, AllBlank t0 ∧
      fstIdx (encodeSyms x 0) ∷ sndIdx (encodeSyms x 0) = encodeSyms x t0 := by
    rcases zero_or_succ (lh x) with h0 | ⟨m, hm⟩
    · have hx0 : x = 0 := by have := sliceWord_self hx.1; rw [h0, sliceWord_zero] at this; exact this.symm
      subst hx0; exact ⟨0 ∷ 0, allBlank_adjoin allBlank_zero, by simp⟩
    · have h0lt : (0 : V) < lh x := by rw [hm]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
      have hstep := encodeSymsIter_step_sub (tail := (0 : V)) h0lt
      rw [Arithmetic.sub_zero] at hstep
      exact ⟨0, allBlank_zero, by unfold encodeSyms; rw [hstep, fstIdx_adjoin, sndIdx_adjoin]⟩
  obtain ⟨t0, ht0, ht0Eq⟩ := hA1
  have hRunSR := skipRight1_execV_blank hO hSR param 0 x t0 (pack 0 0 0) 0 hx (allBlank_fst ht0) (by simp)
  simp only [oExits1_0] at hRunSR
  obtain ⟨t1, ht1, hRunR2⟩ := repAtom2_blank_execV hO R hR2 param (revSyms x (0 ∷ 0)) (sndIdx t0)
    (pack 0 0 0) 0 (allBlank_snd ht0) (by simp)
  have hRunR1 := repAtom1_zeros_execV hO R hR1 param (revSyms x (0 ∷ 0)) t1 (pack 0 0 0) 0 (by simp)
  have hRunSL := skipLeft1_execV hO hSL param 0 x (Nat.iterate (fun s => 0 ∷ s) R t1)
    (pack 0 0 0) 0 hx (by simp)
  have hEnc0 : encodeSyms x (0 ∷ Nat.iterate (fun s => 0 ∷ s) R t1) =
      encodeSlotsFrom R (initRegs R x) (0 ∷ t1) 0 := by
    rw [encodeSlotsFrom]; simp only [hR, ↓reduceDIte, initRegs, ↓reduceIte]
    rw [encodeSlotsFrom_initRegs_tail x (0 ∷ t1) 1 (by omega) (by omega)]
    have hEq : Nat.iterate (fun s => 0 ∷ s) (R - 1) (0 ∷ t1) = Nat.iterate (fun s => 0 ∷ s) R t1 := by
      conv_rhs => rw [show R = (R - 1) + 1 by omega, Function.iterate_succ_apply]
    rw [hEq]
  have hSum : 2 * lh x + 2 * (R : V) + 5 =
      (((1 + (lh x + 2)) + (R : V)) + (R : V)) + (lh x + 2) := by
    rw [show (2 : V) * lh x = lh x + lh x by rw [two_mul],
      show (2 : V) * (R : V) = (R : V) + (R : V) by rw [two_mul],
      show (5 : V) = 1 + 2 + 2 by norm_num]
    ac_rfl
  let bR1 : OBlock 1 := (oRepSeq R (OBlock.atom 1)).seq skipLeft1
  let bR2 : OBlock 1 := (oRepSeq R (OBlock.atom 2)).seq bR1
  let bSR : OBlock 1 := skipRight1.seq bR2
  have heSR : oEntry bSR (0 + (OBlock.atom 1).len) exits = 1 :=
    oEntry_pos (by simp [bSR, OBlock.seq, skipRight1, OBlock.atom]) _ _
  have heR2 : oEntry bR2 (1 + skipRight1.len) exits =
      oEntry (oRepSeq R (OBlock.atom 2)) (1 + skipRight1.len)
        (oExits1 (oEntry bR1 (1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len) exits)) := by
    by_cases h0 : (oRepSeq R (OBlock.atom 2)).len = 0 <;> simp [bR2, oEntry, OBlock.seq, h0]
  have heR1 : oEntry bR1 (1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len) exits =
      oEntry (oRepSeq R (OBlock.atom 1))
        (1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len)
        (oExits1 (oEntry skipLeft1
          (1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len + (oRepSeq R (OBlock.atom 1)).len) exits)) := by
    by_cases h0 : (oRepSeq R (OBlock.atom 1)).len = 0 <;> simp [bR1, oEntry, OBlock.seq, h0]
  have heSL : oEntry skipLeft1
      (1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len + (oRepSeq R (OBlock.atom 1)).len) exits =
      1 + skipRight1.len + (oRepSeq R (OBlock.atom 2)).len + (oRepSeq R (OBlock.atom 1)).len :=
    oEntry_pos (by simp [skipLeft1, OBlock.seq, OBlock.atom]) _ _
  refine ⟨0 ∷ t1, allBlank_adjoin ht1, ?_⟩
  have h0pair : (0 : V) = ⟪0, 0⟫ := by simp [FFL.FirstOrder.Arithmetic.pair]
  have hfst0 : fstIdx (0 : V) = 0 := by simp only [fstIdx, Arithmetic.zero_sub]; conv_lhs => rw [h0pair]; rw [pi₁_pair]
  have hsnd0 : sndIdx (0 : V) = 0 := by simp only [sndIdx, Arithmetic.zero_sub]; conv_lhs => rw [h0pair]; rw [pi₂_pair]
  dsimp only [bSR, bR2, bR1] at heSR heR2 heR1
  rw [execOracle_eq_runOracle, hInit, hSum,
    runOracle_add (u := ((1 + (lh x + 2)) + (R : V)) + (R : V)),
    runOracle_add (u := (1 + (lh x + 2)) + (R : V)),
    runOracle_add (u := 1 + (lh x + 2)),
    add_comm (1 : V) (lh x + 2), runOracle_succ_front, hStep0, tm_ord_op1,
    hfst0, hsnd0, ht0Eq, heSR]
  simp only [OBlock.atom_len, Nat.zero_add, oExits1_0] at hRunSR hRunR2 hRunR1 hRunSL heR2 heR1 heSL
  rw [hRunSR, heR2, hRunR2, heR1, hRunR1, heSL, hRunSL, hEnc0]
  rfl

/-- Top-level `OInstalled` witness for `(initSlotsBlock R).seq (compileWProg P)` inside
`compileWProgTop P`. -/
theorem compileWProgTop_installed {R : Nat} (P : WProg R) :
    let B := (initSlotsBlock R).seq (compileWProg P)
    OInstalled B (compileWProgTop P) 0 (oExits3 (B.len + 1) B.len (B.len + 1)) := by
  intro B
  refine ⟨fun i => match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨_ + 2, _⟩ => by simp [compileWProgTop_length, B, oExits3],
    by simp [compileWProgTop_length, B], fun j hj => ?_⟩
  simp only [Nat.zero_add, compileWProgTop]
  exact List.getElem?_append_left (by rw [B.rows_length]; exact hj)

/-- Acceptance step from the `qAcc = B.len` state of `compileWProgTop P`: one additional step
writes `2` and halts, so `evalWordCodeV` returns `y + 1` and `evalOracle` returns `2` at `t0 + 1`. -/
theorem compileWProgTop_accept_from_WState {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (hR : 0 < R) (P : WProg R)
    {param x y t0 : V} {regs' : Fin R → V} {wl' tailW' ql' qr' tr' : V}
    (hW' : AllWords regs') (hy0 : regs' ⟨0, hR⟩ = y)
    (hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x t0 =
      WState (((initSlotsBlock R).seq (compileWProg P)).len : V) regs' wl' tailW' ql' qr' tr') :
    evalWordCodeV OVal hO param ((compileWProgCode P : Nat) : V) x (t0 + 1) = y + 1 ∧
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x (t0 + 1) = 2 := by
  tm_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  let p := compileWProgTop P
  let qAcc := B.len
  let qHalt := B.len + 2
  have hpLen : p.length = B.len + 3 := compileWProgTop_length P
  have hRowAcc : p[qAcc]? = some (rowAll (qHalt, qHalt, 5)) := by
    dsimp only [p, compileWProgTop, qAcc, qHalt]
    rw [List.getElem?_append_right (by rw [B.rows_length]), B.rows_length, Nat.sub_self]; rfl
  have hRowHalt : p[qHalt]? = some (rowAll (0, 0, 0)) := by
    dsimp only [p, compileWProgTop, qHalt]
    rw [List.getElem?_append_right (by rw [B.rows_length]; omega), B.rows_length,
      show B.len + 2 - B.len = 2 by omega]; rfl
  have hStepAcc := step_rowAll (OVal := OVal) (p := p) (q := qAcc) (q' := qHalt) (op := 5)
    (by omega) (by omega) (by omega) hRowAcc param
    (pack wl' 0 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr') tr' (by simp) (by simp)
  simp only [Nat.cast_ofNat] at hStepAcc
  have hRunAll : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (t0 + 1) =
      ⟪pack (qHalt : V) (pack wl' 2 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr'), tr'⟫ := by
    rw [execOracle_eq_runOracle, runOracle_succ, ← execOracle_eq_runOracle, hAt]
    unfold WState
    change stepOracleVal OVal param ((Encodable.encode p : Nat) : V) _ = _
    rw [hStepAcc, tm_ord_op5]
  have hObs : observeOracle ((compileWProgCode P : Nat) : V)
      (pack (qHalt : V) (pack wl' 2 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr')) = 2 := by
    have h := observe_rowHalt (p := p) (q := qHalt) (by omega) hRowHalt
      (pack wl' 2 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr') (by simp) (by simp)
    simpa [compileWProgCode, p] using h
  have hRead : readWorkWord (pack (qHalt : V) (pack wl' 2 (encodeSlotsFrom R regs' tailW' 0))
      (pack ql' 0 qr')) = y := by
    rw [encodeSlotsFrom]; simp only [hR, ↓reduceDIte, hy0]
    exact readWorkWord_encodeSyms (hy0 ▸ hW' ⟨0, hR⟩)
  exact ⟨by unfold evalWordCodeV; dsimp only; rw [hRunAll, pi₁_pair, hObs]; simp [hRead],
    by unfold evalOracle; rw [hRunAll, pi₁_pair, hObs]⟩

/-- Rejection step from the `qRej = B.len + 1` state of `compileWProgTop P`: one additional step
writes `1` and halts, so `evalOracle` returns `1` at `t0 + 1`. -/
theorem compileWProgTop_reject_from_WState {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (P : WProg R)
    {param x t0 : V} {regs' : Fin R → V} {wl' tailW' ql' qr' tr' : V}
    (hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x t0 =
      WState ((((initSlotsBlock R).seq (compileWProg P)).len + 1 : Nat) : V) regs' wl' tailW' ql' qr' tr') :
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x (t0 + 1) = 1 := by
  tm_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  let p := compileWProgTop P
  let qRej := B.len + 1
  let qHalt := B.len + 2
  have hpLen : p.length = B.len + 3 := compileWProgTop_length P
  have hRowRej : p[qRej]? = some (rowAll (qHalt, qHalt, 4)) := by
    dsimp only [p, compileWProgTop, qRej, qHalt]
    rw [List.getElem?_append_right (by rw [B.rows_length]; omega), B.rows_length,
      show B.len + 1 - B.len = 1 by omega]; rfl
  have hRowHalt : p[qHalt]? = some (rowAll (0, 0, 0)) := by
    dsimp only [p, compileWProgTop, qHalt]
    rw [List.getElem?_append_right (by rw [B.rows_length]; omega), B.rows_length,
      show B.len + 2 - B.len = 2 by omega]; rfl
  have hStepRej := step_rowAll (OVal := OVal) (p := p) (q := qRej) (q' := qHalt) (op := 4)
    (by omega) (by omega) (by omega) hRowRej param
    (pack wl' 0 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr') tr' (by simp) (by simp)
  simp only [Nat.cast_ofNat] at hStepRej
  have hRunAll : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (t0 + 1) =
      ⟪pack (qHalt : V) (pack wl' 1 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr'), tr'⟫ := by
    rw [execOracle_eq_runOracle, runOracle_succ, ← execOracle_eq_runOracle, hAt]
    unfold WState
    change stepOracleVal OVal param ((Encodable.encode p : Nat) : V) _ = _
    rw [hStepRej, tm_ord_op4]
  have hObs : observeOracle ((compileWProgCode P : Nat) : V)
      (pack (qHalt : V) (pack wl' 1 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr')) = 1 := by
    have h := observe_rowHalt (p := p) (q := qHalt) (by omega) hRowHalt
      (pack wl' 1 (encodeSlotsFrom R regs' tailW' 0)) (pack ql' 0 qr') (by simp) (by simp)
    simpa [compileWProgCode, p] using h
  unfold evalOracle; rw [hRunAll, pi₁_pair, hObs]

/-- Every canonical `WState` has blank work head (`0`), so `observeOracle` always returns `0`. -/
theorem observeOracle_WState {R : Nat} (e q : V) (regs : Fin R → V) (wl tailW ql qr tr : V) :
    observeOracle e (π₁ (WState q regs wl tailW ql qr tr)) = 0 := by
  simp [WState, observeOracle]

/-- If `execOracle` is at a canonical `WState` at step `t`, then `evalWordCodeV` returns `0`. -/
theorem evalWordCodeV_zero_of_WState {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {param e x t q : V}
    {regs : Fin R → V} {wl tailW ql qr tr : V}
    (h : execOracle OVal hO param e x t = WState q regs wl tailW ql qr tr) :
    evalWordCodeV OVal hO param e x t = 0 := by
  unfold evalWordCodeV; dsimp only; rw [h, observeOracle_WState]; simp

/-- Uniqueness of halted `evalWordCodeV` outputs across arbitrary budgets `t₁, t₂`. -/
theorem evalWordCodeV_unique {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x t₁ t₂ y₁ y₂ : V}
    (h1 : evalWordCodeV OVal hO param e x t₁ = y₁ + 1)
    (h2 : evalWordCodeV OVal hO param e x t₂ = y₂ + 1) : y₁ = y₂ := by
  tm_fast_pa V
  rcases le_total t₁ t₂ with hle | hle
  · have hm := evalWordCodeV_mono OVal hO hle h1; rw [h2] at hm; exact (add_left_inj 1).mp hm.symm
  · have hm := evalWordCodeV_mono OVal hO hle h2; rw [h1] at hm; exact (add_left_inj 1).mp hm

/-- Relocatable big-step execution of a structured `WProg R` block `P`: for every program `p`,
base offset `base`, and 3-exit array `exits` into which `compileWProg P` is installed, starting
from canonical `WState` on `regs` with blank margins reaches `exits exIdx` with output registers
`regs'`, blank margins, and transcript `tr'` in `dt` physical transitions (`1 ≤ dt ≤ budget`). -/
def WExecV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    (P : WProg R) (param : V) (regs regs' : Fin R → V) (tr tr' : V)
    (exIdx : Fin 3) (budget : V) : Prop :=
  ∀ (p : OracleTapeMachine.Program) (base : Nat) (exits : Fin 3 → Nat),
    OInstalled (compileWProg P) p base exits →
    ∀ wl tailW ql qr : V, AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr →
      ∃ tailW' ql' qr' dt : V,
        AllBlank tailW' ∧ AllBlank ql' ∧ AllBlank qr' ∧ 1 ≤ dt ∧ dt ≤ budget ∧
        runOracle OVal hO param ((Encodable.encode p : Nat) : V)
          (WState (base : V) regs wl tailW ql qr tr) dt =
          WState (exits exIdx : V) regs' wl tailW' ql' qr' tr'

/-- Relax the step budget of a `WExecV` derivation. -/
theorem WExecV.weaken {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {P : WProg R}
    {param : V} {regs regs' : Fin R → V} {tr tr' : V} {exIdx : Fin 3} {b₁ b₂ : V}
    (h : WExecV hO P param regs regs' tr tr' exIdx b₁) (hle : b₁ ≤ b₂) :
    WExecV hO P param regs regs' tr tr' exIdx b₂ := fun p base exits hInst wl tailW ql qr hB => by
  obtain ⟨t', ql', qr', dt, ht', hql', hqr', h1, hdt, hr⟩ := h p base exits hInst wl tailW ql qr hB
  exact ⟨t', ql', qr', dt, ht', hql', hqr', h1, hdt.trans hle, hr⟩

private theorem WExecV_atom3_retarget {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {P : WProg R} (exIdx : Fin 3)
    (hDef : compileWProg P = (OBlock.atom 3).retarget (fun _ => exIdx))
    (param : V) (regs : Fin R → V) (tr : V) :
    WExecV hO P param regs regs tr tr exIdx 1 := by
  intro p base exits hInst wl tailW ql qr hB
  rw [hDef] at hInst
  have hAt : OInstalled (OBlock.atom 3) p base (oExits1 (exits exIdx)) := hInst.retarget
  have hs := installed_atom_step (OVal := OVal) (by omega) hAt param
    (pack wl 0 (encodeSlotsFrom R regs tailW 0)) (pack ql 0 qr) tr (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_ofNat] at hs
  refine ⟨tailW, ql, qr, 1, hB.2.1, hB.2.2.1, hB.2.2.2, le_refl 1, le_refl 1, ?_⟩
  unfold WState
  rw [show (1 : V) = 0 + 1 by simp, runOracle_succ, runOracle_zero, hs, tm_ord_op3]

/-- Big-step execution of `.nop` (`1` transition, exits `0`). -/
theorem WExecV.nop {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) (tr : V) :
    WExecV hO .nop param regs regs tr tr 0 1 :=
  WExecV_atom3_retarget hO 0 rfl param regs tr

/-- Big-step execution of `.haltAccept` (`1` transition, exits `1`). -/
theorem WExecV.haltAccept {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) (tr : V) :
    WExecV hO .haltAccept param regs regs tr tr 1 1 :=
  WExecV_atom3_retarget hO 1 rfl param regs tr

/-- Big-step execution of `.haltReject` (`1` transition, exits `2`). -/
theorem WExecV.haltReject {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) (tr : V) :
    WExecV hO .haltReject param regs regs tr tr 2 1 :=
  WExecV_atom3_retarget hO 2 rfl param regs tr

/-- Big-step execution of `.push r b` (`≤ 10 * totLen regs + 10 * R + 6` transitions, exits `0`). -/
theorem WExecV.push {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) (b : Bool)
    (param : V) (regs : Fin R → V) (tr : V) (hW : AllWords regs) :
    WExecV hO (.push r b) param regs (slotSet regs r (regs r ⁀' (if b then 1 else 0)))
      tr tr 0 (10 * totLen regs + 10 * (R : V) + 6) := by
  intro p base exits hInst wl tailW ql qr hB
  have hP : OInstalled (pushBlock R r b) p base (oExits1 (exits 0)) := hInst.retarget
  obtain ⟨t', qr', dt, ht', hqr', h1, hdt, hr⟩ := pushBlock_execV hO r b hP param regs wl tailW ql qr tr hW hB
  exact ⟨t', ql, qr', dt, ht', hB.2.2.1, hqr', h1, hdt, by simpa [oExits1_0] using hr⟩

/-- Big-step execution of `.popBranch r onE on0 on1` when `regs r = 0`. -/
theorem WExecV.popBranch_empty {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {onE on0 on1 : WProg R}
    {param : V} {regs regs' : Fin R → V} {tr tr' : V} {exIdx : Fin 3} {bE : V}
    (hW : AllWords regs) (hr0 : regs r = 0)
    (hE : WExecV hO onE param regs regs' tr tr' exIdx bE) :
    WExecV hO (.popBranch r onE on0 on1) param regs regs' tr tr' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bE) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hHead, hC0, _, _⟩ := hInst.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).1 hr0
  simp only [oExits3_0, oEntry_pos (compileWProg_len_pos onE)] at hr1
  obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
    hE p _ exits hC0 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
  refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
  rw [runOracle_add, hr1, hr2]

/-- Big-step execution of `.popBranch r onE on0 on1` when `regs r = w' ⁀' b` (`b ∈ {0, 1}`). -/
theorem WExecV.popBranch_bit {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {onE on0 on1 : WProg R}
    {param w' b : V} {regs regs' : Fin R → V} {tr tr' : V} {exIdx : Fin 3} {bSub : V}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hSub : WExecV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' tr tr' exIdx bSub) :
    WExecV hO (.popBranch r onE on0 on1) param regs regs' tr tr' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bSub) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hHead, _, hC1, hC2⟩ := hInst.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hSub
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC1 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
    rw [runOracle_add, hr1, hr2]
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hSub
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC2 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
    rw [runOracle_add, hr1, hr2]

/-- Sequential composition when `p1` continues (`exit 0`) into `p2`. -/
theorem WExecV.seq_cont {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {p1 p2 : WProg R}
    {param : V} {regs₀ regs₁ regs₂ : Fin R → V} {tr₀ tr₁ tr₂ : V} {exIdx : Fin 3} {b1 b2 : V}
    (h1 : WExecV hO p1 param regs₀ regs₁ tr₀ tr₁ 0 b1)
    (h2 : WExecV hO p2 param regs₁ regs₂ tr₁ tr₂ exIdx b2) :
    WExecV hO (.seq p1 p2) param regs₀ regs₂ tr₀ tr₂ exIdx (b1 + b2) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hI1, hI2⟩ := hInst.seq3Pass_parts
  obtain ⟨t1, ql1, q1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩ := h1 p base _ hI1 wl tailW ql qr hB
  simp only [oExits3_0, oEntry_pos (compileWProg_len_pos p2)] at hr1
  obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
    h2 p _ exits hI2 wl t1 ql1 q1 ⟨hB.1, ht1, hql1, hq1⟩
  refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
  rw [runOracle_add, hr1, hr2]

/-- Sequential composition short-circuiting when `p1` halts (`exit 1` or `exit 2`). -/
theorem WExecV.seq_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {p1 p2 : WProg R}
    {param : V} {regs₀ regs₁ : Fin R → V} {tr₀ tr₁ : V} {exIdx : Fin 3} {b1 : V}
    (hNe : exIdx ≠ 0) (h1 : WExecV hO p1 param regs₀ regs₁ tr₀ tr₁ exIdx b1) :
    WExecV hO (.seq p1 p2) param regs₀ regs₁ tr₀ tr₁ exIdx b1 := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hI1, _⟩ := hInst.seq3Pass_parts
  obtain ⟨t1, ql1, q1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩ := h1 p base _ hI1 wl tailW ql qr hB
  have hEx : oExits3 (oEntry (compileWProg p2) (base + (compileWProg p1).len) exits)
      (exits 1) (exits 2) exIdx = exits exIdx := by
    rcases exIdx with ⟨i, hi⟩
    match i with
    | 0 => exact absurd rfl hNe
    | 1 | 2 => rfl
    | _ + 3 => omega
  rw [hEx] at hr1
  exact ⟨t1, ql1, q1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩

/-- Big-step execution of `.queryBranch r on0 on1`. -/
theorem WExecV.queryBranch {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param : V} {regs regs' : Fin R → V} {tr tr' : V} {exIdx : Fin 3} {bSub : V}
    (hW : AllWords regs)
    (hSub : WExecV hO (if OVal param (regs r) = 1 then on1 else on0)
      param regs regs' (tr ⁀' regs r) tr' exIdx bSub) :
    WExecV hO (.queryBranch r on0 on1) param regs regs' tr tr' exIdx
      ((9 * totLen regs + 4 * (R : V) + 9) + bSub) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hQ, hC0, hC1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨ql1, q1, dt1, hql1, hq1, h1a, hdt1, hr1⟩ :=
    querySlotBlock_execV hO r hQ param regs wl tailW ql qr tr hW hB
  by_cases hAns : OVal param (regs r) = 1
  · simp only [hAns, ↓reduceIte, oExits2_1, oEntry_pos (compileWProg_len_pos on1)] at hr1 hSub
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC1 wl tailW ql1 q1 ⟨hB.1, hB.2.1, hql1, hq1⟩
    refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
    rw [runOracle_add, hr1, hr2]
  · simp only [hAns, ↓reduceIte, oExits2_0, oEntry_pos (compileWProg_len_pos on0)] at hr1 hSub
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC0 wl tailW ql1 q1 ⟨hB.1, hB.2.1, hql1, hq1⟩
    refine ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2, ?_⟩
    rw [runOracle_add, hr1, hr2]

/-- Loop exit of `.whilePop r on0 on1` when `regs r = 0`. -/
theorem WExecV.whilePop_empty {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) (on0 on1 : WProg R)
    (param : V) (regs : Fin R → V) (tr : V) (hW : AllWords regs) (hr0 : regs r = 0) :
    WExecV hO (.whilePop r on0 on1) param regs regs tr tr 0 (10 * totLen regs + 10 * (R : V) + 6) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hHead, _, _⟩ := hInst.loop3_parts (popHeadBlock_len_pos R r)
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).1 hr0
  exact ⟨t1, ql, q1, dt1, ht1, hB.2.2.1, hq1, h1a, hdt1, by simpa [oExits3_0] using hr1⟩

/-- Single non-halting iteration of `.whilePop r on0 on1` returning to the loop entry `base`. -/
theorem WExecV.whilePop_one_iter_cont {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (hInst : OInstalled (compileWProg (.whilePop r on0 on1)) p base exits)
    {param w' b : V} {regs regs' : Fin R → V} {tr tr' : V} {bBody : V}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hBody : WExecV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' tr tr' 0 bBody)
    {wl tailW ql qr : V} (hB : AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr) :
    ∃ tailW' ql' qr' dt : V, AllBlank tailW' ∧ AllBlank ql' ∧ AllBlank qr' ∧
      1 ≤ dt ∧ dt ≤ (10 * totLen regs + 10 * (R : V) + 6) + bBody ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        (WState (base : V) regs wl tailW ql qr tr) dt =
        WState (base : V) regs' wl tailW' ql' qr' tr' := by
  obtain ⟨hHead, hB0, hB1⟩ := hInst.loop3_parts (popHeadBlock_len_pos R r)
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hBody
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB0 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    simp only [oExits3_0] at hr2
    exact ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2,
      by rw [runOracle_add, hr1, hr2]⟩
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hBody
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB1 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    simp only [oExits3_0] at hr2
    exact ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2,
      by rw [runOracle_add, hr1, hr2]⟩

/-- Single halting iteration of `.whilePop r on0 on1` exiting at `exIdx ∈ {1, 2}`. -/
theorem WExecV.whilePop_one_iter_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param w' b : V} {regs regs' : Fin R → V} {tr tr' : V} {exIdx : Fin 3} {bBody : V}
    (hNe : exIdx ≠ 0) (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hBody : WExecV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' tr tr' exIdx bBody) :
    WExecV hO (.whilePop r on0 on1) param regs regs' tr tr' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bBody) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨hHead, hB0, hB1⟩ := hInst.loop3_parts (popHeadBlock_len_pos R r)
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  have hEx : oExits3 base (exits 1) (exits 2) exIdx = exits exIdx := by
    rcases exIdx with ⟨i, hi⟩
    match i with
    | 0 => exact absurd rfl hNe
    | 1 | 2 => rfl
    | _ + 3 => omega
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hBody
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB0 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    rw [hEx] at hr2
    exact ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2,
      by rw [runOracle_add, hr1, hr2]⟩
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hBody
    obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB1 wl t1 ql q1 ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    rw [hEx] at hr2
    exact ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2,
      by rw [runOracle_add, hr1, hr2]⟩

/-- Recursive step rule for `.whilePop r on0 on1`: one continuing iteration followed by the rest. -/
theorem WExecV.whilePop_step_cont {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param w' b : V} {regs regs₁ regs₂ : Fin R → V} {tr tr₁ tr₂ : V} {exIdx : Fin 3} {bBody bRest : V}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hBody : WExecV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs₁ tr tr₁ 0 bBody)
    (hRest : WExecV hO (.whilePop r on0 on1) param regs₁ regs₂ tr₁ tr₂ exIdx bRest) :
    WExecV hO (.whilePop r on0 on1) param regs regs₂ tr tr₂ exIdx
      (((10 * totLen regs + 10 * (R : V) + 6) + bBody) + bRest) := by
  intro p base exits hInst wl tailW ql qr hB
  obtain ⟨t1, ql1, q1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩ :=
    WExecV.whilePop_one_iter_cont hInst hW hw' hb heq hBody hB
  obtain ⟨t2, ql2, q2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
    hRest p base exits hInst wl t1 ql1 q1 ⟨hB.1, ht1, hql1, hq1⟩
  exact ⟨t2, ql2, q2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add, add_le_add hdt1 hdt2,
    by rw [runOracle_add, hr1, hr2]⟩

/-- Top-level `OInstalled` witness for the compiled body `compileWProg P` inside `compileWProgTop P`. -/
theorem compileWProgTop_body_installed {R : Nat} (P : WProg R) :
    let B := (initSlotsBlock R).seq (compileWProg P)
    OInstalled (compileWProg P) (compileWProgTop P) (initSlotsBlock R).len
      (oExits3 (B.len + 1) B.len (B.len + 1)) := by
  intro B
  simpa only [Nat.zero_add] using (compileWProgTop_installed P).seq_right

/-- Lift a `WExecV` acceptance derivation (`exIdx = 1`) to `evalWordCodeV` and `evalOracle` at budget
`(2 * lh x + 2 * R + 5) + budget + 1`. -/
theorem WExecV.to_accept {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} (hR : 0 < R) {P : WProg R}
    {param x y budget : V} {regs' : Fin R → V} {tr' : V} (hx : Word x)
    (hW' : AllWords regs') (hy0 : regs' ⟨0, hR⟩ = y)
    (hExec : WExecV hO P param (initRegs R x) regs' 0 tr' 1 budget) :
    evalWordCodeV OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = y + 1 ∧
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = 2 := by
  tm_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  have hBodyInst := compileWProgTop_body_installed P
  have hInit := (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  obtain ⟨tailW, htW, hRunInit⟩ := initSlotsBlock_execV hO hR hInit param x hx
  obtain ⟨tailW', ql', qr', dt, _, _, _, _, hdt, hRunBody⟩ :=
    hExec (compileWProgTop P) (initSlotsBlock R).len _ hBodyInst 0 tailW 0 0
      ⟨allBlank_zero, htW, allBlank_zero, allBlank_zero⟩
  have hInit' : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
      WState ((initSlotsBlock R).len : V) (initRegs R x) 0 tailW 0 0 0 := by
    simpa [compileWProgCode, oExits1_0, Nat.zero_add, oEntry_pos (compileWProg_len_pos P)] using hRunInit
  have hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + dt) =
      WState (B.len : V) regs' 0 tailW' ql' qr' tr' := by
    rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit']
    simpa [compileWProgCode, B, oExits3_1] using hRunBody
  obtain ⟨hwAt, hoAt⟩ := compileWProgTop_accept_from_WState hO hR P hW' hy0 hAt
  have hle : (2 * lh x + 2 * (R : V) + 5) + dt + 1 ≤ (2 * lh x + 2 * (R : V) + 5) + budget + 1 :=
    add_le_add_left (add_le_add_right hdt _) 1
  exact ⟨evalWordCodeV_mono OVal hO hle hwAt, evalOracle_mono OVal hO hle (by rw [hoAt]; norm_num) ▸ hoAt⟩

/-- Lift a `WExecV` rejection/fallthrough derivation (`exIdx = 0 ∨ exIdx = 2`) to `evalOracle = 1`
at budget `(2 * lh x + 2 * R + 5) + budget + 1`. -/
theorem WExecV.to_reject {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} (hR : 0 < R) {P : WProg R}
    {param x budget : V} {regs' : Fin R → V} {tr' : V} {exIdx : Fin 3} (hx : Word x)
    (hEx : exIdx = 0 ∨ exIdx = 2)
    (hExec : WExecV hO P param (initRegs R x) regs' 0 tr' exIdx budget) :
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = 1 := by
  tm_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  have hBodyInst := compileWProgTop_body_installed P
  have hInit := (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  obtain ⟨tailW, htW, hRunInit⟩ := initSlotsBlock_execV hO hR hInit param x hx
  obtain ⟨tailW', ql', qr', dt, _, _, _, _, hdt, hRunBody⟩ :=
    hExec (compileWProgTop P) (initSlotsBlock R).len _ hBodyInst 0 tailW 0 0
      ⟨allBlank_zero, htW, allBlank_zero, allBlank_zero⟩
  have hInit' : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
      WState ((initSlotsBlock R).len : V) (initRegs R x) 0 tailW 0 0 0 := by
    simpa [compileWProgCode, oExits1_0, Nat.zero_add, oEntry_pos (compileWProg_len_pos P)] using hRunInit
  have hExitEq : oExits3 (B.len + 1) B.len (B.len + 1) exIdx = B.len + 1 := by
    rcases hEx with rfl | rfl <;> rfl
  have hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + dt) =
      WState ((B.len + 1 : Nat) : V) regs' 0 tailW' ql' qr' tr' := by
    rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit']
    simpa [compileWProgCode, B, hExitEq] using hRunBody
  have hoAt := compileWProgTop_reject_from_WState hO P hAt
  have hle : (2 * lh x + 2 * (R : V) + 5) + dt + 1 ≤ (2 * lh x + 2 * (R : V) + 5) + budget + 1 :=
    add_le_add_left (add_le_add_right hdt _) 1
  exact (evalOracle_mono OVal hO hle (by rw [hoAt]; norm_num)).trans hoAt

/-- Prefix execution for `P = .seq init body`: initializes slots and runs `init` to `exit 0`,
landing at `qBody = (initSlotsBlock R).len + (compileWProg init).len` with `body` installed. -/
theorem WExecV.to_seq_entry {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} (hR : 0 < R) {init body : WProg R}
    {param x bInit : V} {regs₀ : Fin R → V} {tr₀ : V} (hx : Word x)
    (hInitExec : WExecV hO init param (initRegs R x) regs₀ 0 tr₀ 0 bInit) :
    let P := WProg.seq init body
    let B := (initSlotsBlock R).seq (compileWProg P)
    let qBody := (initSlotsBlock R).len + (compileWProg init).len
    OInstalled (compileWProg body) (compileWProgTop P) qBody (oExits3 (B.len + 1) B.len (B.len + 1)) ∧
    ∃ tailW ql qr dt : V, AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧
      1 ≤ dt ∧ dt ≤ bInit ∧
      execOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + dt) =
        WState (qBody : V) regs₀ 0 tailW ql qr tr₀ := by
  tm_fast_pa V
  intro P B qBody
  have hBodyInst := compileWProgTop_body_installed P
  obtain ⟨hI1, hI2⟩ := hBodyInst.seq3Pass_parts
  refine ⟨hI2, ?_⟩
  have hInit := (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  obtain ⟨tailW0, htW0, hRunInit⟩ := initSlotsBlock_execV hO hR hInit param x hx
  obtain ⟨tailW, ql, qr, dt, htW, hql, hqr, h1, hdt, hRun1⟩ :=
    hInitExec (compileWProgTop P) (initSlotsBlock R).len _ hI1 0 tailW0 0 0
      ⟨allBlank_zero, htW0, allBlank_zero, allBlank_zero⟩
  have hInit' : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
      WState ((initSlotsBlock R).len : V) (initRegs R x) 0 tailW0 0 0 0 := by
    simpa [compileWProgCode, oExits1_0, Nat.zero_add, oEntry_pos (compileWProg_len_pos P)] using hRunInit
  refine ⟨tailW, ql, qr, dt, htW, hql, hqr, h1, hdt, ?_⟩
  rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit']
  simpa [compileWProgCode, qBody, oExits3_0, oEntry_pos (compileWProg_len_pos body)] using hRun1

end WProgPeano
end WProgCompiler


local macro "ul_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

local macro "ul_fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfISigma1;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

private theorem ul_fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem ul_fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem ul_fin_succ_5 {n : Nat} : (Fin.succ (5 : Fin (n + 6))) = 6 := rfl
private theorem ul_fin_succ_6 {n : Nat} : (Fin.succ (6 : Fin (n + 7))) = 7 := rfl
private theorem ul_fin_succ_7 {n : Nat} : (Fin.succ (7 : Fin (n + 8))) = 8 := rfl
private theorem ul_fin_succ_8 {n : Nat} : (Fin.succ (8 : Fin (n + 9))) = 9 := rfl
private theorem ul_fin_succ_9 {n : Nat} : (Fin.succ (9 : Fin (n + 10))) = 10 := rfl
private theorem ul_fin_succ_10 {n : Nat} : (Fin.succ (10 : Fin (n + 11))) = 11 := rfl
private theorem ul_fin_succ_11 {n : Nat} : (Fin.succ (11 : Fin (n + 12))) = 12 := rfl
private theorem ul_fin_succ_12 {n : Nat} : (Fin.succ (12 : Fin (n + 13))) = 13 := rfl
private theorem ul_fin_succ_13 {n : Nat} : (Fin.succ (13 : Fin (n + 14))) = 14 := rfl
private theorem ul_fin_succ_14 {n : Nat} : (Fin.succ (14 : Fin (n + 15))) = 15 := rfl
private theorem ul_fin_succ_15 {n : Nat} : (Fin.succ (15 : Fin (n + 16))) = 16 := rfl
private theorem ul_fin_succ_16 {n : Nat} : (Fin.succ (16 : Fin (n + 17))) = 17 := rfl
private theorem ul_fin_succ_17 {n : Nat} : (Fin.succ (17 : Fin (n + 18))) = 18 := rfl
private theorem ul_fin_succ_18 {n : Nat} : (Fin.succ (18 : Fin (n + 19))) = 19 := rfl
private theorem ul_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) : Matrix.vecCons a v 10 = v 9 := rfl
private theorem ul_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) : Matrix.vecCons a v 11 = v 10 := rfl
private theorem ul_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) : Matrix.vecCons a v 12 = v 11 := rfl
private theorem ul_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) : Matrix.vecCons a v 13 = v 12 := rfl
private theorem ul_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) : Matrix.vecCons a v 14 = v 13 := rfl
private theorem ul_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) : Matrix.vecCons a v 15 = v 14 := rfl
private theorem ul_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) : Matrix.vecCons a v 16 = v 15 := rfl
private theorem ul_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) : Matrix.vecCons a v 17 = v 16 := rfl
private theorem ul_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) : Matrix.vecCons a v 18 = v 17 := rfl
private theorem ul_op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem ul_op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ul_op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ul_comp₅ {α β : Type*} (g : α → β) (a b c d e : α) :
    g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
private theorem ul_comp₆ {α β : Type*} (g : α → β) (a b c d e f : α) :
    g ∘ ![a, b, c, d, e, f] = ![g a, g b, g c, g d, g e, g f] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 6 _))
private theorem ul_comp₇ {α β : Type*} (g : α → β) (a b c d e f h : α) :
    g ∘ ![a, b, c, d, e, f, h] = ![g a, g b, g c, g d, g e, g f, g h] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 7 _))
private theorem ul_comp₈ {α β : Type*} (g : α → β) (a b c d e f h k : α) :
    g ∘ ![a, b, c, d, e, f, h, k] = ![g a, g b, g c, g d, g e, g f, g h, g k] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

local syntax "ul_evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]"
  (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| ul_evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three, ul_fin_succ_3, ul_fin_succ_4, ul_fin_succ_5, ul_fin_succ_6,
      ul_fin_succ_7, ul_fin_succ_8, ul_fin_succ_9, ul_fin_succ_10, ul_fin_succ_11,
      ul_fin_succ_12, ul_fin_succ_13, ul_fin_succ_14, ul_fin_succ_15, ul_fin_succ_16,
      ul_fin_succ_17, ul_fin_succ_18,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Bounding.HierarchySymbol.Semiformula.val_mkPi,
      Bounding.HierarchySymbol.Semiformula.val_sigma,
      Bounding.HierarchySymbol.Defined.iff,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT,
      Semiformula.eval_bexsLT, Semiformula.eval_ballLE, eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel,
      Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.arrow_eq,
      LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, ul_op_num_val, ul_op_add_val, ul_op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      ul_comp₅, ul_comp₆, ul_comp₇, ul_comp₈,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      ul_cons_app_10, ul_cons_app_11, ul_cons_app_12, ul_cons_app_13, ul_cons_app_14,
      ul_cons_app_15, ul_cons_app_16, ul_cons_app_17, ul_cons_app_18,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two,
      numeral_three_eq_three, numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      pi₁_pair, pi₂_pair, ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right,
      exists_eq_right_right, exists_eq_left', exists_eq_right', forall_eq, forall_eq',
      true_and, and_true, ne_eq] $[$loc]?)

/-! ## Section 2A: `WRunV`, Register-Vector Reachability Formula, and `Peano` Loop Induction -/

/-- `𝚺ᴬ₁` graph formula for `encodeSyms w tail`. -/
def encodeSymsDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out w tail. ∃ l, !lhDef l w ∧ !encodeSymsIterDef.val out l w l tail”

/-- `ℒₒᵣ` formula asserting `AllBlank s` (`∀ i < len s, s.[i] = 0`). -/
def allBlankDef : ArithmeticSemisentence 1 :=
  “s. ∃ l, !lenDef l s ∧ ∀ i < l, !nthDef 0 s i”

/-- `𝚺ᴬ₁` formula computing `encodeSlotsFrom R (fun j => znth rVec j) tail i` recursively on `d = R - i`. -/
def encodeSlotsVecDefAux (R : Nat) : Nat → Nat → 𝚺ᴬ₁.Semisentence 3
  | _, 0 => .mkSigma “out rVec tail. out = tail”
  | i, d + 1 =>
    .mkSigma “out rVec tail. ∃ rest rest0 w,
      !(encodeSlotsVecDefAux R (i + 1) d).val rest rVec tail ∧
      !adjoinDef rest0 0 rest ∧ !znthDef w rVec ↑i ∧
      !encodeSymsDef.val out w rest0”

/-- `𝚺ᴬ₁` formula computing `encodeSlotsFrom R (fun j => znth rVec j) tail 0` from an HFS sequence `rVec`. -/
def encodeSlotsVecDef (R : Nat) : 𝚺ᴬ₁.Semisentence 3 :=
  encodeSlotsVecDefAux R 0 R

/-- `𝚺ᴬ₁` formula asserting `s = WState q (fun j => znth rVec j) wl tailW ql qr tr`. -/
def wStateVecDef (R : Nat) : 𝚺ᴬ₁.Semisentence 8 := .mkSigma
  “s q rVec wl tailW ql qr tr. ∃ wr wt qt cfg,
    !(encodeSlotsVecDef R).val wr rVec tailW ∧
    !packDef wt wl 0 wr ∧ !packDef qt ql 0 qr ∧
    !packDef cfg q wt qt ∧ !pairDef s cfg tr”

/-- Fixed-arity `ℒₒᵣ` reachability formula `wReachDef OValDef R` (`#[qIn, qOut, e, param, rVecIn, rVecOut, B]`):
for all blank tape margins `(wl, tailW, ql, qr)` and any initial transcript `tr`, there exist blank
margins `(tailW', ql', qr')`, transcript `tr'`, and step count `dt ≤ B` taking `WStateVec qIn rVecIn`
to `WStateVec qOut rVecOut` under `runOracle`. -/
def wReachDef (OValDef : 𝚺ᴬ₁.Semisentence 3) (R : Nat) : ArithmeticSemisentence 7 :=
  “qIn qOut e param rVecIn rVecOut B.
    ∀ wl tailW ql qr tr,
      !allBlankDef wl → !allBlankDef tailW → !allBlankDef ql → !allBlankDef qr →
      ∃ tailW' ql' qr' tr' dt s0 s1,
        !allBlankDef tailW' ∧ !allBlankDef ql' ∧ !allBlankDef qr' ∧ dt ≤ B ∧
        !(wStateVecDef R).val s0 qIn rVecIn wl tailW ql qr tr ∧
        !(wStateVecDef R).val s1 qOut rVecOut wl tailW' ql' qr' tr' ∧
        !(runOracleBlueprint OValDef).resultDef s1 dt e param s0”

section Section2ACodecs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Graph correspondence for `encodeSymsDef`. -/
@[simp] theorem encodeSymsDef_eval (out w tail : V) :
    encodeSymsDef.val.Evalb ![out, w, tail] ↔ out = encodeSyms w tail := by
  have he : ∀ r k a b c : V,
      encodeSymsIterDef.val.Evalb ![r, k, a, b, c] ↔ r = encodeSymsIter a b c k := fun r k a b c => by
    simpa [encodeSymsIterDef, encodeSymsIter, Matrix.fun_eq_vec_three] using
      (encodeSymsConstruction (V := V)).result_defined_iff ![r, k, a, b, c]
  ul_evalb_simp [encodeSymsDef, encodeSyms, he]

/-- Graph correspondence for `allBlankDef`. -/
@[simp] theorem allBlankDef_eval (s : V) : allBlankDef.Evalb ![s] ↔ AllBlank s := by
  ul_evalb_simp [allBlankDef, AllBlank]
  exact forall_congr' fun _ => imp_congr_right fun _ => eq_comm

/-- Pack `regs : Fin R → V` into an HFS sequence of length `R` (`znth (packRegs R regs) j = regs j`). -/
noncomputable def packRegsAux {R : Nat} (regs : Fin R → V) : Nat → V
  | 0 => 0
  | k + 1 =>
    if hk : k < R then packRegsAux regs k ⁀' regs ⟨k, hk⟩ else packRegsAux regs k

/-- HFS sequence encoding of a register vector `regs : Fin R → V`. -/
noncomputable def packRegs (R : Nat) (regs : Fin R → V) : V :=
  packRegsAux regs R

private theorem packRegsAux_props {R : Nat} (regs : Fin R → V) (k : Nat) (hk : k ≤ R) :
    Seq (packRegsAux regs k) ∧ lh (packRegsAux regs k) = (k : V) ∧
    ∀ j : Fin R, j.val < k → znth (packRegsAux regs k) (j.val : V) = regs j := by
  ul_fast_is1 V
  induction k with
  | zero => exact ⟨sequence_zero, by simp [packRegsAux], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have hmR : m < R := by omega
    obtain ⟨hS, hL, hZ⟩ := ih (by omega)
    refine ⟨by simp only [packRegsAux, hmR, ↓reduceDIte]; exact hS.seqCons _,
      by simp only [packRegsAux, hmR, ↓reduceDIte, hS.lh_seqCons, hL, Nat.cast_add, Nat.cast_one],
      fun j hj => ?_⟩
    simp only [packRegsAux, hmR, ↓reduceDIte]
    by_cases hjm : j.val < m
    · rw [znth_append_old hS (by rw [hL]; exact Nat.cast_lt.mpr hjm)]
      exact hZ j hjm
    · have hEq : j = ⟨m, hmR⟩ := Fin.ext (by dsimp; omega)
      subst hEq; dsimp only; rw [← hL, znth_append_last hS]

/-- Reading slot `j` back from `packRegs R regs` yields `regs j`. -/
@[simp] theorem znth_packRegs {R : Nat} (regs : Fin R → V) (j : Fin R) :
    znth (packRegs R regs) (j.val : V) = regs j :=
  (packRegsAux_props regs R (le_refl R)).2.2 j j.isLt

/-- Unpack an HFS sequence `rVec : V` into a register vector `Fin R → V`. -/
noncomputable def unpackRegs (R : Nat) (rVec : V) : Fin R → V :=
  fun j => znth rVec (j.val : V)

/-- Unpacking `packRegs R regs` recovers `regs` identically. -/
@[simp] theorem unpackRegs_packRegs {R : Nat} (regs : Fin R → V) :
    unpackRegs R (packRegs R regs) = regs :=
  funext fun j => znth_packRegs regs j

private theorem encodeSlotsVecDefAux_eval (R i d : Nat) (hid : i + d = R) (out rVec tail : V) :
    (encodeSlotsVecDefAux R i d).val.Evalb ![out, rVec, tail] ↔
      out = encodeSlotsFrom R (unpackRegs R rVec) tail i := by
  induction d generalizing i out with
  | zero =>
    have hge : ¬(i < R) := by omega
    ul_evalb_simp [encodeSlotsVecDefAux]; rw [encodeSlotsFrom]; simp [hge]
  | succ d ih =>
    have hi : i < R := by omega
    have h1 : (encodeSlotsVecDefAux R i (d + 1)).val.Evalb ![out, rVec, tail] ↔
        ∃ rest : V, rest = encodeSlotsFrom R (unpackRegs R rVec) tail (i + 1) ∧
          out = encodeSyms (znth rVec (i : V)) (0 ∷ rest) := by
      ul_evalb_simp [encodeSlotsVecDefAux, encodeSymsDef_eval, ih (i + 1) (by omega)]
    rw [h1]
    simp only [exists_eq_left]
    conv_rhs => rw [encodeSlotsFrom]
    simp only [hi, ↓reduceDIte, unpackRegs]

/-- Evaluation correspondence for `encodeSlotsVecDef`. -/
@[simp] theorem encodeSlotsVecDef_eval (R : Nat) (out rVec tail : V) :
    (encodeSlotsVecDef R).val.Evalb ![out, rVec, tail] ↔
      out = encodeSlotsFrom R (unpackRegs R rVec) tail 0 :=
  encodeSlotsVecDefAux_eval R 0 R (Nat.zero_add R) out rVec tail

/-- Unary word encoding `unaryWord n = 1^n = repeatAppend 1 0 n`. -/
noncomputable def unaryWord (n : V) : V := repeatAppend 1 0 n

/-- `𝚺ᴬ₁` graph formula for `unaryWord`. -/
def unaryWordDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “w n. !repeatDef w n 1 0”

/-- Graph correspondence for `unaryWordDef`. -/
@[simp] theorem unaryWordDef_eval (w n : V) : unaryWordDef.val.Evalb ![w, n] ↔ w = unaryWord n := by
  simp [unaryWordDef, unaryWord]

instance unaryWord_defined : 𝚺ᴬ₁-Function₁[V] unaryWord via unaryWordDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact unaryWordDef_eval _ _
instance unaryWord_definable : 𝚺ᴬ₁-Function₁[V] unaryWord := unaryWord_defined.to_definable

/-- `unaryWord 0 = 0`. -/
@[simp] theorem unaryWord_zero : unaryWord (0 : V) = 0 := by simp [unaryWord]

/-- `unaryWord (n + 1) = unaryWord n ⁀' 1`. -/
@[simp] theorem unaryWord_succ (n : V) : unaryWord (n + 1) = unaryWord n ⁀' 1 := by simp [unaryWord]

/-- `lh (unaryWord n) = n`. -/
@[simp] theorem lh_unaryWord (n : V) : lh (unaryWord n) = n := by
  unfold unaryWord; rw [repeat_length 1 0 n sequence_zero]; simp [← emptyset_def]

/-- Every `unaryWord n` is a normalized binary `Word`. -/
theorem unaryWord_word (n : V) : Word (unaryWord n) := by
  ul_fast_is1 V
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [word_zero]
  case succ k ih => rw [unaryWord_succ]; exact ih.append (by norm_num)

/-- Primitive-recursive blueprint reversing an HFS word `w` from index `k` downward (`revWordIter`). -/
def revWordBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z w. z = 0”
  succ := .mkSigma “u z i w. ∃ l idx b, !lhDef l w ∧ !subDef idx l (i + 1) ∧
    !znthDef b w idx ∧ !seqConsDef u z b”

/-- `PR.Construction` realizing `revWordBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def revWordConstruction : PR.Construction V revWordBlueprint where
  zero _ := 0
  succ v i z := z ⁀' znth (v 0) (lh (v 0) - (i + 1))
  zero_defined := .mk fun _ => by simp [revWordBlueprint]
  succ_defined := .mk fun _ => by simp [revWordBlueprint]

/-- Partial reversal of the last `k` bits of `w`. -/
noncomputable def revWordIter (w k : V) : V := revWordConstruction.result ![w] k

/-- Full bit-reversal of a binary word `w`. -/
noncomputable def revWord (w : V) : V := revWordIter w (lh w)

/-- `𝚺ᴬ₁` graph formula for `revWordIter` (`(out, k, w)`). -/
def revWordIterDef : 𝚺ᴬ₁.Semisentence 3 := revWordBlueprint.resultDef

/-- `𝚺ᴬ₁` graph formula for `revWord`. -/
def revWordDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “r w. ∃ l, !lhDef l w ∧ !revWordIterDef.val r l w”

/-- Graph correspondence for `revWordIterDef`. -/
@[simp] theorem revWordIterDef_eval (r k w : V) :
    revWordIterDef.val.Evalb ![r, k, w] ↔ r = revWordIter w k := by
  have hv : (fun _ : Fin 1 => w) = ![w] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [revWordIterDef, revWordIter, hv] using revWordConstruction.result_defined_iff ![r, k, w]

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `revWordIter` (`(out, w, k)`). -/
def revWordIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := revWordIterDef.rew (Rew.subst ![#0, #2, #1])

instance revWordIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k w => revWordIter w k) via revWordIterDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact revWordIterDef_eval _ _ _
instance revWordIter_definable : 𝚺ᴬ₁-Function₂[V] (fun k w => revWordIter w k) := revWordIter_defined.to_definable
instance revWordIter_ord_defined : 𝚺ᴬ₁-Function₂[V] revWordIter via revWordIterOrderedDef :=
  .mk fun _ => by simp [revWordIterOrderedDef]
instance revWordIter_ord_definable : 𝚺ᴬ₁-Function₂[V] revWordIter := revWordIter_ord_defined.to_definable

/-- Graph correspondence for `revWordDef`. -/
@[simp] theorem revWordDef_eval (r w : V) : revWordDef.val.Evalb ![r, w] ↔ r = revWord w := by
  ul_evalb_simp [revWordDef, revWord]

/-- Base case: `revWordIter w 0 = 0`. -/
@[simp] theorem revWordIter_zero (w : V) : revWordIter w 0 = 0 :=
  revWordConstruction.result_zero ![w]

/-- Step law: `revWordIter w (k + 1) = revWordIter w k ⁀' znth w (lh w - (k + 1))`. -/
@[simp] theorem revWordIter_succ (w k : V) :
    revWordIter w (k + 1) = revWordIter w k ⁀' znth w (lh w - (k + 1)) :=
  revWordConstruction.result_succ ![w] k

/-- `revWordIter w k` is a `Word` whenever `Word w` and `k ≤ lh w`. -/
theorem revWordIter_word {w k : V} (hw : Word w) (hk : k ≤ lh w) : Word (revWordIter w k) := by
  ul_fast_is1 V
  have hall : ∀ m : V, m ≤ lh w → Word (revWordIter w m) := by
    intro m; induction m using ISigma1.pi1_succ_induction
    · definability
    case zero => intro _; simp [word_zero]
    case succ m ih =>
      intro hm
      have hm_lt : m < lh w := lt_of_lt_of_le (lt_add_one m) hm
      have hsub_lt : lh w - (m + 1) < lh w := by
        have hpos : (0 : V) < m + 1 := add_pos_of_nonneg_of_pos (Arithmetic.zero_le m) Arithmetic.zero_lt_one
        have hsum : (lh w - (m + 1)) + (m + 1) = lh w := sub_add_self_of_le hm
        calc lh w - (m + 1) < (lh w - (m + 1)) + (m + 1) := lt_add_of_pos_right _ hpos
          _ = lh w := hsum
      rw [revWordIter_succ]
      exact (ih (le_of_lt hm_lt)).append (hw.2 _ hsub_lt)
  exact hall k hk

/-- `lh (revWordIter w k) = k` whenever `Word w` and `k ≤ lh w`. -/
theorem lh_revWordIter {w k : V} (hw : Word w) (hk : k ≤ lh w) : lh (revWordIter w k) = k := by
  ul_fast_is1 V
  have hall : ∀ m : V, m ≤ lh w → lh (revWordIter w m) = m := by
    intro m; induction m using ISigma1.pi1_succ_induction
    · definability
    case zero => intro _; simp
    case succ m ih =>
      intro hm
      have hle : m ≤ lh w := le_trans le_self_add hm
      rw [revWordIter_succ, (revWordIter_word hw hle).1.lh_seqCons, ih hle]
  exact hall k hk

/-- `Word (revWord w)` whenever `Word w`. -/
theorem revWord_word {w : V} (hw : Word w) : Word (revWord w) :=
  revWordIter_word hw (le_refl _)

/-- `lh (revWord w) = lh w` whenever `Word w`. -/
@[simp] theorem lh_revWord {w : V} (hw : Word w) : lh (revWord w) = lh w :=
  lh_revWordIter hw (le_refl _)


end Section2ACodecs

section Section2AWRunV
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Evaluation correspondence for `wStateVecDef`. -/
@[simp] theorem wStateVecDef_eval (R : Nat) (s q rVec wl tailW ql qr tr : V) :
    (wStateVecDef R).val.Evalb ![s, q, rVec, wl, tailW, ql, qr, tr] ↔
      s = WState q (unpackRegs R rVec) wl tailW ql qr tr := by
  ul_fast_pa V
  ul_evalb_simp [wStateVecDef, encodeSlotsVecDef_eval, WState]

/-- Semantic reachability predicate `WReachAt` corresponding to `wReachDef`. -/
def WReachAt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (R : Nat)
    (qIn qOut e param rVecIn rVecOut budget : V) : Prop :=
  ∀ wl tailW ql qr tr : V,
    AllBlank wl → AllBlank tailW → AllBlank ql → AllBlank qr →
    ∃ tailW' ql' qr' tr' dt : V,
      AllBlank tailW' ∧ AllBlank ql' ∧ AllBlank qr' ∧ dt ≤ budget ∧
      runOracle OVal hO param e
        (WState qIn (unpackRegs R rVecIn) wl tailW ql qr tr) dt =
        WState qOut (unpackRegs R rVecOut) wl tailW' ql' qr' tr'

/-- Evaluation correspondence for `wReachDef`. -/
@[simp] theorem wReachDef_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (R : Nat)
    (qIn qOut e param rVecIn rVecOut budget : V) :
    (wReachDef OValDef R).Evalb ![qIn, qOut, e, param, rVecIn, rVecOut, budget] ↔
      WReachAt hO R qIn qOut e param rVecIn rVecOut budget := by
  ul_fast_pa V
  have hRun : ∀ r dt e0 p0 s0 : V,
      (runOracleBlueprint OValDef).resultDef.val.Evalb ![r, dt, e0, p0, s0] ↔
        r = runOracle OVal hO p0 e0 s0 dt := fun r dt e0 p0 s0 => by
    simp [runOracle, Matrix.fun_eq_vec_three,
      (runOracleConstruction OVal OValDef hO).result_defined_iff]
  ul_evalb_simp [wReachDef, WReachAt, allBlankDef_eval, wStateVecDef_eval, hRun]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Reflexivity of `WReachAt` (`0` transitions). -/
theorem WReachAt.refl {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (R : Nat) (q e param rVec : V) :
    WReachAt hO R q q e param rVec rVec 0 := fun _ tailW ql qr tr _ htW hql hqr =>
  ⟨tailW, ql, qr, tr, 0, htW, hql, hqr, le_refl 0, by rw [runOracle_zero]⟩

/-- Transitivity of `WReachAt` (adding step budgets). -/
theorem WReachAt.trans {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat}
    {q0 q1 q2 e param r0 r1 r2 b1 b2 : V}
    (h1 : WReachAt hO R q0 q1 e param r0 r1 b1)
    (h2 : WReachAt hO R q1 q2 e param r1 r2 b2) :
    WReachAt hO R q0 q2 e param r0 r2 (b1 + b2) := fun wl tailW ql qr tr hwl htW hql hqr => by
  obtain ⟨t1, ql1, q1', tr1, dt1, ht1, hql1, hq1', hdt1, hr1⟩ := h1 wl tailW ql qr tr hwl htW hql hqr
  obtain ⟨t2, ql2, q2', tr2, dt2, ht2, hql2, hq2', hdt2, hr2⟩ := h2 wl t1 ql1 q1' tr1 hwl ht1 hql1 hq1'
  exact ⟨t2, ql2, q2', tr2, dt1 + dt2, ht2, hql2, hq2', add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Budget weakening for `WReachAt`. -/
theorem WReachAt.weaken {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat}
    {q0 q1 e param r0 r1 b1 b2 : V} (h : WReachAt hO R q0 q1 e param r0 r1 b1) (hle : b1 ≤ b2) :
    WReachAt hO R q0 q1 e param r0 r1 b2 := fun wl tailW ql qr tr hwl htW hql hqr => by
  obtain ⟨t1, ql1, q1', tr1, dt1, ht1, hql1, hq1', hdt1, hr1⟩ := h wl tailW ql qr tr hwl htW hql hqr
  exact ⟨t1, ql1, q1', tr1, dt1, ht1, hql1, hq1', hdt1.trans hle, hr1⟩

/-- Relocatable transcript-erased big-step execution of `P : WProg R` in `Peano`:
for every installed program `(p, base, exits)` and blank margins `(wl, tailW, ql, qr)` with any
initial transcript `tr`, execution reaches `exits exIdx` with output registers `regs'` and blank
margins in `dt` transitions (`1 ≤ dt ≤ budget`). -/
def WRunV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    (P : WProg R) (param : V) (regs regs' : Fin R → V) (exIdx : Fin 3) (budget : V) : Prop :=
  ∀ (p : OracleTapeMachine.Program) (base : Nat) (exits : Fin 3 → Nat),
    OInstalled (compileWProg P) p base exits →
    ∀ wl tailW ql qr tr : V, AllBlank wl ∧ AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr →
      ∃ tailW' ql' qr' tr' dt : V,
        AllBlank tailW' ∧ AllBlank ql' ∧ AllBlank qr' ∧ 1 ≤ dt ∧ dt ≤ budget ∧
        runOracle OVal hO param ((Encodable.encode p : Nat) : V)
          (WState (base : V) regs wl tailW ql qr tr) dt =
          WState (exits exIdx : V) regs' wl tailW' ql' qr' tr'

/-- Lift any `WExecV` derivation into `WRunV`. -/
theorem WExecV.toWRunV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {P : WProg R}
    {param : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {budget : V}
    (h : ∀ tr : V, ∃ tr' : V, WExecV hO P param regs regs' tr tr' exIdx budget) :
    WRunV hO P param regs regs' exIdx budget := fun p base exits hInst wl tailW ql qr tr hB => by
  obtain ⟨tr', hE⟩ := h tr
  obtain ⟨t', ql', qr', dt, ht', hql', hqr', h1, hdt, hr⟩ := hE p base exits hInst wl tailW ql qr hB
  exact ⟨t', ql', qr', tr', dt, ht', hql', hqr', h1, hdt, hr⟩

/-- Budget weakening for `WRunV`. -/
theorem WRunV.weaken {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {P : WProg R}
    {param : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {b1 b2 : V}
    (h : WRunV hO P param regs regs' exIdx b1) (hle : b1 ≤ b2) :
    WRunV hO P param regs regs' exIdx b2 := fun p base exits hInst wl tailW ql qr tr hB => by
  obtain ⟨t', ql', qr', tr', dt, ht', hql', hqr', h1, hdt, hr⟩ := h p base exits hInst wl tailW ql qr tr hB
  exact ⟨t', ql', qr', tr', dt, ht', hql', hqr', h1, hdt.trans hle, hr⟩

/-- `.nop` executes in `1` step, exiting `0`. -/
theorem WRunV.nop {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) :
    WRunV hO .nop param regs regs 0 1 :=
  WExecV.toWRunV fun tr => ⟨tr, WExecV.nop hO param regs tr⟩

/-- `.haltAccept` executes in `1` step, exiting `1`. -/
theorem WRunV.haltAccept {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) :
    WRunV hO .haltAccept param regs regs 1 1 :=
  WExecV.toWRunV fun tr => ⟨tr, WExecV.haltAccept hO param regs tr⟩

/-- `.haltReject` executes in `1` step, exiting `2`. -/
theorem WRunV.haltReject {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (param : V) (regs : Fin R → V) :
    WRunV hO .haltReject param regs regs 2 1 :=
  WExecV.toWRunV fun tr => ⟨tr, WExecV.haltReject hO param regs tr⟩

/-- `.push r b` appends bit `b` to `regs r` in `≤ 10 * totLen regs + 10 * R + 6` steps. -/
theorem WRunV.push {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) (b : Bool)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) :
    WRunV hO (.push r b) param regs (slotSet regs r (regs r ⁀' (if b then 1 else 0)))
      0 (10 * totLen regs + 10 * (R : V) + 6) :=
  WExecV.toWRunV fun tr => ⟨tr, WExecV.push hO r b param regs tr hW⟩

/-- `.popBranch r onE on0 on1` when `regs r = 0`. -/
theorem WRunV.popBranch_empty {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {onE on0 on1 : WProg R}
    {param : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {bE : V}
    (hW : AllWords regs) (hr0 : regs r = 0)
    (hE : WRunV hO onE param regs regs' exIdx bE) :
    WRunV hO (.popBranch r onE on0 on1) param regs regs' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bE) := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hHead, hC0, _, _⟩ := hInst.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).1 hr0
  simp only [oExits3_0, oEntry_pos (compileWProg_len_pos onE)] at hr1
  obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
    hE p _ exits hC0 wl t1 ql q1 tr ⟨hB.1, ht1, hB.2.2.1, hq1⟩
  exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
    add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- `.popBranch r onE on0 on1` when `regs r = w' ⁀' b` (`b ∈ {0, 1}`). -/
theorem WRunV.popBranch_bit {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {onE on0 on1 : WProg R}
    {param w' b : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {bSub : V}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hSub : WRunV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' exIdx bSub) :
    WRunV hO (.popBranch r onE on0 on1) param regs regs' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bSub) := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hHead, _, hC1, hC2⟩ := hInst.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hSub
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC1 wl t1 ql q1 tr ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hSub
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC2 wl t1 ql q1 tr ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Sequential composition of `WRunV` when `p1` continues (`exit 0`). -/
theorem WRunV.seq_cont {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {p1 p2 : WProg R}
    {param : V} {regs0 regs1 regs2 : Fin R → V} {exIdx : Fin 3} {b1 b2 : V}
    (h1 : WRunV hO p1 param regs0 regs1 0 b1)
    (h2 : WRunV hO p2 param regs1 regs2 exIdx b2) :
    WRunV hO (.seq p1 p2) param regs0 regs2 exIdx (b1 + b2) := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hI1, hI2⟩ := hInst.seq3Pass_parts
  obtain ⟨t1, ql1, q1, tr1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩ := h1 p base _ hI1 wl tailW ql qr tr hB
  simp only [oExits3_0, oEntry_pos (compileWProg_len_pos p2)] at hr1
  obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
    h2 p _ exits hI2 wl t1 ql1 q1 tr1 ⟨hB.1, ht1, hql1, hq1⟩
  exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
    add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Short-circuiting sequential composition of `WRunV` when `p1` halts (`exIdx ≠ 0`). -/
theorem WRunV.seq_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {p1 p2 : WProg R}
    {param : V} {regs0 regs1 : Fin R → V} {exIdx : Fin 3} {b1 : V}
    (hNe : exIdx ≠ 0) (h1 : WRunV hO p1 param regs0 regs1 exIdx b1) :
    WRunV hO (.seq p1 p2) param regs0 regs1 exIdx b1 := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hI1, _⟩ := hInst.seq3Pass_parts
  obtain ⟨t1, ql1, q1, tr1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩ := h1 p base _ hI1 wl tailW ql qr tr hB
  have hEx : oExits3 (oEntry (compileWProg p2) (base + (compileWProg p1).len) exits)
      (exits 1) (exits 2) exIdx = exits exIdx := by
    rcases exIdx with ⟨i, hi⟩
    match i with
    | 0 => exact absurd rfl hNe
    | 1 | 2 => rfl
    | _ + 3 => omega
  rw [hEx] at hr1
  exact ⟨t1, ql1, q1, tr1, dt1, ht1, hql1, hq1, h1a, hdt1, hr1⟩

/-- Oracle query branch rule for `WRunV`. -/
theorem WRunV.queryBranch {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {bSub : V}
    (hW : AllWords regs)
    (hSub : WRunV hO (if OVal param (regs r) = 1 then on1 else on0) param regs regs' exIdx bSub) :
    WRunV hO (.queryBranch r on0 on1) param regs regs' exIdx
      ((9 * totLen regs + 4 * (R : V) + 9) + bSub) := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hQ, hC0, hC1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨ql1, q1, dt1, hql1, hq1, h1a, hdt1, hr1⟩ :=
    querySlotBlock_execV hO r hQ param regs wl tailW ql qr tr hW hB
  by_cases hAns : OVal param (regs r) = 1
  · simp only [hAns, ↓reduceIte, oExits2_1, oEntry_pos (compileWProg_len_pos on1)] at hr1 hSub
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC1 wl tailW ql1 q1 (tr ⁀' regs r) ⟨hB.1, hB.2.1, hql1, hq1⟩
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩
  · simp only [hAns, ↓reduceIte, oExits2_0, oEntry_pos (compileWProg_len_pos on0)] at hr1 hSub
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hSub p _ exits hC0 wl tailW ql1 q1 (tr ⁀' regs r) ⟨hB.1, hB.2.1, hql1, hq1⟩
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Empty exit of `.whilePop r on0 on1` for `WRunV`. -/
theorem WRunV.whilePop_empty {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) (on0 on1 : WProg R)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) (hr0 : regs r = 0) :
    WRunV hO (.whilePop r on0 on1) param regs regs 0 (10 * totLen regs + 10 * (R : V) + 6) :=
  WExecV.toWRunV fun tr => ⟨tr, WExecV.whilePop_empty hO r on0 on1 param regs tr hW hr0⟩

/-- Single continuing iteration of `.whilePop r on0 on1` returning to `base` in `WReachAt` form. -/
theorem WRunV.whilePop_iter_reach {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (hInst : OInstalled (compileWProg (.whilePop r on0 on1)) p base exits)
    {param w' b : V} {regs regs' : Fin R → V} {bBody : V}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hBody : WRunV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' 0 bBody) :
    WReachAt hO R (base : V) (base : V) ((Encodable.encode p : Nat) : V) param
      (packRegs R regs) (packRegs R regs') ((10 * totLen regs + 10 * (R : V) + 6) + bBody) := by
  intro wl tailW ql qr tr hwl htW hql hqr
  simp only [unpackRegs_packRegs]
  have hHeadPos : 0 < (popHeadBlock R r).len := by
    simp only [popHeadBlock, OBlock.seq, OBlock.seq3, OBlock.atom_len, OBlock.branchW_len]; omega
  obtain ⟨hHead, hB0, hB1⟩ := hInst.loop3_parts hHeadPos
  obtain ⟨t1, q1, dt1, ht1, hq1, _, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW ⟨hwl, htW, hql, hqr⟩).2 w' b hw' hb heq
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hBody
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB0 wl t1 ql q1 tr ⟨hwl, ht1, hql, hq1⟩
    simp only [oExits3_0] at hr2
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hBody
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB1 wl t1 ql q1 tr ⟨hwl, ht1, hql, hq1⟩
    simp only [oExits3_0] at hr2
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Generic `Peano` loop-induction combinator for `WRunV`: given a `ℒₒᵣ`-definable trajectory
`stepFn k = ⟪packRegs R (regs k), B k⟫` (`via StepDef` with parameter `pV`), if each step `k < n`
is a continuing iteration of `.whilePop r on0 on1` within budget `dB k` (`B k + dB k ≤ B (k + 1)`),
and at `k = n` the loop finishes with `WRunV` exiting `exIdx` to `regsEnd` within `bEnd`, then
the whole loop runs from `regs 0` to `regsEnd` in `≤ B n + bEnd` transitions. -/
theorem WRunV.whilePop_ind {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    (StepDef : ArithmeticSemisentence 3) (pV : V)
    (regs : V → Fin R → V) (B : V → V)
    (hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, pV] ↔ out = ⟪packRegs R (regs k), B k⟫)
    {param n : V} {regsEnd : Fin R → V} {exIdx : Fin 3} {bEnd : V}
    (hStep : ∀ k : V, k < n →
      ∃ w' b dB : V, AllWords (regs k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regs k r = w' ⁀' b ∧
        B k + ((10 * totLen (regs k) + 10 * (R : V) + 6) + dB) ≤ B (k + 1) ∧
        WRunV hO (if b = 0 then on0 else on1) param (slotSet (regs k) r w') (regs (k + 1)) 0 dB)
    (hEnd : WRunV hO (.whilePop r on0 on1) param (regs n) regsEnd exIdx bEnd) :
    WRunV hO (.whilePop r on0 on1) param (regs 0) regsEnd exIdx (B n + bEnd) := by
  ul_fast_pa V
  intro p base exits hInst wl tailW ql qr tr hB
  let φ : ArithmeticSemisentence 6 :=
    “k n pV qB e param. k ≤ n → ∃ z0 zk rv0 rvk bk,
      !StepDef z0 0 pV ∧ !StepDef zk k pV ∧ !pi₁Def rv0 z0 ∧ !pi₁Def rvk zk ∧ !pi₂Def bk zk ∧
      !(wReachDef OValDef R) qB qB e param rv0 rvk bk”
  have hInd : ∀ k : V, k ≤ n →
      WReachAt hO R (base : V) (base : V) ((Encodable.encode p : Nat) : V) param
        (packRegs R (regs 0)) (packRegs R (regs k)) (B k) := by
    intro k
    refine pa_ind_param φ ![n, pV, (base : V), ((Encodable.encode p : Nat) : V), param]
      (fun k => k ≤ n → WReachAt hO R (base : V) (base : V) ((Encodable.encode p : Nat) : V) param
        (packRegs R (regs 0)) (packRegs R (regs k)) (B k))
      (fun k => by ul_evalb_simp [φ, hStepDef, wReachDef_eval])
      (fun _ => (WReachAt.refl hO R (base : V) _ param _).weaken (Arithmetic.zero_le (B 0)))
      (fun k ih hk1 => ?_) k
    have hk : k < n := lt_of_lt_of_le (lt_add_one k) hk1
    obtain ⟨w', b, dB, hWk, hw', hb, hEq, hBle, hBody⟩ := hStep k hk
    have hIter := WRunV.whilePop_iter_reach hInst hWk hw' hb hEq hBody
    exact ((ih (le_of_lt hk)).trans hIter).weaken hBle
  obtain ⟨t1, ql1, q1, tr1, dt1, ht1, hql1, hq1, hdt1, hr1⟩ :=
    hInd n (le_refl n) wl tailW ql qr tr hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  simp only [unpackRegs_packRegs] at hr1
  obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, h1b, hdt2, hr2⟩ :=
    hEnd p base exits hInst wl t1 ql1 q1 tr1 ⟨hB.1, ht1, hql1, hq1⟩
  exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1b.trans le_add_self,
    add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Lift a `WRunV` acceptance derivation (`exIdx = 1`) to `evalWordCodeV` and `evalOracle`. -/
theorem WRunV.to_accept {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} (hR : 0 < R) {P : WProg R}
    {param x y budget : V} {regs' : Fin R → V} (hx : Word x)
    (hW' : AllWords regs') (hy0 : regs' ⟨0, hR⟩ = y)
    (hRun : WRunV hO P param (initRegs R x) regs' 1 budget) :
    evalWordCodeV OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = y + 1 ∧
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = 2 := by
  ul_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  have hBodyInst := compileWProgTop_body_installed P
  have hInit := (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  obtain ⟨tailW, htW, hRunInit⟩ := initSlotsBlock_execV hO hR hInit param x hx
  obtain ⟨tailW', ql', qr', tr', dt, _, _, _, _, hdt, hRunBody⟩ :=
    hRun (compileWProgTop P) (initSlotsBlock R).len _ hBodyInst 0 tailW 0 0 0
      ⟨allBlank_zero, htW, allBlank_zero, allBlank_zero⟩
  have hInit' : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
      WState ((initSlotsBlock R).len : V) (initRegs R x) 0 tailW 0 0 0 := by
    simpa [compileWProgCode, oExits1_0, Nat.zero_add, oEntry_pos (compileWProg_len_pos P)] using hRunInit
  have hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + dt) =
      WState (B.len : V) regs' 0 tailW' ql' qr' tr' := by
    rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit']
    simpa [compileWProgCode, B, oExits3_1] using hRunBody
  obtain ⟨hwAt, hoAt⟩ := compileWProgTop_accept_from_WState hO hR P hW' hy0 hAt
  have hle : (2 * lh x + 2 * (R : V) + 5) + dt + 1 ≤ (2 * lh x + 2 * (R : V) + 5) + budget + 1 :=
    add_le_add_left (add_le_add_right hdt _) 1
  exact ⟨evalWordCodeV_mono OVal hO hle hwAt, evalOracle_mono OVal hO hle (by rw [hoAt]; norm_num) ▸ hoAt⟩

/-- Lift a `WRunV` rejection/fallthrough derivation (`exIdx = 0 ∨ exIdx = 2`) to `evalOracle = 1`. -/
theorem WRunV.to_reject {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} (hR : 0 < R) {P : WProg R}
    {param x budget : V} {regs' : Fin R → V} {exIdx : Fin 3} (hx : Word x)
    (hEx : exIdx = 0 ∨ exIdx = 2)
    (hRun : WRunV hO P param (initRegs R x) regs' exIdx budget) :
    evalOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + budget + 1) = 1 := by
  ul_fast_pa V
  let B := (initSlotsBlock R).seq (compileWProg P)
  have hBodyInst := compileWProgTop_body_installed P
  have hInit := (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  obtain ⟨tailW, htW, hRunInit⟩ := initSlotsBlock_execV hO hR hInit param x hx
  obtain ⟨tailW', ql', qr', tr', dt, _, _, _, _, hdt, hRunBody⟩ :=
    hRun (compileWProgTop P) (initSlotsBlock R).len _ hBodyInst 0 tailW 0 0 0
      ⟨allBlank_zero, htW, allBlank_zero, allBlank_zero⟩
  have hInit' : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x (2 * lh x + 2 * (R : V) + 5) =
      WState ((initSlotsBlock R).len : V) (initRegs R x) 0 tailW 0 0 0 := by
    simpa [compileWProgCode, oExits1_0, Nat.zero_add, oEntry_pos (compileWProg_len_pos P)] using hRunInit
  have hExitEq : oExits3 (B.len + 1) B.len (B.len + 1) exIdx = B.len + 1 := by
    rcases hEx with rfl | rfl <;> rfl
  have hAt : execOracle OVal hO param ((compileWProgCode P : Nat) : V) x ((2 * lh x + 2 * (R : V) + 5) + dt) =
      WState ((B.len + 1 : Nat) : V) regs' 0 tailW' ql' qr' tr' := by
    rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit']
    simpa [compileWProgCode, B, hExitEq] using hRunBody
  have hoAt := compileWProgTop_reject_from_WState hO P hAt
  have hle : (2 * lh x + 2 * (R : V) + 5) + dt + 1 ≤ (2 * lh x + 2 * (R : V) + 5) + budget + 1 :=
    add_le_add_left (add_le_add_right hdt _) 1
  exact (evalOracle_mono OVal hO hle (by rw [hoAt]; norm_num)).trans hoAt

end Section2AWRunV

/-- `𝚺ᴬ₁` recursive formula updating slot `r` in a packed `R`-register vector `rVec`. -/
def vecSetDefAux (R : Nat) (r : Fin R) : Nat → 𝚺ᴬ₁.Semisentence 3
  | 0 => .mkSigma “out rVec w. out = 0”
  | k + 1 =>
    if k = r.val then
      .mkSigma “out rVec w. ∃ prev, !(vecSetDefAux R r k).val prev rVec w ∧ !seqConsDef out prev w”
    else
      .mkSigma “out rVec w. ∃ prev v, !(vecSetDefAux R r k).val prev rVec w ∧
        !znthDef v rVec ↑k ∧ !seqConsDef out prev v”

/-- `𝚺ᴬ₁` formula for `packRegs R (slotSet (unpackRegs R rVec) r w)`. -/
def vecSetDef (R : Nat) (r : Fin R) : 𝚺ᴬ₁.Semisentence 3 :=
  vecSetDefAux R r R

/-! ## Section 2B: Verified `WordVM` Subroutine Library -/


section Section2BLibProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem vecSetDefAux_eval {R : Nat} (r : Fin R) (k : Nat) (hk : k ≤ R) (out rVec w : V) :
    (vecSetDefAux R r k).val.Evalb ![out, rVec, w] ↔
      out = packRegsAux (slotSet (unpackRegs R rVec) r w) k := by
  ul_fast_pa V
  induction k generalizing out with
  | zero => ul_evalb_simp [vecSetDefAux, packRegsAux]
  | succ m ih =>
    have hmR : m < R := by omega
    by_cases hmr : m = r.val
    · have hEq : (⟨m, hmR⟩ : Fin R) = r := Fin.ext hmr
      unfold vecSetDefAux; rw [ite_eq_left hmr]
      ul_evalb_simp [ih (by omega), packRegsAux, hmR, ↓reduceDIte, hEq, slotSet, ↓reduceIte]
    · have hNe : (⟨m, hmR⟩ : Fin R) ≠ r := fun h => hmr (congrArg Fin.val h)
      unfold vecSetDefAux; rw [ite_eq_right hmr]
      ul_evalb_simp [ih (by omega), packRegsAux, hmR, ↓reduceDIte, hNe, slotSet, unpackRegs, ↓reduceIte]

/-- Graph correspondence for `vecSetDef`. -/
@[simp] theorem vecSetDef_eval {R : Nat} (r : Fin R) (out rVec w : V) :
    (vecSetDef R r).val.Evalb ![out, rVec, w] ↔
      out = packRegs R (slotSet (unpackRegs R rVec) r w) :=
  vecSetDefAux_eval r R (le_refl R) out rVec w

/-- TotLen bound when modifying one slot `r` to a word of length `≤ lh (regs r)`. -/
theorem totLen_slotSet_le_of_le {R : Nat} {regs : Fin R → V} {r : Fin R} {w : V}
    (hw : lh w ≤ lh (regs r)) : totLen (slotSet regs r w) ≤ totLen regs := by
  ul_fast_pa V
  have hL : ∀ n i : Nat, i + n ≤ R →
      slotSum R (slotSet regs r w) i n ≤ slotSum R regs i n := by
    intro n; induction n with
    | zero => intro _ _; simp [slotSum]
    | succ m ih =>
      intro i him
      have hi : i < R := by omega
      simp only [slotSum, hi, ↓reduceDIte]
      have hhd : lh (slotSet regs r w ⟨i, hi⟩) ≤ lh (regs ⟨i, hi⟩) := by
        by_cases hEq : (⟨i, hi⟩ : Fin R) = r
        · subst hEq; simpa [slotSet] using hw
        · simp [slotSet, hEq]
      exact add_le_add hhd (ih (i + 1) (by omega))
  exact hL R 0 (by omega)

/-- TotLen identity when modifying one slot `r` to `w`:
`totLen (slotSet regs r w) + lh (regs r) = totLen regs + lh w`. -/
theorem totLen_slotSet_add {R : Nat} (regs : Fin R → V) (r : Fin R) (w : V) :
    totLen (slotSet regs r w) + lh (regs r) = totLen regs + lh w := by
  ul_fast_pa V
  have hS : ∀ n i : Nat, i + n ≤ R →
      slotSum R (slotSet regs r w) i n + (if i ≤ r.val ∧ r.val < i + n then lh (regs r) else 0) =
        slotSum R regs i n + (if i ≤ r.val ∧ r.val < i + n then lh w else 0) := by
    intro n; induction n with
    | zero =>
      intro i _
      have hF : ¬(i ≤ r.val ∧ r.val < i) := by omega
      simp [slotSum, hF]
    | succ m ih =>
      intro i him
      have hi : i < R := by omega
      simp only [slotSum, hi, ↓reduceDIte]
      have hrec := ih (i + 1) (by omega)
      by_cases hEq : i = r.val
      · have hrEq : (⟨i, hi⟩ : Fin R) = r := Fin.ext hEq
        have hIn : i ≤ r.val ∧ r.val < i + (m + 1) := by omega
        have hOut : ¬(i + 1 ≤ r.val ∧ r.val < i + 1 + m) := by omega
        rw [ite_eq_right hOut, ite_eq_right hOut, add_zero, add_zero] at hrec
        rw [ite_eq_left hIn, ite_eq_left hIn, hrEq, show slotSet regs r w r = w by simp [slotSet], hrec]
        ac_rfl
      · have hrNe : (⟨i, hi⟩ : Fin R) ≠ r := fun h => hEq (congrArg Fin.val h)
        have hIff : (i ≤ r.val ∧ r.val < i + (m + 1)) ↔ (i + 1 ≤ r.val ∧ r.val < i + 1 + m) := by omega
        simp only [slotSet, hrNe, ↓reduceIte, hIff]
        calc lh (regs ⟨i, hi⟩) + slotSum R (slotSet regs r w) (i + 1) m +
              (if i + 1 ≤ r.val ∧ r.val < i + 1 + m then lh (regs r) else 0)
            = lh (regs ⟨i, hi⟩) + (slotSum R (slotSet regs r w) (i + 1) m +
              (if i + 1 ≤ r.val ∧ r.val < i + 1 + m then lh (regs r) else 0)) := by ac_rfl
          _ = lh (regs ⟨i, hi⟩) + (slotSum R regs (i + 1) m +
              (if i + 1 ≤ r.val ∧ r.val < i + 1 + m then lh w else 0)) := by rw [hrec]
          _ = lh (regs ⟨i, hi⟩) + slotSum R regs (i + 1) m +
              (if i + 1 ≤ r.val ∧ r.val < i + 1 + m then lh w else 0) := by ac_rfl
  have h0 := hS R 0 (by omega)
  have hIn : 0 ≤ r.val ∧ r.val < 0 + R := ⟨Nat.zero_le _, by have := r.isLt; omega⟩
  rw [ite_eq_left hIn, ite_eq_left hIn] at h0
  exact h0

/-- Upper bound `totLen (slotSet regs r w) ≤ totLen regs + lh w` for any single-slot update. -/
theorem totLen_slotSet_le_add {R : Nat} (regs : Fin R → V) (r : Fin R) (w : V) :
    totLen (slotSet regs r w) ≤ totLen regs + lh w := by
  rw [← totLen_slotSet_add regs r w]; exact le_self_add

/-- Any single register's length is bounded by `totLen regs`. -/
theorem lh_slot_le_totLen {R : Nat} (regs : Fin R → V) (r : Fin R) :
    lh (regs r) ≤ totLen regs := by
  have h := totLen_slotSet_add regs r 0
  have h0 : lh (0 : V) = 0 := by simp
  rw [h0, add_zero] at h
  rw [← h]; exact le_add_self


/-- Uniform per-operation physical transition bound when `totLen regs ≤ M`. -/
noncomputable def wUnit (R : Nat) (M : V) : V :=
  10 * M + 10 * (R : V) + 10

/-- Single push/pop physical step cost is bounded by `wUnit R M` whenever `totLen regs ≤ M`. -/
theorem wStep_le_wUnit {R : Nat} {regs : Fin R → V} {M : V} (hM : totLen regs ≤ M) :
    10 * totLen regs + 10 * (R : V) + 6 ≤ wUnit R M := by
  ul_fast_pa V
  dsimp only [wUnit]
  exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hM) _) 6).trans
    (add_le_add_right (by norm_num) _)

/-- Lower bound `1 ≤ wUnit R M`. -/
theorem one_le_wUnit (R : Nat) (M : V) : (1 : V) ≤ wUnit R M := by
  dsimp only [wUnit]; exact le_trans (by norm_num) le_add_self

/-- Monotonicity of `wUnit R` in the total-length bound `M`. -/
theorem wUnit_mono {R : Nat} {M₁ M₂ : V} (h : M₁ ≤ M₂) : wUnit R M₁ ≤ wUnit R M₂ :=
  add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left h) _) 10

/-- Sequence extensionality for normalized binary words in `Peano`. -/
theorem word_ext {u v : V} (hu : Word u) (hv : Word v) (hlh : lh u = lh v)
    (hznth : ∀ i < lh u, znth u i = znth v i) : u = v := by
  ul_fast_pa V
  have hall : ∀ k : V, k ≤ lh u → sliceWord u 0 k = sliceWord v 0 k := by
    intro k
    let φ : ArithmeticSemisentence 3 :=
      “k u v. ∃ lu su sv, !lhDef lu u ∧ !sliceWordDef.val su u 0 k ∧ !sliceWordDef.val sv v 0 k ∧
        (k ≤ lu → su = sv)”
    refine pa_ind_param φ ![u, v]
      (fun k => k ≤ lh u → sliceWord u 0 k = sliceWord v 0 k)
      (fun k => by ul_evalb_simp [φ])
      (fun _ => by simp)
      (fun k ih hk1 => by
        have hk : k < lh u := lt_of_lt_of_le (lt_add_one k) hk1
        rw [sliceWord_succ, sliceWord_succ, zero_add, ih (le_of_lt hk), hznth k hk]) k
  have hfull := hall (lh u) (le_refl _)
  rw [sliceWord_self hu.1, hlh, sliceWord_self hv.1] at hfull
  exact hfull

/-- Right-identity of `concatWord` on normalized words. -/
@[simp] theorem concatWord_zero_right {u : V} (hu : Word u) : concatWord u 0 = u := by
  apply word_ext (concatWord_word u 0) hu
  · simp [length_of_word hu]
  · intro i hi
    rw [concatWord_lh, length_of_word hu, WordNormalization.length_zero, add_zero] at hi
    rw [concatWord_znth_left u 0 (by rwa [length_of_word hu]), norm_of_word hu]

/-- Left-identity of `concatWord` on normalized words. -/
@[simp] theorem concatWord_zero_left {v : V} (hv : Word v) : concatWord 0 v = v := by
  apply word_ext (concatWord_word 0 v) hv
  · simp [length_of_word hv]
  · intro i hi
    rw [concatWord_lh, WordNormalization.length_zero, zero_add, length_of_word hv] at hi
    have h := concatWord_znth_right (0 : V) v (by rwa [length_of_word hv])
    simpa [WordNormalization.length_zero, norm_of_word hv] using h

/-- Right-append law for `concatWord`. -/
theorem concatWord_seqCons {u v b : V} (hu : Word u) (hv : Word v) (hb : b < 2) :
    concatWord u (v ⁀' b) = concatWord u v ⁀' b := by
  ul_fast_pa V
  have hvb : Word (v ⁀' b) := hv.append hb
  apply word_ext (concatWord_word u (v ⁀' b)) ((concatWord_word u v).append hb)
  · rw [concatWord_lh, (concatWord_word u v).1.lh_seqCons, concatWord_lh,
      length_of_word hu, length_of_word hvb, length_of_word hv, hv.1.lh_seqCons, add_assoc]
  · intro i hi
    rw [concatWord_lh, length_of_word hu, length_of_word hvb, hv.1.lh_seqCons] at hi
    by_cases hiu : i < lh u
    · rw [concatWord_znth_left u (v ⁀' b) (by rwa [length_of_word hu]), norm_of_word hu,
        znth_append_old (concatWord_word u v).1
          (by rw [concatWord_lh, length_of_word hu, length_of_word hv]; exact lt_of_lt_of_le hiu le_self_add),
        concatWord_znth_left u v (by rwa [length_of_word hu]), norm_of_word hu]
    · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt hiu)
      have hjLt : j < lh v + 1 := by
        rw [hj] at hi; exact (add_lt_add_iff_left (lh u)).mp hi
      rw [hj, ← length_of_word hu, concatWord_znth_right u (v ⁀' b)
        (by rw [length_of_word hvb, hv.1.lh_seqCons]; exact hjLt), norm_of_word hvb]
      rcases lt_or_eq_of_le (lt_iff_succ_le.mp hjLt) with hjl | hjeq
      · have hjl' : j < lh v := (add_lt_add_iff_right 1).mp (by simpa using hjl)
        rw [znth_append_old hv.1 hjl',
          znth_append_old (concatWord_word u v).1
            (by rw [concatWord_lh, length_of_word hv]; exact add_lt_add_right hjl' _),
          concatWord_znth_right u v (by rwa [length_of_word hv]), norm_of_word hv]
      · have hjv : j = lh v := (add_left_inj 1).mp hjeq
        rw [hjv, znth_append_last hv.1,
          show wlen u + lh v = lh (concatWord u v) by rw [concatWord_lh, length_of_word hv],
          znth_append_last (concatWord_word u v).1]

/-- Indexing into `revWordIter w k` reverses the trailing `k` bits of `w`. -/
theorem znth_revWordIter {w k j : V} (hw : Word w) (hk : k ≤ lh w) (hj : j < k) :
    znth (revWordIter w k) j = znth w (lh w - (j + 1)) := by
  ul_fast_pa V
  have hall : ∀ m : V, m ≤ lh w → j < m → znth (revWordIter w m) j = znth w (lh w - (j + 1)) := by
    intro m
    let φ : ArithmeticSemisentence 3 :=
      “m w j. ∃ lw rm b1 b2 idx, !lhDef lw w ∧ !revWordIterDef.val rm m w ∧
        !znthDef b1 rm j ∧ !subDef idx lw (j + 1) ∧ !znthDef b2 w idx ∧
        (m ≤ lw → j < m → b1 = b2)”
    refine pa_ind_param φ ![w, j]
      (fun m => m ≤ lh w → j < m → znth (revWordIter w m) j = znth w (lh w - (j + 1)))
      (fun m => by ul_evalb_simp [φ])
      (fun _ hj0 => absurd hj0 (not_lt_of_ge (Arithmetic.zero_le j)))
      (fun m ih hm1 hjm1 => by
        have hm : m ≤ lh w := le_trans le_self_add hm1
        have hwm := revWordIter_word hw hm
        rw [revWordIter_succ]
        rcases lt_or_eq_of_le (lt_iff_succ_le.mp hjm1) with hlt | heq
        · have hjm : j < m := (add_lt_add_iff_right 1).mp (by simpa using hlt)
          rw [znth_append_old hwm.1 (by rw [lh_revWordIter hw hm]; exact hjm)]
          exact ih hm hjm
        · have hjm : j = m := (add_left_inj 1).mp heq
          rw [hjm]
          have hlast := znth_append_last (a := znth w (lh w - (m + 1))) hwm.1
          rwa [lh_revWordIter hw hm] at hlast) m
  exact hall k hk hj

/-- Double reversal is the identity on normalized binary words: `revWord (revWord w) = w`. -/
@[simp] theorem revWord_revWord {w : V} (hw : Word w) : revWord (revWord w) = w := by
  ul_fast_pa V
  apply word_ext (revWord_word (revWord_word hw)) hw (by simp [lh_revWord hw, lh_revWord (revWord_word hw)])
  intro i hi
  rw [lh_revWord (revWord_word hw), lh_revWord hw] at hi
  rw [revWord, znth_revWordIter (revWord_word hw) (le_refl _) (by rwa [lh_revWord hw]),
    lh_revWord hw, revWord, znth_revWordIter hw (le_refl _)]
  · have hsub : lh w - (lh w - (i + 1) + 1) = i := by
      have hi1 : i + 1 ≤ lh w := lt_iff_succ_le.mp hi
      have h1 : (lh w - (i + 1)) + (i + 1) = lh w := sub_add_self_of_le hi1
      have h2 : i + (lh w - (i + 1) + 1) = lh w := by
        calc i + (lh w - (i + 1) + 1) = (lh w - (i + 1)) + (i + 1) := by ac_rfl
          _ = lh w := h1
      have hle : lh w - (i + 1) + 1 ≤ lh w :=
        le_trans (le_add_self (a := lh w - (i + 1) + 1) (b := i)) (le_of_eq h2)
      exact (add_left_inj (lh w - (i + 1) + 1)).mp ((sub_add_self_of_le hle).trans h2.symm)
    rw [hsub]
  · have hi1 : i + 1 ≤ lh w := lt_iff_succ_le.mp hi
    have h1 : (lh w - (i + 1)) + (i + 1) = lh w := sub_add_self_of_le hi1
    calc lh w - (i + 1) < (lh w - (i + 1)) + (i + 1) :=
          lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)
      _ = lh w := h1

/-- Reusable bit-peeling decomposition of `sliceWord w 0 (lh w - k)` for `k < lh w`. -/
theorem word_slice_peel {w k : V} (hw : Word w) (hk : k < lh w) :
    let b := znth w (lh w - (k + 1))
    Word (sliceWord w 0 (lh w - k)) ∧
    Word (sliceWord w 0 (lh w - (k + 1))) ∧
    (b = 0 ∨ b = 1) ∧
    lh (sliceWord w 0 (lh w - k)) = lh w - k ∧
    sliceWord w 0 (lh w - k) = sliceWord w 0 (lh w - (k + 1)) ⁀' b := by
  ul_fast_pa V
  have hnk_eq : lh w - k = (lh w - (k + 1)) + 1 := by
    have h1 : (lh w - k) + k = lh w := sub_add_self_of_le (le_of_lt hk)
    have h2 : (lh w - (k + 1)) + (k + 1) = lh w := sub_add_self_of_le (lt_iff_succ_le.mp hk)
    have h3 : ((lh w - (k + 1)) + 1) + k = lh w := by
      calc ((lh w - (k + 1)) + 1) + k = (lh w - (k + 1)) + (k + 1) := by ac_rfl
        _ = lh w := h2
    exact (add_left_inj k).mp (h1.trans h3.symm)
  have hnk_le : 0 + (lh w - k) ≤ lh w := by
    rw [zero_add]; exact le_trans le_self_add (by rw [sub_add_self_of_le (le_of_lt hk)])
  have hnk1_le : 0 + (lh w - (k + 1)) ≤ lh w := by
    rw [zero_add]; exact le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp hk)])
  have hbLt : znth w (lh w - (k + 1)) < 2 := hw.2 _ (by
    have hlt : lh w - (k + 1) < (lh w - (k + 1)) + 1 := lt_add_one _
    rw [← hnk_eq] at hlt; rw [zero_add] at hnk_le; exact lt_of_lt_of_le hlt hnk_le)
  have hb01 : znth w (lh w - (k + 1)) = 0 ∨ znth w (lh w - (k + 1)) = 1 := by
    rcases zero_or_succ (znth w (lh w - (k + 1))) with h0 | ⟨j, hj⟩
    · exact Or.inl h0
    · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
      · exact Or.inr (by simpa using hj)
      · exfalso; rw [hj] at hbLt
        exact not_le_of_gt hbLt (by
          rw [show (2 : V) = 0 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
  exact ⟨sliceWord_word hw hnk_le, sliceWord_word hw hnk1_le, hb01,
    sliceWord_lh _ _ _, by rw [hnk_eq, sliceWord_succ, zero_add]⟩


end Section2BLibProofs

end PNP.PhysicalTMWordVM
