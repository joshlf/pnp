import PNP.NearMaxCircuitAndLinearBounds
import PNP.BinaryBlock

/-!
# Verified `K`-Stack Virtual Machine Compiler to `BinaryMachine` and `OracleTapeMachine`

This module implements a step-counted compiler from deterministic `k`-stack machines (`KProg k`)
down to concrete three-symbol `BinaryMachine.Program` and two-tape `OracleTapeMachine.Program`
state tables.

## Main Definitions and Theorems
- `KInstr` and `KProg`: `k`-stack instructions (`push`, `pop` with empty/`false`/`true` branches,
  Boolean halt, and word-query halt).
- `KExec`: step- and peak-bit-bounded big-step semantics for `KProg k`.
- `compileKProg` and `compileKProg_eval`: relocatable `BinaryBlock` compilation to
  `BinaryMachine.Program` with an explicit quadratic step bound in virtual steps and peak total
  stack bits.
- `compileKProgOTM` and `compileKProgOTM_eval`: lifted compilation to `OracleTapeMachine.Program`,
  appending an explicit query-tape copy epilogue that copies stack `0` onto the oracle query tape,
  queries oracle `O`, and halts with `O q`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformEPrMANearMaxVM

open PNP.BinaryMachine
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.NearMaxCircuitAndLinearBounds

/-- Alias for binary bitstrings (`List Bool`). -/
abbrev Word := BinaryMachine.Word


section KStackCompiler

private def AllBlank (l : List BinaryMachine.Symbol) : Prop := ∀ s ∈ l, s = none

private theorem allBlank_nil : AllBlank [] := fun _ h => absurd h List.not_mem_nil

private theorem allBlank_cons_none {l : List BinaryMachine.Symbol} (h : AllBlank l) :
    AllBlank (none :: l) := fun s hs => (List.mem_cons.mp hs).elim id (h s)

private theorem allBlank_tail {l : List BinaryMachine.Symbol} (h : AllBlank l) :
    AllBlank l.tail := by
  cases l with | nil => exact allBlank_nil | cons a l' => exact fun s hs => h s (List.mem_cons_of_mem a hs)

private theorem allBlank_headD {l : List BinaryMachine.Symbol} (h : AllBlank l) :
    l.head?.getD none = none := by
  cases l with | nil => rfl | cons a _ => exact h a List.mem_cons_self

private def fieldSyms (w : Word) : List BinaryMachine.Symbol := some true :: w.map some

private def tapeSyms : List Word → List BinaryMachine.Symbol
  | [] => []
  | w :: ws => fieldSyms w ++ none :: tapeSyms ws

private def leftTapeSyms : List Word → List BinaryMachine.Symbol → List BinaryMachine.Symbol
  | [], L => L
  | w :: ws, L => leftTapeSyms ws ((fieldSyms w).reverse ++ none :: L)

private theorem tapeSyms_append (xs ys : List Word) :
    tapeSyms (xs ++ ys) = tapeSyms xs ++ tapeSyms ys := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.cons_append, tapeSyms, ih, List.append_assoc]

private theorem leftTapeSyms_append (xs ys : List Word) (L : List BinaryMachine.Symbol) :
    leftTapeSyms (xs ++ ys) L = leftTapeSyms ys (leftTapeSyms xs L) := by
  induction xs generalizing L with | nil => rfl | cons w xs ih => exact ih _

/-- Total number of bits stored across a list of stack words. -/
def totalBits : List Word → Nat
  | [] => 0
  | w :: ws => w.length + totalBits ws

private theorem totalBits_append (xs ys : List Word) :
    totalBits (xs ++ ys) = totalBits xs + totalBits ys := by
  induction xs with | nil => simp [totalBits] | cons w xs ih => simp [totalBits, ih]; omega

private theorem totalBits_replicate_nil (m : Nat) : totalBits (List.replicate m []) = 0 := by
  induction m with | zero => rfl | succ m ih => simp [List.replicate_succ, totalBits, ih]

private def repBlock : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repBlock n B)

@[simp] private theorem repBlock_len (n : Nat) (B : Block 1) : (repBlock n B).len = n * B.len := by
  induction n with
  | zero => simp [repBlock]
  | succ n ih => simp [repBlock, ih, Nat.succ_mul, Nat.add_comm]

private theorem entry_seq_pos {k} {A : Block 1} (hA : 0 < A.len) (B : Block k)
    (base : Nat) (e : Fin k → Nat) : entry (A.seq B) base e = base :=
  entry_of_pos (Nat.add_pos_left hA _) base e

private theorem entry_atom_seq {k} (op : Nat) (B : Block k)
    (base : Nat) (e : Fin k → Nat) : entry ((Block.atom op).seq B) base e = base :=
  entry_of_pos (by simp [Block.seq_len]) base e

private theorem entry_atom_eq (op : Nat) (base : Nat) (e : Fin 1 → Nat) :
    entry (Block.atom op) base e = base :=
  entry_of_pos (by simp) base e

private theorem repBlock_entry_eq {B : Block 1} (hB : 0 < B.len) (m base : Nat) (e : Fin 1 → Nat) :
    entry (repBlock m B) base e = if m = 0 then e 0 else base := by
  cases m with
  | zero => simp [repBlock]
  | succ m => simp [repBlock, entry_seq_pos hB]

private def skipFieldR : Block 1 :=
  (Block.atom 2).seq (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2)))

@[simp] private theorem skipFieldR_len : skipFieldR.len = 2 := rfl
private theorem skipFieldR_len_pos : 0 < skipFieldR.len := by decide

private theorem scanNonBlankR_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))) p base exits)
    (xs : Word) (L R : List BinaryMachine.Symbol) (hR : R.head?.getD none = none) :
    Executes (BinaryMachine.step p)
      (base, (L, (xs.map some ++ R).head?.getD none, (xs.map some ++ R).tail))
      (xs.length + 1)
      (exits 0, (xs.reverse.map some ++ L, none, R.tail)) := by
  induction xs generalizing L with
  | nil =>
      have hs := Block.branch3_exec (h.loop (by decide)) (t := (L, none, R.tail)) rfl
      simpa only [List.map_nil, List.nil_append, hR, List.length_nil, Nat.zero_add,
        List.reverse_nil, exits2_zero, BinaryMachine.write] using hs
  | cons a xs ih =>
      have hb := h.loop (by decide)
      have hs : Executes (BinaryMachine.step p) (base, (L, some a, xs.map some ++ R)) 1
          (base, (some a :: L, (xs.map some ++ R).head?.getD none, (xs.map some ++ R).tail)) := by
        cases a
        · exact Block.branch3_exec hb (t := (L, some false, xs.map some ++ R)) rfl
        · exact Block.branch3_exec hb (t := (L, some true, xs.map some ++ R)) rfl
      have hrev : (a :: xs).reverse.map some ++ L = xs.reverse.map some ++ some a :: L := by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hrev, show (a :: xs).length + 1 = 1 + (xs.length + 1) by simp; omega]
      exact execComp hs (ih (some a :: L))

private theorem skipFieldR_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipFieldR p base exits) (w : Word) (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base, (L, none, fieldSyms w ++ none :: R))
      (w.length + 3)
      (exits 0, ((fieldSyms w).reverse ++ none :: L, none, R)) := by
  have hl := h.seq_left (Or.inl Nat.zero_lt_one)
  have hr := h.seq_right
  have hent : entry (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))) (base + 1) exits = base + 1 :=
    entry_of_pos (by decide) _ _
  have h1 : Executes (BinaryMachine.step p) (base, (L, none, fieldSyms w ++ none :: R)) 1
      (base + 1, (none :: L, some true, w.map some ++ none :: R)) := by
    simpa only [Block.atom_len, exits1_app, hent, fieldSyms, BinaryMachine.right,
      List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons] using
      Block.atom_exec hl (t := (L, none, fieldSyms w ++ none :: R)) rfl
  have h2 := scanNonBlankR_exec hr (true :: w) (none :: L) (none :: R) rfl
  have hrev : (true :: w).reverse.map some = (fieldSyms w).reverse := by
    simp only [fieldSyms, List.reverse_cons, List.map_append, List.map_singleton, List.map_reverse]
  rw [hrev] at h2
  have hcomp := execComp h1 (by
    simpa only [Block.atom_len, List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
      List.tail_cons, List.length_cons] using h2)
  simpa only [show 1 + (w.length + 1 + 1) = w.length + 3 by omega] using hcomp

private def skipFieldL : Block 1 :=
  (Block.atom 1).seq (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1)))

@[simp] private theorem skipFieldL_len : skipFieldL.len = 2 := rfl
private theorem skipFieldL_len_pos : 0 < skipFieldL.len := by decide

private theorem scanNonBlankL_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))) p base exits)
    (xs : Word) (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base, ((xs.map some ++ none :: L).tail, (xs.map some ++ none :: L).head?.getD none, R))
      (xs.length + 1)
      (exits 0, (L, none, xs.reverse.map some ++ R)) := by
  induction xs generalizing R with
  | nil =>
      have hs := Block.branch3_exec (h.loop (by decide)) (t := (L, none, R)) rfl
      simpa only [List.map_nil, List.nil_append, List.tail_cons, List.head?_cons, Option.getD_some,
        List.length_nil, Nat.zero_add, List.reverse_nil, exits2_zero, BinaryMachine.write] using hs
  | cons a xs ih =>
      have hb := h.loop (by decide)
      have hs : Executes (BinaryMachine.step p) (base, (xs.map some ++ none :: L, some a, R)) 1
          (base, ((xs.map some ++ none :: L).tail,
            (xs.map some ++ none :: L).head?.getD none, some a :: R)) := by
        cases a
        · exact Block.branch3_exec hb (t := (xs.map some ++ none :: L, some false, R)) rfl
        · exact Block.branch3_exec hb (t := (xs.map some ++ none :: L, some true, R)) rfl
      have hrev : (a :: xs).reverse.map some ++ R = xs.reverse.map some ++ some a :: R := by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hrev, show (a :: xs).length + 1 = 1 + (xs.length + 1) by simp; omega]
      exact execComp hs (ih (some a :: R))

private theorem skipFieldL_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipFieldL p base exits) (w : Word) (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base, ((fieldSyms w).reverse ++ none :: L, none, R))
      (w.length + 3)
      (exits 0, (L, none, fieldSyms w ++ none :: R)) := by
  have hl := h.seq_left (Or.inl Nat.zero_lt_one)
  have hr := h.seq_right
  have hent : entry (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1))) (base + 1) exits = base + 1 :=
    entry_of_pos (by decide) _ _
  have hrev_eq : (fieldSyms w).reverse = (true :: w).reverse.map some := by
    simp only [fieldSyms, List.reverse_cons, List.map_append, List.map_singleton, List.map_reverse]
  obtain ⟨a, ys, hay⟩ := List.exists_cons_of_ne_nil (show (true :: w).reverse ≠ [] by simp)
  have h1 : Executes (BinaryMachine.step p) (base, ((fieldSyms w).reverse ++ none :: L, none, R)) 1
      (base + 1, (ys.map some ++ none :: L, some a, none :: R)) := by
    rw [hrev_eq, hay]
    simpa only [Block.atom_len, exits1_app, hent, BinaryMachine.left, List.map_cons,
      List.cons_append, List.tail_cons, List.head?_cons, Option.getD_some] using
      Block.atom_exec hl (t := (some a :: (ys.map some ++ none :: L), none, R)) rfl
  have h2 := scanNonBlankL_exec hr (a :: ys) L (none :: R)
  have hlen : (a :: ys).length = w.length + 1 := by
    have := congrArg List.length hay; simp only [List.length_reverse, List.length_cons] at this
    exact this.symm
  have hrev2 : (a :: ys).reverse.map some = fieldSyms w := by
    have : (a :: ys).reverse = true :: w := by rw [← hay, List.reverse_reverse]
    rw [this]; rfl
  rw [hlen, hrev2] at h2
  have hcomp := execComp h1 (by
    simpa only [Block.atom_len, List.map_cons, List.cons_append, List.tail_cons, List.head?_cons,
      Option.getD_some] using h2)
  simpa only [show 1 + (w.length + 1 + 1) = w.length + 3 by omega] using hcomp

private theorem repSkipFieldR_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (repBlock ws.length skipFieldR) p base exits)
    (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (entry (repBlock ws.length skipFieldR) base exits, (L, none, tapeSyms ws ++ R))
      (totalBits ws + 3 * ws.length)
      (exits 0, (leftTapeSyms ws L, none, R)) := by
  induction ws generalizing base L with
  | nil =>
      simpa only [List.length_nil, repBlock, tapeSyms, List.nil_append, totalBits, Nat.mul_zero,
        Nat.add_zero, leftTapeSyms] using Block.nop_exec (p := p) (base := base) (exits := exits) (L, none, R)
  | cons w ws ih =>
      simp only [List.length_cons, repBlock] at h ⊢
      have h1 := skipFieldR_exec (h.seq_left (Or.inl Nat.zero_lt_one)) w L (tapeSyms ws ++ R)
      have h2 := ih h.seq_right ((fieldSyms w).reverse ++ none :: L)
      rw [entry_seq_pos skipFieldR_len_pos]
      simpa only [tapeSyms, leftTapeSyms, totalBits, List.append_assoc, List.cons_append,
        show w.length + 3 + (totalBits ws + 3 * ws.length) =
          w.length + totalBits ws + 3 * (ws.length + 1) by omega] using execComp h1 h2

private theorem repSkipFieldL_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (repBlock ws.length skipFieldL) p base exits)
    (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (entry (repBlock ws.length skipFieldL) base exits, (leftTapeSyms ws L, none, R))
      (totalBits ws + 3 * ws.length)
      (exits 0, (L, none, tapeSyms ws ++ R)) := by
  induction ws using List.reverseRecOn generalizing base R with
  | nil =>
      simpa only [List.length_nil, repBlock, leftTapeSyms, tapeSyms, List.nil_append, totalBits,
        Nat.mul_zero, Nat.add_zero] using Block.nop_exec (p := p) (base := base) (exits := exits) (L, none, R)
  | append_singleton us w ih =>
      have hlen : (us ++ [w]).length = us.length + 1 := by simp
      rw [hlen] at h ⊢; simp only [repBlock] at h ⊢
      have h1 := skipFieldL_exec (h.seq_left (Or.inl Nat.zero_lt_one)) w (leftTapeSyms us L) R
      have h2 := ih h.seq_right (fieldSyms w ++ none :: R)
      rw [entry_seq_pos skipFieldL_len_pos, leftTapeSyms_append, tapeSyms_append, totalBits_append]
      simpa only [leftTapeSyms, tapeSyms, totalBits, List.append_assoc, List.nil_append,
        List.singleton_append, Nat.add_zero,
        show w.length + 3 + (totalBits us + 3 * us.length) =
          totalBits us + w.length + 3 * (us.length + 1) by omega] using execComp h1 h2

private def writeOp : BinaryMachine.Symbol → Nat
  | none => 3
  | some false => 4
  | some true => 5

private def shiftSeg (c : BinaryMachine.Symbol) : Block 1 :=
  ⟨6, fun base exits =>
    [ branchRow (base + 3, writeOp c) (base + 4, writeOp c) (base + 5, writeOp c),
      branchRow (base + 3, 4) (base + 4, 4) (base + 5, 4),
      branchRow (base + 3, 5) (base + 4, 5) (base + 5, 5),
      constRow (exits 0) 2, constRow (base + 1) 2, constRow (base + 2) 2 ],
    fun _ _ => rfl⟩

@[simp] private theorem shiftSeg_len (c : BinaryMachine.Symbol) : (shiftSeg c).len = 6 := rfl
private theorem shiftSeg_len_pos (c : BinaryMachine.Symbol) : 0 < (shiftSeg c).len := by simp

private theorem shiftSeg_step {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {c : BinaryMachine.Symbol} (h : Installed (shiftSeg c) p base exits)
    (st : Nat) (hst : st < 3) (sym : BinaryMachine.Symbol)
    (hsym : (st = 0 → sym = c) ∧ (st = 1 → sym = some false) ∧ (st = 2 → sym = some true))
    (L : List BinaryMachine.Symbol) (cur : BinaryMachine.Symbol) (R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p) (base + st, (L, cur, R)) 2
      (match cur with | none => exits 0 | some false => base + 1 | some true => base + 2,
        (sym :: L, R.head?.getD none, R.tail)) := by
  have hlen : base + 6 ≤ p.length := h.2.1
  have hrow := h.2.2 st (by simp; omega)
  have h3 := h.2.2 3 (by simp)
  have h4 := h.2.2 4 (by simp)
  have h5 := h.2.2 5 (by simp)
  have hwop : BinaryMachine.action (writeOp sym) (L, cur, R) = some (L, sym, R) := by
    cases sym with | none => rfl | some b => cases b <;> rfl
  have h2step (qidx qtgt : Nat) (hqlt1 : base + qidx < p.length) (hqlt2 : qtgt < p.length)
      (hlu1 : BinaryMachine.lookup p (base + st) cur = some (base + qidx, writeOp sym))
      (hlu2 : BinaryMachine.lookup p (base + qidx) sym = some (qtgt, 2)) :
      Executes (BinaryMachine.step p) (base + st, (L, cur, R)) 2
        (qtgt, (sym :: L, R.head?.getD none, R.tail)) := by
    refine Executes.next (c' := (base + qidx, (L, sym, R))) ?_
      (Executes.next (c' := (qtgt, (sym :: L, R.head?.getD none, R.tail))) ?_ (Executes.refl _))
    · simp only [BinaryMachine.step, hlu1, Option.bind_some, hqlt1, ↓reduceIte, hwop, Option.map_some]
    · simp only [BinaryMachine.step, hlu2, Option.bind_some, hqlt2, ↓reduceIte,
        BinaryMachine.action, BinaryMachine.right, Option.map_some]
      simp
  have hst_cases : st = 0 ∨ st = 1 ∨ st = 2 := by omega
  rcases hst_cases with rfl | rfl | rfl
  · cases hsym.1 rfl
    cases cur with
    | none =>
        exact h2step 3 (exits 0) (by omega) (h.1 0)
          (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
          (by unfold BinaryMachine.lookup; rw [h3]; simp [shiftSeg, constRow_get])
    | some b =>
        cases b with
        | false =>
            exact h2step 4 (base + 1) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h4]; simp [shiftSeg, constRow_get])
        | true =>
            exact h2step 5 (base + 2) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h5]; simp [shiftSeg, constRow_get])
  · cases hsym.2.1 rfl
    cases cur with
    | none =>
        exact h2step 3 (exits 0) (by omega) (h.1 0)
          (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
          (by unfold BinaryMachine.lookup; rw [h3]; rfl)
    | some b =>
        cases b with
        | false =>
            exact h2step 4 (base + 1) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h4]; rfl)
        | true =>
            exact h2step 5 (base + 2) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h5]; rfl)
  · cases hsym.2.2 rfl
    cases cur with
    | none =>
        exact h2step 3 (exits 0) (by omega) (h.1 0)
          (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
          (by unfold BinaryMachine.lookup; rw [h3]; rfl)
    | some b =>
        cases b with
        | false =>
            exact h2step 4 (base + 1) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h4]; rfl)
        | true =>
            exact h2step 5 (base + 2) (by omega) (by omega)
              (by unfold BinaryMachine.lookup; rw [hrow]; rfl)
              (by unfold BinaryMachine.lookup; rw [h5]; rfl)

private theorem shiftSeg_exec_gen {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {c : BinaryMachine.Symbol} (h : Installed (shiftSeg c) p base exits)
    (xs : Word) (st : Nat) (hst : st < 3) (sym : BinaryMachine.Symbol)
    (hsym : (st = 0 → sym = c) ∧ (st = 1 → sym = some false) ∧ (st = 2 → sym = some true))
    (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base + st, (L, (xs.map some ++ none :: R).head?.getD none, (xs.map some ++ none :: R).tail))
      (2 * (xs.length + 1))
      (exits 0, (xs.reverse.map some ++ sym :: L, R.head?.getD none, R.tail)) := by
  induction xs generalizing st sym L with
  | nil =>
      simpa only [List.map_nil, List.nil_append, List.head?_cons, Option.getD_some,
        List.tail_cons, List.length_nil, Nat.zero_add, Nat.mul_one, List.reverse_nil] using
        shiftSeg_step h st hst sym hsym L none R
  | cons a xs ih =>
      have h1 := shiftSeg_step h st hst sym hsym L (some a) (xs.map some ++ none :: R)
      have hrev : (a :: xs).reverse.map some ++ sym :: L =
          xs.reverse.map some ++ some a :: sym :: L := by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
      rw [hrev, show 2 * ((a :: xs).length + 1) = 2 + 2 * (xs.length + 1) by simp; omega]
      cases a
      · exact execComp h1 (ih 1 (by decide) (some false) ⟨by omega, fun _ => rfl, by omega⟩ (sym :: L))
      · exact execComp h1 (ih 2 (by decide) (some true) ⟨by omega, by omega, fun _ => rfl⟩ (sym :: L))

private theorem shiftSeg_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (c : BinaryMachine.Symbol) (h : Installed (shiftSeg c) p base exits)
    (xs : Word) (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base, (L, (xs.map some ++ none :: R).head?.getD none, (xs.map some ++ none :: R).tail))
      (2 * (xs.length + 1))
      (exits 0, (xs.reverse.map some ++ c :: L, R.head?.getD none, R.tail)) := by
  simpa only [Nat.add_zero] using
    shiftSeg_exec_gen h xs 0 (by decide) c ⟨fun _ => rfl, by omega, by omega⟩ L R

private theorem repShiftSegNone_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (repBlock ws.length (shiftSeg none)) p base exits)
    (L : List BinaryMachine.Symbol) {r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    ∃ r', AllBlank r' ∧
      Executes (BinaryMachine.step p)
        (entry (repBlock ws.length (shiftSeg none)) base exits,
          (L, (tapeSyms ws ++ r).head?.getD none, (tapeSyms ws ++ r).tail))
        (2 * totalBits ws + 4 * ws.length)
        (exits 0, (leftTapeSyms ws L, none, r')) := by
  induction ws generalizing base L with
  | nil =>
      refine ⟨r.tail, allBlank_tail hr, ?_⟩
      simpa only [List.length_nil, repBlock, tapeSyms, List.nil_append, allBlank_headD hr,
        totalBits, Nat.mul_zero, Nat.add_zero, leftTapeSyms] using
        Block.nop_exec (p := p) (base := base) (exits := exits) (L, none, r.tail)
  | cons w ws ih =>
      simp only [List.length_cons, repBlock] at h ⊢
      have h1 := shiftSeg_exec none (h.seq_left (Or.inl Nat.zero_lt_one)) (true :: w) L (tapeSyms ws ++ r)
      obtain ⟨r', hrb, h2⟩ := ih h.seq_right ((fieldSyms w).reverse ++ none :: L)
      have hrev : (true :: w).reverse.map some = (fieldSyms w).reverse := by
        simp only [fieldSyms, List.reverse_cons, List.map_append, List.map_singleton, List.map_reverse]
      rw [hrev] at h1
      refine ⟨r', hrb, ?_⟩
      rw [entry_seq_pos (shiftSeg_len_pos none)]
      simpa only [tapeSyms, fieldSyms, leftTapeSyms, totalBits, List.map_cons, List.cons_append,
        List.append_assoc, List.length_cons,
        show 2 * (w.length + 1 + 1) + (2 * totalBits ws + 4 * ws.length) =
          2 * (w.length + totalBits ws) + 4 * (ws.length + 1) by omega] using execComp h1 h2

private def shiftLeftWord : Block 1 :=
  ⟨7, fun base exits =>
    [ constRow (base + 1) 2, branchRow (base + 2, 1) (base + 3, 1) (base + 4, 1),
      constRow (base + 5) 3, constRow (base + 6) 4, constRow (base + 6) 5,
      constRow (exits 0) 2, constRow base 2 ],
    fun _ _ => rfl⟩

@[simp] private theorem shiftLeftWord_len : shiftLeftWord.len = 7 := rfl
private theorem shiftLeftWord_len_pos : 0 < shiftLeftWord.len := by decide

private theorem step_const_row {p : BinaryMachine.Program} {q next op : Nat}
    {t t' : BinaryMachine.TapeData} (hq : p[q]? = some (constRow next op))
    (hnext : next < p.length) (ha : BinaryMachine.action op t = some t') :
    BinaryMachine.step p (q, t) = some (next, t') := by
  simp only [BinaryMachine.step, BinaryMachine.lookup, hq, Option.bind_some, constRow_get,
    hnext, ↓reduceIte, ha, Option.map_some]

private theorem shiftLeftWord_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftLeftWord p base exits)
    (xs : Word) (L : List BinaryMachine.Symbol) (cur : BinaryMachine.Symbol)
    (R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (base, (L, cur, xs.map some ++ none :: R))
      (4 * (xs.length + 1))
      (exits 0, (none :: xs.reverse.map some ++ L, none, R)) := by
  have hlen : base + 7 ≤ p.length := h.2.1
  have h0 : p[base]? = some (constRow (base + 1) 2) := by simpa [shiftLeftWord] using h.2.2 0 (by simp)
  have h1 : p[base + 1]? = some (branchRow (base + 2, 1) (base + 3, 1) (base + 4, 1)) := by
    simpa [shiftLeftWord] using h.2.2 1 (by simp)
  have h2 : p[base + 2]? = some (constRow (base + 5) 3) := by simpa [shiftLeftWord] using h.2.2 2 (by simp)
  have h3 : p[base + 3]? = some (constRow (base + 6) 4) := by simpa [shiftLeftWord] using h.2.2 3 (by simp)
  have h4 : p[base + 4]? = some (constRow (base + 6) 5) := by simpa [shiftLeftWord] using h.2.2 4 (by simp)
  have h5 : p[base + 5]? = some (constRow (exits 0) 2) := by simpa [shiftLeftWord] using h.2.2 5 (by simp)
  have h6 : p[base + 6]? = some (constRow base 2) := by simpa [shiftLeftWord] using h.2.2 6 (by simp)
  induction xs generalizing L cur with
  | nil =>
      refine Executes.next (c' := (base + 1, (cur :: L, none, R))) (step_const_row h0 (by omega) rfl) ?_
      refine Executes.next (c' := (base + 2, (L, cur, none :: R))) (by
        simp [BinaryMachine.step, BinaryMachine.lookup, h1, branchRow,
          show base + 2 < p.length by omega, BinaryMachine.action, BinaryMachine.left]) ?_
      refine Executes.next (c' := (base + 5, (L, none, none :: R))) (step_const_row h2 (by omega) rfl) ?_
      exact Executes.next (c' := (exits 0, (none :: L, none, R))) (step_const_row h5 (h.1 0) rfl) (Executes.refl _)
  | cons a xs ih =>
      have h4step : Executes (BinaryMachine.step p)
          (base, (L, cur, some a :: (xs.map some ++ none :: R))) 4
          (base, (some a :: L, some a, xs.map some ++ none :: R)) := by
        cases a
        · refine Executes.next (c' := (base + 1, (cur :: L, some false, xs.map some ++ none :: R)))
            (step_const_row h0 (by omega) rfl) ?_
          refine Executes.next (c' := (base + 3, (L, cur, some false :: (xs.map some ++ none :: R)))) (by
            simp [BinaryMachine.step, BinaryMachine.lookup, h1, branchRow,
              show base + 3 < p.length by omega, BinaryMachine.action, BinaryMachine.left]) ?_
          refine Executes.next (c' := (base + 6, (L, some false, some false :: (xs.map some ++ none :: R))))
            (step_const_row h3 (by omega) rfl) ?_
          exact Executes.next (c' := (base, (some false :: L, some false, xs.map some ++ none :: R)))
            (step_const_row h6 (by omega) rfl) (Executes.refl _)
        · refine Executes.next (c' := (base + 1, (cur :: L, some true, xs.map some ++ none :: R)))
            (step_const_row h0 (by omega) rfl) ?_
          refine Executes.next (c' := (base + 4, (L, cur, some true :: (xs.map some ++ none :: R)))) (by
            simp [BinaryMachine.step, BinaryMachine.lookup, h1, branchRow,
              show base + 4 < p.length by omega, BinaryMachine.action, BinaryMachine.left]) ?_
          refine Executes.next (c' := (base + 6, (L, some true, some true :: (xs.map some ++ none :: R))))
            (step_const_row h4 (by omega) rfl) ?_
          exact Executes.next (c' := (base, (some true :: L, some true, xs.map some ++ none :: R)))
            (step_const_row h6 (by omega) rfl) (Executes.refl _)
      have hrev : none :: (a :: xs).reverse.map some ++ L =
          none :: xs.reverse.map some ++ some a :: L := by
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, List.cons_append, List.nil_append]
      rw [hrev, show 4 * ((a :: xs).length + 1) = 4 + 4 * (xs.length + 1) by simp; omega]
      exact execComp h4step (ih (some a :: L) (some a))

private theorem repShiftLeftWord_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (repBlock ws.length shiftLeftWord) p base exits)
    (L R : List BinaryMachine.Symbol) :
    Executes (BinaryMachine.step p)
      (entry (repBlock ws.length shiftLeftWord) base exits, (none :: L, none, tapeSyms ws ++ R))
      (4 * totalBits ws + 8 * ws.length)
      (exits 0, (none :: leftTapeSyms ws L, none, R)) := by
  induction ws generalizing base L with
  | nil =>
      simpa only [List.length_nil, repBlock, tapeSyms, List.nil_append, totalBits, Nat.mul_zero,
        Nat.add_zero, leftTapeSyms] using Block.nop_exec (p := p) (base := base) (exits := exits) (none :: L, none, R)
  | cons w ws ih =>
      simp only [List.length_cons, repBlock] at h ⊢
      have h1 := shiftLeftWord_exec (h.seq_left (Or.inl Nat.zero_lt_one))
        (true :: w) (none :: L) none (tapeSyms ws ++ R)
      have hrev : (true :: w).reverse.map some = (fieldSyms w).reverse := by
        simp only [fieldSyms, List.reverse_cons, List.map_append, List.map_singleton, List.map_reverse]
      rw [hrev] at h1
      have h2 := ih h.seq_right ((fieldSyms w).reverse ++ none :: L)
      rw [entry_seq_pos shiftLeftWord_len_pos]
      simpa only [tapeSyms, fieldSyms, leftTapeSyms, totalBits, List.map_cons, List.cons_append,
        List.append_assoc, List.length_cons,
        show 4 * (w.length + 1 + 1) + (4 * totalBits ws + 8 * ws.length) =
          4 * (w.length + totalBits ws) + 8 * (ws.length + 1) by omega] using execComp h1 h2

private def pushStackBlock (k i : Nat) (b : Bool) : Block 1 :=
  (repBlock i skipFieldR).seq <|
    (Block.atom 2).seq <| (Block.atom 2).seq <|
      (shiftSeg (some b)).seq <| (repBlock (k - 1 - i) (shiftSeg none)).seq (repBlock k skipFieldL)

private theorem pushStackBlock_len_pos (k i : Nat) (b : Bool) : 0 < (pushStackBlock k i b).len := by
  simp only [pushStackBlock, Block.seq_len, Block.atom_len, shiftSeg_len]; omega

private theorem pushStackBlock_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {k i : Nat} (hi : i < k) (b : Bool) (h : Installed (pushStackBlock k i b) p base exits)
    (ws : List Word) (hws : ws.length = k) {l r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    ∃ t r', t ≤ 4 * totalBits ws + 10 * k + 8 ∧ AllBlank r' ∧
      Executes (BinaryMachine.step p) (base, (l, none, tapeSyms ws ++ r)) t
        (exits 0, (l, none, tapeSyms (ws.set i (b :: ws.getD i [])) ++ r')) := by
  have hsplit : ws = ws.take i ++ [ws[i]'(hws.symm ▸ hi)] ++ ws.drop (i + 1) := by
    have := List.take_append_drop i ws
    rw [List.drop_eq_getElem_cons (hws.symm ▸ hi)] at this
    simpa only [List.append_assoc, List.singleton_append] using this.symm
  set pre := ws.take i; set w := ws[i]'(hws.symm ▸ hi); set suf := ws.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (by omega)
  have hsuf_len : suf.length = k - 1 - i := by simp [suf, hws]; omega
  have hset_eq : ws.set i (b :: ws.getD i []) = pre ++ [b :: w] ++ suf := by
    have hget : ws.getD i [] = w := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hws.symm ▸ hi), w]
    rw [hget]; conv_lhs => rw [hsplit]
    rw [List.append_assoc, List.set_append]; simp [hpre_len, List.append_assoc]
  have htb : totalBits ws = totalBits pre + w.length + totalBits suf := by
    rw [hsplit]; simp [totalBits_append, totalBits]; omega
  have h1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have h2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  set b1 := base + (repBlock i skipFieldR).len
  have he1 : Executes (BinaryMachine.step p) (base, (l, none, tapeSyms (pre ++ [w] ++ suf) ++ r))
      (totalBits pre + 3 * i) (b1, (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) := by
    have hx := repSkipFieldR_exec pre (hpre_len.symm ▸ h1) l (fieldSyms w ++ none :: (tapeSyms suf ++ r))
    rw [repBlock_entry_eq skipFieldR_len_pos, hpre_len, exits1_app, entry_atom_seq] at hx
    have hbase_eq : (if i = 0 then b1 else base) = base := by cases i <;> simp [b1, repBlock]
    rw [hbase_eq] at hx
    simpa only [tapeSyms_append, tapeSyms, List.append_assoc, List.nil_append, List.singleton_append,
      List.cons_append] using hx
  have he2 : Executes (BinaryMachine.step p)
      (b1, (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) 1
      (b1 + 1, (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) := by
    simpa only [b1, Block.atom_len, exits1_app, entry_atom_seq, fieldSyms,
      BinaryMachine.right, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons] using
      Block.atom_exec h2 (t := (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) rfl
  have he3 : Executes (BinaryMachine.step p)
      (b1 + 1, (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) 1
      (b1 + 1 + 1, (some true :: none :: leftTapeSyms pre l,
        (w.map some ++ none :: (tapeSyms suf ++ r)).head?.getD none,
        (w.map some ++ none :: (tapeSyms suf ++ r)).tail)) := by
    simpa only [b1, Block.atom_len, exits1_app, entry_seq_pos (shiftSeg_len_pos (some b)),
      BinaryMachine.right] using
      Block.atom_exec h3 (t := (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) rfl
  have he4 := shiftSeg_exec (some b) h4 w (some true :: none :: leftTapeSyms pre l) (tapeSyms suf ++ r)
  have hrev_bw : w.reverse.map some ++ some b :: some true :: none :: leftTapeSyms pre l =
      (fieldSyms (b :: w)).reverse ++ none :: leftTapeSyms pre l := by
    simp [fieldSyms, List.reverse_cons, List.append_assoc]
  rw [hrev_bw] at he4
  have h5' : Installed (repBlock suf.length (shiftSeg none)) p
      (b1 + 1 + 1 + (shiftSeg (some b)).len)
      (exits1 (entry (repBlock k skipFieldL)
        (b1 + 1 + 1 + (shiftSeg (some b)).len + (repBlock (k - 1 - i) (shiftSeg none)).len) exits)) := by
    rw [hsuf_len]; exact h5
  obtain ⟨r', hrb, he5⟩ := repShiftSegNone_exec suf h5'
    ((fieldSyms (b :: w)).reverse ++ none :: leftTapeSyms pre l) hr
  have hnew_len : (pre ++ [b :: w] ++ suf).length = k := by simp [pre, suf, hpre_len, hsuf_len]; omega
  rw [show leftTapeSyms suf ((fieldSyms (b :: w)).reverse ++ none :: leftTapeSyms pre l) =
      leftTapeSyms (pre ++ [b :: w] ++ suf) l by simp [leftTapeSyms_append, leftTapeSyms]] at he5
  have h6' : Installed (repBlock (pre ++ [b :: w] ++ suf).length skipFieldL) p
      (b1 + 1 + 1 + (shiftSeg (some b)).len + (repBlock (k - 1 - i) (shiftSeg none)).len) exits := by
    rw [hnew_len]; exact h6
  have he6 := repSkipFieldL_exec (pre ++ [b :: w] ++ suf) h6' l r'
  have he4' : Executes (BinaryMachine.step p)
      (b1 + 1 + 1, (some true :: none :: leftTapeSyms pre l,
        (w.map some ++ none :: (tapeSyms suf ++ r)).head?.getD none,
        (w.map some ++ none :: (tapeSyms suf ++ r)).tail))
      (2 * (w.length + 1))
      (entry (repBlock suf.length (shiftSeg none)) (b1 + 1 + 1 + (shiftSeg (some b)).len)
          (exits1 (entry (repBlock k skipFieldL)
            (b1 + 1 + 1 + (shiftSeg (some b)).len + (repBlock (k - 1 - i) (shiftSeg none)).len) exits)),
        ((fieldSyms (b :: w)).reverse ++ none :: leftTapeSyms pre l,
          (tapeSyms suf ++ r).head?.getD none, (tapeSyms suf ++ r).tail)) := by
    simpa only [b1, Block.atom_len, exits1_app, entry_seq, hsuf_len] using he4
  have he5' : Executes (BinaryMachine.step p)
      (entry (repBlock suf.length (shiftSeg none)) (b1 + 1 + 1 + (shiftSeg (some b)).len)
          (exits1 (entry (repBlock k skipFieldL)
            (b1 + 1 + 1 + (shiftSeg (some b)).len + (repBlock (k - 1 - i) (shiftSeg none)).len) exits)),
        ((fieldSyms (b :: w)).reverse ++ none :: leftTapeSyms pre l,
          (tapeSyms suf ++ r).head?.getD none, (tapeSyms suf ++ r).tail))
      (2 * totalBits suf + 4 * suf.length)
      (entry (repBlock (pre ++ [b :: w] ++ suf).length skipFieldL)
          (b1 + 1 + 1 + (shiftSeg (some b)).len + (repBlock (k - 1 - i) (shiftSeg none)).len) exits,
        (leftTapeSyms (pre ++ [b :: w] ++ suf) l, none, r')) := by
    simpa only [exits1_app, hnew_len] using he5
  have hcomp := execComp he1 (execComp he2 (execComp he3 (execComp he4' (execComp he5' he6))))
  have htb_new : totalBits (pre ++ [b :: w] ++ suf) = totalBits pre + (w.length + 1) + totalBits suf := by
    simp [totalBits_append, totalBits]; omega
  rw [← hsplit] at hcomp
  rw [hset_eq]
  refine ⟨_, r', ?_, hrb, hcomp⟩
  rw [htb, htb_new, hnew_len, hsuf_len]; omega

private def popRewindEmpty (i : Nat) : Block 3 :=
  (Block.atom 1).seq ((Block.atom 1).seq ((repBlock i skipFieldL).retarget (fun _ => 0)))

private def popBitBlock (k i : Nat) (ex : Fin 3) : Block 3 :=
  ((shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).seq
    ((Block.atom 1).seq (repBlock k skipFieldL))).retarget (fun _ => ex)

private def popBody (k i : Nat) : Block 3 :=
  ⟨1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + (popBitBlock k i 2).len,
    fun base exits =>
      [branchRow (entry (popRewindEmpty i) (base + 1) exits, 3)
        (entry (popBitBlock k i 1) (base + 1 + (popRewindEmpty i).len) exits, 4)
        (entry (popBitBlock k i 2) (base + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len) exits, 5)] ++
        (popRewindEmpty i).rows (base + 1) exits ++
        (popBitBlock k i 1).rows (base + 1 + (popRewindEmpty i).len) exits ++
        (popBitBlock k i 2).rows (base + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len) exits,
    fun _ _ => by simp only [List.length_append, List.length_singleton, Block.rows_length]⟩

@[simp] private theorem popBody_len (k i : Nat) :
    (popBody k i).len = 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + (popBitBlock k i 2).len := rfl

private theorem popBody_len_pos (k i : Nat) : 0 < (popBody k i).len := by
  simp only [popBody_len]; omega

private def popStackBlock (k i : Nat) : Block 3 :=
  (repBlock i skipFieldR).seq ((Block.atom 2).seq ((Block.atom 2).seq (popBody k i)))

private theorem popStackBlock_len_pos (k i : Nat) : 0 < (popStackBlock k i).len := by
  simp only [popStackBlock, Block.seq_len, Block.atom_len]; omega

private theorem popStackBlock_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    {k i : Nat} (hi : i < k) (h : Installed (popStackBlock k i) p base exits)
    (ws : List Word) (hws : ws.length = k) {l r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    match ws.getD i [] with
    | [] => ∃ t, t ≤ 2 * totalBits ws + 6 * k + 6 ∧
        Executes (BinaryMachine.step p) (base, (l, none, tapeSyms ws ++ r)) t
          (exits 0, (l, none, tapeSyms ws ++ r))
    | b :: rest => ∃ t r', t ≤ 6 * totalBits ws + 16 * k + 12 ∧ AllBlank r' ∧
        Executes (BinaryMachine.step p) (base, (l, none, tapeSyms ws ++ r)) t
          (exits (if b then 2 else 1), (l, none, tapeSyms (ws.set i rest) ++ r')) := by
  have hsplit : ws = ws.take i ++ [ws[i]'(hws.symm ▸ hi)] ++ ws.drop (i + 1) := by
    have := List.take_append_drop i ws
    rw [List.drop_eq_getElem_cons (hws.symm ▸ hi)] at this
    simpa only [List.append_assoc, List.singleton_append] using this.symm
  set pre := ws.take i; set w := ws[i]'(hws.symm ▸ hi); set suf := ws.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (by omega)
  have hsuf_len : suf.length = k - 1 - i := by simp [suf, hws]; omega
  have hget : ws.getD i [] = w := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hws.symm ▸ hi), w]
  have htb : totalBits ws = totalBits pre + w.length + totalBits suf := by
    rw [hsplit]; simp [totalBits_append, totalBits]; omega
  have h1 := h.seq_left (Or.inl (by decide))
  have h2 := h.seq_right.seq_left (Or.inl (by decide))
  have h3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have hbody := h.seq_right.seq_right.seq_right
  set b1 := base + (repBlock i skipFieldR).len
  set b0 := b1 + 1 + 1
  have he1 : Executes (BinaryMachine.step p) (base, (l, none, tapeSyms (pre ++ [w] ++ suf) ++ r))
      (totalBits pre + 3 * i) (b1, (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) := by
    have hx := repSkipFieldR_exec pre (hpre_len.symm ▸ h1) l (fieldSyms w ++ none :: (tapeSyms suf ++ r))
    rw [repBlock_entry_eq skipFieldR_len_pos, hpre_len, exits1_app, entry_atom_seq] at hx
    have hbase_eq : (if i = 0 then b1 else base) = base := by cases i <;> simp [b1, repBlock]
    rw [hbase_eq] at hx
    simpa only [tapeSyms_append, tapeSyms, List.append_assoc, List.nil_append, List.singleton_append,
      List.cons_append] using hx
  have he2 : Executes (BinaryMachine.step p)
      (b1, (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) 1
      (b1 + 1, (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) := by
    simpa only [b1, Block.atom_len, exits1_app, entry_atom_seq, fieldSyms,
      BinaryMachine.right, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons] using
      Block.atom_exec h2 (t := (leftTapeSyms pre l, none, fieldSyms w ++ none :: (tapeSyms suf ++ r))) rfl
  have he3 : Executes (BinaryMachine.step p)
      (b1 + 1, (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) 1
      (b0, (some true :: none :: leftTapeSyms pre l,
        (w.map some ++ none :: (tapeSyms suf ++ r)).head?.getD none,
        (w.map some ++ none :: (tapeSyms suf ++ r)).tail)) := by
    simpa only [b0, b1, Block.atom_len, exits1_app, entry_of_pos (popBody_len_pos k i),
      BinaryMachine.right] using
      Block.atom_exec h3 (t := (none :: leftTapeSyms pre l, some true, w.map some ++ none :: (tapeSyms suf ++ r))) rfl
  have hbody' : Installed (popBody k i) p b0 exits := by
    simpa only [b0, b1, Block.atom_len] using hbody
  have hbody0 : p[b0]? = some (branchRow (entry (popRewindEmpty i) (b0 + 1) exits, 3)
      (entry (popBitBlock k i 1) (b0 + 1 + (popRewindEmpty i).len) exits, 4)
      (entry (popBitBlock k i 2) (b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len) exits, 5)) := by
    have hx := hbody'.2.2 0 (popBody_len_pos k i)
    simp only [popBody, Nat.add_zero, List.append_assoc, List.singleton_append,
      List.getElem?_cons_zero] at hx
    exact hx
  have hinst_rew : Installed (popRewindEmpty i) p (b0 + 1) exits := by
    refine ⟨hbody'.1, by have := hbody'.2.1; simp only [popBody_len] at this; omega, fun j hj => ?_⟩
    rw [show b0 + 1 + j = b0 + (1 + j) by omega,
      hbody'.2.2 (1 + j) (by simp only [popBody_len]; omega)]
    simp only [popBody, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      show 1 + j = j + 1 by omega, List.getElem?_cons_succ]
    exact List.getElem?_append_left (by rw [(popRewindEmpty i).rows_length]; exact hj)
  have hinst_p1 : Installed (popBitBlock k i 1) p (b0 + 1 + (popRewindEmpty i).len) exits := by
    refine ⟨hbody'.1, by have := hbody'.2.1; simp only [popBody_len] at this; omega, fun j hj => ?_⟩
    rw [show b0 + 1 + (popRewindEmpty i).len + j = b0 + (1 + (popRewindEmpty i).len + j) by omega,
      hbody'.2.2 (1 + (popRewindEmpty i).len + j) (by simp only [popBody_len]; omega)]
    simp only [popBody, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      show 1 + (popRewindEmpty i).len + j = ((popRewindEmpty i).len + j) + 1 by omega,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [(popRewindEmpty i).rows_length]; omega),
      (popRewindEmpty i).rows_length, Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by rw [(popBitBlock k i 1).rows_length]; exact hj)
  have hinst_p2 : Installed (popBitBlock k i 2) p
      (b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len) exits := by
    refine ⟨hbody'.1, by have := hbody'.2.1; simp only [popBody_len] at this; omega, fun j hj => ?_⟩
    rw [show b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + j =
          b0 + (1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + j) by omega,
      hbody'.2.2 (1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + j) (by simp only [popBody_len]; omega)]
    simp only [popBody, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      show 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len + j =
        ((popRewindEmpty i).len + (popBitBlock k i 1).len + j) + 1 by omega,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [(popRewindEmpty i).rows_length]; omega), (popRewindEmpty i).rows_length,
      show (popRewindEmpty i).len + (popBitBlock k i 1).len + j - (popRewindEmpty i).len =
        (popBitBlock k i 1).len + j by omega,
      List.getElem?_append_right (by rw [(popBitBlock k i 1).rows_length]; omega), (popBitBlock k i 1).rows_length,
      Nat.add_sub_cancel_left]
  rw [hget]
  cases hw : w with
  | nil =>
      dsimp only
      have hrw_pos : 0 < (popRewindEmpty i).len := by simp [popRewindEmpty]
      have hbr : Executes (BinaryMachine.step p)
          (b0, (some true :: none :: leftTapeSyms pre l, none, tapeSyms suf ++ r)) 1
          (b0 + 1, (some true :: none :: leftTapeSyms pre l, none, tapeSyms suf ++ r)) :=
        Executes.next (by
          have hlt : b0 + 1 < p.length := by have := hinst_rew.2.1; omega
          simp [BinaryMachine.step, BinaryMachine.lookup, hbody0, branchRow,
            entry_of_pos hrw_pos, hlt, BinaryMachine.action, BinaryMachine.write]) (Executes.refl _)
      have hr1 := Block.atom_exec (hinst_rew.seq_left (Or.inl (by decide)))
        (t := (some true :: none :: leftTapeSyms pre l, none, tapeSyms suf ++ r)) rfl
      have hr2 := Block.atom_exec (hinst_rew.seq_right.seq_left (Or.inl (by decide)))
        (t := (none :: leftTapeSyms pre l, some true, none :: (tapeSyms suf ++ r))) rfl
      have hr3 := repSkipFieldL_exec pre (hpre_len.symm ▸ hinst_rew.seq_right.seq_right.retarget) l
        (fieldSyms [] ++ none :: (tapeSyms suf ++ r))
      have hret_ent : entry ((repBlock i skipFieldL).retarget (fun _ => 0)) (b0 + 1 + 1 + 1) exits =
          entry (repBlock pre.length skipFieldL) (b0 + 1 + 1 + 1) (fun _ => exits 0) := by
        rw [hpre_len]; rfl
      have hcomp := execComp (by simpa only [hw] using he1)
        (execComp (by simpa only [hw] using he2)
          (execComp (by simpa only [hw, List.map_nil, List.nil_append, List.head?_cons,
              Option.getD_some, List.tail_cons] using he3)
            (execComp hbr
              (execComp (by simpa only [Block.atom_len, exits1_app, entry_atom_seq,
                  BinaryMachine.left, List.tail_cons, List.head?_cons, Option.getD_some] using hr1)
                (execComp (by simpa only [Block.atom_len, exits1_app, hret_ent, BinaryMachine.left,
                    List.tail_cons, List.head?_cons, Option.getD_some, fieldSyms, List.map_nil,
                    List.cons_append, List.nil_append] using hr2) hr3)))))
      have hcomp' : Executes (BinaryMachine.step p)
          (base, (l, none, tapeSyms ws ++ r))
          (totalBits pre + 3 * i + (1 + (1 + (1 + (1 + (1 + (totalBits pre + 3 * pre.length)))))))
          (exits 0, (l, none, tapeSyms ws ++ r)) := by
        rw [hsplit, hw]
        simpa only [tapeSyms_append, tapeSyms, List.append_assoc, List.nil_append,
          List.singleton_append, List.cons_append] using hcomp
      refine ⟨_, ?_, hcomp'⟩
      rw [htb, hw, hpre_len]; simp only [List.length_nil]; omega
  | cons b rest =>
      dsimp only
      have hset_eq : ws.set i rest = pre ++ [rest] ++ suf := by
        conv_lhs => rw [hsplit]
        rw [List.append_assoc, List.set_append]; simp [hpre_len, List.append_assoc]
      have hrun_pop : ∀ (ex : Fin 3) (bp : Nat), Installed (popBitBlock k i ex) p bp exits →
          Executes (BinaryMachine.step p)
            (bp, (some true :: none :: leftTapeSyms pre l, some b,
              rest.map some ++ none :: (tapeSyms suf ++ r)))
            (4 * (rest.length + 1) + (4 * totalBits suf + 8 * suf.length) + 1 +
              (totalBits (pre ++ [rest] ++ suf) + 3 * k))
            (exits ex, (l, none, tapeSyms (pre ++ [rest] ++ suf) ++ none :: r)) := by
        intro ex bp hbp
        have hbp1 := hbp.retarget
        have hs1 := hbp1.seq_left (Or.inl Nat.zero_lt_one)
        have hs2 := hbp1.seq_right
        have ha1 := shiftLeftWord_exec (hs1.seq_left (Or.inl Nat.zero_lt_one)) rest
          (some true :: none :: leftTapeSyms pre l) (some b) (tapeSyms suf ++ r)
        rw [show none :: rest.reverse.map some ++ some true :: none :: leftTapeSyms pre l =
            none :: leftTapeSyms (pre ++ [rest]) l by
          simp [leftTapeSyms_append, leftTapeSyms, fieldSyms, List.reverse_cons, List.append_assoc]] at ha1
        have hs1r : Installed (repBlock suf.length shiftLeftWord) p (bp + shiftLeftWord.len)
            (exits1 (entry ((Block.atom 1).seq (repBlock k skipFieldL))
              (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len) (fun _ => exits ex))) := by
          rw [hsuf_len]; exact hs1.seq_right
        have ha2 := repShiftLeftWord_exec suf hs1r (leftTapeSyms (pre ++ [rest]) l) r
        rw [show leftTapeSyms suf (leftTapeSyms (pre ++ [rest]) l) =
            leftTapeSyms (pre ++ [rest] ++ suf) l by simp [leftTapeSyms_append]; rfl] at ha2
        have ha3 := Block.atom_exec (hs2.seq_left (Or.inl Nat.zero_lt_one))
          (t := (none :: leftTapeSyms (pre ++ [rest] ++ suf) l, none, r)) rfl
        have hnew_len : (pre ++ [rest] ++ suf).length = k := by simp [pre, suf, hpre_len, hsuf_len]; omega
        have hs2r : Installed (repBlock (pre ++ [rest] ++ suf).length skipFieldL) p
            (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len + 1) (fun _ => exits ex) := by
          rw [hnew_len]; exact hs2.seq_right
        have ha4 := repSkipFieldL_exec (pre ++ [rest] ++ suf) hs2r l (none :: r)
        have ha1' : Executes (BinaryMachine.step p)
            (bp, (some true :: none :: leftTapeSyms pre l, some b,
              rest.map some ++ none :: (tapeSyms suf ++ r)))
            (4 * (rest.length + 1))
            (entry (repBlock suf.length shiftLeftWord) (bp + shiftLeftWord.len)
              (exits1 (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len)),
              (none :: leftTapeSyms (pre ++ [rest]) l, none, tapeSyms suf ++ r)) := by
          simpa only [exits1_app, entry_atom_seq, hsuf_len] using ha1
        have ha2' : Executes (BinaryMachine.step p)
            (entry (repBlock suf.length shiftLeftWord) (bp + shiftLeftWord.len)
              (exits1 (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len)),
              (none :: leftTapeSyms (pre ++ [rest]) l, none, tapeSyms suf ++ r))
            (4 * totalBits suf + 8 * suf.length)
            (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len,
              (none :: leftTapeSyms (pre ++ [rest] ++ suf) l, none, r)) := by
          simpa only [exits1_app, entry_atom_seq] using ha2
        have ha3' : Executes (BinaryMachine.step p)
            (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len,
              (none :: leftTapeSyms (pre ++ [rest] ++ suf) l, none, r)) 1
            (entry (repBlock (pre ++ [rest] ++ suf).length skipFieldL)
                (bp + (shiftLeftWord.seq (repBlock (k - 1 - i) shiftLeftWord)).len + 1) (fun _ => exits ex),
              (leftTapeSyms (pre ++ [rest] ++ suf) l, none, none :: r)) := by
          simpa only [Block.atom_len, exits1_app, hnew_len, BinaryMachine.left,
            List.tail_cons, List.head?_cons, Option.getD_some] using ha3
        have hcomp := execComp ha1' (execComp ha2' (execComp ha3' ha4))
        simpa only [hnew_len, Nat.add_assoc] using hcomp
      have hnew_tb : totalBits (pre ++ [rest] ++ suf) = totalBits pre + rest.length + totalBits suf := by
        simp [totalBits_append, totalBits]; omega
      cases b
      · have hp1_pos : 0 < (popBitBlock k i 1).len := by simp [popBitBlock]
        have hbr : Executes (BinaryMachine.step p)
            (b0, (some true :: none :: leftTapeSyms pre l, some false,
              rest.map some ++ none :: (tapeSyms suf ++ r))) 1
            (b0 + 1 + (popRewindEmpty i).len, (some true :: none :: leftTapeSyms pre l, some false,
              rest.map some ++ none :: (tapeSyms suf ++ r))) :=
          Executes.next (by
            have hlt : b0 + 1 + (popRewindEmpty i).len < p.length := by have := hinst_p1.2.1; omega
            simp [BinaryMachine.step, BinaryMachine.lookup, hbody0, branchRow,
              entry_of_pos hp1_pos, hlt, BinaryMachine.action, BinaryMachine.write]) (Executes.refl _)
        have hcomp := execComp (by simpa only [hw] using he1)
          (execComp (by simpa only [hw] using he2)
            (execComp (by simpa only [hw, List.map_cons, List.cons_append, List.head?_cons,
                Option.getD_some, List.tail_cons] using he3)
              (execComp hbr (hrun_pop 1 (b0 + 1 + (popRewindEmpty i).len) hinst_p1))))
        rw [← hw, ← hsplit] at hcomp
        rw [hset_eq]
        refine ⟨_, none :: r, ?_, allBlank_cons_none hr, hcomp⟩
        rw [htb, hw, hnew_tb, hsuf_len]; simp only [List.length_cons]; omega
      · have hp2_pos : 0 < (popBitBlock k i 2).len := by simp [popBitBlock]
        have hbr : Executes (BinaryMachine.step p)
            (b0, (some true :: none :: leftTapeSyms pre l, some true,
              rest.map some ++ none :: (tapeSyms suf ++ r))) 1
            (b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len,
              (some true :: none :: leftTapeSyms pre l, some true,
                rest.map some ++ none :: (tapeSyms suf ++ r))) :=
          Executes.next (by
            have hlt : b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len < p.length := by
              have := hinst_p2.2.1; omega
            simp [BinaryMachine.step, BinaryMachine.lookup, hbody0, branchRow,
              entry_of_pos hp2_pos, hlt, BinaryMachine.action, BinaryMachine.write]) (Executes.refl _)
        have hcomp := execComp (by simpa only [hw] using he1)
          (execComp (by simpa only [hw] using he2)
            (execComp (by simpa only [hw, List.map_cons, List.cons_append, List.head?_cons,
                Option.getD_some, List.tail_cons] using he3)
              (execComp hbr (hrun_pop 2 (b0 + 1 + (popRewindEmpty i).len + (popBitBlock k i 1).len) hinst_p2))))
        rw [← hw, ← hsplit] at hcomp
        rw [hset_eq]
        refine ⟨_, none :: r, ?_, allBlank_cons_none hr, hcomp⟩
        rw [htb, hw, hnew_tb, hsuf_len]; simp only [List.length_cons]; omega

private def initStacksBlock (k : Nat) : Block 1 :=
  (Block.atom 1).seq <| (Block.atom 1).seq <| (Block.atom 2).seq <| (Block.atom 5).seq <|
    (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))).seq <|
      (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).seq
        (repBlock k skipFieldL)

private theorem initStacksBlock_len_pos (k : Nat) : 0 < (initStacksBlock k).len := by
  simp only [initStacksBlock, Block.seq_len, Block.atom_len]; omega

private theorem initEmptyFields_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (m : Nat) (h : Installed (repBlock m ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) p base exits)
    (L : List BinaryMachine.Symbol) {r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    ∃ r', AllBlank r' ∧
      Executes (BinaryMachine.step p)
        (entry (repBlock m ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) base exits,
          (L, none, r))
        (3 * m) (exits 0, (leftTapeSyms (List.replicate m []) L, none, r')) := by
  induction m generalizing base L r with
  | zero =>
      refine ⟨r, hr, ?_⟩
      simpa only [repBlock, Nat.mul_zero, List.replicate_zero, leftTapeSyms] using
        Block.nop_exec (p := p) (base := base) (exits := exits) (L, none, r)
  | succ m ih =>
      simp only [repBlock] at h ⊢
      have hl := h.seq_left (Or.inl Nat.zero_lt_one)
      have h1 := Block.atom_exec (hl.seq_left (Or.inl Nat.zero_lt_one)) (t := (L, none, r)) rfl
      have h2 := Block.atom_exec (hl.seq_right.seq_left (Or.inl Nat.zero_lt_one))
        (t := (none :: L, none, r.tail)) rfl
      have h3 := Block.atom_exec hl.seq_right.seq_right (t := (none :: L, some true, r.tail)) rfl
      obtain ⟨r', hrb, hrest⟩ := ih h.seq_right (some true :: none :: L) (allBlank_tail (allBlank_tail hr))
      have h1' : Executes (BinaryMachine.step p) (base, (L, none, r)) 1
          (base + 1, (none :: L, none, r.tail)) := by
        simpa only [Block.atom_len, exits1_app, entry_atom_seq, BinaryMachine.right,
          allBlank_headD hr] using h1
      have h2' : Executes (BinaryMachine.step p) (base + 1, (none :: L, none, r.tail)) 1
          (base + 1 + 1, (none :: L, some true, r.tail)) := by
        simpa only [Block.atom_len, exits1_app, entry_atom_eq, BinaryMachine.write] using h2
      have h3' : Executes (BinaryMachine.step p) (base + 1 + 1, (none :: L, some true, r.tail)) 1
          (entry (repBlock m ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) (base + 3) exits,
            (some true :: none :: L, none, r.tail.tail)) := by
        simpa only [Block.atom_len, Block.seq_len, exits1_app, BinaryMachine.right,
          allBlank_headD (allBlank_tail hr), show base + 1 + 1 + 1 = base + 3 by omega] using h3
      refine ⟨r', hrb, ?_⟩
      rw [entry_seq_pos (by decide : 0 < ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2))).len)]
      rw [show 3 * (m + 1) = 1 + (1 + (1 + 3 * m)) by omega]
      simpa only [List.replicate_succ, leftTapeSyms, fieldSyms, List.map_nil, List.reverse_singleton,
        List.singleton_append] using
        execComp h1' (execComp h2' (execComp h3' (by simpa only [Block.seq_len, Block.atom_len] using hrest)))

private theorem initStacksBlock_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {k : Nat} (hk : 1 ≤ k) (h : Installed (initStacksBlock k) p base exits) (x : Word) :
    ∃ t r, t ≤ 2 * x.length + 6 * k + 10 ∧ AllBlank r ∧
      Executes (BinaryMachine.step p) (base, (BinaryMachine.initial x).2) t
        (exits 0, ([], none, tapeSyms (x :: List.replicate (k - 1) []) ++ r)) := by
  have h1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have h2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have h7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have he1 : Executes (BinaryMachine.step p) (base, (BinaryMachine.initial x).2) 1
      (base + 1, ([], none, (x.map some).head?.getD none :: (x.map some).tail)) := by
    simpa only [Block.atom_len, exits1_app, entry_atom_seq, BinaryMachine.initial,
      BinaryMachine.left, List.tail_nil, List.head?_nil, Option.getD_none] using
      Block.atom_exec h1 (t := (BinaryMachine.initial x).2) rfl
  have he2 : Executes (BinaryMachine.step p)
      (base + 1, ([], none, (x.map some).head?.getD none :: (x.map some).tail)) 1
      (base + 1 + 1, ([], none, none :: (x.map some).head?.getD none :: (x.map some).tail)) := by
    simpa only [Block.atom_len, exits1_app, entry_atom_seq, BinaryMachine.left,
      List.tail_nil, List.head?_nil, Option.getD_none] using
      Block.atom_exec h2 (t := ([], none, (x.map some).head?.getD none :: (x.map some).tail)) rfl
  have he3 : Executes (BinaryMachine.step p)
      (base + 1 + 1, ([], none, none :: (x.map some).head?.getD none :: (x.map some).tail)) 1
      (base + 1 + 1 + 1, ([none], none, (x.map some).head?.getD none :: (x.map some).tail)) := by
    simpa only [Block.atom_len, exits1_app, entry_atom_seq, BinaryMachine.right,
      List.head?_cons, Option.getD_some, List.tail_cons] using
      Block.atom_exec h3 (t := ([], none, none :: (x.map some).head?.getD none :: (x.map some).tail)) rfl
  have he4 : Executes (BinaryMachine.step p)
      (base + 1 + 1 + 1, ([none], none, (x.map some).head?.getD none :: (x.map some).tail)) 1
      (base + 1 + 1 + 1 + 1, ([none], some true, (x.map some).head?.getD none :: (x.map some).tail)) := by
    have hlp : 0 < (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))).len := by decide
    simpa only [Block.atom_len, exits1_app, entry_seq_pos hlp, BinaryMachine.write] using
      Block.atom_exec h4 (t := ([none], none, (x.map some).head?.getD none :: (x.map some).tail)) rfl
  set b5 := base + 1 + 1 + 1 + 1 + 1
  have he5_raw : ∃ r0, AllBlank r0 ∧
      Executes (BinaryMachine.step p)
        (base + 1 + 1 + 1 + 1, ([none], some true, (x.map some).head?.getD none :: (x.map some).tail))
        (x.length + 2)
        (entry (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) b5
            (exits1 (entry (repBlock k skipFieldL)
              (b5 + (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).len) exits)),
          ((fieldSyms x).reverse ++ [none], none, r0)) := by
    cases x with
    | nil =>
        refine ⟨[], allBlank_nil, ?_⟩
        have hsc := scanNonBlankR_exec h5 [true] [none] [none] rfl
        simpa only [b5, Block.atom_len, Block.loop_len, Block.branch3_len, exits1_app, entry_seq,
          fieldSyms, List.map_nil, List.head?_nil, Option.getD_none, List.tail_nil,
          List.map_singleton, List.singleton_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.length_singleton, List.length_nil, List.reverse_singleton] using hsc
    | cons a xs =>
        refine ⟨[], allBlank_nil, ?_⟩
        have hsc := scanNonBlankR_exec h5 (true :: a :: xs) [none] [] rfl
        have hrev : (true :: a :: xs).reverse.map some ++ [none] = (fieldSyms (a :: xs)).reverse ++ [none] := by
          simp [fieldSyms, List.reverse_cons]
        rw [← hrev, show (a :: xs).length + 2 = (true :: a :: xs).length + 1 by simp]
        simpa [b5, entry_seq] using hsc
  obtain ⟨r0, hr0, he5⟩ := he5_raw
  have h6' : Installed (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) p b5
      (exits1 (entry (repBlock k skipFieldL)
        (b5 + (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).len) exits)) := by
    simpa only [b5, Block.atom_len, Block.loop_len, Block.branch3_len] using h6
  obtain ⟨r1, hr1, he6⟩ := initEmptyFields_exec (k - 1) h6' ((fieldSyms x).reverse ++ [none]) hr0
  have hlen_ws : (x :: List.replicate (k - 1) []).length = k := by
    simp only [List.length_cons, List.length_replicate]; omega
  have h7' : Installed (repBlock k skipFieldL) p
      (b5 + (repBlock (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).len) exits := by
    simpa only [b5, Block.atom_len, Block.loop_len, Block.branch3_len] using h7
  have he7 := repSkipFieldL_exec (x :: List.replicate (k - 1) []) (hlen_ws.symm ▸ h7') [] r1
  have hcomp := execComp he1 (execComp he2 (execComp he3 (execComp he4 (execComp he5
    (execComp (by simpa only [b5, Block.atom_len, exits1_app, hlen_ws, leftTapeSyms] using he6) he7)))))
  refine ⟨_, r1, ?_, hr1, hcomp⟩
  simp only [totalBits, totalBits_replicate_nil, Nat.add_zero, hlen_ws]; omega

/-! ### Labeled `k`-Stack Programs (`KInstr`) Compiled to `BinaryMachine` & `OracleTapeMachine` -/

/-- One instruction of a `k`-stack deterministic machine over binary words (`push`, `pop`,
    Boolean halt, or word-query halt). -/
inductive KInstr (k : Nat) where
  | push (i : Fin k) (b : Bool) (next : Nat)
  | pop (i : Fin k) (onEmpty onFalse onTrue : Nat)
  | haltBool (b : Bool)
  | haltWord

/-- A finite `k`-stack program indexed by zero-based program counter. -/
abbrev KProg (k : Nat) := List (KInstr k)

private def kInstrLen (k : Nat) : KInstr k → Nat
  | .push i b _ => (pushStackBlock k i.1 b).len
  | .pop i _ _ _ => (popStackBlock k i.1).len
  | .haltBool b => (Block.haltBool b).len
  | .haltWord => 1

private theorem kInstrLen_pos (k : Nat) (ins : KInstr k) : 0 < kInstrLen k ins := by
  cases ins with
  | push i b _ => exact pushStackBlock_len_pos k i.1 b
  | pop i _ _ _ => exact popStackBlock_len_pos k i.1
  | haltBool b => simp [kInstrLen]
  | haltWord => simp [kInstrLen]

private def kProgOff {k : Nat} : KProg k → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | ins :: rest, pc + 1 => kInstrLen k ins + kProgOff rest pc

private def kProgLen {k : Nat} : KProg k → Nat
  | [] => 0
  | ins :: rest => kInstrLen k ins + kProgLen rest

private theorem kProgOff_add_len_le {k : Nat} : ∀ (prog : KProg k) (pc : Nat) (ins : KInstr k),
    prog[pc]? = some ins → kProgOff prog pc + kInstrLen k ins ≤ kProgLen prog
  | [], _, _, h => by simp at h
  | a :: rest, 0, ins, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simp [kProgOff, kProgLen]
  | a :: rest, pc + 1, ins, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := kProgOff_add_len_le rest pc ins h
      simp only [kProgOff, kProgLen]; omega

private theorem kProgOff_lt {k : Nat} {prog : KProg k} {pc : Nat} {ins : KInstr k}
    (h : prog[pc]? = some ins) : kProgOff prog pc < kProgLen prog := by
  have hle := kProgOff_add_len_le prog pc ins h
  have hpos := kInstrLen_pos k ins
  omega

private def kTarget {k : Nat} (base fallback : Nat) (prog : KProg k) (tgt : Nat) : Nat :=
  if tgt < prog.length then base + kProgOff prog tgt else fallback

private def exits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

private def kInstrRows {k : Nat} (base fallback haltWordTgt : Nat) (prog : KProg k)
    (cur : Nat) : KInstr k → BinaryMachine.Program
  | .push i b next => (pushStackBlock k i.1 b).rows cur (exits1 (kTarget base fallback prog next))
  | .pop i e f t => (popStackBlock k i.1).rows cur
      (exits3 (kTarget base fallback prog e) (kTarget base fallback prog f) (kTarget base fallback prog t))
  | .haltBool b => (Block.haltBool b).rows cur Fin.elim0
  | .haltWord => [constRow haltWordTgt 3]

private theorem kInstrRows_length {k : Nat} (base fallback haltWordTgt : Nat) (prog : KProg k)
    (cur : Nat) (ins : KInstr k) :
    (kInstrRows base fallback haltWordTgt prog cur ins).length = kInstrLen k ins := by
  cases ins <;> simp [kInstrRows, kInstrLen, Block.rows_length]

private def kProgRowsAux {k : Nat} (base fallback haltWordTgt : Nat) (prog : KProg k)
    (cur : Nat) : KProg k → BinaryMachine.Program
  | [] => []
  | ins :: rest =>
      kInstrRows base fallback haltWordTgt prog cur ins ++
        kProgRowsAux base fallback haltWordTgt prog (cur + kInstrLen k ins) rest

private theorem kProgRowsAux_length {k : Nat} (base fallback haltWordTgt : Nat) (prog : KProg k) :
    ∀ (cur : Nat) (sub : KProg k),
      (kProgRowsAux base fallback haltWordTgt prog cur sub).length = kProgLen sub
  | _, [] => rfl
  | cur, ins :: rest => by
      simp only [kProgRowsAux, List.length_append, kInstrRows_length, kProgLen,
        kProgRowsAux_length base fallback haltWordTgt prog _ rest]

private theorem kProgRowsAux_get {k : Nat} (base fallback haltWordTgt : Nat) (prog : KProg k) :
    ∀ (cur : Nat) (sub : KProg k) (pc : Nat) (ins : KInstr k),
      sub[pc]? = some ins → ∀ j < kInstrLen k ins,
        GetElem?.getElem? (kProgRowsAux base fallback haltWordTgt prog cur sub) (kProgOff sub pc + j) =
          GetElem?.getElem? (kInstrRows base fallback haltWordTgt prog (cur + kProgOff sub pc) ins) j
  | _, [], _, _, h, _, _ => by simp at h
  | cur, a :: rest, 0, ins, h, j, hj => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [kProgOff, Nat.zero_add, Nat.add_zero, kProgRowsAux]
      exact List.getElem?_append_left (by rw [kInstrRows_length]; exact hj)
  | cur, a :: rest, pc + 1, ins, h, j, hj => by
      simp only [List.getElem?_cons_succ] at h
      simp only [kProgOff, kProgRowsAux]
      rw [Nat.add_assoc, List.getElem?_append_right (by rw [kInstrRows_length]; omega),
        kInstrRows_length, Nat.add_sub_cancel_left]
      simpa only [Nat.add_assoc] using
        kProgRowsAux_get base fallback haltWordTgt prog (cur + kInstrLen k a) rest pc ins h j hj

/-- Compile a `k`-stack program into a concrete three-symbol `BinaryMachine.Program`. -/
def compileKProg (k : Nat) (prog : KProg k) : BinaryMachine.Program :=
  let base := (initStacksBlock k).len
  let fallback := base + kProgLen prog
  (initStacksBlock k).rows 0 (exits1 (kTarget base fallback prog 0)) ++
    kProgRowsAux base fallback fallback prog base prog ++
    [constRow fallback 0]

private theorem compileKProg_length (k : Nat) (prog : KProg k) :
    (compileKProg k prog).length = (initStacksBlock k).len + kProgLen prog + 1 := by
  simp only [compileKProg, List.length_append, Block.rows_length, kProgRowsAux_length,
    List.length_singleton]

/-- Step- and space-bounded big-step execution semantics for `KProg k`, recording both the
    number of virtual stack instructions executed and the peak total bit count across all stacks. -/
inductive KExec {k : Nat} (prog : KProg k) :
    Nat → List Word → Nat → Nat → Sum Bool Word → Prop where
  | haltBool {pc ws M b} (hins : prog[pc]? = some (.haltBool b))
      (hM : totalBits ws ≤ M) :
      KExec prog pc ws 0 M (Sum.inl b)
  | haltWord {pc ws M} (hins : prog[pc]? = some .haltWord)
      (hM : totalBits ws ≤ M) :
      KExec prog pc ws 0 M (Sum.inr (ws.getD 0 []))
  | push {pc ws T M res i b next} (hins : prog[pc]? = some (.push i b next))
      (hM : totalBits ws ≤ M)
      (hrest : KExec prog next (ws.set i.1 (b :: ws.getD i.1 [])) T M res) :
      KExec prog pc ws (T + 1) M res
  | popEmpty {pc ws T M res i e f t} (hins : prog[pc]? = some (.pop i e f t))
      (hM : totalBits ws ≤ M) (hempty : ws.getD i.1 [] = [])
      (hrest : KExec prog e ws T M res) :
      KExec prog pc ws (T + 1) M res
  | popBit {pc ws T M res i e f t b rest} (hins : prog[pc]? = some (.pop i e f t))
      (hM : totalBits ws ≤ M) (hbit : ws.getD i.1 [] = b :: rest)
      (hrest : KExec prog (if b then t else f) (ws.set i.1 rest) T M res) :
      KExec prog pc ws (T + 1) M res

private theorem compileKProg_installed_init (k : Nat) (prog : KProg k) :
    Installed (initStacksBlock k) (compileKProg k prog) 0
      (exits1 (kTarget (initStacksBlock k).len ((initStacksBlock k).len + kProgLen prog) prog 0)) := by
  set base := (initStacksBlock k).len
  set fb := base + kProgLen prog
  have hlen := compileKProg_length k prog
  have htgt_lt : kTarget base fb prog 0 < (compileKProg k prog).length := by
    dsimp only [kTarget]
    split_ifs with h0
    · have hins : prog[0]? = some prog[0] := List.getElem?_eq_getElem h0
      have := kProgOff_lt hins; omega
    · omega
  refine ⟨fun _ => htgt_lt, by omega, fun j hj => ?_⟩
  rw [Nat.zero_add]
  dsimp only [compileKProg]
  rw [List.append_assoc, List.getElem?_append_left (by rw [Block.rows_length]; exact hj)]

private theorem compileKProg_exec_aux {k : Nat} (prog : KProg k)
    {pc T M : Nat} {ws : List Word} {b : Bool}
    (hws : ws.length = k) (hex : KExec prog pc ws T M (Sum.inl b))
    {l r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    ∃ t final, t ≤ T * (6 * M + 16 * k + 12) + 1 ∧
      Executes (BinaryMachine.step (compileKProg k prog))
        ((initStacksBlock k).len + kProgOff prog pc, (l, none, tapeSyms ws ++ r)) t final ∧
      BinaryMachine.haltOutput (compileKProg k prog) final = some b := by
  set p := compileKProg k prog
  set base := (initStacksBlock k).len
  set fb := base + kProgLen prog
  have hp_len : p.length = fb + 1 := compileKProg_length k prog
  have htarget_lt : ∀ tgt, kTarget base fb prog tgt < p.length := fun tgt => by
    dsimp only [kTarget]
    split_ifs with hlt
    · have hins : prog[tgt]? = some prog[tgt] := List.getElem?_eq_getElem hlt
      have := kProgOff_lt hins; omega
    · omega
  have hget_row : ∀ {q : Nat} {ins : KInstr k}, prog[q]? = some ins → ∀ j < kInstrLen k ins,
      p[base + kProgOff prog q + j]? =
        GetElem?.getElem? (kInstrRows base fb fb prog (base + kProgOff prog q) ins) j := by
    intro q ins hq j hj
    have hle := kProgOff_add_len_le prog q ins hq
    dsimp only [p, compileKProg]
    rw [List.getElem?_append_left (by simp [Block.rows_length, kProgRowsAux_length, base]; omega)]
    rw [List.getElem?_append_right (by rw [Block.rows_length]; omega), Block.rows_length,
      show base + kProgOff prog q + j - base = kProgOff prog q + j by omega]
    exact kProgRowsAux_get base fb fb prog base prog q ins hq j hj
  suffices hgen : ∀ {pc T M : Nat} {ws : List Word} {res : Sum Bool Word},
      ws.length = k → KExec prog pc ws T M res →
      ∀ {b' : Bool}, res = Sum.inl b' →
      ∀ {r : List BinaryMachine.Symbol}, AllBlank r →
        ∃ t final, t ≤ T * (6 * M + 16 * k + 12) + 1 ∧
          Executes (BinaryMachine.step p)
            (base + kProgOff prog pc, (l, none, tapeSyms ws ++ r)) t final ∧
          BinaryMachine.haltOutput p final = some b' from
    hgen hws hex rfl hr
  intro pc T M ws res hws' hex'
  induction hex' with
  | @haltBool pc ws M b0 hins _ =>
      intro b' hres r hr'
      cases hres
      have hinst : Installed (Block.haltBool b0) p (base + kProgOff prog pc) Fin.elim0 := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun i => i.elim0, by dsimp [Block.haltBool, kInstrLen] at hle ⊢; omega, fun j hj => ?_⟩
        exact hget_row hins j hj
      obtain ⟨he, hh⟩ := Block.haltBool_exec b0 hinst (l, none, tapeSyms ws ++ r)
      exact ⟨1, _, by omega, he, hh⟩
  | haltWord _ _ =>
      intro _ hres; cases hres
  | @push pc ws T M _ i b' next hins hM hrest ih =>
      intro b0 hres r hr'
      have hinst : Installed (pushStackBlock k i.1 b') p (base + kProgOff prog pc)
          (exits1 (kTarget base fb prog next)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun _ => htarget_lt next, by dsimp [kInstrLen] at hle; omega, fun j hj => ?_⟩
        exact hget_row hins j hj
      obtain ⟨t1, r1, ht1, hr1, he1⟩ := pushStackBlock_exec i.2 b' hinst ws hws' hr'
      have hnext_lt : next < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      have hkt : kTarget base fb prog next = base + kProgOff prog next := by
        simp [kTarget, hnext_lt]
      rw [exits1_app, hkt] at he1
      obtain ⟨t2, fin, ht2, he2, hh⟩ := ih (by simp [hws']) hres hr1
      refine ⟨t1 + t2, fin, ?_, execComp he1 he2, hh⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) = T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := by
        rw [Nat.succ_mul]
      omega
  | @popEmpty pc ws T M _ i e f t hins hM hempty hrest ih =>
      intro b0 hres r hr'
      have hinst : Installed (popStackBlock k i.1) p (base + kProgOff prog pc)
          (exits3 (kTarget base fb prog e) (kTarget base fb prog f) (kTarget base fb prog t)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun idx => by rcases idx with ⟨_ | _ | _, _⟩ <;> exact htarget_lt _,
          by dsimp [kInstrLen] at hle; omega, fun j hj => hget_row hins j hj⟩
      have hpop := popStackBlock_exec (l := l) i.2 hinst ws hws' hr'
      rw [hempty] at hpop
      obtain ⟨t1, ht1, he1⟩ := hpop
      have he_lt : e < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      have hkt : exits3 (kTarget base fb prog e) (kTarget base fb prog f) (kTarget base fb prog t) 0 =
          base + kProgOff prog e := by simp [exits3, kTarget, he_lt]
      rw [hkt] at he1
      obtain ⟨t2, fin, ht2, he2, hh⟩ := ih hws' hres hr'
      refine ⟨t1 + t2, fin, ?_, execComp he1 he2, hh⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) = T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := by
        rw [Nat.succ_mul]
      omega
  | @popBit pc ws T M _ i e f t b' rest hins hM hbit hrest ih =>
      intro b0 hres r hr'
      have hinst : Installed (popStackBlock k i.1) p (base + kProgOff prog pc)
          (exits3 (kTarget base fb prog e) (kTarget base fb prog f) (kTarget base fb prog t)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun idx => by rcases idx with ⟨_ | _ | _, _⟩ <;> exact htarget_lt _,
          by dsimp [kInstrLen] at hle; omega, fun j hj => hget_row hins j hj⟩
      have hpop := popStackBlock_exec (l := l) i.2 hinst ws hws' hr'
      rw [hbit] at hpop
      obtain ⟨t1, r1, ht1, hr1, he1⟩ := hpop
      have hnext_lt : (if b' then t else f) < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      have hkt : exits3 (kTarget base fb prog e) (kTarget base fb prog f) (kTarget base fb prog t)
          (if b' then 2 else 1) = base + kProgOff prog (if b' then t else f) := by
        cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] at hnext_lt ⊢ <;>
          simp [exits3, kTarget, hnext_lt]
      rw [hkt] at he1
      obtain ⟨t2, fin, ht2, he2, hh⟩ := ih (by simp [hws']) hres hr1
      refine ⟨t1 + t2, fin, ?_, execComp he1 he2, hh⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) = T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := by
        rw [Nat.succ_mul]
      omega

/-- Soundness and explicit step bound for `compileKProg`: any terminating Boolean execution of a
    `k`-stack program compiles to a halting `BinaryMachine.evaluate` run within quadratic overhead
    in peak stack size and virtual step count. -/
theorem compileKProg_eval {k : Nat} (hk : 1 ≤ k) (prog : KProg k) (x : Word)
    {T M fuel : Nat} {b : Bool}
    (hex : KExec prog 0 (x :: List.replicate (k - 1) []) T M (Sum.inl b))
    (hfuel : 2 * x.length + 6 * k + 11 + T * (6 * M + 16 * k + 12) ≤ fuel) :
    BinaryMachine.evaluate (compileKProg k prog) x fuel = some b := by
  have hinit := initStacksBlock_exec hk (compileKProg_installed_init k prog) x
  obtain ⟨t0, r0, ht0, hr0, he0⟩ := hinit
  have h0_lt : 0 < prog.length := by
    cases hex with
    | haltBool h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
        exact (List.getElem?_eq_some_iff.mp h).1
  have hkt0 : kTarget (initStacksBlock k).len ((initStacksBlock k).len + kProgLen prog) prog 0 =
      (initStacksBlock k).len + kProgOff prog 0 := by simp [kTarget, h0_lt]
  rw [exits1_app, hkt0] at he0
  have hws : (x :: List.replicate (k - 1) []).length = k := by simp; omega
  obtain ⟨t1, fin, ht1, he1, hh⟩ := compileKProg_exec_aux prog hws hex hr0
  exact evaluate_of_executes_halt (by omega) (execComp he0 he1) hh

/-! ### `KProg` → `OracleTapeMachine.Program` Compiler (Compute Stack 0, Query `O`, Halt) -/

private def otmRowWork (insNone insFalse insTrue : OracleTapeMachine.Instruction) :
    List OracleTapeMachine.Instruction :=
  [insNone, insNone, insNone, insFalse, insFalse, insFalse, insTrue, insTrue, insTrue]

private def otmRowQHead (insQNone insQSome : OracleTapeMachine.Instruction) :
    List OracleTapeMachine.Instruction :=
  [insQNone, insQSome, insQSome, insQNone, insQSome, insQSome, insQNone, insQSome, insQSome]

/-- Nine-state `OracleTapeMachine` epilogue: copies stack `0` onto the query tape, queries `O`, halts. -/
private def copyStack0QueryEpilogue (base : Nat) : OracleTapeMachine.Program :=
  [ otmRowWork (base + 1, 0, 2) (base + 1, 0, 2) (base + 1, 0, 2),
    otmRowWork (base + 2, 0, 2) (base + 2, 0, 2) (base + 2, 0, 2),
    otmRowWork (base + 5, 0, 6) (base + 3, 0, 9) (base + 3, 0, 10),
    otmRowWork (base + 4, 0, 7) (base + 4, 0, 7) (base + 4, 0, 7),
    otmRowWork (base + 2, 0, 2) (base + 2, 0, 2) (base + 2, 0, 2),
    otmRowQHead (base + 6, 0, 7) (base + 5, 0, 6),
    otmRowWork (base + 7, base + 8, 11) (base + 7, base + 8, 11) (base + 7, base + 8, 11),
    otmRowWork (base + 9, 0, 4) (base + 9, 0, 4) (base + 9, 0, 4),
    otmRowWork (base + 9, 0, 5) (base + 9, 0, 5) (base + 9, 0, 5),
    otmRowWork (base + 9, 0, 0) (base + 9, 0, 0) (base + 9, 0, 0) ]

/-- Compile a `k`-stack program into a two-tape `OracleTapeMachine.Program` whose word-halt
    epilogue copies stack `0` onto the query tape, queries oracle `O`, and halts with `O q`. -/
def compileKProgOTM (k : Nat) (prog : KProg k) : OracleTapeMachine.Program :=
  let base := (initStacksBlock k).len
  let epBase := base + kProgLen prog
  let bmPart : BinaryMachine.Program :=
    (initStacksBlock k).rows 0 (exits1 (kTarget base epBase prog 0)) ++
      kProgRowsAux base epBase epBase prog base prog
  liftBMProgram bmPart ++ copyStack0QueryEpilogue epBase

private theorem otm_run_add (p : OracleTapeMachine.Program) (A : Word → Bool)
    (t₁ t₂ : Nat) (s : OracleTapeMachine.Config) :
    OracleTapeMachine.run p A (t₁ + t₂) s =
      OracleTapeMachine.run p A t₂ (OracleTapeMachine.run p A t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp [OracleTapeMachine.run]
  | succ t₁ ih =>
      rw [Nat.succ_add]; dsimp only [OracleTapeMachine.run]
      cases hm : OracleTapeMachine.machine p s with
      | halt ob =>
          clear ih
          induction t₂ with
          | zero => rfl
          | succ t₂ _ => dsimp only [OracleTapeMachine.run]; rw [hm]
      | step d => exact ih d
      | query q next => exact ih (next (A q))

private theorem otm_run_halt_stay (p : OracleTapeMachine.Program) (A : Word → Bool)
    (t : Nat) {s : OracleTapeMachine.Config} {ob : Option Bool}
    (hm : OracleTapeMachine.machine p s = .halt ob) :
    OracleTapeMachine.run p A t s = s := by
  induction t with | zero => rfl | succ t _ => dsimp only [OracleTapeMachine.run]; rw [hm]

private theorem otm_readQuery_map_some (ys : Word) :
    OracleTapeMachine.readQuery (ys.map some ++ [none]) = ys := by
  induction ys with | nil => rfl | cons y ys ih => simp [OracleTapeMachine.readQuery, ih]

private theorem copyStack0QueryEpilogue_eval (pre : OracleTapeMachine.Program) (O : Word → Bool)
    (q : Word) (L R : List BinaryMachine.Symbol) :
    ∃ t, t ≤ 4 * q.length + 10 ∧
      let p := pre ++ copyStack0QueryEpilogue pre.length
      let final := OracleTapeMachine.run p O t
        (pre.length, (L, none, fieldSyms q ++ none :: R), OracleTapeMachine.blank)
      OracleTapeMachine.machine p final = .halt (some (O q)) := by
  set ep := pre.length
  set p := pre ++ copyStack0QueryEpilogue ep
  have hp_len : p.length = ep + 10 := by simp [p, ep, copyStack0QueryEpilogue]
  have hep_get : ∀ j < 10, p[ep + j]? = GetElem?.getElem? (copyStack0QueryEpilogue ep) j := fun j hj => by
    dsimp only [p, ep]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlu_work : ∀ (j : Nat) (hj : j < 10) (i0 i1 i2 : OracleTapeMachine.Instruction),
      GetElem?.getElem? (copyStack0QueryEpilogue ep) j = some (otmRowWork i0 i1 i2) →
      ∀ (wt qt : BinaryMachine.TapeData),
        OracleTapeMachine.lookup p (ep + j, wt, qt) =
          some (match wt.2.1 with | none => i0 | some false => i1 | some true => i2) := by
    intro j hj i0 i1 i2 hrow wt qt
    dsimp only [OracleTapeMachine.lookup]
    rw [hep_get j hj, hrow, Option.bind_some]
    rcases wt.2.1 with _ | (_ | _) <;> rcases qt.2.1 with _ | (_ | _) <;> rfl
  have hlu_qhead : ∀ (j : Nat) (hj : j < 10) (i0 i1 : OracleTapeMachine.Instruction),
      GetElem?.getElem? (copyStack0QueryEpilogue ep) j = some (otmRowQHead i0 i1) →
      ∀ (wt qt : BinaryMachine.TapeData),
        OracleTapeMachine.lookup p (ep + j, wt, qt) =
          some (match qt.2.1 with | none => i0 | some _ => i1) := by
    intro j hj i0 i1 hrow wt qt
    dsimp only [OracleTapeMachine.lookup]
    rw [hep_get j hj, hrow, Option.bind_some]
    rcases wt.2.1 with _ | (_ | _) <;> rcases qt.2.1 with _ | (_ | _) <;> rfl
  -- Steps 0 -> 2: move right past sentinel `none` and marker `some true`
  have hs02 : OracleTapeMachine.run p O 2
      (ep, (L, none, fieldSyms q ++ none :: R), OracleTapeMachine.blank) =
      (ep + 2, (some true :: none :: L, (q.map some ++ none :: R).head?.getD none,
        (q.map some ++ none :: R).tail), OracleTapeMachine.blank) := by
    rw [show (2 : Nat) = 1 + 1 by rfl, otm_run_add]
    have hm0 : OracleTapeMachine.machine p (ep, (L, none, fieldSyms q ++ none :: R), OracleTapeMachine.blank) =
        .step (ep + 1, (none :: L, some true, q.map some ++ none :: R), OracleTapeMachine.blank) := by
      dsimp only [OracleTapeMachine.machine]
      have hl := hlu_work 0 (by decide) _ _ _ rfl (L, none, fieldSyms q ++ none :: R) OracleTapeMachine.blank
      rw [Nat.add_zero] at hl; rw [hl]
      simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right, fieldSyms]
    have hm1 : OracleTapeMachine.machine p
        (ep + 1, (none :: L, some true, q.map some ++ none :: R), OracleTapeMachine.blank) =
        .step (ep + 2, (some true :: none :: L, (q.map some ++ none :: R).head?.getD none,
          (q.map some ++ none :: R).tail), OracleTapeMachine.blank) := by
      dsimp only [OracleTapeMachine.machine]
      rw [hlu_work 1 (by decide) _ _ _ rfl]
      simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right]
    simp [OracleTapeMachine.run, hm0, hm1]
  -- Copy loop (states 2 -> 3 -> 4 -> 2)
  have hcopy : ∀ (xs : Word) (wl ql : List BinaryMachine.Symbol),
      OracleTapeMachine.run p O (3 * xs.length)
        (ep + 2, (wl, (xs.map some ++ none :: R).head?.getD none, (xs.map some ++ none :: R).tail),
          (ql, none, [])) =
        (ep + 2, (xs.reverse.map some ++ wl, none, R), (xs.reverse.map some ++ ql, none, [])) := by
    intro xs
    induction xs with
    | nil => intro wl ql; rfl
    | cons a xs ih =>
        intro wl ql
        have hstep3 : OracleTapeMachine.run p O 3
            (ep + 2, (wl, some a, xs.map some ++ none :: R), (ql, none, [])) =
            (ep + 2, (some a :: wl, (xs.map some ++ none :: R).head?.getD none,
              (xs.map some ++ none :: R).tail), (some a :: ql, none, [])) := by
          have hm2 : OracleTapeMachine.machine p (ep + 2, (wl, some a, xs.map some ++ none :: R), (ql, none, [])) =
              .step (ep + 3, (wl, some a, xs.map some ++ none :: R), (ql, some a, [])) := by
            dsimp only [OracleTapeMachine.machine]
            rw [hlu_work 2 (by decide) _ _ _ rfl]
            cases a <;> simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write]
          have hm3 : OracleTapeMachine.machine p (ep + 3, (wl, some a, xs.map some ++ none :: R), (ql, some a, [])) =
              .step (ep + 4, (wl, some a, xs.map some ++ none :: R), (some a :: ql, none, [])) := by
            dsimp only [OracleTapeMachine.machine]
            rw [hlu_work 3 (by decide) _ _ _ rfl]
            cases a <;> simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right]
          have hm4 : OracleTapeMachine.machine p
              (ep + 4, (wl, some a, xs.map some ++ none :: R), (some a :: ql, none, [])) =
              .step (ep + 2, (some a :: wl, (xs.map some ++ none :: R).head?.getD none,
                (xs.map some ++ none :: R).tail), (some a :: ql, none, [])) := by
            dsimp only [OracleTapeMachine.machine]
            rw [hlu_work 4 (by decide) _ _ _ rfl]
            cases a <;> simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right]
          rw [show (3 : Nat) = 1 + 1 + 1 by rfl, otm_run_add, otm_run_add]
          simp [OracleTapeMachine.run, hm2, hm3, hm4]
        rw [List.length_cons, show 3 * (xs.length + 1) = 3 + 3 * xs.length by omega, otm_run_add]
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
        rw [hstep3, ih (some a :: wl) (some a :: ql)]
        simp [List.reverse_cons, List.append_assoc]
  -- Rewind query tape (state 5) when query head is `some c`
  have hrew : ∀ (rev : Word) (c : Bool) (suf : List BinaryMachine.Symbol) (wt : BinaryMachine.TapeData),
      OracleTapeMachine.run p O (rev.length + 1) (ep + 5, wt, (rev.map some, some c, suf)) =
        (ep + 5, wt, ([], none, rev.reverse.map some ++ some c :: suf)) := by
    intro rev
    induction rev with
    | nil =>
        intro c suf wt
        have hm5 : OracleTapeMachine.machine p (ep + 5, wt, ([], some c, suf)) =
            .step (ep + 5, wt, ([], none, some c :: suf)) := by
          dsimp only [OracleTapeMachine.machine]
          rw [hlu_qhead 5 (by decide) _ _ rfl]
          simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
        simp [OracleTapeMachine.run, hm5]
    | cons a rev ih =>
        intro c suf wt
        have hm5 : OracleTapeMachine.machine p (ep + 5, wt, (some a :: rev.map some, some c, suf)) =
            .step (ep + 5, wt, (rev.map some, some a, some c :: suf)) := by
          dsimp only [OracleTapeMachine.machine]
          rw [hlu_qhead 5 (by decide) _ _ rfl]
          simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
        rw [List.length_cons, show rev.length + 1 + 1 = 1 + (rev.length + 1) by omega, otm_run_add]
        have h1 : OracleTapeMachine.run p O 1 (ep + 5, wt, ((a :: rev).map some, some c, suf)) =
            (ep + 5, wt, (rev.map some, some a, some c :: suf)) := by
          simp only [List.map_cons, OracleTapeMachine.run, hm5]
        rw [h1, ih a (some c :: suf) wt]
        simp [List.reverse_cons, List.append_assoc]
  set wt' : BinaryMachine.TapeData := (q.reverse.map some ++ some true :: none :: L, none, R)
  have hto2 : OracleTapeMachine.run p O (2 + 3 * q.length)
      (ep, (L, none, fieldSyms q ++ none :: R), OracleTapeMachine.blank) =
      (ep + 2, wt', (q.reverse.map some, none, [])) := by
    rw [otm_run_add, hs02]
    simpa only [wt', OracleTapeMachine.blank, List.append_nil] using
      hcopy q (some true :: none :: L) []
  have hto5 : ∃ t_r, t_r ≤ q.length + 2 ∧
      OracleTapeMachine.run p O t_r (ep + 2, wt', (q.reverse.map some, none, [])) =
        (ep + 5, wt', ([], none, q.map some ++ [none])) := by
    cases hrev_q : q.reverse with
    | nil =>
        have hqnil : q = [] := List.reverse_eq_nil_iff.mp hrev_q
        subst hqnil
        refine ⟨1, by simp, ?_⟩
        have hm2 : OracleTapeMachine.machine p (ep + 2, wt', ([], none, [])) =
            .step (ep + 5, wt', ([], none, [none])) := by
          dsimp only [OracleTapeMachine.machine]
          rw [hlu_work 2 (by decide) _ _ _ rfl]
          simp [wt', hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
        simp [OracleTapeMachine.run, hm2]
    | cons a rest =>
        have hqlen : q.length = rest.length + 1 := by
          rw [← List.length_reverse, hrev_q, List.length_cons]
        have hrev_back : rest.reverse ++ [a] = q := by
          have := List.reverse_reverse q; rw [hrev_q, List.reverse_cons] at this; exact this
        have hm2 : OracleTapeMachine.machine p (ep + 2, wt', (some a :: rest.map some, none, [])) =
            .step (ep + 5, wt', (rest.map some, some a, [none])) := by
          dsimp only [OracleTapeMachine.machine]
          rw [hlu_work 2 (by decide) _ _ _ rfl]
          simp [wt', hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.left]
        refine ⟨1 + (rest.length + 1), by omega, ?_⟩
        rw [otm_run_add]
        have hstep1 : OracleTapeMachine.run p O 1 (ep + 2, wt', ((a :: rest).map some, none, [])) =
            (ep + 5, wt', (rest.map some, some a, [none])) := by
          simp only [List.map_cons, OracleTapeMachine.run, hm2]
        rw [hstep1, hrew rest a [none] wt', ← hrev_back]
        simp [List.map_append, List.append_assoc]
  obtain ⟨t_r, ht_r, hrun_r⟩ := hto5
  have h5to6 : OracleTapeMachine.run p O 1 (ep + 5, wt', ([], none, q.map some ++ [none])) =
      (ep + 6, wt', ([none], (q.map some ++ [none]).head?.getD none, (q.map some ++ [none]).tail)) := by
    have hm5 : OracleTapeMachine.machine p (ep + 5, wt', ([], none, q.map some ++ [none])) =
        .step (ep + 6, wt', ([none], (q.map some ++ [none]).head?.getD none, (q.map some ++ [none]).tail)) := by
      dsimp only [OracleTapeMachine.machine]
      rw [hlu_qhead 5 (by decide) _ _ rfl]
      simp [hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.right]
    simp [OracleTapeMachine.run, hm5]
  set qt_q : BinaryMachine.TapeData :=
    ([none], (q.map some ++ [none]).head?.getD none, (q.map some ++ [none]).tail)
  have hqword : OracleTapeMachine.queryWord qt_q = q := by
    dsimp only [OracleTapeMachine.queryWord, qt_q]
    have hcons : (q.map some ++ [none]).head?.getD none :: (q.map some ++ [none]).tail =
        q.map some ++ [none] := by cases q <;> rfl
    rw [hcons, otm_readQuery_map_some]
  have h6to9 : OracleTapeMachine.run p O 2 (ep + 6, wt', qt_q) =
      (ep + 9, (wt'.1, some (O q), wt'.2.2), qt_q) := by
    have hm6 : OracleTapeMachine.machine p (ep + 6, wt', qt_q) =
        .query q (fun ans => (if ans then ep + 8 else ep + 7, wt', qt_q)) := by
      dsimp only [OracleTapeMachine.machine]
      rw [hlu_work 6 (by decide) _ _ _ rfl]
      simp [wt', hp_len, hqword]
    have hm78 : OracleTapeMachine.machine p (if O q then ep + 8 else ep + 7, wt', qt_q) =
        .step (ep + 9, (wt'.1, some (O q), wt'.2.2), qt_q) := by
      cases hOq : O q
      · simp only [Bool.false_eq_true, ↓reduceIte, OracleTapeMachine.machine]
        rw [hlu_work 7 (by decide) _ _ _ rfl]
        simp [wt', hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write]
      · simp only [↓reduceIte, OracleTapeMachine.machine]
        rw [hlu_work 8 (by decide) _ _ _ rfl]
        simp [wt', hp_len, OracleTapeMachine.ordinary, BinaryMachine.action, BinaryMachine.write]
    rw [show (2 : Nat) = 1 + 1 by rfl, otm_run_add]
    simp [OracleTapeMachine.run, hm6, hm78]
  have hhalt9 : OracleTapeMachine.machine p (ep + 9, (wt'.1, some (O q), wt'.2.2), qt_q) =
      .halt (some (O q)) := by
    dsimp only [OracleTapeMachine.machine]
    rw [hlu_work 9 (by decide) _ _ _ rfl]
    cases O q <;> simp
  refine ⟨2 + 3 * q.length + t_r + 1 + 2, by omega, ?_⟩
  dsimp only
  rw [otm_run_add, otm_run_add, otm_run_add, hto2, hrun_r, h5to6, h6to9, hhalt9]

private theorem compileKProgOTM_exec_aux {k : Nat} (prog : KProg k)
    {pc T M : Nat} {ws : List Word} {q : Word}
    (hws : ws.length = k) (hex : KExec prog pc ws T M (Sum.inr q))
    {l r : List BinaryMachine.Symbol} (hr : AllBlank r) :
    let base := (initStacksBlock k).len
    let epBase := base + kProgLen prog
    let bmPart : BinaryMachine.Program :=
      (initStacksBlock k).rows 0 (exits1 (kTarget base epBase prog 0)) ++
        kProgRowsAux base epBase epBase prog base prog
    ∃ t ws_end r_end, t ≤ T * (6 * M + 16 * k + 12) + 1 ∧ AllBlank r_end ∧
      ws_end.length = k ∧ ws_end.getD 0 [] = q ∧
      Executes (BinaryMachine.step (bmPart ++ [constRow epBase 0]))
        (base + kProgOff prog pc, (l, none, tapeSyms ws ++ r)) t
        (epBase, (l, none, tapeSyms ws_end ++ r_end)) := by
  intro base epBase bmPart
  set p := bmPart ++ [constRow epBase 0]
  have hbm_len : bmPart.length = epBase := by
    simp [bmPart, epBase, base, Block.rows_length, kProgRowsAux_length]
  have hp_len : p.length = epBase + 1 := by simp [p, hbm_len]
  have htarget_lt : ∀ tgt, kTarget base epBase prog tgt < p.length := fun tgt => by
    dsimp only [kTarget]
    split_ifs with hlt
    · have hins : prog[tgt]? = some prog[tgt] := List.getElem?_eq_getElem hlt
      have := kProgOff_lt hins; omega
    · omega
  have hget_row : ∀ {q0 : Nat} {ins : KInstr k}, prog[q0]? = some ins → ∀ j < kInstrLen k ins,
      p[base + kProgOff prog q0 + j]? =
        GetElem?.getElem? (kInstrRows base epBase epBase prog (base + kProgOff prog q0) ins) j := by
    intro q0 ins hq0 j hj
    have hle := kProgOff_add_len_le prog q0 ins hq0
    dsimp only [p, bmPart]
    rw [List.getElem?_append_left (by simp [Block.rows_length, kProgRowsAux_length, base]; omega)]
    rw [List.getElem?_append_right (by rw [Block.rows_length]; omega), Block.rows_length,
      show base + kProgOff prog q0 + j - base = kProgOff prog q0 + j by omega]
    exact kProgRowsAux_get base epBase epBase prog base prog q0 ins hq0 j hj
  suffices hgen : ∀ {pc T M : Nat} {ws : List Word} {res : Sum Bool Word},
      ws.length = k → KExec prog pc ws T M res →
      ∀ {q' : Word}, res = Sum.inr q' →
      ∀ {r : List BinaryMachine.Symbol}, AllBlank r →
        ∃ t ws_end r_end, t ≤ T * (6 * M + 16 * k + 12) + 1 ∧ AllBlank r_end ∧
          ws_end.length = k ∧ ws_end.getD 0 [] = q' ∧
          Executes (BinaryMachine.step p)
            (base + kProgOff prog pc, (l, none, tapeSyms ws ++ r)) t
            (epBase, (l, none, tapeSyms ws_end ++ r_end)) from
    hgen hws hex rfl hr
  intro pc T M ws res hws' hex'
  induction hex' with
  | haltBool _ _ =>
      intro _ hres; cases hres
  | @haltWord pc ws M hins _ =>
      intro q' hres r hr'
      cases hres
      have hrow : p[base + kProgOff prog pc]? = some (constRow epBase 3) := by
        simpa only [Nat.add_zero, kInstrRows, List.getElem?_cons_zero] using
          hget_row hins 0 (by simp [kInstrLen])
      refine ⟨1, ws, r, by omega, hr', hws', rfl, Executes.next ?_ (Executes.refl _)⟩
      exact step_const_row hrow (by omega) rfl
  | @push pc ws T M _ i b' next hins hM hrest ih =>
      intro q' hres r hr'
      have hinst : Installed (pushStackBlock k i.1 b') p (base + kProgOff prog pc)
          (exits1 (kTarget base epBase prog next)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun _ => htarget_lt next, by dsimp [kInstrLen] at hle; omega, fun j hj => hget_row hins j hj⟩
      obtain ⟨t1, r1, ht1, hr1, he1⟩ := pushStackBlock_exec i.2 b' hinst ws hws' hr'
      have hnext_lt : next < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      rw [exits1_app, show kTarget base epBase prog next = base + kProgOff prog next by simp [kTarget, hnext_lt]] at he1
      obtain ⟨t2, ws2, r2, ht2, hr2, hws2, hq2, he2⟩ := ih (by simp [hws']) hres hr1
      refine ⟨t1 + t2, ws2, r2, ?_, hr2, hws2, hq2, execComp he1 he2⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) =
          T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := Nat.succ_mul _ _
      omega
  | @popEmpty pc ws T M _ i e f t hins hM hempty hrest ih =>
      intro q' hres r hr'
      have hinst : Installed (popStackBlock k i.1) p (base + kProgOff prog pc)
          (exits3 (kTarget base epBase prog e) (kTarget base epBase prog f) (kTarget base epBase prog t)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun idx => by rcases idx with ⟨_ | _ | _, _⟩ <;> exact htarget_lt _,
          by dsimp [kInstrLen] at hle; omega, fun j hj => hget_row hins j hj⟩
      have hpop := popStackBlock_exec (l := l) i.2 hinst ws hws' hr'
      rw [hempty] at hpop
      obtain ⟨t1, ht1, he1⟩ := hpop
      have he_lt : e < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      rw [show exits3 (kTarget base epBase prog e) (kTarget base epBase prog f) (kTarget base epBase prog t) 0 =
          base + kProgOff prog e by simp [exits3, kTarget, he_lt]] at he1
      obtain ⟨t2, ws2, r2, ht2, hr2, hws2, hq2, he2⟩ := ih hws' hres hr'
      refine ⟨t1 + t2, ws2, r2, ?_, hr2, hws2, hq2, execComp he1 he2⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) =
          T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := Nat.succ_mul _ _
      omega
  | @popBit pc ws T M _ i e f t b' rest hins hM hbit hrest ih =>
      intro q' hres r hr'
      have hinst : Installed (popStackBlock k i.1) p (base + kProgOff prog pc)
          (exits3 (kTarget base epBase prog e) (kTarget base epBase prog f) (kTarget base epBase prog t)) := by
        have hle := kProgOff_add_len_le prog pc _ hins
        refine ⟨fun idx => by rcases idx with ⟨_ | _ | _, _⟩ <;> exact htarget_lt _,
          by dsimp [kInstrLen] at hle; omega, fun j hj => hget_row hins j hj⟩
      have hpop := popStackBlock_exec (l := l) i.2 hinst ws hws' hr'
      rw [hbit] at hpop
      obtain ⟨t1, r1, ht1, hr1, he1⟩ := hpop
      have hnext_lt : (if b' then t else f) < prog.length := by
        cases hrest with
        | haltBool h _ | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
            exact (List.getElem?_eq_some_iff.mp h).1
      rw [show exits3 (kTarget base epBase prog e) (kTarget base epBase prog f) (kTarget base epBase prog t)
          (if b' then 2 else 1) = base + kProgOff prog (if b' then t else f) by
        cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] at hnext_lt ⊢ <;>
          simp [exits3, kTarget, hnext_lt]] at he1
      obtain ⟨t2, ws2, r2, ht2, hr2, hws2, hq2, he2⟩ := ih (by simp [hws']) hres hr1
      refine ⟨t1 + t2, ws2, r2, ?_, hr2, hws2, hq2, execComp he1 he2⟩
      have hmul : (T + 1) * (6 * M + 16 * k + 12) =
          T * (6 * M + 16 * k + 12) + (6 * M + 16 * k + 12) := Nat.succ_mul _ _
      omega

private theorem liftBMProgram_step_swap {bmPart : BinaryMachine.Program} {suf : OracleTapeMachine.Program}
    (hsuf : 1 ≤ suf.length) {c₁ c₂ : BinaryMachine.Config}
    (hs : BinaryMachine.step (bmPart ++ [constRow bmPart.length 0]) c₁ = some c₂)
    (qt : BinaryMachine.TapeData) :
    OracleTapeMachine.machine (liftBMProgram bmPart ++ suf) (c₁.1, c₁.2, qt) =
      .step (c₂.1, c₂.2, qt) := by
  dsimp only [BinaryMachine.step] at hs
  cases hl : BinaryMachine.lookup (bmPart ++ [constRow bmPart.length 0]) c₁.1 c₁.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      rw [hl] at hs; dsimp only [Option.bind_some] at hs
      split_ifs at hs with hin
      obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hs
      have h15 : 1 ≤ ins.2 ∧ ins.2 ≤ 5 := by dsimp only [BinaryMachine.action] at ha; split_ifs at ha <;> omega
      have hq_lt_bm : c₁.1 < bmPart.length := by
        by_contra hge
        have hlt := lookup_label_lt hl
        simp only [List.length_append, List.length_singleton] at hlt
        have heq : c₁.1 = bmPart.length := by omega
        dsimp only [BinaryMachine.lookup] at hl
        rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.bind_some, constRow_get] at hl
        cases Option.some.inj hl; omega
      have hl_bm : BinaryMachine.lookup bmPart c₁.1 c₁.2.2.1 = some ins := by
        dsimp only [BinaryMachine.lookup] at hl ⊢
        rwa [List.getElem?_append_left hq_lt_bm] at hl
      have hq_lift : c₁.1 < (liftBMProgram bmPart).length := by simp [liftBMProgram, hq_lt_bm]
      have hin' : ins.1 < (liftBMProgram bmPart ++ suf).length := by
        simp only [List.length_append, List.length_singleton] at hin
        simp only [List.length_append, liftBMProgram, List.length_map]; omega
      have hlu : OracleTapeMachine.lookup (liftBMProgram bmPart ++ suf) (c₁.1, c₁.2, qt) =
          some (ins.1, 0, ins.2) := by
        dsimp only [OracleTapeMachine.lookup]
        rw [List.getElem?_append_left hq_lift]
        dsimp only [BinaryMachine.lookup] at hl_bm
        obtain ⟨row, hrow, hins_row⟩ := Option.bind_eq_some_iff.mp hl_bm
        simp only [liftBMProgram, List.getElem?_map, hrow, Option.map_some, Option.bind_some]
        have hw : Encodable.encode c₁.2.2.1 < 3 := by rcases c₁.2.2.1 with _ | (_ | _) <;> decide
        have hqt : Encodable.encode qt.2.1 < 3 := by rcases qt.2.1 with _ | (_ | _) <;> decide
        have hidx : 3 * Encodable.encode c₁.2.2.1 + Encodable.encode qt.2.1 < 9 := by omega
        have hdiv : (3 * Encodable.encode c₁.2.2.1 + Encodable.encode qt.2.1) / 3 =
            Encodable.encode c₁.2.2.1 := by omega
        simp only [liftBMRow, List.getElem?_map, List.getElem?_range hidx, Option.map_some, hdiv,
          hins_row, h15.2, ↓reduceIte]
      dsimp only [OracleTapeMachine.machine]
      rw [hlu]
      simp only [show ins.2 ≠ 0 by omega, show ins.2 ≠ 11 by omega, hin', ↓reduceIte,
        OracleTapeMachine.ordinary, h15.2, ha, Option.map_some]

private theorem liftBMProgram_executes_swap {bmPart : BinaryMachine.Program} {suf : OracleTapeMachine.Program}
    (hsuf : 1 ≤ suf.length) (A : Word → Bool) {c₁ c₂ : BinaryMachine.Config} {t : Nat}
    (he : Executes (BinaryMachine.step (bmPart ++ [constRow bmPart.length 0])) c₁ t c₂)
    (qt : BinaryMachine.TapeData) :
    OracleTapeMachine.run (liftBMProgram bmPart ++ suf) A t (c₁.1, c₁.2, qt) = (c₂.1, c₂.2, qt) := by
  induction he with
  | refl => rfl
  | next hs _ ih =>
      dsimp only [OracleTapeMachine.run]
      rw [liftBMProgram_step_swap hsuf hs qt]
      exact ih

/-- Soundness and explicit step bound for `compileKProgOTM`: any word-halting execution of a
    `k`-stack program compiles to an `OracleTapeMachine.evaluate` run that queries oracle `O` on
    the final stack-`0` word `q` and returns `some (O q)`. -/
theorem compileKProgOTM_eval {k : Nat} (hk : 1 ≤ k) (prog : KProg k) (O : Word → Bool)
    (x : Word) {T M fuel : Nat} {q : Word}
    (hex : KExec prog 0 (x :: List.replicate (k - 1) []) T M (Sum.inr q))
    (hfuel : 2 * x.length + 6 * k + 21 + T * (6 * M + 16 * k + 12) + 4 * q.length ≤ fuel) :
    OracleTapeMachine.evaluate (compileKProgOTM k prog) O x fuel = some (O q) := by
  set base := (initStacksBlock k).len
  set epBase := base + kProgLen prog
  set bmPart : BinaryMachine.Program :=
    (initStacksBlock k).rows 0 (exits1 (kTarget base epBase prog 0)) ++
      kProgRowsAux base epBase epBase prog base prog
  have hbm_len : bmPart.length = epBase := by
    simp [bmPart, epBase, base, Block.rows_length, kProgRowsAux_length]
  have hinit_inst : Installed (initStacksBlock k) (bmPart ++ [constRow bmPart.length 0]) 0
      (exits1 (kTarget base epBase prog 0)) := by
    have htgt : kTarget base epBase prog 0 < (bmPart ++ [constRow bmPart.length 0]).length := by
      simp only [List.length_append, List.length_singleton, hbm_len]
      dsimp only [kTarget]
      split_ifs with h0
      · have hins : prog[0]? = some prog[0] := List.getElem?_eq_getElem h0
        have := kProgOff_lt hins; omega
      · omega
    refine ⟨fun _ => htgt,
      by simp only [List.length_append, List.length_singleton, hbm_len, epBase, base]; omega,
      fun j hj => ?_⟩
    rw [Nat.zero_add]
    dsimp only [bmPart]
    rw [List.append_assoc, List.getElem?_append_left (by rw [Block.rows_length]; exact hj)]
  obtain ⟨t0, r0, ht0, hr0, he0⟩ := initStacksBlock_exec hk hinit_inst x
  have h0_lt : 0 < prog.length := by
    cases hex with
    | haltWord h _ | push h _ _ | popEmpty h _ _ _ | popBit h _ _ _ =>
        exact (List.getElem?_eq_some_iff.mp h).1
  rw [exits1_app, show kTarget base epBase prog 0 = base + kProgOff prog 0 by simp [kTarget, h0_lt]] at he0
  have hws : (x :: List.replicate (k - 1) []).length = k := by simp; omega
  obtain ⟨t1, ws_end, r_end, ht1, _, hws_end, hq_end, he1⟩ := compileKProgOTM_exec_aux prog hws hex hr0
  have he_bm : Executes (BinaryMachine.step (bmPart ++ [constRow bmPart.length 0]))
      (BinaryMachine.initial x) (t0 + t1) (epBase, ([], none, tapeSyms ws_end ++ r_end)) :=
    execComp he0 (hbm_len.symm ▸ he1)
  have hrun_bm : OracleTapeMachine.run (compileKProgOTM k prog) O (t0 + t1) (OracleTapeMachine.initial x) =
      (epBase, ([], none, tapeSyms ws_end ++ r_end), OracleTapeMachine.blank) :=
    liftBMProgram_executes_swap (suf := copyStack0QueryEpilogue epBase)
      (by simp [copyStack0QueryEpilogue]) O he_bm OracleTapeMachine.blank
  obtain ⟨w0, ws_tail, hws_cons⟩ := List.exists_cons_of_ne_nil
    (show ws_end ≠ [] by intro h; rw [h] at hws_end; simp at hws_end; omega)
  have hw0_eq : w0 = q := by rw [hws_cons] at hq_end; exact hq_end
  subst hw0_eq
  have hpre_len : (liftBMProgram bmPart).length = epBase := by simp [liftBMProgram, hbm_len]
  obtain ⟨t2, ht2, hhalt⟩ := copyStack0QueryEpilogue_eval (liftBMProgram bmPart) O w0 [] (tapeSyms ws_tail ++ r_end)
  rw [hpre_len] at hhalt
  have hadd : fuel = (t0 + t1) + t2 + (fuel - (t0 + t1 + t2)) := by omega
  dsimp only [OracleTapeMachine.evaluate, OracleFuel.output]
  rw [hadd, otm_run_add, otm_run_add, hrun_bm]
  rw [hws_cons]
  simp only [tapeSyms, List.append_assoc]
  have hhalt' : OracleTapeMachine.machine (compileKProgOTM k prog)
      (OracleTapeMachine.run (compileKProgOTM k prog) O t2
        (epBase, ([], none, fieldSyms w0 ++ (none :: tapeSyms ws_tail ++ r_end)), OracleTapeMachine.blank)) =
      .halt (some (O w0)) := hhalt
  rw [otm_run_halt_stay _ _ _ hhalt', hhalt']

end KStackCompiler


end PNP.UniformEPrMANearMaxVM
