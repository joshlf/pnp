import PNP.BinaryMachine

/-!
Relocation and concatenation of finite `BinaryMachine` transition tables.

Given a subroutine table `p`, `linked pre p post` shifts every target state label
inside `p` by `pre.length` and splices the relocated rows between `pre` and `post`.
Every successful transition in `p` transports to `linked pre p post` with the exact
same step count and zero relocation overhead. No preservation of invalid or halted
source transitions is asserted: a target label that was out of range in `p` may
become in range inside the larger linked program.
-/
namespace PNP.BinarySubroutineComposition
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

/-- Relocate a single instruction's target state label by `offset`; its move/write
opcode is unchanged. -/
def relocateInstruction (offset : Nat) (ins : BinaryMachine.Instruction) :
    BinaryMachine.Instruction := (offset + ins.1, ins.2)

/-- Relocate every row of `p` by `offset`, preserving row lengths as well as any
empty rows or missing symbol cells. -/
def relocate (offset : Nat) (p : BinaryMachine.Program) : BinaryMachine.Program :=
  p.map (List.map (relocateInstruction offset))

/-- Shift a configuration's control state by `offset` while leaving the tape
completely unchanged. -/
def shiftConfig (offset : Nat) (c : Config) : Config := (offset + c.1, c.2)

/-- Splice a relocated subroutine `p` between arbitrary finite `pre` and `post`
transition tables. -/
def linked (pre p post : BinaryMachine.Program) : BinaryMachine.Program :=
  pre ++ (relocate pre.length p ++ post)

/-- Relocating an instruction by `0` leaves it unchanged. -/
@[simp] theorem relocateInstruction_zero (ins : BinaryMachine.Instruction) :
    relocateInstruction 0 ins = ins := by simp [relocateInstruction]

/-- Relocating a program table by `0` leaves it unchanged. -/
@[simp] theorem relocate_zero (p : BinaryMachine.Program) : relocate 0 p = p := by
  have hi : relocateInstruction 0 = id := funext relocateInstruction_zero
  simp [relocate, hi]

/-- Shifting a configuration's state by `0` leaves it unchanged. -/
@[simp] theorem shiftConfig_zero (c : Config) : shiftConfig 0 c = c := by
  simp [shiftConfig]

/-- Linking with an empty prefix reduces to plain table concatenation `p ++ post`. -/
@[simp] theorem linked_nil_left (p post : BinaryMachine.Program) :
    linked [] p post = p ++ post := by simp [linked]

/-- Relocation preserves the number of state rows in `p`. -/
@[simp] theorem relocate_length (offset : Nat) (p : BinaryMachine.Program) :
    (relocate offset p).length = p.length := by simp [relocate]

/-- Row count of `linked pre p post` is the sum of the three component lengths. -/
@[simp] theorem linked_length (pre p post : BinaryMachine.Program) :
    (linked pre p post).length = pre.length + p.length + post.length := by
  simp [linked, Nat.add_assoc]

/-- Any successful `lookup p q a = some ins` implies that state `q` lies within
the row bounds of `p`. -/
theorem lookup_label_lt {p : BinaryMachine.Program} {q : Nat} {a : Symbol}
    {ins : BinaryMachine.Instruction} (h : lookup p q a = some ins) : q < p.length := by
  unfold lookup at h
  obtain ⟨row, hr, _⟩ := Option.bind_eq_some_iff.mp h
  exact (List.getElem?_eq_some_iff.mp hr).1

/-- Lookup commutes with relocation at every state label `q < p.length` inside
the linked subroutine. -/
theorem lookup_linked (pre p post : BinaryMachine.Program) (q : Nat) (a : Symbol)
    (hq : q < p.length) :
    lookup (linked pre p post) (pre.length + q) a =
      (lookup p q a).map (relocateInstruction pre.length) := by
  unfold lookup linked
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hq)]
  simp only [relocate, List.getElem?_map, Option.bind_map, Option.map_bind,
    Function.comp_def]

/-- A successful source move or write transports to one linked move or write on
shifted configurations; the source successor-bounds check supplies the target's
successor-bounds check. -/
theorem step_linked (pre post : BinaryMachine.Program) {p : BinaryMachine.Program}
    {c d : Config} (h : step p c = some d) :
    step (linked pre p post) (shiftConfig pre.length c) =
      some (shiftConfig pre.length d) := by
  unfold step at h
  obtain ⟨ins, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  have hq := lookup_label_lt hl
  have hi : ins.1 < p.length := by
    by_contra hn
    simp [hn] at hs
  simp only [hi, ↓reduceIte] at hs
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have hn : pre.length + ins.1 < (linked pre p post).length := by
    rw [linked_length]
    omega
  simp only [step, shiftConfig, lookup_linked pre p post c.1 c.2.2.1 hq,
    hl, Option.map_some, Option.bind_some, relocateInstruction, hn, ↓reduceIte,
    ht]

/-- Relocation and concatenation add no moves or writes to a finite execution.
The final state need not halt; it may transfer directly to a caller-owned
continuation row. -/
theorem executes_linked (pre post : BinaryMachine.Program) {p : BinaryMachine.Program}
    {c d : Config} {t : Nat} (h : Executes (step p) c t d) :
    Executes (step (linked pre p post)) (shiftConfig pre.length c) t
      (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_linked pre post hs) ih

/-- Lift `executes_linked` to Mathlib's ordinary `TM0` semantics with the exact
same physical transition count `t`. -/
theorem actual_executes_linked (pre post : BinaryMachine.Program)
    {p : BinaryMachine.Program} {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (Turing.TM0.step (machine (linked pre p post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_linked pre post h)

/-- The linked table still defines an ordinary finite-control three-symbol `TM0`
machine supported on labels below `pre.length + p.length + post.length + 1`. -/
theorem linked_finite_control (pre p post : BinaryMachine.Program) :
    Turing.TM0.Supports (machine (linked pre p post))
      {q | q < pre.length + p.length + post.length + 1} := by
  simpa only [linked_length] using finite_control (linked pre p post)

end PNP.BinarySubroutineComposition
