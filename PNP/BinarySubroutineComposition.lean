import PNP.BinaryMachine

/-! Relocation and concatenation of actual finite transition tables.
Successful source transitions preserve their exact count with zero relocation
overhead. No preservation of invalid or halted source transitions is asserted:
an originally out-of-range successor may become valid in a larger program. -/
namespace PNP.BinarySubroutineComposition
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

/-- Relocate a stored target label; the move/write opcode is unchanged. -/
def relocateInstruction (offset : Nat) (ins : BinaryMachine.Instruction) :
    BinaryMachine.Instruction := (offset + ins.1, ins.2)

/-- Relocate each finite row, retaining all missing-row and missing-cell shapes. -/
def relocate (offset : Nat) (p : BinaryMachine.Program) : BinaryMachine.Program :=
  p.map (List.map (relocateInstruction offset))

/-- The tape is identical; only the finite-control label changes. -/
def shiftConfig (offset : Nat) (c : Config) : Config := (offset + c.1, c.2)

/-- Place a relocated subroutine between arbitrary finite prefix/suffix tables. -/
def linked (pre p post : BinaryMachine.Program) : BinaryMachine.Program :=
  pre ++ (relocate pre.length p ++ post)

@[simp] theorem relocateInstruction_zero (ins : BinaryMachine.Instruction) :
    relocateInstruction 0 ins = ins := by simp [relocateInstruction]

@[simp] theorem relocate_zero (p : BinaryMachine.Program) : relocate 0 p = p := by
  have hi : relocateInstruction 0 = id := funext relocateInstruction_zero
  simp [relocate, hi]

@[simp] theorem shiftConfig_zero (c : Config) : shiftConfig 0 c = c := by
  simp [shiftConfig]

@[simp] theorem linked_nil_left (p post : BinaryMachine.Program) :
    linked [] p post = p ++ post := by simp [linked]

@[simp] theorem relocate_length (offset : Nat) (p : BinaryMachine.Program) :
    (relocate offset p).length = p.length := by simp [relocate]

@[simp] theorem linked_length (pre p post : BinaryMachine.Program) :
    (linked pre p post).length = pre.length + p.length + post.length := by
  simp [linked, Nat.add_assoc]

theorem lookup_label_lt {p : BinaryMachine.Program} {q : Nat} {a : Symbol}
    {ins : BinaryMachine.Instruction} (h : lookup p q a = some ins) : q < p.length := by
  unfold lookup at h
  obtain ⟨row, hr, _⟩ := Option.bind_eq_some_iff.mp h
  exact (List.getElem?_eq_some_iff.mp hr).1

/-- Lookup commutes with relocation at every label inside the subroutine. -/
theorem lookup_linked (pre p post : BinaryMachine.Program) (q : Nat) (a : Symbol)
    (hq : q < p.length) :
    lookup (linked pre p post) (pre.length + q) a =
      (lookup p q a).map (relocateInstruction pre.length) := by
  unfold lookup linked
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hq)]
  simp only [relocate, List.getElem?_map, Option.bind_map, Option.map_bind,
    Function.comp_def]

/-- A successful source move or write is exactly one linked move or write.
The source validity check supplies the target's successor validity check. -/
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

/-- Relocation/concatenation adds no moves or writes to a finite execution.
The final state need not halt; it can transfer to a caller-owned continuation. -/
theorem executes_linked (pre post : BinaryMachine.Program) {p : BinaryMachine.Program}
    {c d : Config} {t : Nat} (h : Executes (step p) c t d) :
    Executes (step (linked pre p post)) (shiftConfig pre.length c) t
      (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_linked pre post hs) ih

/-- The same relocation theorem produces an ordinary TM0 execution with exactly
the original number of physical transitions. -/
theorem actual_executes_linked (pre post : BinaryMachine.Program)
    {p : BinaryMachine.Program} {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (Turing.TM0.step (machine (linked pre p post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_linked pre post h)

/-- The linked table is still an ordinary finite-control three-symbol machine. -/
theorem linked_finite_control (pre p post : BinaryMachine.Program) :
    Turing.TM0.Supports (machine (linked pre p post))
      {q | q < pre.length + p.length + post.length + 1} := by
  simpa only [linked_length] using finite_control (linked pre p post)

end PNP.BinarySubroutineComposition
