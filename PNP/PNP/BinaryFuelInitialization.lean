import PNP.BinaryTapeResources

/-!
# Binary Fuel Initializer

Defines a concrete five-state, three-symbol `TM0` subroutine (`programWithExit`)
that overwrites an already blank-delimited unary field `1^s 0` with the
little-endian binary field `0^s 1` (representing `2^s`) in exactly `3 * s + 4`
physical move/write transitions, preserving the surrounding tape and returning
the head to the left delimiter.

## Scope and modeling boundaries
- Assumes the input unary field `1^s 0` is already isolated between blank
  delimiters; this module does not parse packets or perform universal
  simulation.
- Parameterizing the fifth state by `exitRow` lets larger machines link the
  initializer directly to a downstream loop without duplicating transitions.
-/
namespace PNP.BinaryFuelInitialization
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

/-- Entry state positioned on the left blank delimiter of the input field. -/
abbrev enter : Nat := 0
/-- Outward-scan state that flips each unary `true` bit to `false` and the
terminating `false` bit to `true`. -/
abbrev flipping : Nat := 1
/-- Step-right state executed immediately after overwriting a unary `true` bit
with `false`. -/
abbrev advancing : Nat := 2
/-- Read-only leftward scan state returning from the flipped high bit to the
left blank delimiter. -/
abbrev returning : Nat := 3
/-- Completion state reached on the left blank delimiter after the return scan;
its behavior is supplied by `exitRow`. -/
abbrev done : Nat := 4

/-- Five-state initializer transition table whose `done` row is supplied by
`exitRow`, allowing callers either to halt (`haltRow`) or to branch into a
subsequent routine. -/
def programWithExit (exitRow : List BinaryMachine.Instruction) : BinaryMachine.Program :=
  [[(flipping,2),(enter,0),(enter,0)],
   [(enter,0),(returning,5),(advancing,4)],
   [(flipping,2),(flipping,2),(flipping,2)],
   [(done,3),(returning,1),(returning,1)],
   exitRow]

/-- Default halting row installed at `done` in the standalone `program`. -/
def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
/-- Standalone five-state initializer that halts upon reaching `done`. -/
def program : BinaryMachine.Program := programWithExit haltRow

/-- Tape configuration in state `q` with the head on the left blank delimiter
immediately preceding the bit word `bits` and its right blank delimiter. -/
def field (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  (q,l,none,bits.map some++none::r)

/-- Tape configuration in state `q` positioned on the first symbol of `bits`
(or on the right blank delimiter when `bits = []`), with reversed left context
`l` and right exterior `r`. -/
def cursor (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,l,some b,bs.map some++none::r)

private theorem trans {C : Type} {f : C → Option C} {a b c : C} {n m : Nat}
    (h : Executes f a n b) (k : Executes f b m c) : Executes f a (n+m) c := by
  induction h with
  | refl a => simpa using k
  | next hs _ ih => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Executes.next hs (ih k)

variable (exitRow : List BinaryMachine.Instruction)

private theorem enters (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExit exitRow) (field enter l bits r)=
      some (cursor flipping (none::l) bits r) := by cases bits <;> rfl

private theorem flip_true (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExit exitRow) (cursor flipping l (true::bits) r)=
      some (cursor advancing l (false::bits) r) := rfl

private theorem advances (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExit exitRow) (cursor advancing l (false::bits) r)=
      some (cursor flipping (some false::l) bits r) := by cases bits <;> rfl

private theorem flip_false (l : List Symbol) (bits : Word) (r : List Symbol) :
    step (programWithExit exitRow) (cursor flipping l (false::bits) r)=
      some (cursor returning l (true::bits) r) := rfl

/-- Outward pass: each of the `s` leading unary `true` bits is overwritten with
`false` in one write and stepped past in one move, for `2 * s` steps total. -/
theorem outward (s : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (cursor flipping l (List.replicate s true++bits) r) (2*s)
      (cursor flipping (List.replicate s (some false)++l) bits r) := by
  induction s generalizing l with
  | zero => simpa using (Executes.refl (step := step (programWithExit exitRow)) (cursor flipping l bits r))
  | succ s ih =>
    have h := Executes.next (flip_true exitRow l (List.replicate s true++bits) r)
      (Executes.next (advances exitRow l (List.replicate s true++bits) r) (ih (some false::l)))
    have he : List.replicate s (some false)++(some false::l)=
        List.replicate (s+1) (some false)++l := by simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    simpa [List.replicate_succ,Nat.mul_add,Nat.add_assoc] using h

/-- Return pass: reads leftward across `xs` without modifying bits and performs
one counted blank-preserving write on the left delimiter to enter `done`, taking
`xs.length + 2` steps. -/
theorem return_scan (xs : Word) (l : List Symbol) (b : Bool) (bits : Word) (r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (cursor returning (xs.map some++none::l) (b::bits) r) (xs.length+2)
      (field done l (xs.reverse++b::bits) r) := by
  induction xs generalizing b bits with
  | nil =>
    have hm : step (programWithExit exitRow) (cursor returning (none::l) (b::bits) r)=
        some (field returning l (b::bits) r) := by cases b <;> rfl
    have hw : step (programWithExit exitRow) (field returning l (b::bits) r)=
        some (field done l (b::bits) r) := rfl
    exact Executes.next hm (Executes.next hw (Executes.refl _))
  | cons x xs ih =>
    have hm : step (programWithExit exitRow)
        (cursor returning (some x::(xs.map some++none::l)) (b::bits) r)=
        some (cursor returning (xs.map some++none::l) (x::b::bits) r) := by cases b <;> rfl
    have h := Executes.next hm (ih x (b::bits))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

/-- End-to-end initialization: converts the delimited unary field `1^s 0` to
little-endian binary `0^s 1` (`2^s`) in exactly `3 * s + 4` physical moves and
writes, independent of `exitRow`. -/
theorem initializes (s : Nat) (l r : List Symbol) :
    Executes (step (programWithExit exitRow))
      (field enter l (List.replicate s true++[false]) r) (3*s+4)
      (field done l (List.replicate s false++[true]) r) := by
  have hreturn := return_scan exitRow (List.replicate s false) l true [] r
  simp only [List.map_replicate,List.length_replicate,List.reverse_replicate] at hreturn
  have hlast := Executes.next (flip_false exitRow (List.replicate s (some false)++none::l) [] r) hreturn
  have hout := trans (outward exitRow s (none::l) [false] r) hlast
  have h := Executes.next (enters exitRow l (List.replicate s true++[false]) r) hout
  convert h using 1
  omega

/-- The standalone initializer `program` halts in state `done` on any delimited
field. -/
@[simp] theorem done_halts (l r : List Symbol) (bits : Word) :
    step program (field done l bits r)=none := rfl

/-- Any `boundedRun` of the standalone `program` with fuel at least `3 * s + 4`
terminates at `done` with `0^s 1` and exact step count `3 * s + 4`. -/
theorem exact_runtime (s fuel : Nat) (l r : List Symbol) (h : 3*s+4≤fuel) :
    boundedRun program fuel (field enter l (List.replicate s true++[false]) r)=
      (field done l (List.replicate s false++[true]) r,3*s+4) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (initializes haltRow s l r) (done_halts l r _) fuel h

/-- The same `3 * s + 4` step count holds in Mathlib's ordinary three-symbol
`Turing.TM0` transition semantics. -/
theorem actual_moves (s : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (field enter l (List.replicate s true++[false]) r)) (3*s+4)
      (toConfig (field done l (List.replicate s false++[true]) r)) :=
  executes_toTM0 program (initializes haltRow s l r)

end PNP.BinaryFuelInitialization
