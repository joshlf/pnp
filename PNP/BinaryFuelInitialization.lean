import PNP.BinaryTapeResources

/-! A concrete three-symbol, finite-control initializer of exponential fuel.
It overwrites an already delimited unary field `1^s 0` with the little-endian
binary field `0^s 1`, preserving the surrounding tape and returning to its
left delimiter. This is not a packet parser or universal simulator. -/
namespace PNP.BinaryFuelInitialization
open PNP.BinaryMachine PNP.ClockedSearch
set_option maxHeartbeats 1000000

abbrev enter : Nat := 0
abbrev flipping : Nat := 1
abbrev advancing : Nat := 2
abbrev returning : Nat := 3
abbrev done : Nat := 4

def programWithExit (exitRow : List BinaryMachine.Instruction) : BinaryMachine.Program :=
  [[(flipping,2),(enter,0),(enter,0)],
   [(enter,0),(returning,5),(advancing,4)],
   [(flipping,2),(flipping,2),(flipping,2)],
   [(done,3),(returning,1),(returning,1)],
   exitRow]

def haltRow : List BinaryMachine.Instruction := [(0,0),(0,0),(0,0)]
def program : BinaryMachine.Program := programWithExit haltRow

def field (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  (q,l,none,bits.map some++none::r)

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

/-- Every source unary one is changed by one write and passed by one move. -/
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

/-- Read-only return through the bits, then one counted delimiter write. -/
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

/-- The source field `U(s)` is converted to binary `2^s` in exactly 3s+4
physical moves/writes. No loop of length 2^s initializes this field. -/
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

@[simp] theorem done_halts (l r : List Symbol) (bits : Word) :
    step program (field done l bits r)=none := rfl

theorem exact_runtime (s fuel : Nat) (l r : List Symbol) (h : 3*s+4≤fuel) :
    boundedRun program fuel (field enter l (List.replicate s true++[false]) r)=
      (field done l (List.replicate s false++[true]) r,3*s+4) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (initializes haltRow s l r) (done_halts l r _) fuel h

theorem actual_moves (s : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine program))
      (toConfig (field enter l (List.replicate s true++[false]) r)) (3*s+4)
      (toConfig (field done l (List.replicate s false++[true]) r)) :=
  executes_toTM0 program (initializes haltRow s l r)

end PNP.BinaryFuelInitialization
