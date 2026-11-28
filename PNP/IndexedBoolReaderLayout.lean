import PNP.IndexedBoolReaderCandidate
import PNP.BinaryUnaryRecord

/-!
# Indexed Boolean Reader Tape Layouts

Defines the literal finite-zipper configurations (`checkpoint`, `gap`) and
helper symbol runs (`zeros`, `ones`) used throughout the verification of the
53-state indexed Boolean reader (`PNP.IndexedBoolReaderCandidate`).

## Scope and modeling boundaries
- Every field and movable blank gap is represented directly as explicit tape
  cells in `List Symbol`, with no numerical list encoding or hidden tape-blank
  trimming.
-/
namespace PNP.IndexedBoolReaderLayout
open PNP.BinaryMachine

/-- Run of `n` consecutive `some false` tape cells (marked/consumed index cells). -/
def zeros (n : Nat) : List Symbol := List.replicate n (some false)
/-- Run of `n` consecutive `some true` tape cells (unconsumed unary index cells). -/
def ones (n : Nat) : List Symbol := List.replicate n (some true)

/-- Zero `some false` cells form the empty list. -/
@[simp] theorem zeros_zero : zeros 0=[] := rfl
/-- Zero `some true` cells form the empty list. -/
@[simp] theorem ones_zero : ones 0=[] := rfl
/-- Unfolding `zeros (n + 1)` exposes a leading `some false` cell. -/
@[simp] theorem zeros_succ (n : Nat) : zeros (n+1)=some false::zeros n := List.replicate_succ
/-- Unfolding `ones (n + 1)` exposes a leading `some true` cell. -/
@[simp] theorem ones_succ (n : Nat) : ones (n+1)=some true::ones n := List.replicate_succ
/-- Reversing a homogeneous run of `some false` cells leaves it unchanged. -/
@[simp] theorem zeros_reverse (n : Nat) : (zeros n).reverse=zeros n := List.reverse_replicate
/-- Reversing a homogeneous run of `some true` cells leaves it unchanged. -/
@[simp] theorem ones_reverse (n : Nat) : (ones n).reverse=ones n := List.reverse_replicate
/-- `zeros n` has length `n`. -/
@[simp] theorem zeros_length (n : Nat) : (zeros n).length=n := List.length_replicate
/-- `ones n` has length `n`. -/
@[simp] theorem ones_length (n : Nat) : (ones n).length=n := List.length_replicate

/-- Loop checkpoint configuration in state `1`, with `j` consumed index cells
(`zeros j`), `m` remaining unary index cells (`ones m`), shifted prefix `u`
before the movable blank gap, and unexamined suffix `v` after it. -/
def checkpoint (j m : Nat) (u v : Word) (L R : List Symbol) : Config :=
  PNP.BinaryUnaryRecord.cursor 1 (none::L)
    (zeros j++ones m++none::(u.map some++none::(v.map some++none::R)))

/-- Configuration in state `q` with the head positioned directly on the movable
blank gap separating the reversed shifted prefix `u` (on the left) from the
remaining suffix `v` (on the right). -/
def gap (q j m : Nat) (u v : Word) (L R : List Symbol) : Config :=
  (q,(u.map some).reverse++none::(ones m++zeros j++none::L),none,v.map some++none::R)

/-- Appending one bit `b` to the shifted prefix `u` places `some b` immediately
to the left of the movable blank gap. -/
theorem gap_append (q j m : Nat) (u : Word) (b : Bool) (v : Word) (L R : List Symbol) :
    gap q j m (u++[b]) v L R=
      (q,some b::((u.map some).reverse++none::(ones m++zeros j++none::L)),none,
        v.map some++none::R) := by
  simp [gap,List.map_append,List.reverse_append]

end PNP.IndexedBoolReaderLayout
