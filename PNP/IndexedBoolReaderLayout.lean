import PNP.IndexedBoolReaderCandidate
import PNP.BinaryUnaryRecord

/-! Literal finite-zipper layouts of the reader. The movable blank is an
explicit cell; no field or frame is encoded as a numerical list. -/
namespace PNP.IndexedBoolReaderLayout
open PNP.BinaryMachine

def zeros (n : Nat) : List Symbol := List.replicate n (some false)
def ones (n : Nat) : List Symbol := List.replicate n (some true)

@[simp] theorem zeros_zero : zeros 0=[] := rfl
@[simp] theorem ones_zero : ones 0=[] := rfl
@[simp] theorem zeros_succ (n : Nat) : zeros (n+1)=some false::zeros n := List.replicate_succ
@[simp] theorem ones_succ (n : Nat) : ones (n+1)=some true::ones n := List.replicate_succ
@[simp] theorem zeros_reverse (n : Nat) : (zeros n).reverse=zeros n := List.reverse_replicate
@[simp] theorem ones_reverse (n : Nat) : (ones n).reverse=ones n := List.reverse_replicate
@[simp] theorem zeros_length (n : Nat) : (zeros n).length=n := List.length_replicate
@[simp] theorem ones_length (n : Nat) : (ones n).length=n := List.length_replicate

def checkpoint (j m : Nat) (u v : Word) (L R : List Symbol) : Config :=
  PNP.BinaryUnaryRecord.cursor 1 (none::L)
    (zeros j++ones m++none::(u.map some++none::(v.map some++none::R)))

def gap (q j m : Nat) (u v : Word) (L R : List Symbol) : Config :=
  (q,(u.map some).reverse++none::(ones m++zeros j++none::L),none,v.map some++none::R)

/-- The only source cells displaced at a checkpoint form this ordinary prefix. -/
theorem gap_append (q j m : Nat) (u : Word) (b : Bool) (v : Word) (L R : List Symbol) :
    gap q j m (u++[b]) v L R=
      (q,some b::((u.map some).reverse++none::(ones m++zeros j++none::L)),none,
        v.map some++none::R) := by
  simp [gap,List.map_append,List.reverse_append]

end PNP.IndexedBoolReaderLayout
