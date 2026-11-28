import PNP.FramedCallCandidate
import PNP.BinaryMovingPacketFuelCore

/-! Literal paired-cell layouts. A finite source zipper marks precisely one
contiguous interval; exterior guard pairs remain genuinely blank. -/
namespace PNP.FramedCallLayout
open PNP.BinaryMachine PNP.FramedCallCandidate

def pairs (xs : List Symbol) : List Symbol := xs.flatMap (fun a => [a,some false])
def reversePairs (xs : List Symbol) : List Symbol := xs.flatMap (fun a => [some false,a])
def blanks (n : Nat) : List Symbol := List.replicate n none

@[simp] theorem pairs_nil : pairs []=[] := rfl
@[simp] theorem pairs_cons (a : Symbol) (xs : List Symbol) :
    pairs (a::xs)=a::some false::pairs xs := rfl
@[simp] theorem pairs_append (xs ys : List Symbol) : pairs (xs++ys)=pairs xs++pairs ys :=
  List.flatMap_append
@[simp] theorem pairs_length (xs : List Symbol) : (pairs xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega
@[simp] theorem reversePairs_nil : reversePairs []=[] := rfl
@[simp] theorem reversePairs_cons (a : Symbol) (xs : List Symbol) :
    reversePairs (a::xs)=some false::a::reversePairs xs := rfl
@[simp] theorem reversePairs_append (xs ys : List Symbol) :
    reversePairs (xs++ys)=reversePairs xs++reversePairs ys := List.flatMap_append
@[simp] theorem reversePairs_length (xs : List Symbol) :
    (reversePairs xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega

theorem reverse_pairs (xs : List Symbol) : (pairs xs).reverse=reversePairs xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,List.append_assoc]

@[simp] theorem blanks_zero : blanks 0=[] := rfl
@[simp] theorem blanks_add (m n : Nat) : blanks (m+n)=blanks m++blanks n := List.replicate_add m n none
@[simp] theorem blanks_two (n : Nat) : blanks (2*(n+1))=none::none::blanks (2*n) := by
  rw [show 2*(n+1)=2+2*n by omega,blanks_add]
  rfl

/-- Caller left frame is reversed, as required by the actual finite zipper. -/
def exterior (lg : Nat) (old : Symbol) (L : List Symbol) : List Symbol :=
  blanks (2*lg)++some true::old::L

def embed (c : Config) (lg rg : Nat) (old : Symbol) (L R : List Symbol) : Config :=
  (source c.1,reversePairs c.2.1++exterior lg old L,c.2.2.1,
    some false::(pairs c.2.2.2++blanks (2*rg)++R))

def width (c : Config) : Nat := c.2.1.length+c.2.2.2.length+1

theorem width_initial (x : Word) : width (initial x)=max x.length 1 := by
  cases x with
  | nil => rfl
  | cons a xs => simp [width,initial]

theorem marked_input (x : Word) :
    markedInput x=pairs [(initial x).2.2.1]++pairs (initial x).2.2.2 := by
  cases x with
  | nil => rfl
  | cons a xs => simp [markedInput,initial,pairs,List.flatMap_map]

/-- The marked interval represented by a source zipper, in tape order. -/
def contents (c : Config) : List Symbol := c.2.1.reverse++c.2.2.1::c.2.2.2
@[simp] theorem contents_length (c : Config) : (contents c).length=width c := by
  simp [contents,width]; omega

theorem contents_ne_nil (c : Config) : contents c≠[] := by
  simp [contents]

theorem width_pos (c : Config) : 0<width c := by unfold width; omega

theorem blanks_cons (n : Nat) (R : List Symbol) :
    blanks n++none::R=none::(blanks n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [blanks,List.replicate_succ,List.cons_append] using congrArg (none::·) ih

end PNP.FramedCallLayout
