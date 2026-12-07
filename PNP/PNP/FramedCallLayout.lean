import PNP.FramedCallCandidate
import PNP.BinaryMovingPacketFuelCore

/-! Literal paired-cell layouts. A finite source zipper marks precisely one
contiguous interval; exterior guard pairs remain genuinely blank. -/
namespace PNP.FramedCallLayout
open PNP.BinaryMachine PNP.FramedCallCandidate

/-- Interleaves each symbol of `xs` with a trailing `some false` separator cell for right-of-head double-spaced tape layout. -/
def pairs (xs : List Symbol) : List Symbol := xs.flatMap (fun a => [a,some false])
/-- Interleaves each symbol of `xs` with a leading `some false` separator cell for reversed left-of-head double-spaced tape layout. -/
def reversePairs (xs : List Symbol) : List Symbol := xs.flatMap (fun a => [some false,a])
/-- Produces a run of `n` blank (`none`) tape symbols. -/
def blanks (n : Nat) : List Symbol := List.replicate n none

/-- Double-spacing the empty list gives `[]`. -/
@[simp] theorem pairs_nil : pairs []=[] := rfl
/-- Unfolding `pairs` on `a :: xs` prepends `a, some false`. -/
@[simp] theorem pairs_cons (a : Symbol) (xs : List Symbol) :
    pairs (a::xs)=a::some false::pairs xs := rfl
/-- `pairs` distributes over list concatenation. -/
@[simp] theorem pairs_append (xs ys : List Symbol) : pairs (xs++ys)=pairs xs++pairs ys :=
  List.flatMap_append
/-- `pairs xs` has exact length `2 * xs.length`. -/
@[simp] theorem pairs_length (xs : List Symbol) : (pairs xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega
/-- `reversePairs` of the empty list is `[]`. -/
@[simp] theorem reversePairs_nil : reversePairs []=[] := rfl
/-- Unfolding `reversePairs` on `a :: xs` prepends `some false, a`. -/
@[simp] theorem reversePairs_cons (a : Symbol) (xs : List Symbol) :
    reversePairs (a::xs)=some false::a::reversePairs xs := rfl
/-- `reversePairs` distributes over list concatenation. -/
@[simp] theorem reversePairs_append (xs ys : List Symbol) :
    reversePairs (xs++ys)=reversePairs xs++reversePairs ys := List.flatMap_append
/-- `reversePairs xs` has exact length `2 * xs.length`. -/
@[simp] theorem reversePairs_length (xs : List Symbol) :
    (reversePairs xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega

/-- Reversing `pairs xs` swaps separator positions, yielding `reversePairs xs.reverse`. -/
theorem reverse_pairs (xs : List Symbol) : (pairs xs).reverse=reversePairs xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih,List.append_assoc]

/-- Zero blank cells is the empty list. -/
@[simp] theorem blanks_zero : blanks 0=[] := rfl
/-- Concatenation law for runs of blank cells: `blanks (m + n) = blanks m ++ blanks n`. -/
@[simp] theorem blanks_add (m n : Nat) : blanks (m+n)=blanks m++blanks n := List.replicate_add m n none
/-- Peels off two leading blank cells from `blanks (2 * (n + 1))`. -/
@[simp] theorem blanks_two (n : Nat) : blanks (2*(n+1))=none::none::blanks (2*n) := by
  rw [show 2*(n+1)=2+2*n by omega,blanks_add]
  rfl

/-- Caller left frame is reversed, as required by the actual finite zipper. -/
def exterior (lg : Nat) (old : Symbol) (L : List Symbol) : List Symbol :=
  blanks (2*lg)++some true::old::L

/-- Embeds a source `BinaryMachine.Config` `c` into the framed double-spaced tape with left/right blank margins `(lg, rg)` and exterior tape `(L, old, R)`. -/
def embed (c : Config) (lg rg : Nat) (old : Symbol) (L R : List Symbol) : Config :=
  (source c.1,reversePairs c.2.1++exterior lg old L,c.2.2.1,
    some false::(pairs c.2.2.2++blanks (2*rg)++R))

/-- Number of active tape cells represented in `BinaryMachine.Config` `c` (left list + head + right list). -/
def width (c : Config) : Nat := c.2.1.length+c.2.2.2.length+1

/-- The initial configuration `initial x` has tape width `max x.length 1`. -/
theorem width_initial (x : Word) : width (initial x)=max x.length 1 := by
  cases x with
  | nil => rfl
  | cons a xs => simp [width,initial]

/-- `markedInput x` equals `pairs` of the head cell followed by `pairs` of the right tape of `initial x`. -/
theorem marked_input (x : Word) :
    markedInput x=pairs [(initial x).2.2.1]++pairs (initial x).2.2.2 := by
  cases x with
  | nil => rfl
  | cons a xs => simp [markedInput,initial,pairs,List.flatMap_map]

/-- The marked interval represented by a source zipper, in tape order. -/
def contents (c : Config) : List Symbol := c.2.1.reverse++c.2.2.1::c.2.2.2
/-- The flattened tape contents `contents c` have length equal to `width c`. -/
@[simp] theorem contents_length (c : Config) : (contents c).length=width c := by
  simp [contents,width]; omega

/-- Because every configuration contains at least the head cell, `contents c` is nonempty. -/
theorem contents_ne_nil (c : Config) : contents c≠[] := by
  simp [contents]

/-- Every configuration has strictly positive tape width (`0 < width c`). -/
theorem width_pos (c : Config) : 0<width c := by unfold width; omega

/-- Commutes a single `none` across `blanks n`. -/
theorem blanks_cons (n : Nat) (R : List Symbol) :
    blanks n++none::R=none::(blanks n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [blanks,List.replicate_succ,List.cons_append] using congrArg (none::·) ih

end PNP.FramedCallLayout
