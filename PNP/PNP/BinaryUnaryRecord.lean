import PNP.BinaryCounter

/-!
# Compact two-field unary records and counted tape scans

This module defines the tape-layout helpers used by the unary increment,
promotion, and unpairing machines in `PNP.BinaryMachine`:

- `record` encodes two unary natural numbers `(a, b)` delimited by three blanks
  (`none`) so that operands are never confused with surrounding padding.
- `cursor` and `leftAt` represent rightward and leftward scanning positions
  over explicit tape slices.
- `right_step`, `right_replicate`, and `left_scan` establish exact step counts
  for self-looping single-symbol scans across arbitrary exterior tape frames.
-/
namespace PNP.BinaryUnaryRecord
open PNP.BinaryMachine PNP.ClockedSearch

/-- A two-field unary record `(a, b)` anchored at its leading delimiter blank:
left tape `l`, head on `none`, and right tape `1^a B 1^b B r`. Every record
carries exactly three blank delimiters (leading anchor, field separator, and
trailing delimiter). -/
def record (q a b : Nat) (l r : List Symbol) : Config :=
  (q,l,none,List.replicate a (some true)++none::(List.replicate b (some true)++none::r))

/-- A machine configuration positioned at the start of `suffix` in state `q`:
the head reads `suffix.head?` (defaulting to blank `none` when `suffix` is
empty), with `l` reversed to the left and `suffix.tail` to the right. -/
def cursor (q : Nat) (l suffix : List Symbol) : Config :=
  (q,l,suffix.head?.getD none,suffix.tail)

/-- A configuration prepared for a leftward scan over `bits` back to an anchor
blank. When `bits` is empty, the head is already on the anchor blank `none`
with `l` to its left; when `bits = b :: bs`, the head is on `some b` with the
remaining symbols `bs` and the anchor `none` queued on the left tape. -/
def leftAt (q : Nat) (l : List Symbol) (bits : Word) (r : List Symbol) : Config :=
  match bits with
  | [] => (q,l,none,r)
  | b::bs => (q,bs.map some++none::l,some b,r)

/-- A single rightward self-loop transition (opcode `2`) consumes one symbol `a`
from the right cursor suffix and pushes it onto the reversed left tape. The
bounds hypothesis `hq` guarantees that state `q` is a valid target index in `p`. -/
theorem right_step (p : Program) (q : Nat) (a : Symbol) (l r : List Symbol)
    (hq : q<p.length) (ha : lookup p q a=some (q,2)) :
    step p (cursor q l (a::r))=some (cursor q (a::l) r) := by
  cases r <;> simp [step,cursor,ha,hq,action,right]

/-- Scanning rightward across `n` copies of symbol `a` in a self-looping
move-right state takes exactly `n` transitions and transfers all `n` copies
onto the reversed left tape while preserving the exterior frames `l` and `r`. -/
theorem right_replicate (p : Program) (q : Nat) (a : Symbol) (n : Nat) (l r : List Symbol)
    (hq : q<p.length) (ha : lookup p q a=some (q,2)) :
    Executes (step p) (cursor q l (List.replicate n a++r)) n
      (cursor q (List.replicate n a++l) r) := by
  induction n generalizing l with
  | zero => simpa using (Executes.refl (step := step p) (cursor q l r))
  | succ n ih =>
    have h := Executes.next (right_step p q a l (List.replicate n a++r) hq ha) (ih (a::l))
    have hh : List.replicate n a++(a::l)=List.replicate (n+1) a++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hh] at h
    simpa [List.replicate_succ] using h

/-- Scanning leftward across every symbol of `bits` from `leftAt q l bits r`
takes exactly `bits.length` transitions whenever state `q` self-loops left
(opcode `1`) on every Boolean symbol appearing in `bits`. It stops on the
anchor blank `none` with `bits.reverse` restored onto the right tape. -/
theorem left_scan (p : Program) (q : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ b∈bits, lookup p q (some b)=some (q,1)) :
    Executes (step p) (leftAt q l bits r) bits.length
      (q,l,none,bits.reverse.map some++r) := by
  induction bits generalizing r with
  | nil => exact Executes.refl _
  | cons b bits ih =>
    have hm : step p (leftAt q l (b::bits) r)=some (leftAt q l bits (some b::r)) := by
      have hr := hrows b (by simp)
      cases bits <;> simp [step,leftAt,hr,hq,action,left]
    have h := Executes.next hm (ih (some b::r) (fun a ha => hrows a (by simp [ha])))
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using h

end PNP.BinaryUnaryRecord
