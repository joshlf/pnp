import PNP.BinaryMovingPacketFuelCore

/-!
# Moving-Packet Cell-Copy Rotation Core

Proves the four-step single-cell copy gadgets (`copy_left`, `copy_right`) and
their segment-level inductions (`copies_left`, `copies_right`) used to shift a
moving packet by one cell in either direction on a three-symbol `TM0` tape.

## Scope and modeling boundaries
- Each single-cell copy executes exactly 4 physical `TM0` transitions (move into
  the adjacent slot, write the copied symbol, step back, and advance to the next
  source cell), handling default blank extension at either tape edge.
- Segment induction retains one explicit temporary duplicate cell `g` at the
  trailing gap; removing or overwriting that cell is left to the surrounding
  packet routine rather than hidden by tape-blank trimming.
-/
namespace PNP.BinaryMovingPacketRotationCore
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor step_instruction)
open PNP.BinaryCounter (executes_trans)

/-- Executing write opcode `Encodable.encode s + 3` writes symbol `s` onto the
current tape cell of `t`. -/
@[simp] theorem write_action (s : Symbol) (t : TapeData) :
    action (Encodable.encode s+3) t=some (write s t) := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Copies the current symbol `s` one cell to the left and advances right to the
next source cell in 4 physical steps, including default blank extension at
either tape edge. -/
theorem copy_left (p : Program) (q w back advance next : Nat) (L R : List Symbol) (s : Symbol)
    (h₁ : lookup p q s=some (w,1))
    (h₂ : ∀ a,lookup p w a=some (back,Encodable.encode s+3))
    (h₃ : lookup p back s=some (advance,2))
    (h₄ : lookup p advance s=some (next,2))
    (hw : w<p.length) (hb : back<p.length) (ha : advance<p.length) (hn : next<p.length) :
    Executes (step p) (q,L,s,R) 4
      (cursor next (s::s::L.tail) R) := by
  have a := step_instruction p q w 1 (L,s,R) (left (L,s,R)) h₁ hw rfl
  have b := step_instruction p w back (Encodable.encode s+3) (left (L,s,R))
    (L.tail,s,s::R) (h₂ _) hb (by simpa only [left,write] using write_action s (left (L,s,R)))
  have c := step_instruction p back advance 2 (L.tail,s,s::R) (s::L.tail,s,R) h₃ ha rfl
  have d := step_instruction p advance next 2 (s::L.tail,s,R)
    (s::s::L.tail,R.head?.getD none,R.tail) h₄ hn rfl
  exact Executes.next a (Executes.next b (Executes.next c (Executes.next d (Executes.refl _))))

/-- Copies the current symbol `s` one cell to the right and advances left to the
next source cell in 4 physical steps, including default blank extension at
either tape edge. -/
theorem copy_right (p : Program) (q w back advance next : Nat) (L R : List Symbol) (s : Symbol)
    (h₁ : lookup p q s=some (w,2))
    (h₂ : ∀ a,lookup p w a=some (back,Encodable.encode s+3))
    (h₃ : lookup p back s=some (advance,1))
    (h₄ : lookup p advance s=some (next,1))
    (hw : w<p.length) (hb : back<p.length) (ha : advance<p.length) (hn : next<p.length) :
    Executes (step p) (q,L,s,R) 4
      (reverseCursor next L (s::s::R.tail)) := by
  have a := step_instruction p q w 2 (L,s,R) (right (L,s,R)) h₁ hw rfl
  have b := step_instruction p w back (Encodable.encode s+3) (right (L,s,R))
    (s::L,s,R.tail) (h₂ _) hb (by simpa only [right,write] using write_action s (right (L,s,R)))
  have c := step_instruction p back advance 1 (s::L,s,R.tail) (L,s,s::R.tail) h₃ ha rfl
  have d := step_instruction p advance next 1 (L,s,s::R.tail)
    (L.tail,L.head?.getD none,s::s::R.tail) h₄ hn rfl
  exact Executes.next a (Executes.next b (Executes.next c (Executes.next d (Executes.refl _))))

/-- Repeated left copies over a segment `xs` take `4 * xs.length` steps, stop on
`stop`, and leave one explicit temporary duplicate `g` immediately to the left
of `stop`. -/
theorem copies_left (p : Program) (q : Nat) (xs : List Symbol)
    (L R : List Symbol) (gap stop : Symbol)
    (hcopy : ∀ a∈xs, ∀ l r : List Symbol, ∀ g : Symbol,
      Executes (step p) (q,g::l,a,r) 4 (cursor q (a::a::l) r)) :
    ∃ g, Executes (step p) (cursor q (gap::L) (xs++stop::R)) (4*xs.length)
      (q,g::(xs.reverse++L),stop,R) := by
  induction xs generalizing L gap with
  | nil => exact ⟨gap,Executes.refl _⟩
  | cons a xs ih =>
    have h₁ := hcopy a (by simp) L (xs++stop::R) gap
    obtain ⟨g,h₂⟩ := ih (a::L) a (fun b hb => hcopy b (by simp [hb]))
    refine ⟨g,?_⟩
    have h := executes_trans h₁ h₂
    simpa [cursor,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_comm] using h

/-- Repeated right copies over a reversed source segment `xs` take `4 * xs.length`
steps, stop on `stop`, and preserve its exact finite suffix `g :: (xs.reverse ++ R)`
even when the eventual simulated neighbor is a default blank. -/
theorem copies_right (p : Program) (q : Nat) (xs : List Symbol)
    (L R : List Symbol) (gap stop : Symbol)
    (hcopy : ∀ a∈xs, ∀ l r : List Symbol, ∀ g : Symbol,
      Executes (step p) (q,l,a,g::r) 4 (reverseCursor q l (a::a::r))) :
    ∃ g, Executes (step p) (reverseCursor q (xs++stop::L) (gap::R)) (4*xs.length)
      (q,L,stop,g::(xs.reverse++R)) := by
  induction xs generalizing R gap with
  | nil => exact ⟨gap,Executes.refl _⟩
  | cons a xs ih =>
    have h₁ := hcopy a (by simp) (xs++stop::L) R gap
    obtain ⟨g,h₂⟩ := ih (a::R) a (fun b hb => hcopy b (by simp [hb]))
    refine ⟨g,?_⟩
    have h := executes_trans h₁ h₂
    simpa [reverseCursor,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_comm] using h

end PNP.BinaryMovingPacketRotationCore
