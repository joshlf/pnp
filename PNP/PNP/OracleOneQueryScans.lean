import PNP.OracleOneQueryCore

/-!
# Leftward Tape-Rewind Scan Lemmas (`PNP.OracleOneQueryScans`)

This module proves exact quiet (zero-oracle-query) step counts for rewinding
either the work tape or the query tape leftward across a contiguous nonblank
word `xs` and stepping back onto its first bit:

- `scan_work_left` / `scan_query_left`: scanning left over `xs` takes exactly
  `xs.length` transitions.
- `restore_work` / `restore_query`: entering from the right blank cell,
  scanning left across `xs`, and stepping one cell right off the left blank
  sentinel takes exactly `xs.length + 2` transitions.
-/

namespace PNP.OracleOneQueryScans
open PNP.BinaryMachine (Word)
open PNP.OracleTapeMachine PNP.ClockedSearch
open PNP.OracleOneQueryCore
open PNP.BinaryCounter (executes_trans)

/-- Configuration helper placing the work-tape head at `L.head?.getD none`
with left tape `L.tail` and right tape `R` (the result of stepping left into `L`). -/
def wl (q : Nat) (L R : List Symbol) (Q : Tape) : Config :=
  (q,(L.tail,L.head?.getD none,R),Q)

/-- Configuration helper placing the query-tape head at `L.head?.getD none`
with left tape `L.tail` and right tape `R`. -/
def ql (q : Nat) (W : Tape) (L R : List Symbol) : Config :=
  (q,W,(L.tail,L.head?.getD none,R))

/-- A self-looping work-tape left-scan state `q` traverses a contiguous
nonblank word `xs` on the left tape in exactly `xs.length` quiet steps. -/
 theorem scan_work_left (p : Program) (q : Nat) (xs : Word) (L R : List Symbol) (Q : Tape)
    (hr : q<p.length)
    (hl : ∀ b l r,lookup p (q,(l,some b,r),Q)=some (q,q,1)) :
    Quiet p (wl q (xs.map some++L) R Q) xs.length
      (wl q L ((xs.map some).reverse++R) Q) := by
  induction xs generalizing R with
  | nil => exact Executes.refl _
  | cons b xs ih =>
    have h₁ := work_left_step p q q (xs.map some++L) R (some b) Q (hl b _ _) hr
    have h₂ := ih (some b::R)
    simpa only [wl,List.map_cons,List.cons_append,List.head?_cons,Option.getD_some,
      List.tail_cons,PNP.BinaryMachine.left,List.length_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append] using Executes.next h₁ h₂

/-- A self-looping query-tape left-scan state `q` traverses a contiguous
nonblank word `xs` on the left side of the query tape in exactly `xs.length`
quiet steps. -/
 theorem scan_query_left (p : Program) (q : Nat) (xs : Word) (W : Tape) (L R : List Symbol)
    (hr : q<p.length)
    (hl : ∀ b l r,lookup p (q,W,(l,some b,r))=some (q,q,6)) :
    Quiet p (ql q W (xs.map some++L) R) xs.length
      (ql q W L ((xs.map some).reverse++R)) := by
  induction xs generalizing R with
  | nil => exact Executes.refl _
  | cons b xs ih =>
    have h₁ := query_left_step p q q W (xs.map some++L) R (some b) (hl b _ _) hr
    have h₂ := ih (some b::R)
    simpa only [ql,List.map_cons,List.cons_append,List.head?_cons,Option.getD_some,
      List.tail_cons,PNP.BinaryMachine.left,List.length_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append] using Executes.next h₁ h₂

/-- Full work-tape rewind subroutine: starting at the right blank cell after
`xs` (with a blank sentinel at the head of `L`), moves left across `xs` and
steps one cell right onto the start of `xs` in exactly `xs.length + 2` quiet steps. -/
 theorem restore_work (p : Program) (entry scan out : Nat) (xs : Word)
    (L R : List Symbol) (Q : Tape) (hb : L.head?.getD none=none)
    (he : ∀ l r,lookup p (entry,(l,none,r),Q)=some (scan,scan,1))
    (hs : ∀ b l r,lookup p (scan,(l,some b,r),Q)=some (scan,scan,1))
    (ho : ∀ l r,lookup p (scan,(l,none,r),Q)=some (out,out,2))
    (hrs : scan<p.length) (hro : out<p.length) :
    Quiet p (entry,((xs.map some).reverse++L,none,R),Q) (xs.length+2)
      (wc out (none::L.tail) (xs.map some++none::R) Q) := by
  have h₁ := work_left_step p entry scan ((xs.map some).reverse++L) R none Q (he _ _) hrs
  have h₂ := scan_work_left p scan xs.reverse L (none::R) Q hrs hs
  have h₃ := work_right_step p scan out L.tail (xs.map some++none::R) none Q (ho _ _) hro
  have h₂' : Quiet p (scan,PNP.BinaryMachine.left ((xs.map some).reverse++L,none,R),Q)
      xs.length (scan,(L.tail,none,xs.map some++none::R),Q) := by
    simpa only [wl,List.map_reverse,List.reverse_reverse,List.length_reverse,PNP.BinaryMachine.left,hb] using h₂
  have h := Executes.next h₁ (executes_trans h₂' (Executes.next h₃ (Executes.refl _)))
  simpa only [wc,PNP.BinaryMachine.right,Nat.add_zero,Nat.add_assoc] using h

/-- Full query-tape rewind subroutine: starting at the right blank cell after a
written packet `xs` (with empty left sentinel), rewinds across `xs` and steps
right onto the first symbol of `xs` in exactly `xs.length + 2` quiet steps. -/
 theorem restore_query (p : Program) (entry scan out : Nat) (xs : Word)
    (W : Tape)
    (he : ∀ l r,lookup p (entry,W,(l,none,r))=some (scan,scan,6))
    (hs : ∀ b l r,lookup p (scan,W,(l,some b,r))=some (scan,scan,6))
    (ho : ∀ l r,lookup p (scan,W,(l,none,r))=some (out,out,7))
    (hrs : scan<p.length) (hro : out<p.length) :
    Quiet p (entry,W,((xs.map some).reverse,none,[])) (xs.length+2)
      (qc out W [none] (xs.map some++[none])) := by
  have h₁ := query_left_step p entry scan W ((xs.map some).reverse) [] none (he _ _) hrs
  have h₂ := scan_query_left p scan xs.reverse W [] [none] hrs hs
  have h₃ := query_right_step p scan out W [] (xs.map some++[none]) none (ho _ _) hro
  have h₂' : Quiet p (scan,W,PNP.BinaryMachine.left ((xs.map some).reverse,none,[]))
      xs.length (scan,W,([],none,xs.map some++[none])) := by
    simpa only [ql,List.map_reverse,List.reverse_reverse,List.length_reverse,PNP.BinaryMachine.left,
      List.append_nil,List.tail_nil,List.head?_nil,Option.getD_none] using h₂
  have h := Executes.next h₁ (executes_trans h₂' (Executes.next h₃ (Executes.refl _)))
  simpa only [qc,PNP.BinaryMachine.right,Nat.add_zero,Nat.add_assoc] using h

end PNP.OracleOneQueryScans
