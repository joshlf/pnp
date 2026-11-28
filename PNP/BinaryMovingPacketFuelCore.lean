import PNP.BinaryUnaryRecord

/-!
# Moving-Packet Fuel Excursion Scan Core

Provides generic physical tape scans (`scan_right`, `scan_left`, `visit`, and
`returning`) that move a three-symbol `TM0` head from the simulated active cell
across an arbitrary data prefix `xs` to a fenced binary fuel counter and back.

## Scope and modeling boundaries
- The data prefix `xs` may contain any mixture of blanks and `some true` bits;
  only the temporary first-cell marker (`some false` written over the packet's
  leading blank) and the trailing `some false` fence before the fuel field serve
  as sentinels.
- The theorems are parameterized over an arbitrary program `p` satisfying local
  row-lookup hypotheses, so they can be instantiated against any concrete
  assembled machine.
-/
namespace PNP.BinaryMovingPacketFuelCore
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)

/-- The complete protected packet layout on tape, beginning with its restorable
leading blank, followed by data prefix `xs`, a `some false` separator, a
blank-delimited little-endian binary fuel word `bits`, and a closing
`some false` fence. -/
def packet (xs : List Symbol) (bits : Word) : List Symbol :=
  none::(xs++some false::none::(bits.map some++[none,some false]))

/-- Machine configuration in state `q` with the head on the active simulated
symbol `s`, left exterior `l`, and `packet xs bits ++ r` immediately to the
right. -/
def front (q : Nat) (xs : List Symbol) (bits : Word)
    (l : List Symbol) (s : Symbol) (r : List Symbol) : Config :=
  (q,l,s,packet xs bits++r)

/-- Reversed left tape context seen from the fuel counter's left blank delimiter
after `visit` has marked the packet's leading blank with `some false` and
scanned across `xs` and the separator `some false`. -/
def markedLeft (xs : List Symbol) (l : List Symbol) (s : Symbol) : List Symbol :=
  some false::(xs.reverse++some false::s::l)

/-- Executes a single resolved `BinaryMachine` instruction given its row lookup,
in-bounds target state `next`, and tape action result. -/
theorem step_instruction (p : Program) (q next op : Nat) (t t' : TapeData)
    (hl : lookup p q t.2.1=some (next,op)) (hn : next<p.length)
    (ha : action op t=some t') : step p (q,t)=some (next,t') := by
  simp only [step,hl,Option.bind_some,hn,↓reduceIte,ha,Option.map_some]

/-- Read-only rightward scan across an explicitly supplied symbol list `xs`,
taking `xs.length` steps while keeping control in state `q`. -/
theorem scan_right (p : Program) (q : Nat) (xs l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ a∈xs,lookup p q a=some (q,2)) :
    Executes (step p) (cursor q l (xs++r)) xs.length
      (cursor q (xs.reverse++l) r) := by
  induction xs generalizing l with
  | nil => simpa only [List.nil_append,List.reverse_nil,List.length_nil] using
      (Executes.refl (step := step p) (cursor q l r))
  | cons a xs ih =>
    have hm := PNP.BinaryUnaryRecord.right_step p q a l (xs++r) hq (hrows a (by simp))
    have hi := ih (a::l) (fun b hb => hrows b (by simp [hb]))
    simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using Executes.next hm hi

/-- Leftward counterpart to `cursor`: places the head on `suffix.head?.getD none`
with `suffix.tail` to its left and `r` to its right, modeling default-blank
extension when `suffix` is empty. -/
def reverseCursor (q : Nat) (suffix r : List Symbol) : Config :=
  (q,suffix.tail,suffix.head?.getD none,r)

/-- Read-only leftward scan across an explicitly supplied reversed symbol list
`xs`, taking `xs.length` steps while keeping control in state `q`. -/
theorem scan_left (p : Program) (q : Nat) (xs l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ a∈xs,lookup p q a=some (q,1)) :
    Executes (step p) (reverseCursor q (xs++l) r) xs.length
      (reverseCursor q l (xs.reverse++r)) := by
  induction xs generalizing r with
  | nil => simpa only [List.nil_append,List.reverse_nil,List.length_nil] using
      (Executes.refl (step := step p) (reverseCursor q l r))
  | cons a xs ih =>
    have hm : step p (reverseCursor q ((a::xs)++l) r)=
        some (reverseCursor q (xs++l) (a::r)) := by
      apply step_instruction p q q 1 _ _ (hrows a (by simp)) hq
      rfl
    have hi := ih (a::r) (fun b hb => hrows b (by simp [hb]))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using Executes.next hm hi

/-- Travels from the active simulated symbol `s` to the binary fuel counter's
left blank delimiter in `xs.length + 4` steps, marking the packet's first blank
with `some false` and preserving all other packet cells. -/
theorem visit (p : Program) (entry mark advance scan counter : Nat)
    (xs : List Symbol) (bits : Word) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (henter : lookup p entry s=some (mark,2))
    (hmark : lookup p mark none=some (advance,4))
    (hadvance : lookup p advance (some false)=some (scan,2))
    (hscan : ∀ a∈xs,lookup p scan a=some (scan,2))
    (hfence : lookup p scan (some false)=some (counter,2))
    (hqm : mark<p.length) (hqa : advance<p.length)
    (hqs : scan<p.length) (hqc : counter<p.length) :
    Executes (step p) (front entry xs bits l s r) (xs.length+4)
      (PNP.BinaryCounter.field counter (markedLeft xs l s) bits (some false::r)) := by
  let rest := bits.map some++none::some false::r
  have he : step p (front entry xs bits l s r)=
      some (mark,s::l,none,xs++some false::none::rest) := by
    apply step_instruction p entry mark 2 _ _ henter hqm
    simp only [packet,List.cons_append,List.append_assoc]
    rfl
  have hm : step p (mark,s::l,none,xs++some false::none::rest)=
      some (advance,s::l,some false,xs++some false::none::rest) :=
    step_instruction p mark advance 4 _ _ hmark hqa rfl
  have ha : step p (advance,s::l,some false,xs++some false::none::rest)=
      some (cursor scan (some false::s::l) (xs++some false::none::rest)) :=
    step_instruction p advance scan 2 _ _ hadvance hqs rfl
  have hs := scan_right p scan xs (some false::s::l) (some false::none::rest) hqs hscan
  have hf : step p (cursor scan (xs.reverse++some false::s::l) (some false::none::rest))=
      some (PNP.BinaryCounter.field counter (markedLeft xs l s) bits (some false::r)) :=
    step_instruction p scan counter 2 _ _ hfence hqc rfl
  have h := Executes.next he (Executes.next hm (Executes.next ha
    (executes_trans hs (Executes.next hf (Executes.refl _)))))
  convert h using 1

/-- Returns from a fuel-counter exit state `exit` back to the active simulated
cell `s` in `xs.length + 4` steps, restoring the packet's leading blank marker
while retaining whatever updated bit word `bits` the counter left behind. -/
theorem returning (p : Program) (exit sep data finish target : Nat)
    (xs : List Symbol) (bits : Word) (l : List Symbol) (s : Symbol) (r : List Symbol)
    (hexit : lookup p exit none=some (sep,1))
    (hsep : lookup p sep (some false)=some (data,1))
    (hdata : ∀ a∈xs,lookup p data a=some (data,1))
    (hmarker : lookup p data (some false)=some (finish,3))
    (hfinish : lookup p finish none=some (target,1))
    (hqs : sep<p.length) (hqd : data<p.length)
    (hqf : finish<p.length) (hqt : target<p.length) :
    Executes (step p)
      (PNP.BinaryCounter.field exit (markedLeft xs l s) bits (some false::r))
      (xs.length+4) (front target xs bits l s r) := by
  let rest := none::(bits.map some++none::some false::r)
  have he : step p (PNP.BinaryCounter.field exit (markedLeft xs l s) bits (some false::r))=
      some (sep,xs.reverse++some false::s::l,some false,rest) :=
    step_instruction p exit sep 1 _ _ hexit hqs rfl
  have hs : step p (sep,xs.reverse++some false::s::l,some false,rest)=
      some (reverseCursor data (xs.reverse++some false::s::l) (some false::rest)) :=
    step_instruction p sep data 1 _ _ hsep hqd rfl
  have hd := scan_left p data xs.reverse (some false::s::l) (some false::rest) hqd
    (by intro a ha; exact hdata a (List.mem_reverse.mp ha))
  simp only [List.reverse_reverse,List.length_reverse,reverseCursor,List.tail_cons,
    List.head?_cons,Option.getD_some] at hd
  have hm : step p (data,s::l,some false,xs++some false::rest)=
      some (finish,s::l,none,xs++some false::rest) :=
    step_instruction p data finish 3 _ _ hmarker hqf rfl
  have hf : step p (finish,s::l,none,xs++some false::rest)=
      some (front target xs bits l s r) := by
    apply step_instruction p finish target 1 _ _ hfinish hqt
    simp only [packet,List.cons_append,List.append_assoc]
    rfl
  have h := Executes.next he (Executes.next hs (executes_trans hd
    (Executes.next hm (Executes.next hf (Executes.refl _)))))
  convert h using 1

end PNP.BinaryMovingPacketFuelCore
