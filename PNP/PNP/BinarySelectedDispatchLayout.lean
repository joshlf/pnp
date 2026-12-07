import PNP.BinaryCopyAcross
import PNP.BinaryDispatchBridges
import PNP.DispatchCost

/-!
Fixed-footprint packet layouts and subroutine-interface wrappers for the
selected dispatcher (`PNP.SelectedDispatchCandidate`).

Every dispatch stage operates inside a fixed total working width `M` (index
width `I` plus code-region capacity `M - I`), flanked on the left by the saved
program code `1^e`, the inspected tape symbol `s`, and exterior left frame `l`,
and on the right by exterior frame `R`. This module defines the named head
positions (`work`, `atSymbol`, `atSaved`, `atCode`, `splitCode`, `atOpcode`) and
reframes each underlying unary subroutine (`BinaryOptionalSelector`,
`BinarySelectorIndexReset`, `BinaryUnaryUnpair`, `BinaryUnaryPromotion`,
`BinaryUnaryClear`, `BinaryCopyAcross`) in terms of those uniform packet layouts.
-/
namespace PNP.BinarySelectedDispatchLayout
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinarySelectorDriver (region)
open PNP.BinarySelectorDecodeBlocks (codeState triple)
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- Unary block of `n` `some true` cells. -/
abbrev ones (n : Nat) : List Symbol := List.replicate n (some true)

/-- Reserve block of `n` blank (`none`) cells. -/
abbrev blanks (n : Nat) : List Symbol := List.replicate n none

/-- Working-packet configuration in state `q`: head on the blank before unary
index `I`, followed by a separator blank and `region (M - I) c R` (preserving
fixed total working footprint `M`). -/
def work (q I c M : Nat) (l R : List Symbol) : Config :=
  (q,l,none,ones I++none::region (M-I) c R)

/-- Reversed left-tape prefix storing the saved program code `1^e`, separator
blank, inspected target symbol `s`, and exterior left frame `l`. -/
def saved (e : Nat) (s : Symbol) (l : List Symbol) : List Symbol := ones e++none::s::l

/-- Configuration with the head on the inspected target symbol `s` immediately
left of `SelectedDispatchCandidate.store e I (M - I) R`. -/
def atSymbol (q e I M : Nat) (s : Symbol) (l R : List Symbol) : Config :=
  (q,l,s,PNP.SelectedDispatchCandidate.store e I (M-I) R)

/-- Configuration with the head on the blank between target symbol `s` (top of
left tape) and the saved program code `1^e`, followed by the working packet `(I, c, M)`. -/
def atSaved (q e I c M : Nat) (s : Symbol) (l R : List Symbol) : Config :=
  (q,s::l,none,ones e++none::(ones I++none::region (M-I) c R))

/-- Configuration anchored at the separator blank before the working code `c`
(with index `1^I` already shifted onto the left tape). -/
def atCode (q I c M : Nat) (l R : List Symbol) : Config :=
  codeState q (M-I) c (ones I++none::l) R

/-- Configuration anchored before an unpaired instruction triple `(j, d, o)`
(raw code `j`, successor state `d`, opcode `o`) inside remaining capacity `M - I`. -/
def splitCode (q I j d o M : Nat) (l R : List Symbol) : Config :=
  triple q j d o (M-I-j-d-o) (ones I++none::l) R

/-- Configuration anchored at the blank immediately preceding the opcode field
`1^o` inside `splitCode`, formatted for `BinaryOpcodeClassifier`. -/
def atOpcode (q I j d o M : Nat) (l R : List Symbol) : Config :=
  PNP.BinaryOpcodeClassifier.field q o
    (ones d++none::(ones j++none::(ones I++none::l)))
    (blanks (M-I-j-d-o)++R)

/-- `work q I c M` is definitionally `BinarySelectorIndexReset.prepared q I c (M - I)`. -/
@[simp] theorem work_prepared (q I c M : Nat) (l R : List Symbol) :
    work q I c M l R=PNP.BinarySelectorIndexReset.prepared q I c (M-I) l R := rfl

/-- `BinarySelectorDriver.final q I (M - I) c` is definitionally `work q I c M`. -/
@[simp] theorem work_final (q I c M : Nat) (l R : List Symbol) :
    PNP.BinarySelectorDriver.final q I (M-I) c l R=work q I c M l R := rfl

/-- `BinaryOptionalSelector.initial I (M - I) c` equals `work 0 I c M`. -/
@[simp] theorem work_initial (I c M : Nat) (l R : List Symbol) :
    PNP.BinaryOptionalSelector.initial I (M-I) c l R=work 0 I c M l R := by
  simp [PNP.BinaryOptionalSelector.initial,PNP.BinarySelectorDriver.loop,
    PNP.BinarySelectorDriver.indexWord,work]

/-- Optional list selection reframed on `work`: when `2*c ≤ M - I`, replaces
working code `c` by `select c I - 1` (exiting at `15` on absence or `12` on
presence) while preserving index `I` and total footprint `M`. -/
theorem selects (I c M : Nat) (l R : List Symbol) (hC : 2*c≤M-I) :
    Executes (step (PNP.PromotionSelectorCandidate.selector [] []))
      (work 0 I c M l R) (PNP.SelectorCost.cost I I c)
      (work (if PNP.SelectedListDecoder.select c I=0 then 15 else 12)
        I (PNP.SelectedListDecoder.select c I-1) M l R) := by
  simpa only [work_initial,PNP.BinaryOptionalSelector.result,work_final] using
    PNP.BinaryOptionalSelector.selects [] [] I c (M-I) l R hC

/-- Index reset reframed on `work`: overwrites index `I` with symbol tag `a ≤ 2`
while preserving working code `c` and total footprint `M` (requiring `I ≤ M`,
`c + a ≤ M`, and `c ≤ M - I`). -/
theorem resets (a I c M : Nat) (l R : List Symbol)
    (ha : a≤2) (hI : I≤M) (hspace : c+a≤M) (hc : c≤M-I) :
    Executes (step (PNP.BinarySelectorIndexReset.programWithExit a []))
      (work 0 I c M l R) (PNP.BinarySelectorIndexReset.cost a I c)
      (work 38 a c M l R) := by
  have h := PNP.BinarySelectorIndexReset.resets_prepared a I c (M-I) [] l R ha hc (by omega)
  simpa only [show M-I+I-a=M-a by omega,←work_prepared] using h

/-- Raw instruction splitting reframed on `atCode` -> `splitCode`: unpairs raw
instruction code `j` into `(d, o) = Nat.unpair j` directly (with no predecessor)
whenever `2*j + 1 ≤ M - I`. -/
theorem unpairs (I j M : Nat) (l R : List Symbol) (hC : 2*j+1≤M-I) :
    Executes (step PNP.PromotionSelectorCandidate.unpairBlock)
      (atCode 0 I j M l R) (PNP.BinaryUnaryUnpair.cost j)
      (splitCode 8 I j (Nat.unpair j).1 (Nat.unpair j).2 M l R) :=
  PNP.BinarySelectorDecodeBlocks.unpair_region j (M-I) (ones I++none::l) R hC

/-- First cleanup promotion (`splitCode` -> `atCode`): removes raw instruction
`j` and opcode `o`, promoting successor label `d` into the code slot when
`j + d + o ≤ M - I`. -/
theorem promotes_raw (I j d o M : Nat) (l R : List Symbol) (hC : j+d+o≤M-I) :
    Executes (step (PNP.PromotionSelectorCandidate.headPromotion []))
      (splitCode 0 I j d o M l R) (PNP.PromotionSelectorCandidate.headCost j d o)
      (atCode 18 I d M l R) :=
  PNP.BinarySelectorDecodeBlocks.head_region j d o (M-I) (ones I++none::l) R hC

/-- Second cleanup promotion (`work 0 I d M` -> `work 18 d 0 M`): removes the
obsolete input index `I` so successor label `d` becomes the new index and the
working code slot resets to `0` (requiring `I + d ≤ M`). -/
theorem promotes_index (I d M : Nat) (l R : List Symbol) (hC : I+d≤M) :
    Executes (step (PNP.PromotionSelectorCandidate.headPromotion []))
      (work 0 I d M l R) (PNP.PromotionSelectorCandidate.headCost I d 0)
      (work 18 d 0 M l R) := by
  have h := PNP.BinarySelectorDecodeBlocks.head_region I d 0 (M+1) l R (by omega)
  have hi : M+1-I-d=M-I-d+1 := by omega
  have ho : M+1-d=M-d+1 := by omega
  simpa only [work,codeState,triple,region,List.replicate_zero,List.nil_append,
    Nat.sub_zero,hi,ho,List.replicate_succ,List.cons_append] using h

/-- Clearing the index field on a failure or halt path (`work 0 I 0 M` ->
`work 17 0 0 M`), releasing `I` blanks while preserving total width `M` (`I ≤ M`). -/
theorem clears_first (I M : Nat) (l R : List Symbol) (hI : I≤M) :
    Executes (step (PNP.BinaryUnaryClear.First.programWithExit []))
      (work 0 I 0 M l R) (PNP.BinaryUnaryClear.First.cost I 0)
      (work 17 0 0 M l R) := by
  have h := PNP.BinaryUnaryClear.First.clears [] I 0 l
    (none::none::(blanks (M-I)++R))
  have he : I+(M-I+2)=M+2 := by omega
  have hs : blanks I++(none::none::(blanks (M-I)++R))=
      none::none::(blanks M++R) := by
    change List.replicate I none++(List.replicate (M-I+2) none++R)=_
    rw [←List.append_assoc,←List.replicate_add,he]
    simp only [List.replicate_succ,List.cons_append]
  simpa only [work,record,region,List.replicate_zero,List.nil_append,Nat.sub_zero,hs,
    PNP.BinaryUnaryClear.First.enter,PNP.BinaryUnaryClear.First.done] using h

/-- Clearing the second field after a successor-row validity check (`work 0 I u M`
-> `work 7 I 0 M`), discarding payload `u` (including `u = 0`) while keeping
index `I` and footprint `M` (`I + u ≤ M`). -/
theorem clears_second (I u M : Nat) (l R : List Symbol) (hspace : I+u≤M) :
    Executes (step (PNP.BinaryUnaryClear.Second.programWithExit []))
      (work 0 I u M l R) (2*I+4*u+5) (work 7 I 0 M l R) := by
  have h := PNP.BinaryUnaryClear.Second.clears [] I u l
    (none::none::(blanks (M-I-u)++R))
  have he : u+(M-I-u+2)=M-I+2 := by omega
  have hs : blanks u++(none::none::(blanks (M-I-u)++R))=
      none::none::(blanks (M-I)++R) := by
    change List.replicate u none++(List.replicate (M-I-u+2) none++R)=_
    rw [←List.append_assoc,←List.replicate_add,he]
    simp only [List.replicate_succ,List.cons_append]
  simpa only [work,record,region,List.replicate_zero,List.nil_append,Nat.sub_zero,hs,
    PNP.BinaryUnaryClear.Second.enter,PNP.BinaryUnaryClear.Second.done] using h

/-- Copying the saved program code `e` across index `I` into the empty working
code slot (`atSaved 0 e I 0 M` -> `atSaved 12 e I e M`) in `copyCost e I` steps
whenever `I + e ≤ M`. -/
theorem copies (e I M : Nat) (s : Symbol) (l R : List Symbol) (hspace : I+e≤M) :
    Executes (step (PNP.SelectedDispatchCandidate.copyAcross []))
      (atSaved 0 e I 0 M s l R) (PNP.SelectedDispatchCandidate.copyCost e I)
      (atSaved 12 e I e M s l R) := by
  have h := PNP.BinaryCopyAcross.copies [] e I (s::l)
    (none::none::(blanks (M-I-e)++R))
  have he : e+1+(M-I-e+2)=M-I+3 := by omega
  have hi : blanks (e+1)++(none::none::(blanks (M-I-e)++R))=
      none::none::none::(blanks (M-I)++R) := by
    have hx : none::none::(blanks (M-I-e)++R)=blanks (M-I-e+2)++R := by
      simp [List.replicate_succ]
    rw [hx,←List.append_assoc,←List.replicate_add,he]
    simp [List.replicate_succ]
  simpa only [PNP.BinaryCopyAcross.initial,PNP.BinaryCopyAcross.final,hi,
    PNP.BinaryCopyAcross.enter,PNP.BinaryCopyAcross.done,atSaved,region,
    List.replicate_zero,List.nil_append,Nat.sub_zero] using h

/-- Expansion of `atSymbol` showing that a clean packet (`c = 0`) matches
`SelectedDispatchCandidate.store` directly. -/
theorem atSymbol_layout (q e I M : Nat) (s : Symbol) (l R : List Symbol) :
    atSymbol q e I M s l R=
      (q,l,s,none::(ones e++none::(ones I++none::region (M-I) 0 R))) := by
  simp [atSymbol,PNP.SelectedDispatchCandidate.store,region,List.replicate_succ,
    List.append_assoc]

end PNP.BinarySelectedDispatchLayout
