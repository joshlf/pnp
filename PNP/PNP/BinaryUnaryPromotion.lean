import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Physical head and tail promotion for three-field unary records

This module proves exact transition-count and tape-transformation theorems for
the `tailPromotion` and `headPromotion` finite-control tables supplied in
`PNP.PromotionSelectorCandidate`, without modifying those tables.

Given an anchored three-field unary layout `B 1^n B 1^h B 1^t B r`:
- `tail_promotes` compacts `1^t` to the front, yielding `B 1^t B B B B^(n+h) r`
  in `tailCost n h t` steps.
- `head_promotes` erases `1^t` and compacts `1^h` to the front, yielding
  `B 1^h B B B B^(n+t) r` in `headCost n h t` steps.

Both proofs share a generic eight-state gap-compaction engine (`gapRows`,
`GapControl`, `gap_compacts`) that shuttles unary `1`s leftward across a
marked `0`-gap (`some false`), erases the gap markers back to blanks, and
returns the head to the original anchor without touching exterior frames `l`
and `r`.
-/
namespace PNP.BinaryUnaryPromotion
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.PromotionSelectorCandidate (Row tailPromotion headPromotion tailCost headCost haltRow)
set_option maxHeartbeats 8000000

/-- A cursor whose supplied `front` list runs leftwards starting at the current
cell: the head reads `front.head?` (defaulting to `none`), `front.tail` lies to
the left, and `r` lies to the right. -/
def reverseCursor (q : Nat) (front r : List Symbol) : Config :=
  (q,front.tail,front.head?.getD none,r)

private theorem left_replicate (p : Program) (q : Nat) (a : Symbol) (n : Nat)
    (l r : List Symbol) (hq : q<p.length) (ha : lookup p q a=some (q,1)) :
    Executes (step p) (reverseCursor q (List.replicate n a++l) r) n
      (reverseCursor q l (List.replicate n a++r)) := by
  induction n generalizing r with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hs : step p (reverseCursor q (List.replicate (n+1) a++l) r)=
        some (reverseCursor q (List.replicate n a++l) (a::r)) := by
      simp only [List.replicate_succ,List.cons_append]
      cases List.replicate n a++l <;> simp [reverseCursor,step,ha,hq,action,left]
    have h := Executes.next hs (ih (a::r))
    have he : List.replicate n a++a::r=List.replicate (n+1) a++r := by
      simp [List.replicate_succ',List.append_assoc]
    simpa [he] using h

/-- Reusable eight-state gap-compaction subroutine relocated to base state `q`
(occupying states `q .. q + 7` and exiting to `q + 8`):
- `q .. q + 4`: shuttle each remaining `1` leftward across a marked `0`-gap.
- `q + 5 .. q + 7`: erase the marked `0`-gap to blanks and return left across
  the compacted `1`s to the anchor blank in state `q + 8`. -/
def gapRows (q : Nat) : Program :=
  [[(q+5,1),(q,2),(q+1,4)],
   [(q+2,1),(q+2,1),(q+2,1)],
   [(q+3,2),(q+2,1),(q+3,2)],
   [(0,0),(q+4,5),(0,0)],
   [(q,2),(q,2),(q,2)],
   [(q+8,3),(q+6,3),(q+7,1)],
   [(q+5,1),(q+5,1),(q+5,1)],
   [(q+8,3),(0,0),(q+7,1)]]

/-- Embedding predicate certifying that program `p` contains `gapRows q`
verbatim at states `q .. q + 7` and has a valid exit state `q + 8 < p.length`. -/
structure GapControl (p : Program) (q : Nat) : Prop where
  -- Ensures exit state `q + 8` (and hence every internal target `≤ q + 8`) is in bounds.
  range : q+8<p.length
  -- Every transition entry in states `q .. q + 7` matches `gapRows q`.
  rows : ∀ j<8, ∀ a, lookup p (q+j) a=lookup (gapRows q) j a

private theorem gap_step {p : Program} {q : Nat} (h : GapControl p q) (j : Nat)
    (t : TapeData) (ins : BinaryMachine.Instruction) (t' : TapeData)
    (hj : j<8) (hl : lookup (gapRows q) j t.2.1=some ins) (hn : ins.1≤q+8)
    (ha : action ins.2 t=some t') :
    step p (q+j,t)=some (ins.1,t') := by
  have hi : ins.1<p.length := lt_of_le_of_lt hn h.range
  simp only [step,h.rows j hj t.2.1,hl,Option.bind_some,hi,↓reduceIte,ha,Option.map_some]

/-- Loop invariant configuration of the gap compactor at state `q`: `i` promoted
`1`s already sit immediately right of the anchor blank `none :: l`, followed by
a marked gap of `g` `some false` cells, with the head positioned at the start
of the remaining `k` source `1`s (`1^k B r`). -/
def gapLoop (q g i k : Nat) (l r : List Symbol) : Config :=
  cursor q (List.replicate g (some false)++List.replicate i (some true)++none::l)
    (List.replicate k (some true)++none::r)

/-- Terminal configuration of the gap compactor at exit state `q + 8`: the head
is back on the leading anchor blank `none` with `i` compacted `1`s followed by
`g + 1` blanks and the preserved right frame `r`. -/
def gapFinal (q g i : Nat) (l r : List Symbol) : Config :=
  (q+8,l,none,List.replicate i (some true)++List.replicate (g+1) none++r)

/-- Move one source `1` leftward across a fixed nonempty marked gap of width `g`
(`hg : 0 < g` guarantees the gap has a leftmost `some false` cell to overwrite),
updating `gapLoop q g i (k + 1)` to `gapLoop q g (i + 1) k` in `2*g + 5` steps. -/
theorem gap_shuttle {p : Program} {q : Nat} (hc : GapControl p q)
    (g i k : Nat) (l r : List Symbol) (hg : 0<g) :
    Executes (step p) (gapLoop q g i (k+1) l r) (2*g+5)
      (gapLoop q g (i+1) k l r) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  let prebits := List.replicate i (some true)++none::l
  let suffix := List.replicate k (some true)++none::r
  have hr := right_replicate p q (some false) (g+1)
    (some true::prebits) suffix (by have h:=hc.range; omega)
    (by simpa [gapRows,lookup] using hc.rows 0 (by decide) (some false))
  have hfill : step p (cursor (q+3) prebits (some false::(List.replicate (g+1) (some false)++suffix)))=
      some (cursor (q+4) prebits (some true::(List.replicate (g+1) (some false)++suffix))) := by
    exact gap_step hc 3 _ (q+4,5) _ (by decide) rfl (by omega) rfl
  have hadv : step p (cursor (q+4) prebits (some true::(List.replicate (g+1) (some false)++suffix)))=
      some (cursor q (some true::prebits) (List.replicate (g+1) (some false)++suffix)) := by
    exact gap_step hc 4 _ (q,2) _ (by decide) rfl (by omega) rfl
  have hturn : step p (reverseCursor (q+2) prebits
      (List.replicate (g+2) (some false)++suffix))=
      some (cursor (q+3) prebits (some false::(List.replicate (g+1) (some false)++suffix))) := by
    cases i with
    | zero => exact gap_step hc 2 _ (q+3,2) _ (by decide) rfl (by omega) rfl
    | succ i => exact gap_step hc 2 _ (q+3,2) _ (by decide) rfl (by omega) rfl
  have hl := left_replicate p (q+2) (some false) (g+1) prebits (some false::suffix)
    (by have h:=hc.range; omega)
    (by simpa [gapRows,lookup] using hc.rows 2 (by decide) (some false))
  have he : List.replicate (g+1) (some false)++some false::suffix=
      List.replicate (g+2) (some false)++suffix := by
    simp [List.replicate_succ',List.append_assoc]
  rw [he] at hl
  have hb : step p (cursor (q+1) (List.replicate (g+1) (some false)++prebits) (some false::suffix))=
      some (reverseCursor (q+2) (List.replicate (g+1) (some false)++prebits) (some false::suffix)) := by
    exact gap_step hc 1 _ (q+2,1) _ (by decide) rfl (by omega) rfl
  have hm : step p (cursor q (List.replicate (g+1) (some false)++prebits) (some true::suffix))=
      some (cursor (q+1) (List.replicate (g+1) (some false)++prebits) (some false::suffix)) := by
    exact gap_step hc 0 _ (q+1,4) _ (by decide) rfl (by omega) rfl
  have h := Executes.next hm (Executes.next hb (executes_trans hl
    (Executes.next hturn (Executes.next hfill (Executes.next hadv hr)))))
  convert h using 1
  · simp [gapLoop,prebits,suffix,List.replicate_succ,List.append_assoc]
  · omega
  · simp [gapLoop,prebits,suffix,List.replicate_succ,List.append_assoc]

private theorem erase_gap {p : Program} {q : Nat} (hc : GapControl p q)
    (g : Nat) (l r : List Symbol) :
    Executes (step p) (reverseCursor (q+5) (List.replicate g (some false)++l) r) (2*g)
      (reverseCursor (q+5) l (List.replicate g none++r)) := by
  induction g generalizing r with
  | zero => exact Executes.refl _
  | succ g ih =>
    have hw : step p (reverseCursor (q+5) (List.replicate (g+1) (some false)++l) r)=
        some (q+6,List.replicate g (some false)++l,none,r) := by
      exact gap_step hc 5 _ (q+6,3) _ (by decide) rfl (by omega) rfl
    have hm : step p (q+6,List.replicate g (some false)++l,none,r)=
        some (reverseCursor (q+5) (List.replicate g (some false)++l) (none::r)) := by
      apply gap_step hc 6 _ (q+5,1) _ (by decide) rfl (by omega)
      cases List.replicate g (some false)++l <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (none::r)))
    have he : List.replicate g (none : Symbol)++none::r=List.replicate (g+1) none++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

private theorem return_output {p : Program} {q : Nat} (hc : GapControl p q)
    (i : Nat) (l r : List Symbol) :
    Executes (step p) (reverseCursor (q+5) (List.replicate i (some true)++none::l) r) (i+1)
      (q+8,l,none,List.replicate i (some true)++r) := by
  cases i with
  | zero =>
    apply Executes.next (c' := (q+8,l,none,r)) _ (Executes.refl _)
    exact gap_step hc 5 _ (q+8,3) _ (by decide) rfl (by omega) rfl
  | succ i =>
    have hm : step p (reverseCursor (q+5) (List.replicate (i+1) (some true)++none::l) r)=
        some (reverseCursor (q+7) (List.replicate i (some true)++none::l) (some true::r)) := by
      apply gap_step hc 5 _ (q+7,1) _ (by decide) rfl (by omega)
      cases i <;> rfl
    have hs := left_replicate p (q+7) (some true) i (none::l) (some true::r)
      (by have h:=hc.range; omega)
      (by simpa [gapRows,lookup] using hc.rows 7 (by decide) (some true))
    have hf : step p (reverseCursor (q+7) (none::l) (List.replicate i (some true)++some true::r))=
        some (q+8,l,none,List.replicate i (some true)++some true::r) := by
      exact gap_step hc 7 _ (q+8,3) _ (by decide) rfl (by omega) rfl
    have h := Executes.next hm (executes_trans hs (Executes.next hf (Executes.refl _)))
    have he : List.replicate i (some true)++some true::r=List.replicate (i+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    simpa [he] using h

/-- Termination phase of gap compaction once no source `1`s remain (`k = 0`):
erases all `g` gap markers back to blanks, returns across the `i` promoted `1`s
to the leading anchor blank, and enters state `q + 8` in `2*g + i + 2` steps. -/
theorem gap_finish {p : Program} {q : Nat} (hc : GapControl p q)
    (g i : Nat) (l r : List Symbol) :
    Executes (step p) (gapLoop q g i 0 l r) (2*g+i+2) (gapFinal q g i l r) := by
  have hm : step p (gapLoop q g i 0 l r)=
      some (reverseCursor (q+5) (List.replicate g (some false)++List.replicate i (some true)++none::l) (none::r)) := by
    apply gap_step hc 0 _ (q+5,1) _ (by decide) rfl (by omega)
    cases List.replicate g (some false)++List.replicate i (some true)++none::l <;> rfl
  have hs := erase_gap hc g (List.replicate i (some true)++none::l) (none::r)
  have hr := return_output hc i l (List.replicate g none++none::r)
  rw [List.append_assoc] at hm
  have h := Executes.next hm (executes_trans hs hr)
  have he : List.replicate g (none : Symbol)++none::r=List.replicate (g+1) none++r := by
    simp [List.replicate_succ',List.append_assoc]
  rw [he] at h
  convert h using 1
  simp [gapFinal,List.append_assoc]

/-- Full gap compaction across a nonempty marked gap (`0 < g`), moving all `k`
remaining source `1`s left to extend the `i` already-compacted `1`s, erasing
the gap, and returning to the anchor in exactly `k*(2*g + 6) + 2*g + i + 2`
transitions. -/
theorem gap_compacts {p : Program} {q : Nat} (hc : GapControl p q)
    (k i g : Nat) (l r : List Symbol) (hg : 0<g) :
    Executes (step p) (gapLoop q g i k l r) (k*(2*g+6)+2*g+i+2)
      (gapFinal q g (i+k) l r) := by
  induction k generalizing i with
  | zero => simpa using gap_finish hc g i l r
  | succ k ih =>
    have h := executes_trans (gap_shuttle hc g i k l r hg) (ih (i+1))
    convert h using 1
    · ring
    · congr 1
      omega

private theorem tail_control (exitRow : Row) : GapControl (tailPromotion exitRow) 7 := by
  constructor
  · norm_num [tailPromotion]
  · intro j hj a
    interval_cases j <;> cases a with
    | none => rfl
    | some b => cases b <;> rfl

private theorem head_control (exitRow : Row) : GapControl (headPromotion exitRow) 10 := by
  constructor
  · norm_num [headPromotion]
  · intro j hj a
    interval_cases j <;> cases a with
    | none => rfl
    | some b => cases b <;> rfl

private theorem mark_ones (p : Program) (q qa n : Nat) (l r : List Symbol)
    (hq : q<p.length) (hqa : qa<p.length)
    (hw : lookup p q (some true)=some (qa,4))
    (hm : lookup p qa (some false)=some (q,2)) :
    Executes (step p) (cursor q l (List.replicate n (some true)++r)) (2*n)
      (cursor q (List.replicate n (some false)++l) r) := by
  induction n generalizing l with
  | zero => exact Executes.refl _
  | succ n ih =>
    have hs : step p (cursor q l (List.replicate (n+1) (some true)++r))=
        some (cursor qa l (some false::(List.replicate n (some true)++r))) := by
      simp [List.replicate_succ,cursor,step,hw,hqa,action,write]
    have ht : step p (cursor qa l (some false::(List.replicate n (some true)++r)))=
        some (cursor q (some false::l) (List.replicate n (some true)++r)) := by
      cases List.replicate n (some true)++r <;> simp [cursor,step,hm,hq,action,right]
    have h := Executes.next hs (Executes.next ht (ih (some false::l)))
    have he : List.replicate n (some false)++some false::l=List.replicate (n+1) (some false)++l := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

/-- Initial three-field unary configuration at entry state `0`: anchor blank
`none` with left frame `l` and right tape `1^n B 1^h B 1^t B r`. -/
def initial (n h t : Nat) (l r : List Symbol) : Config :=
  (0,l,none,List.replicate n (some true)++none::
    (List.replicate h (some true)++none::(List.replicate t (some true)++none::r)))

/-- Final configuration of `tailPromotion` at caller-owned exit state `15`:
anchor blank `none` with `1^t B B B B^(n+h) r` on the right, preserving both
exterior frames `l` and `r`. -/
def tailFinal (n h t : Nat) (l r : List Symbol) : Config :=
  (15,l,none,List.replicate t (some true)++none::none::none::(List.replicate (n+h) none++r))

/-- Final configuration of `headPromotion` at caller-owned exit state `18`:
anchor blank `none` with `1^h B B B B^(n+t) r` on the right, preserving both
exterior frames `l` and `r`. -/
def headFinal (n h t : Nat) (l r : List Symbol) : Config :=
  (18,l,none,List.replicate h (some true)++none::none::none::(List.replicate (n+t) none++r))

private theorem tail_prepares (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (step (tailPromotion exitRow)) (initial n h t l r)
      (2*(n+h+2)+1) (gapLoop 7 (n+h+2) 0 t l r) := by
  let suffix := List.replicate t (some true)++none::r
  let l1 := List.replicate n (some false)++none::l
  let l2 := some false::l1
  let l3 := List.replicate h (some false)++l2
  have hh := mark_ones (tailPromotion exitRow) 4 5 h l2 (none::suffix)
    (by norm_num [tailPromotion]) (by norm_num [tailPromotion]) rfl rfl
  have hm2 : step (tailPromotion exitRow) (cursor 4 l3 (none::suffix))=
      some (cursor 6 l3 (some false::suffix)) := rfl
  have ha2 : step (tailPromotion exitRow) (cursor 6 l3 (some false::suffix))=
      some (cursor 7 (some false::l3) suffix) := by cases t <;> rfl
  have htail := executes_trans hh (Executes.next hm2 (Executes.next ha2 (Executes.refl _)))
  have hm1 : step (tailPromotion exitRow)
      (cursor 1 l1 (none::(List.replicate h (some true)++none::suffix)))=
      some (cursor 3 l1 (some false::(List.replicate h (some true)++none::suffix))) := rfl
  have ha1 : step (tailPromotion exitRow)
      (cursor 3 l1 (some false::(List.replicate h (some true)++none::suffix)))=
      some (cursor 4 l2 (List.replicate h (some true)++none::suffix)) := by
    cases h <;> rfl
  have hn := mark_ones (tailPromotion exitRow) 1 2 n (none::l)
    (none::(List.replicate h (some true)++none::suffix))
    (by norm_num [tailPromotion]) (by norm_num [tailPromotion]) rfl rfl
  have he : step (tailPromotion exitRow) (initial n h t l r)=
      some (cursor 1 (none::l) (List.replicate n (some true)++none::(List.replicate h (some true)++none::suffix))) := by
    cases n <;> rfl
  have ht := Executes.next he (executes_trans hn (Executes.next hm1 (Executes.next ha1 htail)))
  have hl : some false::l3=List.replicate (n+h+2) (some false)++none::l := by
    calc
      some false::l3 = List.replicate (h+1) (some false)++
          (List.replicate (n+1) (some false)++none::l) := by
        simp [l3,l2,l1,List.replicate_succ]
      _ = List.replicate ((h+1)+(n+1)) (some false)++none::l := by
        rw [←List.append_assoc,←List.replicate_add]
      _ = _ := by congr 2; omega
  rw [hl] at ht
  convert ht using 1
  · omega
  · simp [gapLoop,suffix]

/-- Exact physical tail promotion: marks the `n` source ones, `h` head ones,
and both intervening separators into an `(n + h + 2)`-cell gap, then compacts
`1^t` across that gap in exactly `tailCost n h t` transitions while preserving
arbitrary exterior tape frames `l` and `r`. -/
theorem tail_promotes (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (step (tailPromotion exitRow)) (initial n h t l r) (tailCost n h t)
      (tailFinal n h t l r) := by
  have ht := executes_trans (tail_prepares exitRow n h t l r)
    (gap_compacts (tail_control exitRow) t 0 (n+h+2) l r (by omega))
  convert ht using 1
  · unfold tailCost
    ring
  · simp only [tailFinal,gapFinal,Nat.zero_add]
    congr 2
    rw [show n+h+2+1=n+h+3 by omega]
    simp [List.replicate_succ,List.append_assoc]

private theorem head_erase (exitRow : Row) (t : Nat) (l r : List Symbol) :
    Executes (step (headPromotion exitRow))
      (reverseCursor 7 (List.replicate t (some false)++l) r) (2*t)
      (reverseCursor 7 l (List.replicate t none++r)) := by
  induction t generalizing r with
  | zero => exact Executes.refl _
  | succ t ih =>
    have hw : step (headPromotion exitRow)
        (reverseCursor 7 (List.replicate (t+1) (some false)++l) r)=
        some (8,List.replicate t (some false)++l,none,r) := rfl
    have hm : step (headPromotion exitRow) (8,List.replicate t (some false)++l,none,r)=
        some (reverseCursor 7 (List.replicate t (some false)++l) (none::r)) := by
      cases List.replicate t (some false)++l <;> rfl
    have h := Executes.next hw (Executes.next hm (ih (none::r)))
    have he : List.replicate t (none : Symbol)++none::r=List.replicate (t+1) none++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [he] at h
    convert h using 1

private theorem head_prepares (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (step (headPromotion exitRow)) (initial n h t l r)
      (2*n+2*h+4*t+7)
      (gapLoop 10 (n+1) 0 h l (List.replicate (t+1) none++r)) := by
  let l1 := List.replicate n (some false)++none::l
  let gapLeft := some false::l1
  let headLeft := List.replicate h (some true)++gapLeft
  let zeros := List.replicate t (none : Symbol)++none::r
  have hback := left_replicate (headPromotion exitRow) 9 (some true) h gapLeft (none::zeros)
    (by norm_num [headPromotion]) rfl
  have hturn : step (headPromotion exitRow)
      (reverseCursor 9 gapLeft (List.replicate h (some true)++none::zeros))=
      some (cursor 10 gapLeft (List.replicate h (some true)++none::zeros)) := by
    cases h <;> rfl
  have hcBack : step (headPromotion exitRow) (reverseCursor 7 (none::headLeft) zeros)=
      some (reverseCursor 9 headLeft (none::zeros)) := by
    cases h <;> rfl
  have herase := head_erase exitRow t (none::headLeft) (none::r)
  have hend : step (headPromotion exitRow)
      (cursor 5 (List.replicate t (some false)++none::headLeft) (none::r))=
      some (reverseCursor 7 (List.replicate t (some false)++none::headLeft) (none::r)) := by
    cases t <;> rfl
  have htail := mark_ones (headPromotion exitRow) 5 6 t (none::headLeft) (none::r)
    (by norm_num [headPromotion]) (by norm_num [headPromotion]) rfl rfl
  have htailAll := executes_trans htail (Executes.next hend (executes_trans herase
    (Executes.next hcBack (executes_trans hback (Executes.next hturn (Executes.refl _))))))
  have hcOut : step (headPromotion exitRow)
      (cursor 4 headLeft (none::(List.replicate t (some true)++none::r)))=
      some (cursor 5 (none::headLeft) (List.replicate t (some true)++none::r)) := by
    cases t <;> rfl
  have hout := right_replicate (headPromotion exitRow) 4 (some true) h gapLeft
    (none::(List.replicate t (some true)++none::r)) (by norm_num [headPromotion]) rfl
  have hheadAll := executes_trans hout (Executes.next hcOut htailAll)
  have hm : step (headPromotion exitRow)
      (cursor 1 l1 (none::(List.replicate h (some true)++none::(List.replicate t (some true)++none::r))))=
      some (cursor 3 l1 (some false::(List.replicate h (some true)++none::(List.replicate t (some true)++none::r)))) := rfl
  have ha : step (headPromotion exitRow)
      (cursor 3 l1 (some false::(List.replicate h (some true)++none::(List.replicate t (some true)++none::r))))=
      some (cursor 4 gapLeft (List.replicate h (some true)++none::(List.replicate t (some true)++none::r))) := by
    cases h <;> rfl
  have hn := mark_ones (headPromotion exitRow) 1 2 n (none::l)
    (none::(List.replicate h (some true)++none::(List.replicate t (some true)++none::r)))
    (by norm_num [headPromotion]) (by norm_num [headPromotion]) rfl rfl
  have he : step (headPromotion exitRow) (initial n h t l r)=
      some (cursor 1 (none::l) (List.replicate n (some true)++none::
        (List.replicate h (some true)++none::(List.replicate t (some true)++none::r)))) := by
    cases n <;> rfl
  have ht := Executes.next he (executes_trans hn (Executes.next hm (Executes.next ha hheadAll)))
  have hz : zeros=List.replicate (t+1) (none : Symbol)++r := by
    simp [zeros,List.replicate_succ',List.append_assoc]
  rw [hz] at ht
  convert ht using 1
  · omega
  · simp [gapLoop,gapLeft,l1,List.replicate_succ]

/-- Exact physical head promotion: marks `1^n` and its trailing separator into
an `(n + 1)`-cell gap, erases the tail `1^t` to blanks, and compacts `1^h`
across the gap in `headCost n h t` steps without allocating or disturbing
exterior cells `l` and `r`. -/
theorem head_promotes (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (step (headPromotion exitRow)) (initial n h t l r) (headCost n h t)
      (headFinal n h t l r) := by
  have ht := executes_trans (head_prepares exitRow n h t l r)
    (gap_compacts (head_control exitRow) h 0 (n+1) l (List.replicate (t+1) none++r) (by omega))
  convert ht using 1
  · unfold headCost
    ring
  · have hz : List.replicate (n+1+1) (none : Symbol)++(List.replicate (t+1) none++r)=
        none::none::none::(List.replicate (n+t) none++r) := by
      rw [←List.append_assoc,←List.replicate_add]
      rw [show n+1+1+(t+1)=n+t+3 by omega]
      simp [List.replicate_succ]
    simp only [headFinal,gapFinal,Nat.zero_add,Nat.reduceAdd,List.append_assoc,hz]

/-- Coarse quadratic upper bound `tailCost n h t ≤ 12*(n + h + t + 2)^2`
without assuming any relationship among `n`, `h`, and `t`. -/
theorem tail_bound (n h t : Nat) : tailCost n h t≤12*(n+h+t+2)^2 := by
  unfold tailCost
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (h*h),Nat.zero_le (t*t),Nat.zero_le (n*h),Nat.zero_le (n*t),Nat.zero_le (h*t)]

/-- Matching coarse quadratic upper bound `headCost n h t ≤ 12*(n + h + t + 2)^2`. -/
theorem head_bound (n h t : Nat) : headCost n h t≤12*(n+h+t+2)^2 := by
  unfold headCost
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (h*h),Nat.zero_le (t*t),Nat.zero_le (n*h),Nat.zero_le (n*t),Nat.zero_le (h*t)]

/-- Sharper quadratic bound `tailCost n h t ≤ 12*(n + 2)^2` under the unpairing
coordinate-sum invariant `h + t ≤ n`. -/
theorem tail_bound_of_sum (n h t : Nat) (hs : h+t≤n) : tailCost n h t≤12*(n+2)^2 := by
  have hh : h≤n := by omega
  have ht : t≤n := by omega
  have hnt := Nat.mul_le_mul_left n ht
  have hht := Nat.mul_le_mul hh ht
  unfold tailCost
  nlinarith [Nat.zero_le (n*n)]

/-- Sharper quadratic bound `headCost n h t ≤ 12*(n + 2)^2` under the unpairing
coordinate-sum invariant `h + t ≤ n`. -/
theorem head_bound_of_sum (n h t : Nat) (hs : h+t≤n) : headCost n h t≤12*(n+2)^2 := by
  have hh : h≤n := by omega
  have ht : t≤n := by omega
  have hnh := Nat.mul_le_mul_left n hh
  unfold headCost
  nlinarith [Nat.zero_le (n*n)]

/-- The standalone halting `tailPromotion haltRow` halts at `tailFinal n h t l r`. -/
@[simp] theorem tail_halts (n h t : Nat) (l r : List Symbol) :
    step (tailPromotion haltRow) (tailFinal n h t l r)=none := rfl

/-- The standalone halting `headPromotion haltRow` halts at `headFinal n h t l r`. -/
@[simp] theorem head_halts (n h t : Nat) (l r : List Symbol) :
    step (headPromotion haltRow) (headFinal n h t l r)=none := rfl

/-- Bounded evaluation of `tailPromotion haltRow` with fuel `≥ tailCost n h t`
terminates at `tailFinal n h t l r` with exact step count `tailCost n h t`. -/
theorem tail_runtime (n h t fuel : Nat) (l r : List Symbol) (hf : tailCost n h t≤fuel) :
    boundedRun (tailPromotion haltRow) fuel (initial n h t l r)=(tailFinal n h t l r,tailCost n h t) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (tail_promotes haltRow n h t l r) (tail_halts n h t l r) fuel hf

/-- Bounded evaluation of `headPromotion haltRow` with fuel `≥ headCost n h t`
terminates at `headFinal n h t l r` with exact step count `headCost n h t`. -/
theorem head_runtime (n h t fuel : Nat) (l r : List Symbol) (hf : headCost n h t≤fuel) :
    boundedRun (headPromotion haltRow) fuel (initial n h t l r)=(headFinal n h t l r,headCost n h t) := by
  rw [boundedRun_eq]
  exact run_of_executes_to_halt _ (head_promotes haltRow n h t l r) (head_halts n h t l r) fuel hf

/-- Exact `Turing.TM0` transition count for `tailPromotion exitRow`. -/
theorem tail_actual_moves (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (tailPromotion exitRow))) (toConfig (initial n h t l r))
      (tailCost n h t) (toConfig (tailFinal n h t l r)) :=
  executes_toTM0 _ (tail_promotes exitRow n h t l r)

/-- Exact `Turing.TM0` transition count for `headPromotion exitRow`. -/
theorem head_actual_moves (exitRow : Row) (n h t : Nat) (l r : List Symbol) :
    Executes (Turing.TM0.step (machine (headPromotion exitRow))) (toConfig (initial n h t l r))
      (headCost n h t) (toConfig (headFinal n h t l r)) :=
  executes_toTM0 _ (head_promotes exitRow n h t l r)

end PNP.BinaryUnaryPromotion
