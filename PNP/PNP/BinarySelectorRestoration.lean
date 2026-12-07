import PNP.PromotionSelectorCandidate
import PNP.BinaryUnaryRecord
import PNP.BinarySelectorDriver

/-!
Counted leftward return and index-restoration paths for `selector`.

After a decoding step or an empty-code test in `PromotionSelectorCandidate.selector`,
control returns leftward across the partially marked index word `0^j 1^k` back to
the left anchor blank:
- `restore_present` (state `9` -> `12`) and `restore_absent` (state `13` -> `15`)
  skip the `k` unmarked `true` cells, rewrite all `j` `false` markers back to
  `true`, and finish on the anchor in `k + 2*j + 1` steps.
- `return_loop` (state `7` -> `0`) preserves all marks and returns to the loop
  anchor in `j + k + 1` steps after a tail-mode decode.
- `empty_head` and `empty_tail` combine the forward scan with `restore_absent`
  when the working code is `0` (`none` in `region C 0 r`).
-/
namespace PNP.BinarySelectorRestoration
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)
open PNP.PromotionSelectorCandidate
set_option maxHeartbeats 2000000

private theorem left_true (p : Program) (q : Nat) (l r : List Symbol) (bits : Word)
    (hq : q<p.length) (hrow : lookup p q (some true)=some (q,1)) :
    step p (leftAt q l (true::bits) r)=some (leftAt q l bits (some true::r)) := by
  cases bits <;> simp [step,leftAt,hrow,hq,action,left]

/-- Generic leftward scan over `k` unmarked `true` cells in state `q`, moving
them onto the right tape unchanged in `k` steps whenever `q` maps `some true`
to `(q, 1)`. -/
theorem keep_true_prefix (p : Program) (q k : Nat) (bits : Word) (l r : List Symbol)
    (hq : q<p.length) (hrow : lookup p q (some true)=some (q,1)) :
    Executes (step p) (leftAt q l (List.replicate k true++bits) r) k
      (leftAt q l bits (List.replicate k (some true)++r)) := by
  induction k generalizing r with
  | zero => simp only [List.replicate_zero,List.nil_append]; exact Executes.refl _
  | succ k ih =>
    have h := Executes.next (left_true p q l r (List.replicate k true++bits) hq hrow)
      (ih (some true::r))
    have hr : List.replicate k (some true)++(some true::r)=
        List.replicate (k+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    simpa only [List.replicate_succ,List.cons_append,hr] using h

/-- Generic leftward restoration of `j` `false` markers back to `true`: each
cell takes one write (`q -> back`) and one left move (`back -> q`), followed by
one blank-preserving transfer (`q -> out`) at the left anchor (`2*j + 1` steps). -/
theorem restore_markers (p : Program) (q back out j : Nat) (l r : List Symbol)
    (hb : back<p.length) (hq : q<p.length) (ho : out<p.length)
    (hblank : lookup p q none=some (out,3))
    (hfalse : lookup p q (some false)=some (back,5))
    (hback : lookup p back (some true)=some (q,1)) :
    Executes (step p) (leftAt q l (List.replicate j false) r) (2*j+1)
      (out,l,none,List.replicate j (some true)++r) := by
  induction j generalizing r with
  | zero =>
    apply Executes.next (c' := (out,l,none,r)) _ (Executes.refl _)
    simp [step,leftAt,hblank,ho,action,write]
  | succ j ih =>
    have hw : step p (leftAt q l (List.replicate (j+1) false) r)=
        some (back,List.replicate j (some false)++none::l,some true,r) := by
      simp [List.replicate_succ,leftAt,step,hfalse,hb,action,write]
    have hm : step p (back,List.replicate j (some false)++none::l,some true,r)=
        some (leftAt q l (List.replicate j false) (some true::r)) := by
      cases j <;> simp [step,hback,hq,action,left,leftAt,List.replicate_succ]
    have h := Executes.next hw (Executes.next hm (ih (some true::r)))
    have hr : List.replicate j (some true)++(some true::r)=
        List.replicate (j+1) (some true)++r := by
      simp [List.replicate_succ',List.append_assoc]
    rw [hr] at h
    convert h using 1

/-- The selector driver block has exactly `16` state rows (`0..15`). -/
@[simp] theorem driver_length (presentRow absentRow : Row) :
    (selectorDriver presentRow absentRow).length=16 := rfl

/-- Every instance of `selector presentRow absentRow` has `265` state rows. -/
@[simp] theorem selector_length (presentRow absentRow : Row) :
    (selector presentRow absentRow).length=265 := by
  simp [selector,plug,PNP.BinarySubroutineComposition.relocate,preparedPred,
    tailPromotion,headPromotion,unpairBlock,PNP.BinaryUnaryUnpair.program_length]

/-- Lookup at any driver state `q < 16` in `selector` agrees identically with
`selectorDriver` because the driver occupies the initial prefix of the table. -/
theorem lookup_driver (presentRow absentRow : Row) (q : Nat) (a : Symbol) (hq : q<16) :
    lookup (selector presentRow absentRow) q a=lookup (selectorDriver presentRow absentRow) q a := by
  unfold selector lookup
  repeat rw [List.getElem?_append_left (by simp [driver_length]; omega)]

private theorem restore_index (presentRow absentRow : Row) (q back out j k : Nat)
    (l r : List Symbol) (hq : q<265) (hb : back<265) (ho : out<265)
    (hblank : lookup (selector presentRow absentRow) q none=some (out,3))
    (hfalse : lookup (selector presentRow absentRow) q (some false)=some (back,5))
    (htrue : lookup (selector presentRow absentRow) q (some true)=some (q,1))
    (hback : lookup (selector presentRow absentRow) back (some true)=some (q,1)) :
    Executes (step (selector presentRow absentRow))
      (leftAt q l (List.replicate k true++List.replicate j false) r) (k+2*j+1)
      (out,l,none,List.replicate (j+k) (some true)++r) := by
  have ha := keep_true_prefix (selector presentRow absentRow) q k (List.replicate j false) l r
    (by simpa using hq) htrue
  have hr := restore_markers (selector presentRow absentRow) q back out j l
    (List.replicate k (some true)++r) (by simpa using hb) (by simpa using hq)
    (by simpa using ho) hblank hfalse hback
  have h := executes_trans ha hr
  simpa only [←List.append_assoc,←List.replicate_add,Nat.add_assoc] using h

/-- Present-exit return (state `9` -> `12`): skips `k` unmarked ones, restores
`j` `false` markers to `true`, and reaches caller exit `12` in `k + 2*j + 1` steps. -/
theorem restore_present (presentRow absentRow : Row) (j k : Nat) (l r : List Symbol) :
    Executes (step (selector presentRow absentRow))
      (leftAt 9 l (List.replicate k true++List.replicate j false) r) (k+2*j+1)
      (12,l,none,List.replicate (j+k) (some true)++r) := by
  apply restore_index presentRow absentRow 9 10 12 j k l r (by decide) (by decide) (by decide)
  all_goals rw [lookup_driver _ _ _ _ (by decide)]; rfl

/-- Absent-exit return (state `13` -> `15`): skips `k` unmarked ones, restores
`j` `false` markers to `true`, and reaches caller exit `15` in `k + 2*j + 1` steps. -/
theorem restore_absent (presentRow absentRow : Row) (j k : Nat) (l r : List Symbol) :
    Executes (step (selector presentRow absentRow))
      (leftAt 13 l (List.replicate k true++List.replicate j false) r) (k+2*j+1)
      (15,l,none,List.replicate (j+k) (some true)++r) := by
  apply restore_index presentRow absentRow 13 14 15 j k l r (by decide) (by decide) (by decide)
  all_goals rw [lookup_driver _ _ _ _ (by decide)]; rfl

/-- Tail-mode loop return (state `7` -> `0`): scans leftward across `k` ones and
`j` `false` markers without modifying them, then transfers to loop anchor `0`
in `j + k + 1` steps. -/
theorem return_loop (presentRow absentRow : Row) (j k : Nat) (l r : List Symbol) :
    Executes (step (selector presentRow absentRow))
      (leftAt 7 l (List.replicate k true++List.replicate j false) r) (j+k+1)
      (0,l,none,List.replicate j (some false)++List.replicate k (some true)++r) := by
  have hs := left_scan (selector presentRow absentRow) 7
    (List.replicate k true++List.replicate j false) l r (by simp) (by
      intro b _
      rw [lookup_driver _ _ _ _ (by decide)]
      cases b <;> rfl)
  have he : (List.replicate k true++List.replicate j false).reverse.map some=
      List.replicate j (some false)++List.replicate k (some true) := by simp [List.reverse_append]
  rw [he] at hs
  have hw : step (selector presentRow absentRow)
      (7,l,none,(List.replicate j (some false)++List.replicate k (some true))++r)=
      some (0,l,none,(List.replicate j (some false)++List.replicate k (some true))++r) := by
    have hl : lookup (selector presentRow absentRow) 7 none=some (0,3) := by
      rw [lookup_driver _ _ _ _ (by decide)]; rfl
    simp [step,hl,action,write]
  have h := executes_trans hs (Executes.next hw (Executes.refl _))
  simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

open PNP.BinarySelectorDriver (region loop anchor final)

private theorem blank_left_to (p : Program) (q out : Nat) (bits : Word) (l r : List Symbol)
    (ho : out<p.length) (hr : lookup p q none=some (out,1)) :
    step p (q,bits.map some++none::l,none,r)=
      some (leftAt out l bits (none::r)) := by
  cases bits <;> simp [step,hr,ho,action,left,leftAt]

/-- Empty code in head mode (`k = 0`, `c = 0`): scans across all `j` marked
index cells, detects the empty code in state `4`, restores all `j` markers, and
reaches absent exit `15` in `3*j + 5` steps. -/
theorem empty_head (pr ar : Row) (j C : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j 0 C 0 l r) (3*j+5)
      (final 15 j C 0 l r) := by
  have hs := PNP.BinarySelectorDriver.head_scan pr ar j C 0 l r
  have h₁ : step (selector pr ar)
      (cursor 4 (none::(List.replicate j (some false)++none::l)) (region C 0 r))=
      some (anchor 11 j 0 C 0 l r) := by
    simp only [anchor,PNP.BinarySelectorDriver.indexWord,List.replicate_zero,
      List.append_nil,List.reverse_replicate,List.map_replicate]
    rfl
  have h₂ : step (selector pr ar) (anchor 11 j 0 C 0 l r)=
      some (leftAt 13 l (List.replicate j false) (none::region C 0 r)) := by
    have h := blank_left_to (selector pr ar) 11 13 (List.replicate j false) l (region C 0 r)
      (by simp) (by rfl)
    simpa only [anchor,PNP.BinarySelectorDriver.indexWord,List.replicate_zero,
      List.append_nil,List.reverse_replicate] using h
  have hr := restore_absent pr ar j 0 l (none::region C 0 r)
  simp only [List.replicate_zero,List.nil_append,Nat.add_zero,Nat.zero_add] at hr
  have h := executes_trans hs (Executes.next h₁ (Executes.next h₂ hr))
  convert h using 1
  · omega
  · rfl

/-- Empty code in tail mode (`k + 1 > 0`, `c = 0`): marks one more index cell
before seeing the empty code in state `5`, then restores all `j + 1` markers
and skips `k` ones to reach absent exit `15` in `2*(j + k + 1) + j + 7` steps. -/
theorem empty_tail (pr ar : Row) (j k C : Nat) (l r : List Symbol) :
    Executes (step (selector pr ar)) (loop j (k+1) C 0 l r)
      (2*(j+k+1)+j+7) (final 15 (j+k+1) C 0 l r) := by
  have hs := PNP.BinarySelectorDriver.tail_scan pr ar j k C 0 l r
  have h₁ : step (selector pr ar)
      (cursor 5 (none::(List.replicate k (some true)++List.replicate (j+1) (some false)++none::l))
        (region C 0 r))=some (anchor 11 (j+1) k C 0 l r) := by
    simp only [anchor,PNP.BinarySelectorDriver.indexWord,List.reverse_append,
      List.reverse_replicate,List.map_append,List.map_replicate,List.append_assoc]
    rfl
  have h₂ : step (selector pr ar) (anchor 11 (j+1) k C 0 l r)=
      some (leftAt 13 l (List.replicate k true++List.replicate (j+1) false)
        (none::region C 0 r)) := by
    have h := blank_left_to (selector pr ar) 11 13
      (List.replicate k true++List.replicate (j+1) false) l (region C 0 r)
      (by simp) (by rfl)
    simpa only [anchor,PNP.BinarySelectorDriver.indexWord,List.reverse_append,
      List.reverse_replicate] using h
  have hr := restore_absent pr ar (j+1) k l (none::region C 0 r)
  have h := executes_trans hs (Executes.next h₁ (Executes.next h₂ hr))
  convert h using 1
  all_goals first | omega | simp [final,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

end PNP.BinarySelectorRestoration
