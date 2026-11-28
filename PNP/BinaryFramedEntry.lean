import PNP.FramedCallTableFacts
import PNP.FramedCallLayout

/-!
# Framed-Call Entry Prefix Verification (`PNP.BinaryFramedEntry`)

This module verifies the 4-state entry prefix of `FramedCallCandidate.compile`:
from `prepared H x old L R` (state `0` on the result cell `old`), it steps
across the `some true` return marker and all `H` left blank guard pairs
(`seek`, `2 * H + 2` steps) until it locates the `some false` marker of the
first source cell, positioning the compiled machine at `embed (initial x) H
(H + 1) old L R` in exact cost `2 * H + 4` (`enters`).
-/
namespace PNP.BinaryFramedEntry
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate PNP.FramedCallLayout
open PNP.FramedCallTableFacts
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (step_instruction)
open PNP.BinaryCounter (executes_trans)

/-- Single-step lemma for any state `i < 4` in the compiled entry prefix
(`FramedCallCandidate.prefix`). -/
 theorem prefix_step (p : Program) (fr tr : Row) (i j op : Nat) (t t' : TapeData)
    (hi : i<4) (hj : j<5) (hl : lookup FramedCallCandidate.prefix i t.2.1=some (j,op))
    (ha : action op t=some t') : step (compile p fr tr) (i,t)=some (j,t') :=
  step_instruction _ _ _ _ _ _ ((lookup_prefix p fr tr i _ hi).trans hl)
    (by rw [compile_length]; omega) ha

/-- Crosses `H` blank guard pairs (`2 * H` blanks) in states `2` and `3` until
detecting the `some false` marker of the first data cell `a`, then steps left
onto `a` in state `source 0` in exact cost `2 * H + 2`. -/
 theorem seek (p : Program) (fr tr : Row) (H : Nat) (a : Symbol) (L R : List Symbol) :
    Executes (step (compile p fr tr)) (cursor 2 L (blanks (2*H)++a::some false::R))
      (2*H+2) (source 0,blanks (2*H)++L,a,some false::R) := by
  induction H generalizing L with
  | zero =>
    have h₁ := prefix_step p fr tr 2 3 2 (L,a,some false::R) (a::L,some false,R)
      (by decide) (by decide) (by cases a with | none => rfl | some z => cases z <;> rfl) rfl
    have h₂ := prefix_step p fr tr 3 4 1 (a::L,some false,R) (L,a,some false::R)
      (by decide) (by decide) rfl rfl
    exact Executes.next h₁ (Executes.next h₂ (Executes.refl _))
  | succ H ih =>
    let rest := blanks (2*H)++a::some false::R
    have h₁ := prefix_step p fr tr 2 3 2 (L,none,none::rest) (none::L,none,rest)
      (by decide) (by decide) rfl rfl
    have h₂ := prefix_step p fr tr 3 2 2 (none::L,none,rest)
      (none::none::L,rest.head?.getD none,rest.tail) (by decide) (by decide) rfl rfl
    have h := Executes.next h₁ (Executes.next h₂ (ih (none::none::L)))
    have hb : blanks (2*(H+1))++L=blanks (2*H)++none::none::L := by
      rw [show 2*(H+1)=2*H+2 by omega,blanks_add,List.append_assoc]
      rfl
    rw [hb]
    simpa only [blanks_two,List.cons_append,cursor,List.head?_cons,List.tail_cons,
      Option.getD_some,rest,show 2*(H+1)+2=2*H+2+1+1 by omega] using h

/-- Complete entry phase: from `prepared H x old L R`, crosses the return
marker and all `H` guard pairs to reach `embed (initial x) H (H + 1) old L R`
in exact cost `2 * H + 4`. -/
theorem enters (p : Program) (fr tr : Row) (H : Nat) (x : Word)
    (old : Symbol) (L R : List Symbol) :
    Executes (step (compile p fr tr)) (prepared H x old L R) (2*H+4)
      (embed (initial x) H (H+1) old L R) := by
  let rest := blanks (2*H)++markedInput x++blanks (2*(H+1))++R
  have h₁ := prefix_step p fr tr 0 1 2 (L,old,some true::rest) (old::L,some true,rest)
    (by decide) (by decide) (by cases old with | none => rfl | some z => cases z <;> rfl) rfl
  have h₂ := prefix_step p fr tr 1 2 2 (old::L,some true,rest)
    (some true::old::L,rest.head?.getD none,rest.tail) (by decide) (by decide) rfl rfl
  have hs := seek p fr tr H (initial x).2.2.1 (some true::old::L)
    (pairs (initial x).2.2.2++blanks (2*(H+1))++R)
  have hr : rest=blanks (2*H)++(initial x).2.2.1::some false::
      (pairs (initial x).2.2.2++blanks (2*(H+1))++R) := by
    simp only [rest,marked_input,pairs_cons,pairs_nil,List.nil_append,List.append_assoc,List.cons_append]
  rw [←hr] at hs
  have h := Executes.next h₁ (Executes.next h₂ hs)
  convert h using 1
  · simp only [prepared,rest,blanks,List.append_assoc,List.cons_append,List.nil_append]
  · simp only [embed,initial,reversePairs_nil,List.nil_append,exterior]

end PNP.BinaryFramedEntry
