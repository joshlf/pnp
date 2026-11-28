import PNP.BinaryFramedCleanup
import PNP.BinaryFramedCallSteps

/-!
# Full Scratch Clearing and Anchor Return (`PNP.BinaryFramedReturn`)

This module composes the cleanup primitives of `BinaryFramedCleanup`
(`search_left`, `sweep`, `anchor_return`) to clear the entire contiguous marked
visited interval of any embedded configuration `embed c lg rg old L R` (with at
least one right guard pair `0 < rg`):

- `from_edge` starts at the unmarked cell immediately left of the nonempty
  visited interval `xs`, sweeps every marked pair to blank, and returns across
  all blank pairs to write `some b` at the caller anchor (`exit p b`) in
  `8 * xs.length + 2 * lg + 6` steps.
- `cleans` prepends `search_left` from the current source marker, clearing the
  full visited interval in exact cost `2 * c.2.1.length + 8 * width c + 2 * lg + 8`.
-/
namespace PNP.BinaryFramedReturn
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate PNP.FramedCallLayout
open PNP.BinaryFramedCleanup
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

/-- The leading symbol of `exterior lg old L` is never `some false` (it is
`some true` when `lg = 0` and `none` when `lg > 0`), stopping `search_left`. -/
 theorem exterior_head (lg : Nat) (old : Symbol) (L : List Symbol) :
    (exterior lg old L).head?.getD none≠some false := by
  cases lg with
  | zero => simp [exterior,blanks]
  | succ lg => simp only [exterior,blanks_two,List.cons_append,List.head?_cons,Option.getD_some]; decide

/-- `exterior lg old L` is nonempty, so splitting into `head?.getD none :: tail`
recovers it verbatim. -/
 theorem exterior_cons (lg : Nat) (old : Symbol) (L : List Symbol) :
    (exterior lg old L).head?.getD none::(exterior lg old L).tail=exterior lg old L := by
  cases lg with
  | zero => rfl
  | succ lg => simp only [exterior,blanks_two,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons]

/-- Sweeps a nonempty marked interval `xs` (`hne : xs ≠ []`) starting from the
unmarked cell immediately to its left, using one right guard pair (`0 < rg`) to
detect the right boundary, then returns across all `xs.length + lg` blank pairs
to write `some b` at the caller anchor in `8 * xs.length + 2 * lg + 6` steps. -/
theorem from_edge (p : Program) (fr tr : Row) (b : Bool) (xs : List Symbol)
    (lg rg : Nat) (old : Symbol) (L R : List Symbol) (hne : xs≠[]) (hrg : 0<rg) :
    Executes (step (compile p fr tr))
      (reverseCursor (cleanup p b) (exterior lg old L) (pairs xs++blanks (2*rg)++R))
      (8*xs.length+2*lg+6)
      (exit p b,L,some b,some true::(blanks (2*(xs.length+lg+rg))++R)) := by
  cases rg with
  | zero => omega
  | succ rg =>
    cases xs with
    | nil => exact (hne rfl).elim
    | cons a xs =>
      let G := exterior lg old L
      let rest := blanks (2*rg)++R
      have hg := exterior_cons lg old L
      change G.head?.getD none::G.tail=G at hg
      have hm := exterior_head lg old L
      change G.head?.getD none≠some false at hm
      have h₁ := clean_step p fr tr b 0 2 2
        (G.tail,G.head?.getD none,a::some false::(pairs xs++none::none::rest))
        (G,a,some false::(pairs xs++none::none::rest))
        (by decide) (by decide) (by
          cases h : G.head?.getD none with
          | none => rfl
          | some z => cases z with
            | false => exact (hm h).elim
            | true => rfl)
        (by simp only [action,show ¬(2:Nat)=1 by decide,↓reduceIte,right,List.head?_cons,Option.getD_some,List.tail_cons,hg])
      have h₂ := clean_step p fr tr b 2 3 2 (G,a,some false::(pairs xs++none::none::rest))
        (a::G,some false,pairs xs++none::none::rest)
        (by decide) (by decide) (by cases a with | none => rfl | some z => cases z <;> rfl) rfl
      have hs := sweep p fr tr b (a::xs) G rest
      have h₃ := clean_step p fr tr b 3 9 1
        (none::(blanks (2*(a::xs).length)++G),none,rest)
        (blanks (2*(a::xs).length)++G,none,none::rest) (by decide) (by decide) rfl rfl
      have h₄ := clean_step p fr tr b 9 10 1
        (blanks (2*(a::xs).length)++G,none,none::rest)
        ((blanks (2*(a::xs).length)++G).tail,
          (blanks (2*(a::xs).length)++G).head?.getD none,none::none::rest)
        (by decide) (by decide) rfl rfl
      have ha := anchor_return p fr tr b ((a::xs).length+lg) old L (none::none::rest)
      have hblank : blanks (2*((a::xs).length+lg))++some true::old::L=
          blanks (2*(a::xs).length)++G := by
        simp only [G,exterior,Nat.mul_add,blanks_add,List.append_assoc]
      rw [hblank] at ha
      have h := Executes.next h₁ (Executes.next h₂
        (executes_trans hs (Executes.next h₃ (Executes.next h₄ ha))))
      have hout : blanks (2*((a::xs).length+lg+(rg+1)))++R=
          blanks (2*(a::xs).length)++blanks (2*lg)++none::none::rest := by
        simp only [rest]
        rw [show 2*((a::xs).length+lg+(rg+1))=2*(a::xs).length+2*lg+2+2*rg by omega]
        simp only [blanks_add,List.append_assoc]
        rfl
      convert h using 1
      · simp only [G,reverseCursor,pairs_cons,blanks_two,List.cons_append,List.append_assoc,rest,Nat.add_zero]
      · omega
      · rw [hout]
        simp only [Nat.mul_add,blanks_add,List.append_assoc]

/-- Complete cleanup from the current source marker of `embed c lg rg old L R`:
searches left to the edge of the visited interval, erases all `width c` pairs,
and returns to `exit p b` with `some b` written at the anchor in exact cost
`2 * c.2.1.length + 8 * width c + 2 * lg + 8`. -/
theorem cleans (p : Program) (fr tr : Row) (b : Bool) (c : Config)
    (lg rg : Nat) (old : Symbol) (L R : List Symbol) (hrg : 0<rg) :
    Executes (step (compile p fr tr))
      (cleanup p b,right (embed c lg rg old L R).2)
      (2*c.2.1.length+8*width c+2*lg+8)
      (exit p b,L,some b,some true::(blanks (2*(width c+lg+rg))++R)) := by
  rcases c with ⟨q,l,a,r⟩
  have hs := search_left p fr tr b (a::l) (exterior lg old L) (pairs r++blanks (2*rg)++R)
  have he := from_edge p fr tr b (l.reverse++a::r) lg rg old L R (by simp) hrg
  simp only [List.reverse_cons,pairs_append,pairs_cons,pairs_nil,
    List.append_assoc,List.cons_append,List.nil_append] at hs he
  have h := executes_trans hs he
  convert h using 1
  · simp only [embed,right,reverseCursor,reversePairs_cons,List.cons_append,
      List.head?_cons,Option.getD_some,List.tail_cons,List.append_assoc]
  · simp only [width,List.length_cons,List.length_append,List.length_reverse]
    omega
  · simp only [width,List.length_append,List.length_reverse,List.length_cons]
    congr 5

end PNP.BinaryFramedReturn
