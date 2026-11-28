import PNP.FramedCallTableFacts
import PNP.FramedCallLayout

/-!
# Framed-Call Cleanup Primitives (`PNP.BinaryFramedCleanup`)

This module verifies the three core phases of the 13-row `cleanupRows` gadget
for each Boolean output branch `b` in `FramedCallCandidate.compile`:

1. `search_left`: steps leftward across each marked `(data, some false)` pair
   in `2 * xs.length` steps to reach the unmarked cell immediately left of the
   visited interval.
2. `erase_cell` and `sweep`: erases every contiguous marked data/marker pair in
   a rightward pass (`6` steps per pair, `6 * xs.length` total).
3. `anchor_return`: crosses `n` blank pairs leftward until finding the unique
   `some true` caller anchor, then steps left onto `old` and writes `some b`,
   entering `exit p b` in `2 * n + 2` steps.
-/
namespace PNP.BinaryFramedCleanup
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate PNP.FramedCallLayout
open PNP.FramedCallTableFacts
open PNP.BinaryMovingPacketFuelCore (reverseCursor step_instruction)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

/-- Single-step lemma inside the 13-row cleanup block `cleanup p b + i`
(`i, j < 13`). -/
 theorem clean_step (p : Program) (fr tr : Row) (b : Bool) (i j op : Nat)
    (t t' : TapeData) (hi : i<13) (hj : j<13)
    (hl : lookup (cleanupRows p b (if b then tr else fr)) i t.2.1=some (cleanup p b+j,op))
    (ha : action op t=some t') :
    step (compile p fr tr) (cleanup p b+i,t)=some (cleanup p b+j,t') :=
  step_instruction _ _ _ _ _ _ ((lookup_cleanup p fr tr b i _ hi).trans hl)
    (cleanup_lt p fr tr b j hj) ha

/-- Scans leftward across `xs.length` marked `(data, some false)` pairs in
`2 * xs.length` steps, stopping at the cell preceding the leftmost pair. -/
theorem search_left (p : Program) (fr tr : Row) (b : Bool) (xs L R : List Symbol) :
    Executes (step (compile p fr tr))
      (reverseCursor (cleanup p b) (reversePairs xs++L) R) (2*xs.length)
      (reverseCursor (cleanup p b) L (pairs xs.reverse++R)) := by
  induction xs generalizing R with
  | nil => simp only [reversePairs_nil,List.nil_append,List.length_nil,Nat.mul_zero,
      List.reverse_nil,pairs_nil]; exact Executes.refl _
  | cons a xs ih =>
    have h₁ := clean_step p fr tr b 0 1 1
      (a::(reversePairs xs++L),some false,R)
      (reversePairs xs++L,a,some false::R) (by decide) (by decide) rfl rfl
    have h₂ := clean_step p fr tr b 1 0 1
      (reversePairs xs++L,a,some false::R)
      ((reversePairs xs++L).tail,(reversePairs xs++L).head?.getD none,a::some false::R)
      (by decide) (by decide) (by cases a with | none => rfl | some z => cases z <;> rfl) rfl
    have h := Executes.next h₁ (Executes.next h₂ (ih (a::some false::R)))
    rw [show 2*xs.length+1+1=2*(xs.length+1) by omega] at h
    simpa [reverseCursor,List.reverse_cons,List.append_assoc] using h

/-- Erases one marked `(a, some false)` pair to `(none, none)` and advances
rightward onto the next marker in `6` steps. -/
theorem erase_cell (p : Program) (fr tr : Row) (b : Bool) (a : Symbol) (L R : List Symbol) :
    Executes (step (compile p fr tr)) (cleanup p b+3,a::L,some false,R) 6
      (cleanup p b+3,R.head?.getD none::none::none::L,
        R.tail.head?.getD none,R.tail.tail) := by
  have h₁ := clean_step p fr tr b 3 4 3 (a::L,some false,R) (a::L,none,R)
    (by decide) (by decide) rfl rfl
  have h₂ := clean_step p fr tr b 4 5 1 (a::L,none,R) (L,a,none::R)
    (by decide) (by decide) rfl rfl
  have h₃ := clean_step p fr tr b 5 6 3 (L,a,none::R) (L,none,none::R)
    (by decide) (by decide) (by cases a with | none => rfl | some z => cases z <;> rfl) rfl
  have h₄ := clean_step p fr tr b 6 7 2 (L,none,none::R) (none::L,none,R)
    (by decide) (by decide) rfl rfl
  have h₅ := clean_step p fr tr b 7 8 2 (none::L,none,R)
    (none::none::L,R.head?.getD none,R.tail) (by decide) (by decide) rfl rfl
  have h₆ := clean_step p fr tr b 8 3 2 (none::none::L,R.head?.getD none,R.tail)
    (R.head?.getD none::none::none::L,R.tail.head?.getD none,R.tail.tail)
    (by decide) (by decide) (by cases R.head?.getD none with | none => rfl | some z => cases z <;> rfl) rfl
  exact Executes.next h₁ (Executes.next h₂ (Executes.next h₃
    (Executes.next h₄ (Executes.next h₅ (Executes.next h₆ (Executes.refl _))))))

/-- Loop-invariant configuration of the rightward erasure sweep: positioned on
the `some false` marker of the next remaining data cell in `xs`, or on the
guard blank `(none, none)` when `xs = []`. -/
def sweeping (q : Nat) (L xs R : List Symbol) : Config :=
  match xs with
  | [] => (q,none::L,none,R)
  | a::xs => (q,a::L,some false,pairs xs++none::none::R)

/-- Iterates `erase_cell` across the entire contiguous marked interval `xs`,
replacing all `2 * xs.length` cells with blanks in `6 * xs.length` steps. -/
theorem sweep (p : Program) (fr tr : Row) (b : Bool) (xs L R : List Symbol) :
    Executes (step (compile p fr tr)) (sweeping (cleanup p b+3) L xs R)
      (6*xs.length) (cleanup p b+3,none::(blanks (2*xs.length)++L),none,R) := by
  induction xs generalizing L with
  | nil => exact Executes.refl _
  | cons a xs ih =>
    have hc := erase_cell p fr tr b a L (pairs xs++none::none::R)
    have hh := ih (none::none::L)
    have he : (cleanup p b+3,(pairs xs++none::none::R).head?.getD none::none::none::L,
        (pairs xs++none::none::R).tail.head?.getD none,(pairs xs++none::none::R).tail.tail)=
        sweeping (cleanup p b+3) (none::none::L) xs R := by cases xs <;> rfl
    rw [he] at hc
    have h := executes_trans hc hh
    have hpad : blanks (2*(xs.length+1))++L=blanks (2*xs.length)++none::none::L := by
      rw [show 2*(xs.length+1)=2*xs.length+2 by omega,blanks_add,List.append_assoc]
      rfl
    simpa only [sweeping,List.length_cons,hpad,
      show 6*(xs.length+1)=6+6*xs.length by omega] using h

/-- Crosses `n` blank pairs leftward back to the `some true` caller anchor,
steps left onto the result cell `old`, writes `some b`, and enters `exit p b`
in `2 * n + 2` steps. -/
theorem anchor_return (p : Program) (fr tr : Row) (b : Bool) (n : Nat)
    (old : Symbol) (L R : List Symbol) :
    Executes (step (compile p fr tr))
      (reverseCursor (cleanup p b+10) (blanks (2*n)++some true::old::L) R)
      (2*n+2) (exit p b,L,some b,some true::(blanks (2*n)++R)) := by
  induction n generalizing R with
  | zero =>
    have h₁ := clean_step p fr tr b 10 11 1 (old::L,some true,R) (L,old,some true::R)
      (by decide) (by decide) rfl rfl
    have h₂ := clean_step p fr tr b 11 12 (if b then 5 else 4)
      (L,old,some true::R) (L,some b,some true::R)
      (by decide) (by decide) (by cases old with | none => rfl | some z => cases z <;> rfl)
      (by cases b <;> rfl)
    exact Executes.next h₁ (Executes.next h₂ (Executes.refl _))
  | succ n ih =>
    have h₁ := clean_step p fr tr b 10 9 1
      (none::(blanks (2*n)++some true::old::L),none,R)
      (blanks (2*n)++some true::old::L,none,none::R) (by decide) (by decide) rfl rfl
    have h₂ := clean_step p fr tr b 9 10 1
      (blanks (2*n)++some true::old::L,none,none::R)
      ((blanks (2*n)++some true::old::L).tail,
        (blanks (2*n)++some true::old::L).head?.getD none,none::none::R)
      (by decide) (by decide) rfl rfl
    have h := Executes.next h₁ (Executes.next h₂ (ih (none::none::R)))
    have hpad : blanks (2*(n+1))++R=blanks (2*n)++none::none::R := by
      rw [show 2*(n+1)=2*n+2 by omega,blanks_add,List.append_assoc]
      rfl
    simpa only [hpad,blanks_two,reverseCursor,List.cons_append,List.tail_cons,
      List.head?_cons,Option.getD_some,blanks_cons,show 2*(n+1)+2=2*n+2+1+1 by omega] using h

end PNP.BinaryFramedCleanup
