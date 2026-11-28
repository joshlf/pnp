import PNP.IndexedBoolReaderCore
import PNP.BinaryTapeResources

/-!
# Trace Confinement Core for the Indexed Boolean Reader

Defines the `Confined` trace judgment certifying that every intermediate
configuration along a physical `BinaryMachine.step` trace keeps the left-tape
length within `[lo, hi]` and preserves the exact represented tape `span`.

## Scope and modeling boundaries
- Keeping `span c'.2 = span c.2` at every step guarantees that the head never
  walks past either end of the explicit finite zipper to trigger default-blank
  extension.
- Because `BinaryMachine.step` is deterministic, `Confined.prefix_bounds`
  transfers the certified interval and span invariants to every prefix of an
  actual `Executes` trace.
-/
namespace PNP.IndexedBoolReaderConfinementCore
open PNP.BinaryMachine PNP.ClockedSearch
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.BinaryTapeResources (span)

/-- Predicate stating that configuration `c` keeps its left-tape zipper length
within the closed interval `[lo, hi]`. -/
def Bounds (lo hi : Nat) (c : Config) : Prop :=
  lo ≤ c.2.1.length ∧ c.2.1.length ≤ hi

/-- Inductive witness that `p` steps from `c` to `d` in `t` transitions while
maintaining `Bounds lo hi` and constant represented tape `span` at every
intermediate configuration. -/
inductive Confined (p : Program) (lo hi : Nat) : Config → Nat → Config → Prop where
  | refl (c : Config) (hc : Bounds lo hi c) : Confined p lo hi c 0 c
  | next {c c' d : Config} {t : Nat} (hc : Bounds lo hi c)
      (hs : step p c = some c') (he : span c'.2 = span c.2)
      (rest : Confined p lo hi c' t d) : Confined p lo hi c (t+1) d

namespace Confined
variable {p : Program} {lo hi lo' hi' : Nat} {c d e : Config} {t u : Nat}

/-- Forgets the confinement bounds to recover the underlying `Executes` trace. -/
theorem executes (h : Confined p lo hi c t d) : Executes (step p) c t d := by
  induction h with
  | refl c _ => exact Executes.refl c
  | next _ hs _ _ ih => exact Executes.next hs ih

/-- Extracts the head-position bounds at the starting configuration `c`. -/
theorem start (h : Confined p lo hi c t d) : Bounds lo hi c := by
  cases h <;> assumption

/-- Extracts the head-position bounds at the final configuration `d`. -/
theorem finish (h : Confined p lo hi c t d) : Bounds lo hi d := by
  induction h with
  | refl _ hc => exact hc
  | next _ _ _ _ ih => exact ih

/-- The final configuration `d` has the exact same represented tape `span` as
the starting configuration `c`. -/
theorem span_eq (h : Confined p lo hi c t d) : span d.2 = span c.2 := by
  induction h with
  | refl => rfl
  | next _ _ he _ ih => exact ih.trans he

/-- Lifts a single span-preserving step between in-bounds configurations into a
`1`-step `Confined` trace. -/
theorem one (hs : step p c=some d) (hc : Bounds lo hi c) (hd : Bounds lo hi d)
    (he : span d.2=span c.2) : Confined p lo hi c 1 d :=
  .next hc hs he (.refl d hd)

/-- Concatenates two adjacent `Confined` traces sharing the same interval
`[lo, hi]`. -/
theorem trans (h : Confined p lo hi c t d) (h' : Confined p lo hi d u e) :
    Confined p lo hi c (t+u) e := by
  induction h with
  | refl => simpa using h'
  | next hc hs he _ ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Confined.next hc hs he (ih h'))

/-- Widens the confinement interval from `[lo, hi]` to any enclosing `[lo', hi']`. -/
theorem mono (h : Confined p lo hi c t d) (hl : lo'≤lo) (hh : hi≤hi') :
    Confined p lo' hi' c t d := by
  induction h with
  | refl c hc => exact .refl c ⟨hl.trans hc.1,hc.2.trans hh⟩
  | next hc hs he _ ih => exact .next ⟨hl.trans hc.1,hc.2.trans hh⟩ hs he ih

/-- Every actual `k`-step prefix (`k ≤ t`) of `Executes (step p) c k v` obeys
`Bounds lo hi v` and preserves `span c.2`, by determinism of `step p`. -/
theorem prefix_bounds (h : Confined p lo hi c t d) {k : Nat} {v : Config}
    (hk : k≤t) (hv : Executes (step p) c k v) :
    Bounds lo hi v ∧ span v.2=span c.2 := by
  induction hv generalizing t with
  | refl => exact ⟨h.start,rfl⟩
  | @next c c' v k hs _ ih =>
    cases h with
    | refl => omega
    | next hc hs' he hr =>
      have hcc : c'= _ := Option.some.inj (hs.symm.trans hs')
      subst c'
      obtain ⟨hb,he'⟩ := ih hr (by omega)
      exact ⟨hb,he'.trans he⟩
end Confined

/-- Confined read-only rightward scan across `xs` when a nonempty suffix `r`
remains to the right so `span` stays constant throughout. -/
theorem scan_right (p : Program) (q : Nat) (xs l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ a∈xs,lookup p q a=some (q,2))
    {lo hi : Nat} (hlo : lo≤l.length) (hhi : l.length+xs.length≤hi)
    (hr : r≠[]) : Confined p lo hi (cursor q l (xs++r)) xs.length
      (cursor q (xs.reverse++l) r) := by
  induction xs generalizing l with
  | nil => apply Confined.refl; simpa [Bounds,cursor] using And.intro hlo hhi
  | cons a xs ih =>
    have hs := PNP.BinaryUnaryRecord.right_step p q a l (xs++r) hq (hrows a (by simp))
    have ht := ih (a::l) (fun b hb => hrows b (by simp [hb])) (by simpa using hlo.trans (Nat.le_succ _)) (by simp_all only [List.length_cons]; omega)
    have he : span (cursor q (a::l) (xs++r)).2 = span (cursor q l ((a::xs)++r)).2 := by
      cases r with
      | nil => contradiction
      | cons b r => simp [span,cursor,List.length_tail]; omega
    have hc : Bounds lo hi (cursor q l ((a::xs)++r)) := by simp only [Bounds,cursor]; omega
    simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using Confined.next hc hs he ht

/-- Confined read-only leftward scan across reversed prefix `xs` when a nonempty
context `l` remains to the left so `span` stays constant throughout. -/
theorem scan_left (p : Program) (q : Nat) (xs l r : List Symbol)
    (hq : q<p.length) (hrows : ∀ a∈xs,lookup p q a=some (q,1))
    {lo hi : Nat} (hlo : lo≤l.length-1) (hhi : xs.length+l.length-1≤hi)
    (hl : l≠[]) : Confined p lo hi (reverseCursor q (xs++l) r) xs.length
      (reverseCursor q l (xs.reverse++r)) := by
  induction xs generalizing r with
  | nil => apply Confined.refl; simpa [Bounds,reverseCursor,List.length_tail] using And.intro hlo hhi
  | cons a xs ih =>
    have hs : step p (reverseCursor q ((a::xs)++l) r)=
        some (reverseCursor q (xs++l) (a::r)) := by
      apply PNP.BinaryMovingPacketFuelCore.step_instruction p q q 1 _ _ (hrows a (by simp)) hq
      rfl
    have ht := ih (a::r) (fun b hb => hrows b (by simp [hb])) (by simp_all only [List.length_cons]; omega)
    have he : span (reverseCursor q (xs++l) (a::r)).2 =
        span (reverseCursor q ((a::xs)++l) r).2 := by
      cases l with
      | nil => contradiction
      | cons b l => simp [span,reverseCursor,List.length_tail]; omega
    have hc : Bounds lo hi (reverseCursor q ((a::xs)++l) r) := by
      simp only [List.length_cons] at hhi
      simp only [Bounds,reverseCursor,List.length_tail,List.length_append,List.length_cons]
      omega
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append] using Confined.next hc hs he ht
end PNP.IndexedBoolReaderConfinementCore
