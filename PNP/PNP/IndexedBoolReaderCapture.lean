import PNP.IndexedBoolReaderCore
import PNP.IndexedBoolReaderLayout

/-! Capturing the optional indexed bit uses two distinct paths: exhaustion of
the unary index and exhaustion of the physical Boolean field. -/
namespace PNP.IndexedBoolReaderCapture
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (scan_right)
open PNP.BinaryCounter (executes_trans)

variable (ar fr tr : Row)

/-- Reading the first unshifted symbol retains the answer in finite control,
and returns to the gap without writing the answer over the anchor. -/
theorem read_value (j m : Nat) (u v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (gap 14 j m u v L R) 2
      (gap (base v.head?) j m u v L R) := by
  let l := (u.map some).reverse++none::(ones m++zeros j++none::L)
  have h₁ := forward_step ar fr tr 14 15 2
    (l,none,v.map some++none::R)
    ((none::l),(v.map some++none::R).head?.getD none,(v.map some++none::R).tail)
    (by decide) (by decide) rfl rfl
  have h₂ : step (programWithExits ar fr tr)
      (15,none::l,(v.map some++none::R).head?.getD none,(v.map some++none::R).tail)=
        some (base v.head?,l,none,v.map some++none::R) := by
    cases v with
    | nil => exact forward_step ar fr tr 15 16 1 _ _ (by decide) (by decide) rfl rfl
    | cons b v =>
      cases b
      · exact forward_step ar fr tr 15 28 1 _ _ (by decide) (by decide) rfl rfl
      · exact forward_step ar fr tr 15 40 1 _ _ (by decide) (by decide) rfl rfl
  exact Executes.next h₁ (Executes.next h₂ (Executes.refl _))

/-- A fully marked index scans only the shifted prefix and reads its next cell.
The equality case (index=word length) reads the terminating blank. -/
theorem index_ended (j : Nat) (u v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (checkpoint j 0 u v L R)
      (j+u.length+3) (gap (base v.head?) j 0 u v L R) := by
  let r := u.map some++none::(v.map some++none::R)
  let l := none::(zeros j++none::L)
  have hz := scan_right (programWithExits ar fr tr) 1 (zeros j) (none::L) (none::r)
    (by rw [program_length]; decide) (by
      intro a ha
      have h : a=some false := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_forward ar fr tr 1 _ (by decide)]
      rfl)
  simp only [zeros_reverse,cursor,List.head?_cons,List.tail_cons,Option.getD_some] at hz
  have hd := forward_step ar fr tr 1 14 2 (zeros j++none::L,none,r)
    (l,r.head?.getD none,r.tail) (by decide) (by decide) rfl rfl
  have hu := scan_right (programWithExits ar fr tr) 14 (u.map some) l
    (none::(v.map some++none::R)) (by rw [program_length]; decide) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      rw [lookup_forward ar fr tr 14 _ (by decide)]
      cases b <;> rfl)
  have hr := read_value ar fr tr j 0 u v L R
  have h := executes_trans hz (Executes.next hd (executes_trans hu hr))
  simpa only [checkpoint,gap,ones_zero,zeros_reverse,zeros_length,List.nil_append,
    List.append_nil,cursor,List.head?_cons,List.tail_cons,Option.getD_some,List.length_map,
    r,l,show j+(u.length+2+1)=j+u.length+3 by omega] using h

/-- An unexhausted index encountering the end of the physical field selects
absence; its final unconsumed index cell was never marked. -/
theorem word_ended_at_gap (j m : Nat) (u : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (gap 3 j m u [] L R) 2
      (gap (base none) j m u [] L R) := by
  let l := (u.map some).reverse++none::(ones m++zeros j++none::L)
  have h₁ := forward_step ar fr tr 3 4 2 (l,none,none::R) (none::l,none,R)
    (by decide) (by decide) rfl rfl
  have h₂ := forward_step ar fr tr 4 16 1 (none::l,none,R) (l,none,none::R)
    (by decide) (by decide) rfl rfl
  exact Executes.next h₁ (Executes.next h₂ (Executes.refl _))

end PNP.IndexedBoolReaderCapture
