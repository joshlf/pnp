import PNP.IndexedBoolReaderCapture
import PNP.IndexedBoolReaderConfinementCore

/-!
# Capture-Phase Confinement for the Indexed Boolean Reader

Certifies `Confined` head-position and constant-span bounds for both
optional-value capture paths of `PNP.IndexedBoolReaderCandidate`: when the
unary index reaches zero (`index_ended`) and when the input word ends before
the index is exhausted (`word_ended_at_gap`). Every step inspects at most the
single cell immediately to the right of the movable blank gap.
-/
namespace PNP.IndexedBoolReaderConfinementCapture
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.IndexedBoolReaderConfinementCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryTapeResources (span)

local macro "coordinates" : tactic => `(tactic|
  (dsimp [Bounds,span,cursor,ones,zeros] at *
   all_goals try simp_all
   all_goals omega))

variable (ar fr tr : Row)

/-- Confined two-step probe from `gap 14`: steps right to inspect `v.head?`
(blank, `false`, or `true`) and steps back to the gap in the matching
restoration block `base v.head?` within `[L.length, L.length + j + m + u.length + 3]`. -/
 theorem read_value (j m : Nat) (u v : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+3)
      (gap 14 j m u v L R) 2 (gap (base v.head?) j m u v L R) := by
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
  have s₁ := Confined.one h₁ (lo:=L.length) (hi:=L.length+j+m+u.length+3)
    (by dsimp [l]; coordinates) (by dsimp [l]; coordinates) (by coordinates)
  have s₂ := Confined.one h₂ (lo:=L.length) (hi:=L.length+j+m+u.length+3)
    (by dsimp [l]; coordinates) (by dsimp [l]; coordinates) (by coordinates)
  exact s₁.trans s₂

/-- Confined index-exhausted capture: when `m = 0`, scans across `zeros j` and
`u`, probes `v.head?`, and enters `base v.head?` in `j + u.length + 3` steps
inside `[L.length, L.length + j + u.length + 3]`. -/
 theorem index_ended (j : Nat) (u v : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+u.length+3)
      (checkpoint j 0 u v L R) (j+u.length+3) (gap (base v.head?) j 0 u v L R) := by
  let r := u.map some++none::(v.map some++none::R)
  let l := none::(zeros j++none::L)
  have hz := scan_right (programWithExits ar fr tr) 1 (zeros j) (none::L) (none::r)
    (by rw [program_length]; decide) (by
      intro a ha
      have h : a=some false := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_forward ar fr tr 1 _ (by decide)]
      rfl)
    (lo:=L.length) (hi:=L.length+j+u.length+3)
    (by coordinates) (by coordinates) (by simp)
  simp only [zeros_reverse,cursor,List.head?_cons,List.tail_cons,Option.getD_some] at hz
  have hd := forward_step ar fr tr 1 14 2 (zeros j++none::L,none,r)
    (l,r.head?.getD none,r.tail) (by decide) (by decide) rfl rfl
  have hu := scan_right (programWithExits ar fr tr) 14 (u.map some) l
    (none::(v.map some++none::R)) (by rw [program_length]; decide) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      rw [lookup_forward ar fr tr 14 _ (by decide)]
      cases b <;> rfl)
    (lo:=L.length) (hi:=L.length+j+u.length+3)
    (by dsimp [l]; coordinates) (by dsimp [l]; coordinates) (by simp)
  have hr := read_value ar fr tr j 0 u v L R
  have sd := Confined.one hd (lo:=L.length) (hi:=L.length+j+u.length+3)
    (by coordinates) (by dsimp [l]; coordinates) (by dsimp [l,r]; coordinates)
  have h := hz.trans (sd.trans (hu.trans hr))
  simpa only [checkpoint,gap,ones_zero,zeros_reverse,zeros_length,List.nil_append,
    List.append_nil,cursor,List.head?_cons,List.tail_cons,Option.getD_some,List.length_map,
    r,l,Nat.add_zero,show j+(1+(u.length+2))=j+u.length+3 by omega] using h

/-- Confined word-exhausted capture at `gap 3`: probes the right delimiter blank
when `v = []` and steps back into the absence-restoration block `base none` in
`2` steps within `[L.length, L.length + j + m + u.length + 3]`. -/
 theorem word_ended_at_gap (j m : Nat) (u : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+3)
      (gap 3 j m u [] L R) 2 (gap (base none) j m u [] L R) := by
  let l := (u.map some).reverse++none::(ones m++zeros j++none::L)
  have h₁ := forward_step ar fr tr 3 4 2 (l,none,none::R) (none::l,none,R)
    (by decide) (by decide) rfl rfl
  have h₂ := forward_step ar fr tr 4 16 1 (none::l,none,R) (l,none,none::R)
    (by decide) (by decide) rfl rfl
  have s₁ := Confined.one h₁ (lo:=L.length) (hi:=L.length+j+m+u.length+3)
    (by dsimp [l]; coordinates) (by dsimp [l]; coordinates) (by coordinates)
  have s₂ := Confined.one h₂ (lo:=L.length) (hi:=L.length+j+m+u.length+3)
    (by dsimp [l]; coordinates) (by dsimp [l]; coordinates) (by coordinates)
  exact s₁.trans s₂

end PNP.IndexedBoolReaderConfinementCapture
