import PNP.IndexedBoolReaderCore
import PNP.IndexedBoolReaderLayout
import Mathlib.Tactic.Ring

/-! The three literal restoration blocks reverse the moving-gap invariant,
restoring both fields and the caller anchor with an exact charged count. -/
namespace PNP.IndexedBoolReaderRestore
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor scan_left scan_right)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000

private theorem range (ar fr tr : Row) (o : Option Bool) (i : Nat) (hi : i<12) :
    base o+i<(programWithExits ar fr tr).length := by
  rw [program_length]
  have := base_bound o
  omega

/-- Travel left across the shifted prefix and restored index ones to the last
unrestored marker. Neither exterior list is inspected. -/
theorem seek_marker (ar fr tr : Row) (o : Option Bool) (w : Word)
    (m : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (base o,(w.map some).reverse++none::(ones m++some false::l),none,r)
      (w.length+m+2)
      (base o+2,l,some false,ones m++none::(w.map some++none::r)) := by
  have h₀ : step (programWithExits ar fr tr)
      (base o,(w.map some).reverse++none::(ones m++some false::l),none,r)=
      some (reverseCursor (base o+1)
        ((w.map some).reverse++none::(ones m++some false::l)) (none::r)) := by
    change step _ (base o+0,_,_,_)=some _
    exact restore_step ar fr tr o 0 1 1 _ _ (by decide) (by decide) rfl rfl
  have h₁ := scan_left (programWithExits ar fr tr) (base o+1)
    (w.map some).reverse (none::(ones m++some false::l)) (none::r)
    (range ar fr tr o 1 (by decide)) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      rw [lookup_restore ar fr tr o 1 (some b) (by decide)]
      cases b <;> rfl)
  simp only [reverseCursor,List.tail_cons,List.head?_cons,Option.getD_some,
    List.reverse_reverse,List.length_reverse,List.length_map] at h₁
  have h₂ : step (programWithExits ar fr tr)
      (base o+1,ones m++some false::l,none,w.map some++none::r)=
      some (reverseCursor (base o+2) (ones m++some false::l)
        (none::(w.map some++none::r))) :=
    restore_step ar fr tr o 1 2 1 _ _ (by decide) (by decide) rfl rfl
  have h₃ := scan_left (programWithExits ar fr tr) (base o+2)
    (ones m) (some false::l) (none::(w.map some++none::r))
    (range ar fr tr o 2 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 2 (some true) (by decide)]
      rfl)
  simp only [ones,List.reverse_replicate,List.length_replicate,reverseCursor,
    List.tail_cons,List.head?_cons,Option.getD_some] at h₃
  convert Executes.next h₀ (executes_trans h₁ (Executes.next h₂ h₃)) using 1
  rfl

/-- Restore the selected zero to one and return across the preserved prefix. -/
theorem reset_marker (ar fr tr : Row) (o : Option Bool) (w : Word)
    (m : Nat) (l r : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (base o+2,l,some false,ones m++none::(w.map some++none::r))
      (m+w.length+3)
      (base o+5,(w.map some).reverse++none::(ones (m+1)++l),none,r) := by
  have h₀ : step (programWithExits ar fr tr)
      (base o+2,l,some false,ones m++none::(w.map some++none::r))=
      some (base o+3,l,some true,ones m++none::(w.map some++none::r)) :=
    restore_step ar fr tr o 2 3 5 _ _ (by decide) (by decide) rfl rfl
  have h₁ : step (programWithExits ar fr tr)
      (base o+3,l,some true,ones m++none::(w.map some++none::r))=
      some (cursor (base o+4) (some true::l) (ones m++none::(w.map some++none::r))) :=
    restore_step ar fr tr o 3 4 2 _ _ (by decide) (by decide) rfl rfl
  have h₂ := scan_right (programWithExits ar fr tr) (base o+4)
    (ones m) (some true::l) (none::(w.map some++none::r))
    (range ar fr tr o 4 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 4 (some true) (by decide)]
      rfl)
  have hr : (ones m).reverse++some true::l=ones (m+1)++l := by
    simp [ones,List.replicate_succ',List.append_assoc]
  simp only [cursor,List.head?_cons,Option.getD_some,List.tail_cons] at h₂
  rw [hr] at h₂
  simp only [ones,List.length_replicate] at h₂
  have h₃ : step (programWithExits ar fr tr)
      (base o+4,ones (m+1)++l,none,w.map some++none::r)=
      some (cursor (base o+5) (none::(ones (m+1)++l)) (w.map some++none::r)) :=
    restore_step ar fr tr o 4 5 2 _ _ (by decide) (by decide) rfl rfl
  have h₄ := scan_right (programWithExits ar fr tr) (base o+5)
    (w.map some) (none::(ones (m+1)++l)) (none::r)
    (range ar fr tr o 5 (by decide)) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      rw [lookup_restore ar fr tr o 5 (some b) (by decide)]
      cases b <;> rfl)
  simp only [cursor,List.head?_cons,Option.getD_some,List.tail_cons,List.length_map] at h₄
  convert Executes.next h₀ (Executes.next h₁ (executes_trans h₂ (Executes.next h₃ h₄))) using 1

/-- The last shifted bit is physically copied right and its old cell cleared. -/
theorem undo_shift (ar fr tr : Row) (o : Option Bool) (b : Bool) (l r : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (base o+5,some b::l,none,r) 5 (base o,l,none,some b::r) := by
  have h₀ : step (programWithExits ar fr tr) (base o+5,some b::l,none,r)=
      some (base o+6,l,some b,none::r) :=
    restore_step ar fr tr o 5 6 1 _ _ (by decide) (by decide) rfl rfl
  have h₁ : step (programWithExits ar fr tr) (base o+6,l,some b,none::r)=
      some (base o+(if b then 8 else 7),some b::l,none,r) := by
    cases b <;> exact restore_step ar fr tr o 6 _ 2 _ _ (by decide) (by decide) rfl rfl
  have h₂ : step (programWithExits ar fr tr)
      (base o+(if b then 8 else 7),some b::l,none,r)=
      some (base o+9,some b::l,some b,r) := by
    cases b <;> exact restore_step ar fr tr o _ 9 _ _ _ (by decide) (by decide) rfl rfl
  have h₃ : step (programWithExits ar fr tr) (base o+9,some b::l,some b,r)=
      some (base o+10,l,some b,some b::r) := by
    apply restore_step ar fr tr o 9 10 1 _ _ (by decide) (by decide)
    · cases b <;> rfl
    · rfl
  have h₄ : step (programWithExits ar fr tr) (base o+10,l,some b,some b::r)=
      some (base o,l,none,some b::r) := by
    simpa only [Nat.add_zero] using restore_step ar fr tr o 10 0 3
      (l,some b,some b::r) (l,none,some b::r) (by decide) (by decide)
      (by cases b <;> rfl) rfl
  exact Executes.next h₀ (Executes.next h₁ (Executes.next h₂
    (Executes.next h₃ (Executes.next h₄ (Executes.refl _)))))

/-- One reverse iteration restores one index cell and one physical word bit. -/
theorem one (ar fr tr : Row) (o : Option Bool) (j m : Nat)
    (u v : Word) (b : Bool) (L R : List Symbol) (hu : u.length=j) :
    Executes (step (programWithExits ar fr tr))
      (gap (base o) (j+1) m (u++[b]) v L R) (2*(j+1+m)+10)
      (gap (base o) j (m+1) u (b::v) L R) := by
  have h₁ := seek_marker ar fr tr o (u++[b]) m (zeros j++none::L) (v.map some++none::R)
  have h₂ := reset_marker ar fr tr o (u++[b]) m (zeros j++none::L) (v.map some++none::R)
  have h₃ := undo_shift ar fr tr o b
    ((u.map some).reverse++none::(ones (m+1)++zeros j++none::L)) (v.map some++none::R)
  simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.append_assoc] at h₁ h₂
  simp only [List.append_assoc] at h₃
  have h := executes_trans h₁ (executes_trans h₂ h₃)
  convert h using 1
  · simp [gap,zeros,List.replicate_succ,List.append_assoc]
  · simp only [List.length_append,List.length_singleton,hu]
    omega
  · simp [gap,List.append_assoc]

/-- When no index markers remain, scan the restored index and write the anchor
blank before entering the caller-owned result port. -/
theorem finish (ar fr tr : Row) (o : Option Bool) (m : Nat)
    (v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (gap (base o) 0 m [] v L R) (m+3)
      (IndexedBoolReaderCandidate.exit o,tapeData m v L R) := by
  let r := v.map some++none::R
  have h₀ : step (programWithExits ar fr tr)
      (base o,none::(ones m++none::L),none,r)=
      some (base o+1,ones m++none::L,none,none::r) := by
    change step _ (base o+0,_,_,_)=some _
    exact restore_step ar fr tr o 0 1 1 _ _ (by decide) (by decide) rfl rfl
  have h₁ : step (programWithExits ar fr tr)
      (base o+1,ones m++none::L,none,none::r)=
      some (reverseCursor (base o+2) (ones m++none::L) (none::none::r)) :=
    restore_step ar fr tr o 1 2 1 _ _ (by decide) (by decide) rfl rfl
  have h₂ := scan_left (programWithExits ar fr tr) (base o+2)
    (ones m) (none::L) (none::none::r)
    (range ar fr tr o 2 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 2 (some true) (by decide)]
      rfl)
  simp only [ones,List.length_replicate,List.reverse_replicate,reverseCursor,
    List.tail_cons,List.head?_cons,Option.getD_some] at h₂
  have h₃ : step (programWithExits ar fr tr)
      (base o+2,L,none,ones m++none::none::r)=
      some (base o+11,L,none,ones m++none::none::r) :=
    restore_step ar fr tr o 2 11 3 _ _ (by decide) (by decide) rfl rfl
  have h := Executes.next h₀ (Executes.next h₁
    (executes_trans h₂ (Executes.next h₃ (Executes.refl _))))
  simpa [gap,zeros,ones,tapeData,exit_eq,r,List.append_assoc,Nat.add_assoc] using h

/-- Reverse the entire shifted prefix. Every restored bit and index marker is
accounted for; neither the unvisited suffix nor either exterior is scanned. -/
theorem restores_word (ar fr tr : Row) (o : Option Bool) (u : Word)
    (m : Nat) (v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (gap (base o) u.length m u v L R)
      (u.length*(2*(u.length+m)+10)+(u.length+m)+3)
      (IndexedBoolReaderCandidate.exit o,tapeData (u.length+m) (u++v) L R) := by
  induction u using List.reverseRecOn generalizing m v with
  | nil => simpa using finish ar fr tr o m v L R
  | append_singleton u b ih =>
    have h₁ := one ar fr tr o u.length m u v b L R rfl
    have h₂ := ih (m+1) (b::v)
    have h := executes_trans h₁ h₂
    convert h using 1
    · simp
    · simp only [List.length_append,List.length_singleton]
      ring
    · simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Parameterized form of full restoration, for the forward checkpoint API. -/
theorem restores (ar fr tr : Row) (o : Option Bool) (j m : Nat)
    (u v : Word) (L R : List Symbol) (hu : u.length=j) :
    Executes (step (programWithExits ar fr tr))
      (gap (base o) j m u v L R) (j*(2*(j+m)+10)+(j+m)+3)
      (IndexedBoolReaderCandidate.exit o,tapeData (j+m) (u++v) L R) := by
  simpa only [hu] using restores_word ar fr tr o u m v L R

end PNP.IndexedBoolReaderRestore
