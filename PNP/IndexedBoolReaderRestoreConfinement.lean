import PNP.IndexedBoolReaderRestore
import PNP.IndexedBoolReaderConfinementCore

/-!
# Restoration-Phase Confinement for the Indexed Boolean Reader

Certifies `Confined` head-position and constant-span bounds for the entire
restoration phase (`restores_word`, `restores`) of
`PNP.IndexedBoolReaderCandidate`, showing that unshifting the prefix `u` and
resetting every marked index cell back to `some true` never moves outside
`[L.length, L.length + (j + m) + j + 2]`.
-/
namespace PNP.IndexedBoolReaderRestoreConfinement
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderCore PNP.IndexedBoolReaderLayout
open PNP.IndexedBoolReaderConfinementCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.BinaryTapeResources (span)
set_option maxHeartbeats 3000000

local macro "coordinates" : tactic => `(tactic|
  (dsimp [Bounds,span,cursor,reverseCursor,ones,zeros] at *
   all_goals try simp_all
   all_goals omega))

private theorem range (ar fr tr : Row) (o : Option Bool) (i : Nat) (hi : i<12) :
    base o+i<(programWithExits ar fr tr).length := by
  rw [program_length]
  have := base_bound o
  omega

/-- Confined leftward scan from `base o` at the movable gap back across `w` and
`ones m` to locate the rightmost `some false` index marker in `w.length + m + 2`
steps. -/
 theorem seek_marker (ar fr tr : Row) (o : Option Bool) (w : Word)
    (m : Nat) (l r : List Symbol) (lo hi : Nat)
    (hlo : lo≤l.length) (hhi : l.length+m+w.length+2≤hi) :
    Confined (programWithExits ar fr tr) lo hi
      (base o,(w.map some).reverse++none::(ones m++some false::l),none,r)
      (w.length+m+2)
      (base o+2,l,some false,ones m++none::(w.map some++none::r)) := by
  have h₀ : step (programWithExits ar fr tr)
      (base o,(w.map some).reverse++none::(ones m++some false::l),none,r)=
      some (reverseCursor (base o+1)
        ((w.map some).reverse++none::(ones m++some false::l)) (none::r)) := by
    change step _ (base o+0,_,_,_)=some _
    exact restore_step ar fr tr o 0 1 1 _ _ (by decide) (by decide) rfl rfl
  have h₁ := IndexedBoolReaderConfinementCore.scan_left (programWithExits ar fr tr) (base o+1)
    (w.map some).reverse (none::(ones m++some false::l)) (none::r)
    (range ar fr tr o 1 (by decide)) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      rw [lookup_restore ar fr tr o 1 (some b) (by decide)]
      cases b <;> rfl)
    (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by simp)
  simp only [reverseCursor,List.tail_cons,List.head?_cons,Option.getD_some,
    List.reverse_reverse,List.length_reverse,List.length_map] at h₁
  have h₂ : step (programWithExits ar fr tr)
      (base o+1,ones m++some false::l,none,w.map some++none::r)=
      some (reverseCursor (base o+2) (ones m++some false::l)
        (none::(w.map some++none::r))) :=
    restore_step ar fr tr o 1 2 1 _ _ (by decide) (by decide) rfl rfl
  have h₃ := IndexedBoolReaderConfinementCore.scan_left (programWithExits ar fr tr) (base o+2)
    (ones m) (some false::l) (none::(w.map some++none::r))
    (range ar fr tr o 2 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 2 (some true) (by decide)]
      rfl)
    (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by simp)
  simp only [ones,List.reverse_replicate,List.length_replicate,reverseCursor,
    List.tail_cons,List.head?_cons,Option.getD_some] at h₃
  have s₀ := Confined.one h₀ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₂ := Confined.one h₂ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  convert s₀.trans (h₁.trans (s₂.trans h₃)) using 1
  · omega
  · rfl

/-- Confined marker reset: overwrites the located `some false` marker back to
`some true` and scans right back to the movable gap in state `base o + 5` in
`m + w.length + 3` steps. -/
 theorem reset_marker (ar fr tr : Row) (o : Option Bool) (w : Word)
    (m : Nat) (l r : List Symbol) (lo hi : Nat)
    (hlo : lo≤l.length) (hhi : l.length+m+w.length+2≤hi) :
    Confined (programWithExits ar fr tr) lo hi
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
  have h₂ := IndexedBoolReaderConfinementCore.scan_right (programWithExits ar fr tr) (base o+4)
    (ones m) (some true::l) (none::(w.map some++none::r))
    (range ar fr tr o 4 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 4 (some true) (by decide)]
      rfl)
    (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by simp)
  have hr : (ones m).reverse++some true::l=ones (m+1)++l := by
    simp [ones,List.replicate_succ',List.append_assoc]
  simp only [cursor,List.head?_cons,Option.getD_some,List.tail_cons] at h₂
  rw [hr] at h₂
  simp only [ones,List.length_replicate] at h₂
  have h₃ : step (programWithExits ar fr tr)
      (base o+4,ones (m+1)++l,none,w.map some++none::r)=
      some (cursor (base o+5) (none::(ones (m+1)++l)) (w.map some++none::r)) :=
    restore_step ar fr tr o 4 5 2 _ _ (by decide) (by decide) rfl rfl
  have h₄ := IndexedBoolReaderConfinementCore.scan_right (programWithExits ar fr tr) (base o+5)
    (w.map some) (none::(ones (m+1)++l)) (none::r)
    (range ar fr tr o 5 (by decide)) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      rw [lookup_restore ar fr tr o 5 (some b) (by decide)]
      cases b <;> rfl)
    (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by simp)
  simp only [cursor,List.head?_cons,Option.getD_some,List.tail_cons,List.length_map] at h₄
  have s₀ := Confined.one h₀ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₁ := Confined.one h₁ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₃ := Confined.one h₃ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  convert s₀.trans (s₁.trans (h₂.trans (s₃.trans h₄))) using 1
  omega

/-- Confined five-step unshift: moves the bit `b` immediately left of the gap
back to the right of the gap and returns to `base o`. -/
 theorem undo_shift (ar fr tr : Row) (o : Option Bool) (b : Bool) (l r : List Symbol)
    (lo hi : Nat) (hlo : lo≤l.length) (hhi : l.length+1≤hi) :
    Confined (programWithExits ar fr tr) lo hi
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
  have s₀ := Confined.one h₀ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₁ := Confined.one h₁ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₂ := Confined.one h₂ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₃ := Confined.one h₃ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₄ := Confined.one h₄ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  exact s₀.trans (s₁.trans (s₂.trans (s₃.trans s₄)))

/-- One confined restoration iteration (`seek_marker` + `reset_marker` +
`undo_shift`): restores one index marker and unshifts one bit `b` in
`2 * (j + 1 + m) + 10` steps. -/
 theorem one (ar fr tr : Row) (o : Option Bool) (j m : Nat)
    (u v : Word) (b : Bool) (L R : List Symbol) (hu : u.length=j)
    (lo hi : Nat) (hlo : lo≤L.length) (hhi : L.length+(j+1+m)+(j+1)+2≤hi) :
    Confined (programWithExits ar fr tr) lo hi
      (gap (base o) (j+1) m (u++[b]) v L R) (2*(j+1+m)+10)
      (gap (base o) j (m+1) u (b::v) L R) := by
  have h₁ := seek_marker ar fr tr o (u++[b]) m (zeros j++none::L) (v.map some++none::R)
    lo hi (by coordinates) (by coordinates)
  have h₂ := reset_marker ar fr tr o (u++[b]) m (zeros j++none::L) (v.map some++none::R)
    lo hi (by coordinates) (by coordinates)
  have h₃ := undo_shift ar fr tr o b
    ((u.map some).reverse++none::(ones (m+1)++zeros j++none::L)) (v.map some++none::R)
    lo hi (by coordinates) (by coordinates)
  simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.append_assoc] at h₁ h₂
  simp only [List.append_assoc] at h₃
  have h := h₁.trans (h₂.trans h₃)
  convert h using 1
  · simp [gap,zeros,List.replicate_succ,List.append_assoc]
  · simp only [List.length_append,List.length_singleton,hu]
    omega
  · simp [gap,List.append_assoc]

/-- Final confined restoration pass once all markers are reset (`j = 0`): scans
left across `ones m` back to the caller anchor blank and enters `exit o` in
`m + 3` steps. -/
 theorem finish (ar fr tr : Row) (o : Option Bool) (m : Nat)
    (v : Word) (L R : List Symbol) (lo hi : Nat)
    (hlo : lo≤L.length) (hhi : L.length+m+2≤hi) :
    Confined (programWithExits ar fr tr) lo hi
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
  have h₂ := IndexedBoolReaderConfinementCore.scan_left (programWithExits ar fr tr) (base o+2)
    (ones m) (none::L) (none::none::r)
    (range ar fr tr o 2 (by decide)) (by
      intro a ha
      have he : a=some true := (List.mem_replicate.mp ha).2
      subst a
      rw [lookup_restore ar fr tr o 2 (some true) (by decide)]
      rfl)
    (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by simp)
  simp only [ones,List.length_replicate,List.reverse_replicate,reverseCursor,
    List.tail_cons,List.head?_cons,Option.getD_some] at h₂
  have h₃ : step (programWithExits ar fr tr)
      (base o+2,L,none,ones m++none::none::r)=
      some (base o+11,L,none,ones m++none::none::r) :=
    restore_step ar fr tr o 2 11 3 _ _ (by decide) (by decide) rfl rfl
  have s₀ := Confined.one h₀ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₁ := Confined.one h₁ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have s₃ := Confined.one h₃ (lo:=lo) (hi:=hi) (by coordinates) (by coordinates) (by coordinates)
  have h := s₀.trans (s₁.trans (h₂.trans s₃))
  convert h using 1
  · simp [gap,zeros,ones,r]
  · omega
  · simp [tapeData,exit_eq,r,ones,List.append_assoc]

/-- Inductive confined restoration over `u`: unshifts all `u.length` bits,
restores `tapeData (u.length + m) (u ++ v) L R`, and arrives at `exit o` inside
`[lo, hi]` with constant span. -/
theorem restores_word (ar fr tr : Row) (o : Option Bool) (u : Word)
    (m : Nat) (v : Word) (L R : List Symbol) (lo hi : Nat)
    (hlo : lo≤L.length) (hhi : L.length+(u.length+m)+u.length+2≤hi) :
    Confined (programWithExits ar fr tr) lo hi
      (gap (base o) u.length m u v L R)
      (u.length*(2*(u.length+m)+10)+(u.length+m)+3)
      (IndexedBoolReaderCandidate.exit o,tapeData (u.length+m) (u++v) L R) := by
  induction u using List.reverseRecOn generalizing m v with
  | nil => simpa using finish ar fr tr o m v L R lo hi hlo (by simpa using hhi)
  | append_singleton u b ih =>
    have h₁ := one ar fr tr o u.length m u v b L R rfl lo hi hlo (by simpa using hhi)
    have h₂ := ih (m+1) (b::v) (by simp only [List.length_append,List.length_singleton] at hhi; omega)
    have h := h₁.trans h₂
    convert h using 1
    · simp
    · simp only [List.length_append,List.length_singleton]
      ring
    · simp [List.append_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Specialization of `restores_word` to the tight interval
`[L.length, L.length + (j + m) + j + 2]` when `u.length = j`. -/
 theorem restores (ar fr tr : Row) (o : Option Bool) (j m : Nat)
    (u v : Word) (L R : List Symbol) (hu : u.length=j) :
    Confined (programWithExits ar fr tr) L.length (L.length+(j+m)+j+2)
      (gap (base o) j m u v L R) (j*(2*(j+m)+10)+(j+m)+3)
      (IndexedBoolReaderCandidate.exit o,tapeData (j+m) (u++v) L R) := by
  simpa only [hu] using restores_word ar fr tr o u m v L R
    L.length (L.length+(j+m)+j+2) le_rfl (by rw [hu])

end PNP.IndexedBoolReaderRestoreConfinement
