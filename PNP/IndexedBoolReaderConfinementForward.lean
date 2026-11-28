import PNP.IndexedBoolReaderConfinementCore
import PNP.IndexedBoolReaderForward

/-!
# Forward-Phase Confinement for the Indexed Boolean Reader

Upgrades every forward-phase transition lemma from `PNP.IndexedBoolReaderForward`
to a `Confined` trace certificate, proving that advancing the movable gap across
the first `k` bits of `x` never moves the head outside
`[L.length, L.length + I + k + 3]` and preserves the exact finite-zipper `span`.
-/
namespace PNP.IndexedBoolReaderConfinementForward
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderLayout PNP.IndexedBoolReaderCore
open PNP.IndexedBoolReaderConfinementCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.BinaryTapeResources (span)
open PNP.IndexedBoolReaderForward (ones_push zeros_push)
local macro "coordinates" : tactic => `(tactic|
  (dsimp [Bounds,span,cursor,reverseCursor,ones,zeros] at *
   all_goals try simp_all
   all_goals omega))

/-- Confined read-only rightward scan in forward state `q < 16`. -/
 theorem scan_r (ar fr tr : Row) (q : Nat) (xs L R : List Symbol)
    (hq : q<16) (hr : ∀ a∈xs,lookup forwardRows q a=some (q,2))
    {lo hi : Nat} (hlo : lo≤L.length) (hhi : L.length+xs.length≤hi) (hR : R≠[]) :
    Confined (programWithExits ar fr tr) lo hi (cursor q L (xs++R)) xs.length
      (cursor q (xs.reverse++L) R) :=
  scan_right _ _ _ _ _ (by rw [program_length]; omega)
    (by intro a ha; rw [lookup_forward ar fr tr q a hq]; exact hr a ha) hlo hhi hR

/-- Confined read-only leftward scan in forward state `q < 16`. -/
 theorem scan_l (ar fr tr : Row) (q : Nat) (xs L R : List Symbol)
    (hq : q<16) (hr : ∀ a∈xs,lookup forwardRows q a=some (q,1))
    {lo hi : Nat} (hlo : lo≤L.length-1) (hhi : xs.length+L.length-1≤hi) (hL : L≠[]) :
    Confined (programWithExits ar fr tr) lo hi (reverseCursor q (xs++L) R) xs.length
      (reverseCursor q L (xs.reverse++R)) :=
  scan_left _ _ _ _ _ (by rw [program_length]; omega)
    (by intro a ha; rw [lookup_forward ar fr tr q a hq]; exact hr a ha) hlo hhi hL
/-- Confined version of `IndexedBoolReaderForward.seek_one`: scans from
`checkpoint j (m + 1)` to `gap 3` inside `[L.length, L.length + j + m + u.length + 3]`. -/
theorem seek_one (ar fr tr : Row) (j m : Nat) (u v : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+3) (checkpoint j (m+1) u v L R)
      (j+m+u.length+2) (gap 3 j (m+1) u v L R) := by
  let F := zeros j++none::L
  let U := u.map some++none::(v.map some++none::R)
  have h₁ := scan_r ar fr tr 1 (zeros j) (none::L) (ones (m+1)++none::U)
    (by decide) (by intro a ha; have h : a=some false := List.eq_of_mem_replicate ha; subst a; rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by coordinates) (by coordinates)
    (by simp [U,ones])
  have h₂ := forward_step ar fr tr 1 2 2 (F,some true,ones m++none::U)
    (some true::F,(ones m++none::U).head?.getD none,(ones m++none::U).tail)
    (by decide) (by decide) rfl rfl
  have h₃ := scan_r ar fr tr 2 (ones m) (some true::F) (none::U)
    (by decide) (by intro a ha; have h : a=some true := List.eq_of_mem_replicate ha; subst a; rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates)
    (by simp [U])
  have h₄ := forward_step ar fr tr 2 3 2 (ones (m+1)++F,none,U)
    (none::(ones (m+1)++F),U.head?.getD none,U.tail)
    (by decide) (by decide) rfl rfl
  have h₅ := scan_r ar fr tr 3 (u.map some) (none::(ones (m+1)++F)) (none::(v.map some++none::R))
    (by decide) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates)
    (by simp [])
  have b₂ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₂ (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates)
  have b₄ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₄ (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates) (by (try dsimp only [F,U] at *); coordinates)
  simp only [zeros_reverse,ones_reverse,ones_push,zeros_length,ones_length,cursor,
    ones_succ,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons] at h₁ h₃
  have h := Confined.trans h₁ (Confined.trans b₂ (Confined.trans h₃ (Confined.trans b₄ h₅)))
  convert h using 1
  · simp only [checkpoint,cursor,ones_succ,List.cons_append,U,List.append_assoc]
  · simp only [List.length_map]; omega
  · simp only [gap,cursor,List.head?_cons,Option.getD_some,List.tail_cons,F,List.append_assoc]


/-- Confined version of `IndexedBoolReaderForward.shift_bit`: swaps bit `b`
left across the gap in `5` steps within `[L.length, L.length + j + m + u.length + 3]`. -/
theorem shift_bit (ar fr tr : Row) (j m : Nat) (u v : Word) (b : Bool) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+3) (gap 3 j m u (b::v) L R) 5
      (gap 9 j m (u++[b]) v L R) := by
  let F := (u.map some).reverse++none::(ones m++zeros j++none::L)
  let V := v.map some++none::R
  let q := if b then 6 else 5
  have h₁ := forward_step ar fr tr 3 4 2 (F,none,some b::V) (none::F,some b,V)
    (by decide) (by decide) rfl rfl
  have h₂ := forward_step ar fr tr 4 q 1 (none::F,some b,V) (F,none,some b::V)
    (by decide) (by cases b <;> decide) (by cases b <;> rfl) rfl
  have h₃ := forward_step ar fr tr q 7 (if b then 5 else 4) (F,none,some b::V)
    (F,some b,some b::V) (by cases b <;> decide) (by decide)
    (by cases b <;> rfl) (by cases b <;> rfl)
  have h₄ := forward_step ar fr tr 7 8 2 (F,some b,some b::V) (some b::F,some b,V)
    (by decide) (by decide) (by cases b <;> rfl) rfl
  have h₅ := forward_step ar fr tr 8 9 3 (some b::F,some b,V) (some b::F,none,V)
    (by decide) (by decide) (by cases b <;> rfl) rfl
  have b₁ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₁ (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates)
  have b₂ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₂ (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates)
  have b₃ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₃ (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates)
  have b₄ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₄ (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates)
  have b₅ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₅ (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates) (by (try dsimp only [F,V] at *); coordinates)
  have h := Confined.trans b₁ (Confined.trans b₂ (Confined.trans b₃
    (Confined.trans b₄ (Confined.trans b₅ (Confined.refl _ (by (try dsimp only [F,V] at *); coordinates))))))
  rw [gap_append]
  simpa only [gap,List.map_cons,List.cons_append,F,V] using h


/-- Confined version of `IndexedBoolReaderForward.commit`: returns from `gap 9`,
commits one index marker, and reaches `checkpoint (j + 1) m` within
`[L.length, L.length + j + m + u.length + 3]`. -/
theorem commit (ar fr tr : Row) (j m : Nat) (u v : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+j+m+u.length+3) (gap 9 j (m+1) u v L R)
      (j+m+u.length+7) (checkpoint (j+1) m u v L R) := by
  let F := zeros j++none::L
  let G := none::(ones (m+1)++F)
  let V := v.map some++none::R
  let U := u.map some++none::V
  have h₁ := forward_step ar fr tr 9 10 1 ((u.map some).reverse++G,none,V)
    (((u.map some).reverse++G).tail,((u.map some).reverse++G).head?.getD none,none::V)
    (by decide) (by decide) rfl rfl
  have h₂ := scan_l ar fr tr 10 (u.map some).reverse G (none::V)
    (by decide) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      cases b <;> rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
    (by simp [F,G,ones,zeros])
  have h₃ := forward_step ar fr tr 10 11 1 (ones (m+1)++F,none,U)
    ((ones (m+1)++F).tail,(ones (m+1)++F).head?.getD none,none::U)
    (by decide) (by decide) rfl rfl
  have h₄ := scan_l ar fr tr 11 (ones (m+1)) F (none::U)
    (by decide) (by intro a ha; have h : a=some true := List.eq_of_mem_replicate ha; subst a; rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
    (by simp [F,zeros])
  have hF : F.head?.getD none::F.tail=F := by cases j <;> rfl
  have h₅ := forward_step ar fr tr 11 12 2 (F.tail,F.head?.getD none,ones (m+1)++none::U)
    (F,some true,ones m++none::U) (by decide) (by decide)
    (by cases j <;> rfl) (by simp only [action,show ¬(2:Nat)=1 by decide,↓reduceIte,right,
      ones_succ,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons,hF])
  have h₆ := forward_step ar fr tr 12 13 4 (F,some true,ones m++none::U)
    (F,some false,ones m++none::U) (by decide) (by decide) rfl rfl
  have h₇ := scan_l ar fr tr 13 (zeros (j+1)) (none::L) (ones m++none::U)
    (by decide) (by intro a ha; have h : a=some false := List.eq_of_mem_replicate ha; subst a; rfl)
    (lo := L.length) (hi := L.length+j+m+u.length+3) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
    (by simp [])
  have h₈ := forward_step ar fr tr 13 1 2 (L,none,zeros (j+1)++ones m++none::U)
    (none::L,(zeros (j+1)++ones m++none::U).head?.getD none,
      (zeros (j+1)++ones m++none::U).tail) (by decide) (by decide) rfl rfl
  have b₁ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₁ (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
  have b₃ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₃ (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
  have b₅ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₅ (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
  have b₆ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₆ (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
  have b₈ := Confined.one (lo := L.length) (hi := L.length+j+m+u.length+3) h₈ (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates) (by (try dsimp only [F,G,V,U] at *); coordinates)
  simp only [reverseCursor,List.reverse_reverse,List.length_reverse,List.length_map,G,
    List.head?_cons,Option.getD_some,List.tail_cons] at h₂
  simp only [reverseCursor,ones_reverse,ones_length] at h₄
  simp only [zeros_reverse,zeros_length] at h₇
  simp only [reverseCursor,zeros_succ,List.cons_append,List.head?_cons,Option.getD_some,
    List.tail_cons] at h₇
  simp only [zeros_succ,List.cons_append,List.append_assoc] at b₈
  have h := Confined.trans b₁ (Confined.trans h₂ (Confined.trans b₃ (Confined.trans h₄
    (Confined.trans b₅ (Confined.trans b₆ (Confined.trans h₇ (Confined.trans b₈ (Confined.refl _ (by (try dsimp only [F,G,V,U] at *); coordinates)))))))))
  convert h using 1
  · simp only [gap,F,G,V,List.append_assoc]
  · omega
  · simp only [checkpoint,cursor,U,V,zeros_succ,List.cons_append,List.append_assoc]


/-- One shifted Boolean never moves the head past that Boolean's old position,
staying inside `[L.length, L.length + 2 * j + m + 4]`. -/
theorem one (ar fr tr : Row) (j m : Nat) (u v : Word) (b : Bool) (L R : List Symbol)
    (hu : u.length=j) :
    Confined (programWithExits ar fr tr) L.length (L.length+2*j+m+4)
      (checkpoint j (m+1) u (b::v) L R) (4*j+2*m+15)
      (checkpoint (j+1) m (u++[b]) v L R) := by
  have hs := (seek_one ar fr tr j m u (b::v) L R).mono (Nat.le_refl _) (show L.length+j+m+u.length+3≤L.length+2*j+m+4 by omega)
  have hb := (shift_bit ar fr tr j (m+1) u v b L R).mono (Nat.le_refl _) (show L.length+j+(m+1)+u.length+3≤L.length+2*j+m+4 by omega)
  have hc := (commit ar fr tr j m (u++[b]) v L R).mono (Nat.le_refl _) (show L.length+j+m+(u++[b]).length+3≤L.length+2*j+m+4 by simp only [List.length_append,List.length_singleton]; omega)
  convert hs.trans (hb.trans hc) using 1
  simp only [List.length_append,List.length_singleton,hu]
  omega

/-- The single charged entry step remains inside `[L.length, L.length + I + 3]`
with constant span. -/
theorem enters (ar fr tr : Row) (I : Nat) (x : Word) (L R : List Symbol) :
    Confined (programWithExits ar fr tr) L.length (L.length+I+3)
      (IndexedBoolReaderCandidate.initial I x L R) 1 (checkpoint 0 I [] x L R) := by
  have h := forward_step ar fr tr 0 1 2
    (IndexedBoolReaderCandidate.tapeData I x L R)
    (none::L,(ones I++none::none::(x.map some++none::R)).head?.getD none,
      (ones I++none::none::(x.map some++none::R)).tail)
    (by decide) (by decide) rfl (by
      simp only [IndexedBoolReaderCandidate.tapeData,action,show ¬(2:Nat)=1 by decide,
        ↓reduceIte,right,ones,List.append_assoc,List.cons_append,List.nil_append])
  have hh := Confined.one h (lo:=L.length) (hi:=L.length+I+3)
    (by dsimp only [IndexedBoolReaderCandidate.tapeData]; coordinates)
    (by coordinates) (by dsimp only [IndexedBoolReaderCandidate.tapeData]; coordinates)
  simpa only [IndexedBoolReaderCandidate.initial,checkpoint,cursor,zeros_zero,List.nil_append,
    List.map_nil] using hh

/-- Confined `k`-iteration forward loop: stays inside
`[L.length, L.length + I + k + 3]` across all `2 * I * k + k * k + 12 * k` steps. -/
 theorem checkpoints (ar fr tr : Row) (I k : Nat) (x : Word) (L R : List Symbol)
    (hI : k≤I) (hx : k≤x.length) :
    Confined (programWithExits ar fr tr) L.length (L.length+I+k+3)
      (checkpoint 0 I [] x L R) (2*I*k+k*k+12*k)
      (checkpoint k (I-k) (x.take k) (x.drop k) L R) := by
  induction k with
  | zero =>
      simpa using (Confined.refl (p:=programWithExits ar fr tr) (lo:=L.length)
        (hi:=L.length+I+3) (checkpoint 0 I [] x L R) (by dsimp [checkpoint]; coordinates))
  | succ k ih =>
    have hi : k<x.length := by omega
    have h₁ := (ih (by omega) (by omega)).mono (Nat.le_refl _)
      (show L.length+I+k+3≤L.length+I+(k+1)+3 by omega)
    have h₂ := (one ar fr tr k (I-(k+1)) (x.take k) (x.drop (k+1)) x[k] L R
      (by simp only [List.length_take]; omega)).mono (Nat.le_refl _)
        (show L.length+2*k+(I-(k+1))+4≤L.length+I+(k+1)+3 by omega)
    have hd := List.drop_eq_getElem_cons hi
    have ht := List.take_succ_eq_append_getElem hi
    have hs : I-k=I-(k+1)+1 := by omega
    rw [← hs,← hd,← ht] at h₂
    have h := h₁.trans h₂
    convert h using 1
    have hn := Nat.sub_add_cancel hI
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

/-- Confined complete forward phase from `initial I x L R` to checkpoint `k`,
staying within `[L.length, L.length + I + k + 3]`. -/
theorem arrives (ar fr tr : Row) (I k : Nat) (x : Word) (L R : List Symbol)
    (hI : k≤I) (hx : k≤x.length) :
    Confined (programWithExits ar fr tr) L.length (L.length+I+k+3)
      (IndexedBoolReaderCandidate.initial I x L R) (1+2*I*k+k*k+12*k)
      (checkpoint k (I-k) (x.take k) (x.drop k) L R) := by
  have he := (enters ar fr tr I x L R).mono (Nat.le_refl _)
    (show L.length+I+3≤L.length+I+k+3 by omega)
  convert he.trans (checkpoints ar fr tr I k x L R hI hx) using 1
  omega

end PNP.IndexedBoolReaderConfinementForward
