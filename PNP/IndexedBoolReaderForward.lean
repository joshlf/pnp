import PNP.IndexedBoolReaderLayout
import PNP.IndexedBoolReaderCore

/-!
# Indexed Boolean Reader Forward Phase

Verifies the counted forward phase of `PNP.IndexedBoolReaderCandidate`
(`arrives`): starting from `initial I x L R`, the reader advances the movable
blank gap across the first `k` bits of `x` (`k ≤ I`, `k ≤ x.length`) in
`1 + 2 * I * k + k * k + 12 * k` physical transitions while converting `k`
leading unary index ones into `some false` markers.

## Scope and modeling boundaries
- Each iteration commits an index marker only after physically swapping the next
  Boolean cell across the movable gap (`seek_one`, `shift_bit`, `commit`), so
  an early end-of-word encounters the blank delimiter without corrupting the
  index.
- Capture of the target bit and tape restoration are proved in separate modules.
-/
namespace PNP.IndexedBoolReaderForward
open PNP.BinaryMachine PNP.ClockedSearch PNP.IndexedBoolReaderCandidate
open PNP.IndexedBoolReaderLayout PNP.IndexedBoolReaderCore
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryMovingPacketFuelCore (reverseCursor)
open PNP.BinaryCounter (executes_trans)

/-- Read-only rightward scan in forward state `q < 16` across symbol list `xs`. -/
 theorem scan_r (ar fr tr : Row) (q : Nat) (xs L R : List Symbol)
    (hq : q<16) (hr : ∀ a∈xs,lookup forwardRows q a=some (q,2)) :
    Executes (step (programWithExits ar fr tr)) (cursor q L (xs++R)) xs.length
      (cursor q (xs.reverse++L) R) :=
  PNP.BinaryMovingPacketFuelCore.scan_right _ _ _ _ _ (by rw [program_length]; omega)
    (by intro a ha; rw [lookup_forward ar fr tr q a hq]; exact hr a ha)

/-- Read-only leftward scan in forward state `q < 16` across reversed symbol
list `xs`. -/
 theorem scan_l (ar fr tr : Row) (q : Nat) (xs L R : List Symbol)
    (hq : q<16) (hr : ∀ a∈xs,lookup forwardRows q a=some (q,1)) :
    Executes (step (programWithExits ar fr tr)) (reverseCursor q (xs++L) R) xs.length
      (reverseCursor q L (xs.reverse++R)) :=
  PNP.BinaryMovingPacketFuelCore.scan_left _ _ _ _ _ (by rw [program_length]; omega)
    (by intro a ha; rw [lookup_forward ar fr tr q a hq]; exact hr a ha)

/-- Absorbs a trailing `some true` into `ones n`, yielding `ones (n + 1)`. -/
 theorem ones_push (n : Nat) (L : List Symbol) : ones n++some true::L=ones (n+1)++L := by
  change List.replicate n (some true)++some true::L=List.replicate (n+1) (some true)++L
  rw [List.replicate_succ',List.append_assoc]
  rfl
/-- Absorbs a trailing `some false` into `zeros n`, yielding `zeros (n + 1)`. -/
 theorem zeros_push (n : Nat) (L : List Symbol) : zeros n++some false::L=zeros (n+1)++L := by
  change List.replicate n (some false)++some false::L=List.replicate (n+1) (some false)++L
  rw [List.replicate_succ',List.append_assoc]
  rfl

/-- Scans right from `checkpoint j (m + 1) u v L R` across the marked zeros,
remaining unary ones, and shifted prefix `u` to locate the movable blank gap in
state `3` in `j + m + u.length + 2` steps without altering the tape. -/
theorem seek_one (ar fr tr : Row) (j m : Nat) (u v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (checkpoint j (m+1) u v L R)
      (j+m+u.length+2) (gap 3 j (m+1) u v L R) := by
  let F := zeros j++none::L
  let U := u.map some++none::(v.map some++none::R)
  have h₁ := scan_r ar fr tr 1 (zeros j) (none::L) (ones (m+1)++none::U)
    (by decide) (by intro a ha; have h : a=some false := List.eq_of_mem_replicate ha; subst a; rfl)
  have h₂ := forward_step ar fr tr 1 2 2 (F,some true,ones m++none::U)
    (some true::F,(ones m++none::U).head?.getD none,(ones m++none::U).tail)
    (by decide) (by decide) rfl rfl
  have h₃ := scan_r ar fr tr 2 (ones m) (some true::F) (none::U)
    (by decide) (by intro a ha; have h : a=some true := List.eq_of_mem_replicate ha; subst a; rfl)
  have h₄ := forward_step ar fr tr 2 3 2 (ones (m+1)++F,none,U)
    (none::(ones (m+1)++F),U.head?.getD none,U.tail)
    (by decide) (by decide) rfl rfl
  have h₅ := scan_r ar fr tr 3 (u.map some) (none::(ones (m+1)++F)) (none::(v.map some++none::R))
    (by decide) (by
      intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      cases b <;> rfl)
  simp only [zeros_reverse,ones_reverse,ones_push,zeros_length,ones_length,cursor,
    ones_succ,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons] at h₁ h₃
  have h := executes_trans h₁ (Executes.next h₂ (executes_trans h₃ (Executes.next h₄ h₅)))
  convert h using 1
  · simp only [checkpoint,cursor,ones_succ,List.cons_append,U,List.append_assoc]
  · simp only [List.length_map]; omega
  · simp only [gap,cursor,List.head?_cons,Option.getD_some,List.tail_cons,F,List.append_assoc]

/-- Swaps the next Boolean cell `b` one position left across the movable blank
gap in `5` physical transitions (arriving at state `9`); the unary index field
is deliberately still unchanged at this point. -/
theorem shift_bit (ar fr tr : Row) (j m : Nat) (u v : Word) (b : Bool) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (gap 3 j m u (b::v) L R) 5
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
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃
    (Executes.next h₄ (Executes.next h₅ (Executes.refl _)))))
  rw [gap_append]
  simpa only [gap,List.map_cons,List.cons_append,F,V] using h

/-- Returns leftward across `u` and the remaining ones, overwrites the first
unconsumed index `some true` with `some false`, and repositions at
`checkpoint (j + 1) m u v L R` in `j + m + u.length + 7` steps. -/
theorem commit (ar fr tr : Row) (j m : Nat) (u v : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr)) (gap 9 j (m+1) u v L R)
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
  have h₃ := forward_step ar fr tr 10 11 1 (ones (m+1)++F,none,U)
    ((ones (m+1)++F).tail,(ones (m+1)++F).head?.getD none,none::U)
    (by decide) (by decide) rfl rfl
  have h₄ := scan_l ar fr tr 11 (ones (m+1)) F (none::U)
    (by decide) (by intro a ha; have h : a=some true := List.eq_of_mem_replicate ha; subst a; rfl)
  have hF : F.head?.getD none::F.tail=F := by cases j <;> rfl
  have h₅ := forward_step ar fr tr 11 12 2 (F.tail,F.head?.getD none,ones (m+1)++none::U)
    (F,some true,ones m++none::U) (by decide) (by decide)
    (by cases j <;> rfl) (by simp only [action,show ¬(2:Nat)=1 by decide,↓reduceIte,right,
      ones_succ,List.cons_append,List.head?_cons,Option.getD_some,List.tail_cons,hF])
  have h₆ := forward_step ar fr tr 12 13 4 (F,some true,ones m++none::U)
    (F,some false,ones m++none::U) (by decide) (by decide) rfl rfl
  have h₇ := scan_l ar fr tr 13 (zeros (j+1)) (none::L) (ones m++none::U)
    (by decide) (by intro a ha; have h : a=some false := List.eq_of_mem_replicate ha; subst a; rfl)
  have h₈ := forward_step ar fr tr 13 1 2 (L,none,zeros (j+1)++ones m++none::U)
    (none::L,(zeros (j+1)++ones m++none::U).head?.getD none,
      (zeros (j+1)++ones m++none::U).tail) (by decide) (by decide) rfl rfl
  simp only [reverseCursor,List.reverse_reverse,List.length_reverse,List.length_map,G,
    List.head?_cons,Option.getD_some,List.tail_cons] at h₂
  simp only [reverseCursor,ones_reverse,ones_length] at h₄
  simp only [zeros_reverse,zeros_length] at h₇
  simp only [reverseCursor,zeros_succ,List.cons_append,List.head?_cons,Option.getD_some,
    List.tail_cons] at h₇
  simp only [zeros_succ,List.cons_append,List.append_assoc] at h₈
  have h := Executes.next h₁ (executes_trans h₂ (Executes.next h₃ (executes_trans h₄
    (Executes.next h₅ (Executes.next h₆ (executes_trans h₇ (Executes.next h₈ (Executes.refl _))))))))
  convert h using 1
  · simp only [gap,F,G,V,List.append_assoc]
  · omega
  · simp only [checkpoint,cursor,U,V,zeros_succ,List.cons_append,List.append_assoc]

/-- One full forward iteration (`seek_one` + `shift_bit` + `commit`): advances
the movable gap by one bit `b` and commits one index marker in `4 * j + 2 * m + 15`
steps when `u.length = j`. -/
 theorem one (ar fr tr : Row) (j m : Nat) (u v : Word) (b : Bool) (L R : List Symbol)
    (hu : u.length=j) :
    Executes (step (programWithExits ar fr tr)) (checkpoint j (m+1) u (b::v) L R)
      (4*j+2*m+15) (checkpoint (j+1) m (u++[b]) v L R) := by
  have h := executes_trans (seek_one ar fr tr j m u (b::v) L R)
    (executes_trans (shift_bit ar fr tr j (m+1) u v b L R)
      (commit ar fr tr j m (u++[b]) v L R))
  convert h using 1
  simp only [List.length_append,List.length_singleton,hu]
  omega


/-- Entry transition: crosses the initial anchor blank in `1` step to reach
`checkpoint 0 I [] x L R`, reusing the gap blank already present in the input. -/
theorem enters (ar fr tr : Row) (I : Nat) (x : Word) (L R : List Symbol) :
    Executes (step (programWithExits ar fr tr))
      (IndexedBoolReaderCandidate.initial I x L R) 1 (checkpoint 0 I [] x L R) := by
  have h := forward_step ar fr tr 0 1 2
    (IndexedBoolReaderCandidate.tapeData I x L R)
    (none::L,(ones I++none::none::(x.map some++none::R)).head?.getD none,
      (ones I++none::none::(x.map some++none::R)).tail)
    (by decide) (by decide) rfl (by
      simp only [IndexedBoolReaderCandidate.tapeData,action,show ¬(2:Nat)=1 by decide,
        ↓reduceIte,right,ones,List.append_assoc,List.cons_append,List.nil_append])
  simpa only [IndexedBoolReaderCandidate.initial,checkpoint,cursor,zeros_zero,List.nil_append,
    List.map_nil] using Executes.next h (Executes.refl _)

/-- Iterated forward loop: executes `k` consecutive shifts (`k ≤ I`,
`k ≤ x.length`) from `checkpoint 0 I [] x L R` to
`checkpoint k (I - k) (x.take k) (x.drop k) L R` in `2 * I * k + k * k + 12 * k`
steps. -/
 theorem checkpoints (ar fr tr : Row) (I k : Nat) (x : Word) (L R : List Symbol)
    (hI : k≤I) (hx : k≤x.length) :
    Executes (step (programWithExits ar fr tr)) (checkpoint 0 I [] x L R)
      (2*I*k+k*k+12*k) (checkpoint k (I-k) (x.take k) (x.drop k) L R) := by
  induction k with
  | zero => simpa using (Executes.refl (step := step (programWithExits ar fr tr)) (checkpoint 0 I [] x L R))
  | succ k ih =>
    have hi : k<x.length := by omega
    have h₁ := ih (by omega) (by omega)
    have h₂ := one ar fr tr k (I-(k+1)) (x.take k) (x.drop (k+1)) x[k] L R
      (by simp only [List.length_take]; omega)
    have hd := List.drop_eq_getElem_cons hi
    have ht := List.take_succ_eq_append_getElem hi
    have hs : I-k=I-(k+1)+1 := by omega
    rw [← hs,← hd,← ht] at h₂
    have h := executes_trans h₁ h₂
    convert h using 1
    have hn := Nat.sub_add_cancel hI
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

/-- Complete forward phase from `initial I x L R` to the `k`-th checkpoint
(`k ≤ I`, `k ≤ x.length`), including the `1`-step entry transition, in
`1 + 2 * I * k + k * k + 12 * k` steps. -/
theorem arrives (ar fr tr : Row) (I k : Nat) (x : Word) (L R : List Symbol)
    (hI : k≤I) (hx : k≤x.length) :
    Executes (step (programWithExits ar fr tr)) (IndexedBoolReaderCandidate.initial I x L R)
      (1+2*I*k+k*k+12*k) (checkpoint k (I-k) (x.take k) (x.drop k) L R) := by
  have h := executes_trans (enters ar fr tr I x L R) (checkpoints ar fr tr I k x L R hI hx)
  convert h using 1
  omega

end PNP.IndexedBoolReaderForward
