/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import PNP.TreeCPVsDAGCP

/-!
# Göös–Pitassi–Watson Block Min-Entropy & Greedy Density Restoration

This module formalizes the block min-entropy invariant, greedy density-restoring partition, and
universal projection / fiber-covering lemmas used in the deterministic query-to-communication
lifting theorem of Göös, Pitassi, and Watson (*FOCS 2015*, pp. 1077–1088; *SIAM J. Comput.*
47(6):2435–2459, 2018, `doi:10.1137/16M1082007`):

1. **GPW Block Min-Entropy (`BlockMinEntropyDense`), `MDense` Equivalence, & Projection Bound:**
   - Defines the exact integer block min-entropy density condition `BlockMinEntropyDense p q A J`
     (`H_∞(A_K) ≥ (p / q) · |K| · log₂ m` for every nonempty `K ⊆ J`), proves exact equivalence
     with `PNP.TreeCPDensityCore.MDense` at `δ = 4/5`, `m = M^5` (`mDense_iff_blockMinEntropyDense`),
     and proves the projection lower bound `m ^ (p * |K|) ≤ |proj_K(A)| ^ q`
     (`blockMinEntropyDense_proj_card_ge`).
2. **Computable Halving & Greedy Density-Restoring Partition (`gpwDensityPartition`):**
   - Provides the computable lossless half-splitter `splitListHalf` and packages
     `PNP.TreeCPDensityCore.densityCarveAux` into `gpwDensityPartition` together with the two-case
     GPW rectangle decomposition (`gpw_density_restoring_half_split`): either a dense remainder `Rfin`
     of size at least `|A| / 4`, or disjoint `M`-dense carved slices `(K_i, β_i, A_i)` covering at
     least `|A| / 4` inputs (`|A| ≤ 8 · |pieces.flatMap elems|`).
3. **Universal Fiber Covering & All-Branch Projection (`gpw_dense_fiber_covers_all_z`, `findThickPiece?`):**
   - Proves constructively (`[propext, Quot.sound]`, via `PNP.TreeCPVsDAGCP.realProtocol_projection_lemma`)
     that any `M`-dense rectangle `(A, B)` with Bob density `(yFiber I α ρ).length ≤ B.length * 2 ^ s`
     covers **every** outer Boolean assignment `z` agreeing with `ρ` on `I` (`∃ x ∈ A, y ∈ B,
     indAssign x y = z`), establishing `gpw_dense_rectangle_covers_all_z`.
   - Defines the computable piece selector `findThickPiece?` and proves `gpw_dense_pieces_universal_projection`:
     under the GPW carving hypothesis, some piece `p ∈ pieces` preserves at least half of Bob's
     expected fiber density across **all** query branches `ρ' : Fin N → Bool` simultaneously.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088, `doi:10.1109/FOCS.2015.70`;
  *SIAM J. Comput.* 47(6):2435–2459 (2018), `doi:10.1137/16M1082007`.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica
  19(3):403–435.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2020), *Monotone circuit lower
  bounds from resolution*, *J. ACM* 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWBlockMinEntropyDensityRestore

open PNP.GGKSResolutionLifting
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.PyramidPebblingAndDARTCore
open PNP.DeterministicQueryLiftingCore

/-! ## Section 1: GPW Block Min-Entropy & Projection Cardinality Lower Bound -/

/-- Exact integer formulation of Göös–Pitassi–Watson block min-entropy density
`H_∞(A_K) ≥ (p / q) · |K| · log₂ m`: for every nonempty `Nodup` coordinate subset `K ⊆ J`
and every pattern `β`, `|A[x|_K = β]| ^ q * m ^ (p * |K|) ≤ |A| ^ q`. -/
def BlockMinEntropyDense {N m : Nat} (p q : Nat) (A : List (XDom N m))
    (J : List (Fin N)) : Prop :=
  ∀ K : List (Fin N), K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
    ∀ β : XDom N m, (A.filter (xAgree K β)).length ^ q * m ^ (p * K.length) ≤ A.length ^ q

private theorem pow_le_pow_iff_of_pos {a b k : Nat} (hk : 0 < k) :
    a ^ k ≤ b ^ k ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hgt : b < a := by omega
    have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hgt (by omega)
    omega
  · intro h
    exact Nat.pow_le_pow_left h k

/-- Exact equivalence between `PNP.TreeCPDensityCore.MDense` at parameter `M` (`m = M^5`) and
GPW block min-entropy density at ratio `δ = 4/5` (`BlockMinEntropyDense 4 5 A J`). -/
theorem mDense_iff_blockMinEntropyDense {N M : Nat} (A : List (XDom N (M ^ 5)))
    (J : List (Fin N)) :
    MDense A J M ↔ BlockMinEntropyDense 4 5 A J := by
  constructor
  · intro hMd K hKne hKnd hKsub β
    have h := hMd K hKne hKnd hKsub β
    have hpow := Nat.pow_le_pow_left h 5
    have hL : ((A.filter (xAgree K β)).length * M ^ (4 * K.length)) ^ 5 =
        (A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (4 * K.length) 5]
    rwa [hL] at hpow
  · intro hB K hKne hKnd hKsub β
    have h := hB K hKne hKnd hKsub β
    have hL : (A.filter (xAgree K β)).length ^ 5 * (M ^ 5) ^ (4 * K.length) =
        ((A.filter (xAgree K β)).length * M ^ (4 * K.length)) ^ 5 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (4 * K.length) 5]
    rw [hL] at h
    exact (pow_le_pow_iff_of_pos (by decide : 0 < 5)).mp h

private theorem xAgree_refl_gpw {N m : Nat} (K : List (Fin N)) (x : XDom N m) :
    xAgree K x x = true :=
  List.all_eq_true.mpr fun v _ => beq_self_eq_true (x v)

private theorem xAgree_symm_gpw {N m : Nat} (K : List (Fin N)) (a b : XDom N m) :
    xAgree K a b = xAgree K b a := by
  dsimp only [xAgree]
  induction K with
  | nil => rfl
  | cons v vs ih =>
      have hb : (a v == b v) = (b v == a v) := by
        by_cases h : a v = b v
        · simp [h]
        · have hne1 : (a v == b v) = false := beq_false_of_ne h
          have hne2 : (b v == a v) = false := beq_false_of_ne (Ne.symm h)
          rw [hne1, hne2]
      simp only [List.all_cons, hb, ih]

private def insertUniqueAgree {N m : Nat} (K : List (Fin N)) (x : XDom N m)
    (acc : List (XDom N m)) : List (XDom N m) :=
  if acc.any (fun β => xAgree K β x) then acc else x :: acc

/-- Computable representative list of all distinct projections of `A` onto coordinate list `K`:
every `x ∈ A` agrees on `K` with a unique element of `projRep K A`. -/
def projRep {N m : Nat} (K : List (Fin N)) : List (XDom N m) → List (XDom N m)
  | [] => []
  | x :: xs => insertUniqueAgree K x (projRep K xs)

/-- Every representative in `projRep K A` comes from `A`. -/
theorem projRep_sub {N m : Nat} (K : List (Fin N)) :
    ∀ (A : List (XDom N m)) {β : XDom N m}, β ∈ projRep K A → β ∈ A
  | [], _, h => False.elim (List.not_mem_nil h)
  | x :: xs, β, h => by
      dsimp only [projRep, insertUniqueAgree] at h
      split at h
      · exact List.mem_cons_of_mem x (projRep_sub K xs h)
      · rcases List.mem_cons.mp h with rfl | hxs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (projRep_sub K xs hxs)

/-- Completeness of `projRep`: every `x ∈ A` agrees on `K` with some representative `β ∈ projRep K A`. -/
theorem mem_projRep_agree {N m : Nat} (K : List (Fin N)) :
    ∀ (A : List (XDom N m)) {x : XDom N m}, x ∈ A →
      ∃ β ∈ projRep K A, xAgree K β x = true
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: as, x, h => by
      dsimp only [projRep, insertUniqueAgree]
      rcases List.mem_cons.mp h with rfl | hxs
      · by_cases hany : (projRep K as).any (fun β => xAgree K β x) = true
        · simp only [hany, ↓reduceIte]
          exact List.any_eq_true.mp hany
        · simp only [hany, Bool.false_eq_true, ↓reduceIte]
          exact ⟨x, List.mem_cons_self, xAgree_refl_gpw K x⟩
      · obtain ⟨β, hβmem, hβag⟩ := mem_projRep_agree K as hxs
        split
        · exact ⟨β, hβmem, hβag⟩
        · exact ⟨β, List.mem_cons_of_mem a hβmem, hβag⟩

/-- Length of `projRep K A` never exceeds `A.length`. -/
theorem projRep_length_le {N m : Nat} (K : List (Fin N)) :
    ∀ A : List (XDom N m), (projRep K A).length ≤ A.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [projRep, insertUniqueAgree]
      have ih := projRep_length_le K xs
      split
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

/-- Nonemptiness of `projRep K A` whenever `A ≠ []`. -/
theorem projRep_ne_nil {N m : Nat} (K : List (Fin N)) (A : List (XDom N m))
    (hAne : A ≠ []) : projRep K A ≠ [] := by
  intro hnil
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil A hAne
  obtain ⟨β, hβ, _⟩ := mem_projRep_agree K A hx
  rw [hnil] at hβ
  exact List.not_mem_nil hβ

/-- Any two distinct indices in `projRep K A` disagree on at least one coordinate of `K`. -/
theorem projRep_distinct {N m : Nat} (K : List (Fin N)) :
    ∀ (A : List (XDom N m)) (i j : Nat) (hi : i < (projRep K A).length)
      (hj : j < (projRep K A).length),
      i ≠ j →
      xAgree K (GetElem.getElem (projRep K A) i hi) (GetElem.getElem (projRep K A) j hj) = false
  | [], _, _, hi, _, _ => by simp [projRep] at hi
  | x :: xs, i, j, hi, hj, hne => by
      dsimp only [projRep, insertUniqueAgree] at hi hj ⊢
      by_cases hany : (projRep K xs).any (fun β => xAgree K β x) = true
      · simp only [hany, ↓reduceIte] at hi hj ⊢
        exact projRep_distinct K xs i j hi hj hne
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hi hj ⊢
        have hnone : ∀ β ∈ projRep K xs, xAgree K β x = false := by
          intro β hβ
          by_contra htrue
          have hbt : xAgree K β x = true := Bool.eq_true_of_not_eq_false htrue
          exact hany (List.any_eq_true.mpr ⟨β, hβ, hbt⟩)
        cases i with
        | zero =>
            cases j with
            | zero => exact False.elim (hne rfl)
            | succ j' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                rw [xAgree_symm_gpw]
                exact hnone _ (List.getElem_mem _)
        | succ i' =>
            cases j with
            | zero =>
                simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                exact hnone _ (List.getElem_mem _)
            | succ j' =>
                simp only [List.getElem_cons_succ]
                exact projRep_distinct K xs i' j' (by simpa using hi) (by simpa using hj)
                  (by omega)

private theorem filter_cons_len_gpw {α : Type} (g : α → Bool) (a : α) (as : List α) :
    ((a :: as).filter g).length = (as.filter g).length + if g a then 1 else 0 := by
  rw [List.filter_cons]
  cases hg : g a <;> simp [hg]

private theorem sum_filter_le_sum_cons_of_mem {α β : Type} (S : List α) (f : α → β → Bool)
    (a : β) (as : List β) (hex : ∃ s ∈ S, f s a = true) :
    (S.map fun s => (as.filter (f s)).length).sum + 1 ≤
      (S.map fun s => ((a :: as).filter (f s)).length).sum := by
  induction S with
  | nil => obtain ⟨_, hs, _⟩ := hex; cases hs
  | cons s ss ih =>
      have hsub : (ss.map fun t => (as.filter (f t)).length).sum ≤
          (ss.map fun t => ((a :: as).filter (f t)).length).sum := by
        clear ih hex
        induction ss with
        | nil => exact Nat.le_refl 0
        | cons t ts ih2 =>
            have hle_t : (as.filter (f t)).length ≤ ((a :: as).filter (f t)).length := by
              rw [filter_cons_len_gpw]; omega
            simp only [List.map_cons, List.sum_cons]
            omega
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨s0, hs0, hfa⟩ := hex
      rcases List.mem_cons.mp hs0 with rfl | hmem
      · have hs_eq : ((a :: as).filter (f s0)).length = (as.filter (f s0)).length + 1 := by
          rw [filter_cons_len_gpw, hfa]; rfl
        omega
      · have hle_s : (as.filter (f s)).length ≤ ((a :: as).filter (f s)).length := by
          rw [filter_cons_len_gpw]; omega
        have hex' : ∃ t ∈ ss, f t a = true := ⟨s0, hmem, hfa⟩
        have ih' := ih hex'
        omega

private theorem list_len_le_sum_filter_cover {α β : Type} (S : List α) (f : α → β → Bool) :
    ∀ L : List β, (∀ x ∈ L, ∃ s ∈ S, f s x = true) →
      L.length ≤ (S.map fun s => (L.filter (f s)).length).sum
  | [], _ => Nat.zero_le _
  | a :: as, hcov => by
      have ih := list_len_le_sum_filter_cover S f as fun x hx => hcov x (List.mem_cons_of_mem a hx)
      have hex := hcov a List.mem_cons_self
      have hstep := sum_filter_le_sum_cons_of_mem S f a as hex
      simp only [List.length_cons]
      omega

private theorem exists_max_on_nonempty_list {α : Type} (f : α → Nat) :
    ∀ (S : List α), S ≠ [] → ∃ sStar ∈ S, ∀ s ∈ S, f s ≤ f sStar
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
      obtain ⟨sStar, hsMem, hsMax⟩ := exists_max_on_nonempty_list f (y :: rest) (by simp)
      by_cases hle : f x ≤ f sStar
      · refine ⟨sStar, List.mem_cons_of_mem x hsMem, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hrest
        · exact hle
        · exact hsMax s hrest
      · refine ⟨x, List.mem_cons_self, fun s hs => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hrest
        · exact Nat.le_refl _
        · have hsle := hsMax s hrest
          omega

private theorem sum_map_le_len_mul_max {α : Type} (S : List α) (f : α → Nat) (Mval : Nat)
    (hmax : ∀ s ∈ S, f s ≤ Mval) :
    (S.map f).sum ≤ S.length * Mval := by
  induction S with
  | nil => simp
  | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hs := hmax s List.mem_cons_self
      have hss := ih fun t ht => hmax t (List.mem_cons_of_mem s ht)
      omega

/-- **Projection Cardinality Lower Bound from GPW Block Min-Entropy:**
For every nonempty `A` satisfying `BlockMinEntropyDense p q A J` (`K ≠ []`, `K.Nodup`, `K ⊆ J`),
the number of distinct projections of `A` onto `K` satisfies `m ^ (p * |K|) ≤ |projRep K A| ^ q`. -/
theorem blockMinEntropyDense_proj_card_ge {N m p q : Nat} {A : List (XDom N m)}
    {J K : List (Fin N)} (hAne : A ≠ []) (hKne : K ≠ []) (hKnd : K.Nodup)
    (hKsub : ∀ v ∈ K, v ∈ J) (hB : BlockMinEntropyDense p q A J) :
    m ^ (p * K.length) ≤ (projRep K A).length ^ q := by
  let S := projRep K A
  have hSne : S ≠ [] := projRep_ne_nil K A hAne
  have hcov : A.length ≤ (S.map fun β => (A.filter (xAgree K β)).length).sum :=
    list_len_le_sum_filter_cover S (xAgree K) A fun x hx => mem_projRep_agree K A hx
  obtain ⟨βStar, _, hβmax⟩ := exists_max_on_nonempty_list (fun β => (A.filter (xAgree K β)).length) S hSne
  have hsum_le : (S.map fun β => (A.filter (xAgree K β)).length).sum ≤
      S.length * (A.filter (xAgree K βStar)).length :=
    sum_map_le_len_mul_max S (fun β => (A.filter (xAgree K β)).length)
      ((A.filter (xAgree K βStar)).length) hβmax
  have hA_le : A.length ≤ S.length * (A.filter (xAgree K βStar)).length :=
    Nat.le_trans hcov hsum_le
  have hAq_le : A.length ^ q ≤ S.length ^ q * (A.filter (xAgree K βStar)).length ^ q := by
    calc A.length ^ q
        ≤ (S.length * (A.filter (xAgree K βStar)).length) ^ q := Nat.pow_le_pow_left hA_le q
      _ = S.length ^ q * (A.filter (xAgree K βStar)).length ^ q := Nat.mul_pow _ _ q
  have hden := hB K hKne hKnd hKsub βStar
  have hmul : A.length ^ q * m ^ (p * K.length) ≤ S.length ^ q * A.length ^ q := by
    calc A.length ^ q * m ^ (p * K.length)
        ≤ (S.length ^ q * (A.filter (xAgree K βStar)).length ^ q) * m ^ (p * K.length) :=
          Nat.mul_le_mul_right _ hAq_le
      _ = S.length ^ q * ((A.filter (xAgree K βStar)).length ^ q * m ^ (p * K.length)) :=
          Nat.mul_assoc _ _ _
      _ ≤ S.length ^ q * A.length ^ q := Nat.mul_le_mul_left _ hden
  have hApos : 0 < A.length ^ q := Nat.pow_pos (List.length_pos_of_ne_nil hAne)
  rw [Nat.mul_comm (A.length ^ q)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hApos

/-- Specialization of `blockMinEntropyDense_proj_card_ge` to `MDense`:
for any `M`-dense set `A ⊆ XDom N (M^5)` and nonempty `K ⊆ J`, `M ^ (4 * |K|) ≤ |projRep K A|`. -/
theorem mDense_proj_card_ge {N M : Nat} {A : List (XDom N (M ^ 5))}
    {J K : List (Fin N)} (hAne : A ≠ []) (hKne : K ≠ []) (hKnd : K.Nodup)
    (hKsub : ∀ v ∈ K, v ∈ J) (hMd : MDense A J M) :
    M ^ (4 * K.length) ≤ (projRep K A).length := by
  have hB := blockMinEntropyDense_proj_card_ge hAne hKne hKnd hKsub
    ((mDense_iff_blockMinEntropyDense A J).mp hMd)
  have hpow : (M ^ 5) ^ (4 * K.length) = (M ^ (4 * K.length)) ^ 5 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 5]
  rw [hpow] at hB
  exact (pow_le_pow_iff_of_pos (by decide : 0 < 5)).mp hB

/-! ## Section 2: Computable Halving & Greedy Density-Restoring Partition -/

/-- Computable lossless factor-`2` split of a list `L` along Boolean predicate `f`. -/
def splitListHalf {α : Type} (L : List α) (f : α → Bool) : Bool × List α :=
  if L.length ≤ 2 * (L.filter f).length then
    (true, L.filter f)
  else
    (false, L.filter fun x => !f x)

private theorem gpw_filter_bool_partition {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hpx : p x <;>
        simp only [hpx, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega

/-- Specification of `splitListHalf`: for any nonempty `Nodup` list `L`, the selected half
preserves `Nodup`, membership, constant `f`-value equal to `bit`, nonemptiness, and `|L| ≤ 2 · |L'|`. -/
theorem splitListHalf_spec {α : Type} (L : List α) (hLnd : L.Nodup) (hLne : L ≠ [])
    (f : α → Bool) :
    let res := splitListHalf L f
    res.2.Nodup ∧ (∀ x ∈ res.2, x ∈ L) ∧ (∀ x ∈ res.2, f x = res.1) ∧
    L.length ≤ 2 * res.2.length ∧ res.2 ≠ [] := by
  have hpart := gpw_filter_bool_partition L f
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  dsimp only [splitListHalf]
  split
  · next hle =>
      dsimp only
      refine ⟨hLnd.filter _, fun _ hx => (List.mem_filter.mp hx).1,
        fun _ hx => (List.mem_filter.mp hx).2, hle, ?_⟩
      exact List.ne_nil_of_length_pos (by omega)
  · next hle =>
      dsimp only
      refine ⟨hLnd.filter _, fun _ hx => (List.mem_filter.mp hx).1, ?_, by omega, ?_⟩
      · intro x hx
        have hnot := (List.mem_filter.mp hx).2
        cases hxval : f x
        · rfl
        · rw [hxval] at hnot; cases hnot
      · exact List.ne_nil_of_length_pos (by omega)

/-- Computable GPW density-restoring partition: wraps `densityCarveAux origLen J M R.length R`. -/
def gpwDensityPartition {N m : Nat} (origLen : Nat) (J : List (Fin N)) (M : Nat)
    (R : List (XDom N m)) : List (XDom N m) × List (CarvedPiece N m) :=
  densityCarveAux origLen J M R.length R

/-- Complete structural and density specification of `gpwDensityPartition`. -/
theorem gpw_density_restoring_partition {N m : Nat} (origLen : Nat) (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) (R : List (XDom N m)) (hRnd : R.Nodup) :
    let (Rfin, pieces) := gpwDensityPartition origLen J M R
    Rfin.Nodup ∧
    (∀ x ∈ Rfin, x ∈ R) ∧
    (∀ p ∈ pieces,
      p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ R) ∧
      (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
      MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M ∧
      2 * p.elems.length * M ^ (4 * p.K.length) ≥ origLen) ∧
    (pieces.flatMap CarvedPiece.elems).Nodup ∧
    (∀ x ∈ pieces.flatMap CarvedPiece.elems, x ∉ Rfin) ∧
    Rfin.length + (pieces.flatMap CarvedPiece.elems).length = R.length ∧
    ((2 * Rfin.length ≥ origLen ∧ MDense Rfin J M) ∨ 2 * Rfin.length < origLen) := by
  exact densityCarveAux_spec origLen J M hJnd R.length R (Nat.le_refl R.length) hRnd

/-- Two-case GPW decomposition after halving `A` into `A1` (`A.length ≤ 2 * A1.length`), running
`gpwDensityPartition A1.length J M A1`: either `Rfin` is `M`-dense on `J` with
`A.length ≤ 4 * Rfin.length`, or `pieces` cover at least `A.length / 4` inputs
(`A.length ≤ 4 * (pieces.flatMap CarvedPiece.elems).length`) and every piece satisfies
`A.length ≤ 4 * p.elems.length * M ^ (4 * p.K.length)`. -/
theorem gpw_density_restoring_half_split {N m : Nat} (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) (A A1 : List (XDom N m)) (hA1nd : A1.Nodup)
    (hAsplit : A.length ≤ 2 * A1.length) :
    let (Rfin, pieces) := gpwDensityPartition A1.length J M A1
    (Rfin.Nodup ∧ (∀ x ∈ Rfin, x ∈ A1) ∧ 2 * Rfin.length ≥ A1.length ∧
      A.length ≤ 4 * Rfin.length ∧ MDense Rfin J M) ∨
    (2 * Rfin.length < A1.length ∧
      (∀ p ∈ pieces,
        p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ A1) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M ∧
        4 * p.elems.length * M ^ (4 * p.K.length) ≥ A.length) ∧
      (pieces.flatMap CarvedPiece.elems).Nodup ∧
      A.length ≤ 4 * (pieces.flatMap CarvedPiece.elems).length) := by
  have hspec := gpw_density_restoring_partition A1.length J M hJnd A1 hA1nd
  dsimp only [gpwDensityPartition] at hspec ⊢
  generalize hres : densityCarveAux A1.length J M A1.length A1 = res at hspec ⊢
  obtain ⟨Rfin, pieces⟩ := res
  obtain ⟨hRfnd, hRfsub, hpall, hflat_nd, _, hlen_sum, hterm⟩ := hspec
  rcases hterm with ⟨hRf_big, hRf_dense⟩ | hRf_small
  · left
    exact ⟨hRfnd, hRfsub, hRf_big, by omega, hRf_dense⟩
  · right
    refine ⟨hRf_small, fun p hp => ?_, hflat_nd, by omega⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpall p hp
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    have hmul : 2 * (2 * p.elems.length * M ^ (4 * p.K.length)) ≥ 2 * A1.length :=
      Nat.mul_le_mul_left 2 h8
    have h4eq : 4 * p.elems.length * M ^ (4 * p.K.length) =
        2 * (2 * p.elems.length * M ^ (4 * p.K.length)) := by
      rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_assoc 2 2, Nat.mul_assoc 2]
    omega

/-! ## Section 3: Universal Fiber Covering & All-Branch Projection -/

private theorem gpw_all_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem gpw_filter_congr {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, h x List.mem_cons_self]
      cases hq : q x <;> simp only [hq, Bool.false_eq_true, ↓reduceIte]
      · exact ih fun y hy => h y (List.mem_cons_of_mem x hy)
      · exact congrArg (x :: ·) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Dense Fiber Covering (`gpw_dense_fiber_covers_all_z`):**
Any nonempty `M`-dense rectangle `(A, B)` whose Alice inputs agree with `α` on `I`, whose Bob inputs
lie inside `yFiber I α ρ` with `(yFiber I α ρ).length ≤ B.length * 2 ^ s` (`s ≤ 2 * t + 1`),
and whose parameters satisfy `1 ≤ N`, `256 * N ≤ M`, and `t ≤ N * Nat.log 2 M`, covers **every**
outer Boolean assignment `z : Assignment N` agreeing with `ρ` on `I`. -/
theorem gpw_dense_fiber_covers_all_z {N M s t : Nat}
    (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
    (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5)))
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (ht : t ≤ N * Nat.log 2 M) (hs : s ≤ 2 * t + 1)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAne : A ≠ []) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A J M)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ s)
    (z : Assignment N) (hzI : ∀ v ∈ I, z v = ρ v) :
    ∃ x ∈ A, ∃ y ∈ B, indAssign x y = z := by
  have hyf_pos : 0 < (yFiber I α ρ).length := yFiber_length_pos I hInd α ρ
  have hBpos : 0 < B.length := by
    by_contra h0
    have hB0 : B.length = 0 := by omega
    rw [hB0, Nat.zero_mul] at hBbig
    omega
  by_cases hJnil : J = []
  · obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil A hAne
    obtain ⟨y, hyB⟩ := List.exists_mem_of_length_pos hBpos
    refine ⟨x, hxA, y, hyB, ?_⟩
    funext v
    have hvI : v ∈ I := by
      by_contra hvNI
      have hvJ := hJcov v hvNI
      rw [hJnil] at hvJ
      exact List.not_mem_nil hvJ
    have hyF := hBsub y hyB
    have hy_all := List.all_eq_true.mp (List.mem_filter.mp hyF).2 v hvI
    dsimp only [indAssign, indexGadget]
    rw [hAfix x hxA v hvI, eq_of_beq hy_all, hzI v hvI]
  · let U : List (TaggedX N (M ^ 5)) := A.map fun x => ⟨x, J, z⟩
    have hUx_eq : U.map TaggedX.x = A := by
      dsimp only [U]
      rw [List.map_map]
      exact List.map_id A
    have hUx_nd : (U.map TaggedX.x).Nodup := hUx_eq ▸ hAnd
    have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact hx
    have hU_big : A.length ≤ 8 * U.length := by
      dsimp only [U]
      rw [List.length_map]
      omega
    have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
      intro u hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨hJnil, hJnd, fun _ hv => hv⟩
    have hB_big' : (yFiber I α ρ).length ≤ B.length * 2 ^ (2 * t + 1) :=
      Nat.le_trans hBbig (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs))
    have hMbound := dart_hMbound_of_log_budget hN hM ht
    obtain ⟨u, huU, hu_good⟩ := realProtocol_projection_lemma I J M t α ρ A B U
      hInd hJdisj (by omega) hAdense hAne hBnd hBsub hB_big' hUx_nd hUx_sub hU_big hUK hMbound
    obtain ⟨x, hxA, rfl⟩ := List.mem_map.mp huU
    have hfilt_pos :
        0 < (B.filter fun y => J.all fun v => y v (x v) == z v).length := by
      by_contra h0
      have h0' : (B.filter fun y => J.all fun v => y v (x v) == z v).length = 0 := by omega
      rw [h0', Nat.mul_zero] at hu_good
      omega
    obtain ⟨y, hy_mem⟩ := List.exists_mem_of_length_pos hfilt_pos
    obtain ⟨hyB, hyJ⟩ := List.mem_filter.mp hy_mem
    have hyJ_all := List.all_eq_true.mp hyJ
    refine ⟨x, hxA, y, hyB, ?_⟩
    funext v
    dsimp only [indAssign, indexGadget]
    by_cases hvI : v ∈ I
    · have hyF := hBsub y hyB
      have hy_all := List.all_eq_true.mp (List.mem_filter.mp hyF).2 v hvI
      rw [hAfix x hxA v hvI, eq_of_beq hy_all, hzI v hvI]
    · exact eq_of_beq (hyJ_all v (hJcov v hvI))

/-- Corollary for search relations: if output `out` is valid on every pair `(x, y) ∈ A × B`
under `liftedRel R (M^5)` (`R (indAssign x y) out`), then `R z out` holds for **every**
`z : Assignment N` agreeing with `ρ` on `I`. -/
theorem gpw_dense_rectangle_covers_all_z {N M s t : Nat} {αOut : Type}
    {R : Assignment N → αOut → Prop}
    (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
    (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5)))
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (ht : t ≤ N * Nat.log 2 M) (hs : s ≤ 2 * t + 1)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAne : A ≠ []) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A J M)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ s)
    {out : αOut} (hrect : ∀ x ∈ A, ∀ y ∈ B, liftedRel R (M ^ 5) x y out)
    (z : Assignment N) (hzI : ∀ v ∈ I, z v = ρ v) :
    R z out := by
  obtain ⟨x, hxA, y, hyB, rfl⟩ := gpw_dense_fiber_covers_all_z I J α ρ A B hN hM ht hs
    hInd hJnd hJdisj hJcov hAnd hAne hAfix hAdense hBnd hBsub hBbig z hzI
  exact hrect x hxA y hyB

/-- Boolean predicate checking whether a `CarvedPiece` preserves at least half of Bob's expected
fiber density in `B1` across **every** pattern `ρK ∈ allBoolOn p.K`. -/
def pieceThickAllBoolB {N m : Nat} (B1 : List (YDom N m)) (p : CarvedPiece N m) : Bool :=
  (allBoolOn p.K).all fun ρK =>
    decide (B1.length ≤ 2 * 2 ^ p.K.length *
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)

/-- Computable selector returning the first piece in `pieces` satisfying `pieceThickAllBoolB B1`. -/
def findThickPiece? {N m : Nat} (B1 : List (YDom N m)) (pieces : List (CarvedPiece N m)) :
    Option (CarvedPiece N m) :=
  pieces.find? (pieceThickAllBoolB B1)

private def badRhoForPiece {N m : Nat} (B1 : List (YDom N m)) (p : CarvedPiece N m) :
    Fin N → Bool :=
  ((allBoolOn p.K).find? fun ρK =>
    !decide (B1.length ≤ 2 * 2 ^ p.K.length *
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)).getD (fun _ => false)

private theorem pieceThickAllBoolB_false_badRho {N m : Nat}
    (B1 : List (YDom N m)) (p : CarvedPiece N m)
    (hfalse : pieceThickAllBoolB B1 p = false) :
    ¬ (B1.length ≤ 2 * 2 ^ p.K.length *
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == badRhoForPiece B1 p v).length) := by
  dsimp only [pieceThickAllBoolB] at hfalse
  have hex : ∃ ρK ∈ allBoolOn p.K,
      decide (B1.length ≤ 2 * 2 ^ p.K.length *
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) = false := by
    by_contra hnone
    have hall : (allBoolOn p.K).all (fun ρK =>
        decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)) = true := by
      refine List.all_eq_true.mpr fun ρK hmem => ?_
      by_contra hnf
      have hf : decide _ = false := Bool.eq_false_iff.mpr hnf
      exact hnone ⟨ρK, hmem, hf⟩
    rw [hall] at hfalse
    cases hfalse
  obtain ⟨ρ0, hρ0mem, hρ0false⟩ := hex
  have hfind_ne : ((allBoolOn p.K).find? fun ρK =>
      !decide (B1.length ≤ 2 * 2 ^ p.K.length *
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)) ≠ none := by
    intro hn
    have hnone := List.find?_eq_none.mp hn ρ0 hρ0mem
    rw [hρ0false] at hnone
    simp at hnone
  cases hopt : (allBoolOn p.K).find? fun ρK =>
      !decide (B1.length ≤ 2 * 2 ^ p.K.length *
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) with
  | none => exact False.elim (hfind_ne hopt)
  | some ρbad =>
      have hbad_true := List.find?_some hopt
      have heq : badRhoForPiece B1 p = ρbad := by
        dsimp only [badRhoForPiece]
        rw [hopt]
        rfl
      rw [heq]
      intro hle
      have hdt : decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρbad v).length) = true :=
        decide_eq_true hle
      rw [hdt] at hbad_true
      cases hbad_true

/-- **All-Branch Universal Projection Theorem (`gpw_dense_pieces_universal_projection`):**
Whenever `A` is `M`-dense on `J`, `B1 ⊆ yFiber I α ρ` satisfies
`(yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1)`, and a carved partition `pieces` satisfies
`A.length ≤ 8 * (pieces.flatMap CarvedPiece.elems).length` with `(pieces.flatMap elems).Nodup`,
`findThickPiece? B1 pieces` constructively returns `some p` with `p ∈ pieces` such that **every**
query assignment `ρ' : Fin N → Bool` retains at least half of Bob's expected fiber density:
`B1.length ≤ 2 * 2 ^ p.K.length * (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length`. -/
theorem gpw_dense_pieces_universal_projection {N M t : Nat}
    (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
    (A : List (XDom N (M ^ 5))) (B1 : List (YDom N (M ^ 5)))
    (pieces : List (CarvedPiece N (M ^ 5)))
    (hN : 1 ≤ N) (hM : 256 * N ≤ M) (ht : t ≤ N * Nat.log 2 M)
    (hInd : I.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I)
    (hAdense : MDense A J M) (hAne : A ≠ [])
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ yFiber I α ρ)
    (hB1big : (yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1))
    (hpall : ∀ p ∈ pieces,
      p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v))
    (hflat_nd : (pieces.flatMap CarvedPiece.elems).Nodup)
    (hflat_big : A.length ≤ 8 * (pieces.flatMap CarvedPiece.elems).length) :
    ∃ p : CarvedPiece N (M ^ 5),
      findThickPiece? B1 pieces = some p ∧ p ∈ pieces ∧
      ∀ ρ' : Fin N → Bool,
        B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
  have hfind_ne : findThickPiece? B1 pieces ≠ none := by
    intro hnone
    have hnone_all : ∀ p ∈ pieces, pieceThickAllBoolB B1 p = false := by
      intro p hp
      exact Bool.eq_false_iff.mpr fun ht => by
        have hm := List.find?_eq_none.mp hnone p hp
        exact hm ht
    let U : List (TaggedX N (M ^ 5)) :=
      pieces.flatMap fun p => p.elems.map fun x => ⟨x, p.K, badRhoForPiece B1 p⟩
    have hUx_eq : U.map TaggedX.x = pieces.flatMap CarvedPiece.elems := by
      have haux : ∀ ps : List (CarvedPiece N (M ^ 5)),
          (ps.flatMap fun p => p.elems.map fun x =>
            (⟨x, p.K, badRhoForPiece B1 p⟩ : TaggedX N (M ^ 5))).map TaggedX.x =
          ps.flatMap CarvedPiece.elems := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
            rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
            congr 1
            exact List.map_id _
      exact haux pieces
    have hUx_nd : (U.map TaggedX.x).Nodup := hUx_eq ▸ hflat_nd
    have hUx_sub : ∀ u ∈ U, u.x ∈ A := by
      intro u hu
      obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
      exact (hpall p hp).2.2.2.1 x hx
    have hU_big : A.length ≤ 8 * U.length := by
      have hUlen : U.length = (pieces.flatMap CarvedPiece.elems).length := by
        rw [← List.length_map (f := TaggedX.x), hUx_eq]
      omega
    have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := by
      intro u hu
      obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hup
      exact ⟨(hpall p hp).1, (hpall p hp).2.1, (hpall p hp).2.2.1⟩
    have hMbound := dart_hMbound_of_log_budget hN hM ht
    obtain ⟨u, huU, hu_good⟩ := realProtocol_projection_lemma I J M t α ρ A B1 U
      hInd hJdisj (by omega) hAdense hAne hB1nd hB1sub hB1big hUx_nd hUx_sub hU_big hUK hMbound
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp huU
    obtain ⟨x_u, hxu_mem, rfl⟩ := List.mem_map.mp hup
    have hfix := (hpall p hp).2.2.2.2 x_u hxu_mem
    have hfilt_eq :
        (B1.filter fun y => p.K.all fun v => y v (x_u v) == badRhoForPiece B1 p v) =
        (B1.filter fun y => p.K.all fun v => y v (p.β v) == badRhoForPiece B1 p v) := by
      refine gpw_filter_congr B1 fun y _ => gpw_all_congr fun v hv => ?_
      rw [hfix v hv]
    rw [hfilt_eq] at hu_good
    exact pieceThickAllBoolB_false_badRho B1 p (hnone_all p hp) hu_good
  cases hopt : findThickPiece? B1 pieces with
  | none => exact False.elim (hfind_ne hopt)
  | some p =>
      have hp_mem : p ∈ pieces := List.mem_of_find?_eq_some hopt
      have hp_thick : pieceThickAllBoolB B1 p = true := List.find?_some hopt
      refine ⟨p, rfl, hp_mem, fun ρ' => ?_⟩
      obtain ⟨ρK, hρK_mem, hρK_ag⟩ := exists_mem_allBoolOn_agree p.K (hpall p hp_mem).2.1 ρ'
      dsimp only [pieceThickAllBoolB] at hp_thick
      have hdec : decide (B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) = true :=
        List.all_eq_true.mp hp_thick ρK hρK_mem
      have hle : B1.length ≤ 2 * 2 ^ p.K.length *
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length :=
        of_decide_eq_true hdec
      have hfilt_eq :
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρK v) =
          (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
        refine gpw_filter_congr B1 fun y _ => gpw_all_congr fun v hv => ?_
        rw [hρK_ag v hv]
      rwa [← hfilt_eq]

end PNP.GPWBlockMinEntropyDensityRestore
