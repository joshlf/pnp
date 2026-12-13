/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import PNP.DeterministicQueryLiftingCore
import PNP.Ang87ObservationTableCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.Cha07NOFRoundEliminationCore

/-!
# Deterministic One-Way Communication Complexity & Communication Matrices (`AJL03` §2)

This module formalizes Section 2 of Jan Arpe, Andreas Jakoby, and Maciej Liśkiewicz,
*"One-Way Communication Complexity of Symmetric Boolean Functions"* (ECCC TR03-083,
`https://eccc.weizmann.ac.il/report/2003/083/`):

1. **Communication Matrices (`Mat m n Alph`), `#row(M)`, and `#col(M)`:**
   - Defines `(m + 1) × (n + 1)` matrices `Mat m n Alph := Fin (m + 1) → Fin (n + 1) → Alph`,
     row vectors `rowVec`, row equivalence `rowEq` (`i ∼_M j`), matrix transpose `Mat.transpose`,
     and distinct row/column counts `numRows` (`#row(M)`) and `numCols` (`#col(M)`).
   - Proves exact cardinality, pigeonhole coincidence (`numRows M < m + 1 ↔ ∃ i < j, rowEq M i j`),
     row-equivalence invariance (`numRows_eq_of_rowEq_equiv`), and an exact equality with
     `PNP.Ang87ObservationTableCore.distinctRows` (`distinctRows_matToObsTable`).
2. **One-Way Protocols (`OneWayAliceProto`, `OneWayBobProto`) & Inline `Fact 1`:**
   - Defines deterministic one-way protocols (`A → B` and `B → A`), exact message-count
     bounds `HasOneWayAliceSize` / `HasOneWayBobSize`, and optimal sizes `oneWayAliceSize` /
     `oneWayBobSize`.
   - Proves **Fact 1** inline (`fact1_oneWayAliceSize_eq_numRows`, `fact1_oneWayBobSize_eq_numCols`):
     `S^{A → B}(f) = #row(M_f)` and `S^{B → A}(f) = #col(M_f)`, with explicit optimal protocols.
3. **Bridges to Two-Way Protocols, Partitions, Fooling Sets, and One-Way NOF Protocols:**
   - Compiles `OneWayAliceProto` to `DetCommProtocol` (`HasCCCost f (Nat.clog 2 S + 1)`) and
     `MonoRectPartition` (`HasRectPartition f (2 * S)`).
   - Proves that every `b`-fooling set (`IsFoolingSet`) satisfies `S.length ≤ #row(M_f)` and
     `S.length ≤ #col(M_f)`.
   - Establishes a two-party (`m = 0`) equivalence between `OneWayAliceProto` and
     `PNP.Cha07NOFRoundEliminationCore.OneWayNOFDet 0`.
-/

set_option autoImplicit false

namespace PNP.HankelDeterministicCCCore

open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition)
open PNP.Ang87ObservationTableCore (ObsTable rowSig distinctRows)
open PNP.GPWQueryToCommClassLiftingCore (IsFoolingSet)
open PNP.Cha07NOFRoundEliminationCore (MPJInput SameExcept OneWayNOFDet)

/-! ## Section 1: Finite Matrices, Row Equivalence, `#row`, `#col`, and `Ang87` Bridge -/

section Matrices

/-- An `(m + 1) × (n + 1)` matrix over alphabet `Σ` with rows `0..m` and columns `0..n`. -/
abbrev Mat (m n : Nat) (Alph : Type) : Type := Fin (m + 1) → Fin (n + 1) → Alph

/-- Communication matrix `M_f ∈ Mat m n Alph` associated to `f : Fin (m + 1) → Fin (n + 1) → Alph`. -/
def commMat {m n : Nat} {Alph : Type} (f : Fin (m + 1) → Fin (n + 1) → Alph) : Mat m n Alph := f

/-- Row `i` of `M` as a list of length `n + 1`. -/
def rowVec {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i : Fin (m + 1)) : List Alph :=
  List.ofFn (fun j : Fin (n + 1) => M i j)

/-- Row equivalence `i ∼_M j`: rows `i` and `j` of `M` agree in every column. -/
def rowEq {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i j : Fin (m + 1)) : Prop :=
  ∀ y : Fin (n + 1), M i y = M j y

/-- Transpose `Mᵀ ∈ Mat n m Alph` swapping rows and columns. -/
def Mat.transpose {m n : Nat} {Alph : Type} (M : Mat m n Alph) : Mat n m Alph :=
  fun j i => M i j

/-- Double transpose recovers `M` identically. -/
@[simp] theorem Mat.transpose_transpose {m n : Nat} {Alph : Type} (M : Mat m n Alph) :
    M.transpose.transpose = M := rfl

/-- `rowVec M i` has length `n + 1`. -/
@[simp] theorem rowVec_length {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i : Fin (m + 1)) :
    (rowVec M i).length = n + 1 := by
  simp [rowVec]

/-- Element access into `rowVec M i` at column `k`. -/
@[simp] theorem rowVec_getElem {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i : Fin (m + 1))
    (k : Nat) (hk : k < (rowVec M i).length) :
    let r := rowVec M i
    r[k]'hk = M i ⟨k, by simpa [rowVec] using hk⟩ := by
  dsimp only [rowVec]
  exact List.getElem_ofFn hk

/-- Two rows have equal `rowVec` iff they are row-equivalent (`i ∼_M j`). -/
theorem rowEq_iff_rowVec_eq {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i j : Fin (m + 1)) :
    rowEq M i j ↔ rowVec M i = rowVec M j := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      have hk : k < n + 1 := by simpa [rowVec] using hk1
      have h1 := rowVec_getElem M i k hk1
      have h2 := rowVec_getElem M j k hk2
      dsimp only at h1 h2
      rw [h1, h2]
      exact h ⟨k, hk⟩
  · intro h y
    have hk1 : y.val < (rowVec M i).length := by simp [y.isLt]
    have hk2 : y.val < (rowVec M j).length := by simp [y.isLt]
    have hget := congrArg (fun l : List Alph => l[y.val]?) h
    rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hget
    injection hget with heq
    have h1 := rowVec_getElem M i y.val hk1
    have h2 := rowVec_getElem M j y.val hk2
    dsimp only at h1 h2
    exact h1.symm.trans (heq.trans h2)

/-- Row equivalence is reflexive. -/
theorem rowEq_refl {m n : Nat} {Alph : Type} (M : Mat m n Alph) (i : Fin (m + 1)) : rowEq M i i :=
  fun _ => rfl

/-- Row equivalence is symmetric. -/
theorem rowEq_symm {m n : Nat} {Alph : Type} (M : Mat m n Alph) {i j : Fin (m + 1)}
    (h : rowEq M i j) : rowEq M j i :=
  fun y => (h y).symm

/-- Row equivalence is transitive. -/
theorem rowEq_trans {m n : Nat} {Alph : Type} (M : Mat m n Alph) {i j k : Fin (m + 1)}
    (h1 : rowEq M i j) (h2 : rowEq M j k) : rowEq M i k :=
  fun y => (h1 y).trans (h2 y)

/-- Deduplicated list of distinct row vectors of `M`. -/
def distinctRowVectors {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) : List (List Alph) :=
  ((List.finRange (m + 1)).map (rowVec M)).dedup

/-- Number of distinct rows `#row(M)` of an `(m + 1) × (n + 1)` matrix `M`. -/
def numRows {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) : Nat :=
  (distinctRowVectors M).length

/-- Number of distinct columns `#col(M) := #row(Mᵀ)` of `M`. -/
def numCols {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) : Nat :=
  numRows M.transpose

/-- `#row(Mᵀ) = #col(M)`. -/
@[simp] theorem numRows_transpose {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numRows M.transpose = numCols M := rfl

/-- `#col(Mᵀ) = #row(M)`. -/
@[simp] theorem numCols_transpose {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numCols M.transpose = numRows M := rfl

/-- `distinctRowVectors M` is duplicate-free. -/
theorem distinctRowVectors_nodup {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    (distinctRowVectors M).Nodup :=
  List.nodup_dedup _

/-- Membership in `distinctRowVectors M` characterizes realized row vectors. -/
theorem mem_distinctRowVectors_iff {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph)
    (v : List Alph) : v ∈ distinctRowVectors M ↔ ∃ i : Fin (m + 1), rowVec M i = v := by
  simp [distinctRowVectors, List.mem_dedup, List.mem_map]

/-- Every element of `distinctRowVectors M` has length `n + 1`. -/
theorem length_eq_of_mem_distinctRowVectors {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (M : Mat m n Alph) {v : List Alph} (hv : v ∈ distinctRowVectors M) : v.length = n + 1 := by
  obtain ⟨i, rfl⟩ := (mem_distinctRowVectors_iff M v).mp hv
  exact rowVec_length M i

/-- `#row(M)` equals the cardinality of the `Finset` image of `rowVec M` over `Fin (m + 1)`. -/
theorem numRows_eq_card_image {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numRows M = (Finset.univ.image (rowVec M)).card := by
  unfold numRows distinctRowVectors
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext v
  simp [List.mem_map]

/-- Every `(m + 1) × (n + 1)` matrix has at least `1` distinct row (`1 ≤ #row(M)`). -/
theorem numRows_pos {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    1 ≤ numRows M := by
  rw [numRows_eq_card_image]
  exact Finset.card_pos.mpr ⟨rowVec M ⟨0, Nat.zero_lt_succ m⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Every `(m + 1) × (n + 1)` matrix has at most `m + 1` distinct rows (`#row(M) ≤ m + 1`). -/
theorem numRows_le {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numRows M ≤ m + 1 := by
  rw [numRows_eq_card_image]
  exact Finset.card_image_le.trans (by simp)

/-- Every `(m + 1) × (n + 1)` matrix has at least `1` distinct column (`1 ≤ #col(M)`). -/
theorem numCols_pos {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    1 ≤ numCols M :=
  numRows_pos M.transpose

/-- Every `(m + 1) × (n + 1)` matrix has at most `n + 1` distinct columns (`#col(M) ≤ n + 1`). -/
theorem numCols_le {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numCols M ≤ n + 1 :=
  numRows_le M.transpose

/-- `#row(M) = m + 1` if and only if all rows of `M` are pairwise distinct. -/
theorem numRows_eq_succ_iff {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numRows M = m + 1 ↔ ∀ i j : Fin (m + 1), rowEq M i j → i = j := by
  rw [numRows_eq_card_image]
  constructor
  · intro hcard i j hij
    by_contra hne
    have heq : rowVec M i = rowVec M j := (rowEq_iff_rowVec_eq M i j).mp hij
    have himg : Finset.univ.image (rowVec M) = (Finset.univ.erase i).image (rowVec M) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hki : k = i
        · subst hki
          exact ⟨j, ⟨fun h => hne h.symm, trivial⟩, heq.symm⟩
        · exact ⟨k, ⟨hki, trivial⟩, rfl⟩
      · rintro ⟨k, _, rfl⟩
        exact ⟨k, rfl⟩
    have hlt : (Finset.univ.image (rowVec M)).card < m + 1 := by
      rw [himg]
      have h1 : ((Finset.univ.erase i).image (rowVec M)).card ≤ (Finset.univ.erase i).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.erase i).card < (Finset.univ : Finset (Fin (m + 1))).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_univ i)
      have h3 : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
      omega
    omega
  · intro hinj
    have hinj' : Function.Injective (rowVec M) := fun i j h =>
      hinj i j ((rowEq_iff_rowVec_eq M i j).mpr h)
    rw [Finset.card_image_of_injective Finset.univ hinj']
    simp

/-- `#row(M) < m + 1` if and only if there exist two distinct row indices `i < j` with `i ∼_M j`. -/
theorem numRows_lt_iff_exists_rowEq {m n : Nat} {Alph : Type} [DecidableEq Alph] (M : Mat m n Alph) :
    numRows M < m + 1 ↔ ∃ i j : Fin (m + 1), i.val < j.val ∧ rowEq M i j := by
  have hle := numRows_le M
  constructor
  · intro hlt
    have hne : numRows M ≠ m + 1 := Nat.ne_of_lt hlt
    have hnot : ¬ ∀ i j : Fin (m + 1), rowEq M i j → i = j :=
      fun h => hne ((numRows_eq_succ_iff M).mpr h)
    push Not at hnot
    obtain ⟨i, j, hij, hneij⟩ := hnot
    rcases Nat.lt_trichotomy i.val j.val with h1 | h2 | h3
    · exact ⟨i, j, h1, hij⟩
    · exact absurd (Fin.ext h2) hneij
    · exact ⟨j, i, h3, rowEq_symm M hij⟩
  · rintro ⟨i, j, hlt, hij⟩
    by_contra hge
    have heq : numRows M = m + 1 := by omega
    have := (numRows_eq_succ_iff M).mp heq i j hij
    subst this
    omega

/-- Invariance of `#row` under a surjective row index map preserving `rowEq`. -/
theorem numRows_eq_of_rowEq_equiv {m n m' n' : Nat} {Alph Alph' : Type}
    [DecidableEq Alph] [DecidableEq Alph'] (M : Mat m n Alph) (M' : Mat m' n' Alph')
    (φ : Fin (m' + 1) → Fin (m + 1)) (hsurj : Function.Surjective φ)
    (hequiv : ∀ a b : Fin (m' + 1), rowEq M' a b ↔ rowEq M (φ a) (φ b)) :
    numRows M' = numRows M := by
  classical
  rw [numRows_eq_card_image, numRows_eq_card_image]
  have hle1 : (Finset.univ.image (rowVec M')).card ≤ (Finset.univ.image (rowVec M)).card := by
    let g : List Alph' → List Alph := fun v =>
      if h : v ∈ Finset.univ.image (rowVec M') then
        rowVec M (φ (Classical.choose (Finset.mem_image.mp h)))
      else []
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro v hv
      have hm : v ∈ Finset.univ.image (rowVec M') := hv
      dsimp only [g]
      split_ifs
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (rowVec M) (Finset.mem_univ _))
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hm₁ : v₁ ∈ Finset.univ.image (rowVec M') := hv₁
      have hm₂ : v₂ ∈ Finset.univ.image (rowVec M') := hv₂
      dsimp only [g] at hEq
      split_ifs at hEq
      have ha₁ := (Finset.mem_image.mp hm₁).choose_spec.2
      have ha₂ := (Finset.mem_image.mp hm₂).choose_spec.2
      have hr : rowEq M (φ (Finset.mem_image.mp hm₁).choose)
          (φ (Finset.mem_image.mp hm₂).choose) := (rowEq_iff_rowVec_eq M _ _).mpr hEq
      have hr' : rowEq M' (Finset.mem_image.mp hm₁).choose (Finset.mem_image.mp hm₂).choose :=
        (hequiv _ _).mpr hr
      rw [← ha₁, ← ha₂]
      exact (rowEq_iff_rowVec_eq M' _ _).mp hr'
  have hle2 : (Finset.univ.image (rowVec M)).card ≤ (Finset.univ.image (rowVec M')).card := by
    let hfun : List Alph → List Alph' := fun w =>
      if h : w ∈ Finset.univ.image (rowVec M) then
        rowVec M' (Classical.choose (hsurj (Classical.choose (Finset.mem_image.mp h))))
      else []
    refine Finset.card_le_card_of_injOn hfun ?_ ?_
    · intro w hw
      have hm : w ∈ Finset.univ.image (rowVec M) := hw
      dsimp only [hfun]
      split_ifs
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (rowVec M') (Finset.mem_univ _))
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hm₁ : w₁ ∈ Finset.univ.image (rowVec M) := hw₁
      have hm₂ : w₂ ∈ Finset.univ.image (rowVec M) := hw₂
      dsimp only [hfun] at hEq
      split_ifs at hEq
      have hx₁ := (Finset.mem_image.mp hm₁).choose_spec.2
      have hx₂ := (Finset.mem_image.mp hm₂).choose_spec.2
      have hφ₁ : φ (Classical.choose (hsurj (Finset.mem_image.mp hm₁).choose)) =
          (Finset.mem_image.mp hm₁).choose :=
        Classical.choose_spec (hsurj _)
      have hφ₂ : φ (Classical.choose (hsurj (Finset.mem_image.mp hm₂).choose)) =
          (Finset.mem_image.mp hm₂).choose :=
        Classical.choose_spec (hsurj _)
      have hr' : rowEq M' (Classical.choose (hsurj (Finset.mem_image.mp hm₁).choose))
          (Classical.choose (hsurj (Finset.mem_image.mp hm₂).choose)) :=
        (rowEq_iff_rowVec_eq M' _ _).mpr hEq
      have hr : rowEq M (Finset.mem_image.mp hm₁).choose (Finset.mem_image.mp hm₂).choose := by
        rw [← hφ₁, ← hφ₂]
        exact (hequiv _ _).mp hr'
      rw [← hx₁, ← hx₂]
      exact (rowEq_iff_rowVec_eq M _ _).mp hr
  omega

/-- Invariance of `#col` under a surjective column index map preserving column equality. -/
theorem numCols_eq_of_colEq_equiv {m n m' n' : Nat} {Alph Alph' : Type}
    [DecidableEq Alph] [DecidableEq Alph'] (M : Mat m n Alph) (M' : Mat m' n' Alph')
    (ψ : Fin (n' + 1) → Fin (n + 1)) (hsurj : Function.Surjective ψ)
    (hequiv : ∀ a b : Fin (n' + 1), rowEq M'.transpose a b ↔ rowEq M.transpose (ψ a) (ψ b)) :
    numCols M' = numCols M :=
  numRows_eq_of_rowEq_equiv M.transpose M'.transpose ψ hsurj hequiv

/-- Encode any Boolean communication matrix `M : Mat m n Bool` as an Angluin observation table
`ObsTable Nat` whose row signatures coincide with `rowVec M`. -/
def matToObsTable {m n : Nat} (M : Mat m n Bool) : ObsTable Nat where
  S := (List.finRange (m + 1)).map (fun i => [i.val])
  E := (List.finRange (n + 1)).map (fun j => [j.val])
  T w := match w with
    | [i, j] => if hi : i < m + 1 then if hj : j < n + 1 then M ⟨i, hi⟩ ⟨j, hj⟩ else false else false
    | _ => false

/-- For every `i : Fin (m + 1)`, `rowSig (matToObsTable M) [i.val] = rowVec M i`. -/
theorem rowSig_matToObsTable {m n : Nat} (M : Mat m n Bool) (i : Fin (m + 1)) :
    rowSig (matToObsTable M) [i.val] = rowVec M i := by
  unfold rowSig matToObsTable rowVec
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk : k < n + 1 := by simpa using hk1
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_ofFn]
    simp [i.isLt, hk]

/-- Exact anchor equality with `PNP.Ang87ObservationTableCore.distinctRows`:
`distinctRows (matToObsTable M) = numRows M`. -/
theorem distinctRows_matToObsTable {m n : Nat} (M : Mat m n Bool) :
    distinctRows (matToObsTable M) = numRows M := by
  unfold distinctRows numRows distinctRowVectors PNP.Ang87ObservationTableCore.distinctRowList
  have hcongr : List.map (rowSig (matToObsTable M) ∘ fun i : Fin (m + 1) => [i.val])
      (List.finRange (m + 1)) = List.map (rowVec M) (List.finRange (m + 1)) := by
    refine List.map_congr_left fun i _ => ?_
    exact rowSig_matToObsTable M i
  change (List.map (rowSig (matToObsTable M))
      (List.map (fun i : Fin (m + 1) => [i.val]) (List.finRange (m + 1)))).dedup.length =
    ((List.finRange (m + 1)).map (rowVec M)).dedup.length
  rw [List.map_map, hcongr]

/-- Transpose version of the `Ang87` anchor equality:
`distinctRows (matToObsTable M.transpose) = numCols M`. -/
theorem distinctRows_matToObsTable_transpose {m n : Nat} (M : Mat m n Bool) :
    distinctRows (matToObsTable M.transpose) = numCols M :=
  distinctRows_matToObsTable M.transpose

end Matrices

/-! ## Section 2: Deterministic One-Way Protocols (`OneWayAliceProto`, `OneWayBobProto`) & `Fact 1` -/

section OneWayProtocols

/-- Deterministic one-way communication protocol of type `A → B`: Alice sends a message in
`Fin msgCap` (`0 < msgCap`) and Bob computes the output from the message and `y : Y`. -/
structure OneWayAliceProto (X Y Alph : Type) where
  -- Message alphabet cardinality (`0 < msgCap`).
  msgCap : Nat
  -- Nonemptiness witness for the message alphabet.
  hPos : 0 < msgCap
  -- Alice's encoding function.
  send : X → Fin msgCap
  -- Bob's decoding function.
  decode : Fin msgCap → Y → Alph

/-- Deterministic one-way communication protocol of type `B → A`: Bob sends a message in
`Fin msgCap` (`0 < msgCap`) and Alice computes the output from the message and `x : X`. -/
structure OneWayBobProto (X Y Alph : Type) where
  -- Message alphabet cardinality (`0 < msgCap`).
  msgCap : Nat
  -- Nonemptiness witness for the message alphabet.
  hPos : 0 < msgCap
  -- Bob's encoding function.
  send : Y → Fin msgCap
  -- Alice's decoding function.
  decode : Fin msgCap → X → Alph

/-- Evaluate a `OneWayAliceProto` on inputs `(x, y)`. -/
def OneWayAliceProto.eval {X Y Alph : Type} (P : OneWayAliceProto X Y Alph) (x : X) (y : Y) : Alph :=
  P.decode (P.send x) y

/-- Evaluate a `OneWayBobProto` on inputs `(x, y)`. -/
def OneWayBobProto.eval {X Y Alph : Type} (P : OneWayBobProto X Y Alph) (x : X) (y : Y) : Alph :=
  P.decode (P.send y) x

/-- Predicate asserting that `P : OneWayAliceProto X Y Alph` computes `f : X → Y → Alph`. -/
def OneWayAliceProto.Computes {X Y Alph : Type} (P : OneWayAliceProto X Y Alph) (f : X → Y → Alph) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- Predicate asserting that `P : OneWayBobProto X Y Alph` computes `f : X → Y → Alph`. -/
def OneWayBobProto.Computes {X Y Alph : Type} (P : OneWayBobProto X Y Alph) (f : X → Y → Alph) : Prop :=
  ∀ x y, P.eval x y = f x y

/-- Convert a `B → A` protocol for `(x, y) ↦ f x y` into an `A → B` protocol for `(y, x) ↦ f x y`. -/
def OneWayBobProto.toAlice {X Y Alph : Type} (P : OneWayBobProto X Y Alph) : OneWayAliceProto Y X Alph :=
  ⟨P.msgCap, P.hPos, P.send, P.decode⟩

/-- Convert an `A → B` protocol for `(y, x) ↦ f x y` into a `B → A` protocol for `(x, y) ↦ f x y`. -/
def OneWayAliceProto.toBob {X Y Alph : Type} (P : OneWayAliceProto Y X Alph) : OneWayBobProto X Y Alph :=
  ⟨P.msgCap, P.hPos, P.send, P.decode⟩

/-- `HasOneWayAliceSize f k`: `f` admits a deterministic `A → B` protocol of size at most `k`. -/
def HasOneWayAliceSize {X Y Alph : Type} (f : X → Y → Alph) (k : Nat) : Prop :=
  ∃ P : OneWayAliceProto X Y Alph, P.msgCap ≤ k ∧ P.Computes f

/-- `HasOneWayBobSize f k`: `f` admits a deterministic `B → A` protocol of size at most `k`. -/
def HasOneWayBobSize {X Y Alph : Type} (f : X → Y → Alph) (k : Nat) : Prop :=
  ∃ P : OneWayBobProto X Y Alph, P.msgCap ≤ k ∧ P.Computes f

/-- `HasOneWayBobSize f k` is equivalent to `HasOneWayAliceSize (fun y x => f x y) k`. -/
theorem hasOneWayBobSize_iff_swap {X Y Alph : Type} (f : X → Y → Alph) (k : Nat) :
    HasOneWayBobSize f k ↔ HasOneWayAliceSize (fun y x => f x y) k := by
  constructor
  · rintro ⟨P, hle, hcomp⟩
    exact ⟨P.toAlice, hle, fun y x => hcomp x y⟩
  · rintro ⟨P, hle, hcomp⟩
    exact ⟨P.toBob, hle, fun x y => hcomp y x⟩

private theorem hasOneWayAliceSize_exists {X Y Alph : Type} [Fintype X] [Nonempty X]
    (f : X → Y → Alph) : ∃ k, HasOneWayAliceSize f k := by
  refine ⟨Fintype.card X, ⟨Fintype.card X, Fintype.card_pos, fun x => Fintype.equivFin X x,
    fun c y => f ((Fintype.equivFin X).symm c) y⟩, le_rfl, fun x y => ?_⟩
  simp [OneWayAliceProto.eval]

private theorem hasOneWayBobSize_exists {X Y Alph : Type} [Fintype Y] [Nonempty Y]
    (f : X → Y → Alph) : ∃ k, HasOneWayBobSize f k := by
  obtain ⟨k, hk⟩ := hasOneWayAliceSize_exists (fun y x => f x y)
  exact ⟨k, (hasOneWayBobSize_iff_swap f k).mpr hk⟩

/-- Exact deterministic one-way communication size `S^{A → B}(f)`. -/
noncomputable def oneWayAliceSize {X Y Alph : Type} [Fintype X] [Nonempty X]
    (f : X → Y → Alph) : Nat :=
  @Nat.find _ (Classical.decPred _) (hasOneWayAliceSize_exists f)

/-- Exact deterministic one-way communication size `S^{B → A}(f)`. -/
noncomputable def oneWayBobSize {X Y Alph : Type} [Fintype Y] [Nonempty Y]
    (f : X → Y → Alph) : Nat :=
  @Nat.find _ (Classical.decPred _) (hasOneWayBobSize_exists f)

/-- `oneWayAliceSize f` is realized by an actual protocol computing `f`. -/
theorem oneWayAliceSize_spec {X Y Alph : Type} [Fintype X] [Nonempty X] (f : X → Y → Alph) :
    HasOneWayAliceSize f (oneWayAliceSize f) :=
  @Nat.find_spec _ (Classical.decPred _) (hasOneWayAliceSize_exists f)

/-- Minimality: any `A → B` bound `HasOneWayAliceSize f k` implies `oneWayAliceSize f ≤ k`. -/
theorem oneWayAliceSize_le {X Y Alph : Type} [Fintype X] [Nonempty X] {f : X → Y → Alph} {k : Nat}
    (h : HasOneWayAliceSize f k) : oneWayAliceSize f ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (hasOneWayAliceSize_exists f) k h

/-- Characterization: `HasOneWayAliceSize f k ↔ oneWayAliceSize f ≤ k`. -/
theorem hasOneWayAliceSize_iff_le {X Y Alph : Type} [Fintype X] [Nonempty X] (f : X → Y → Alph)
    (k : Nat) : HasOneWayAliceSize f k ↔ oneWayAliceSize f ≤ k := by
  constructor
  · exact oneWayAliceSize_le
  · intro hle
    obtain ⟨P, hP, hcomp⟩ := oneWayAliceSize_spec f
    exact ⟨P, le_trans hP hle, hcomp⟩

/-- `oneWayBobSize f` equals `oneWayAliceSize (fun y x => f x y)`. -/
theorem oneWayBobSize_eq_swap {X Y Alph : Type} [Fintype Y] [Nonempty Y] (f : X → Y → Alph) :
    oneWayBobSize f = oneWayAliceSize (fun y x => f x y) := by
  classical
  unfold oneWayBobSize oneWayAliceSize
  congr 1
  ext k
  exact hasOneWayBobSize_iff_swap f k

/-- Characterization: `HasOneWayBobSize f k ↔ oneWayBobSize f ≤ k`. -/
theorem hasOneWayBobSize_iff_le {X Y Alph : Type} [Fintype Y] [Nonempty Y] (f : X → Y → Alph)
    (k : Nat) : HasOneWayBobSize f k ↔ oneWayBobSize f ≤ k := by
  rw [hasOneWayBobSize_iff_swap, oneWayBobSize_eq_swap]
  exact hasOneWayAliceSize_iff_le (fun y x => f x y) k

/-- Any protocol `P : OneWayAliceProto X Y Alph` whose send map takes at most `k` distinct values
(`(Finset.univ.image P.send).card ≤ k`) compresses to a protocol with `msgCap = card ≤ k`. -/
theorem compressAliceProto {X Y Alph : Type} [Fintype X] [Nonempty X]
    (P : OneWayAliceProto X Y Alph) {f : X → Y → Alph} (hcomp : P.Computes f) :
    HasOneWayAliceSize f (Finset.univ.image P.send).card := by
  let L : List (Fin P.msgCap) := ((List.finRange P.msgCap).filter
    fun c => decide (c ∈ Finset.univ.image P.send))
  have hmem : ∀ x : X, P.send x ∈ L := by
    intro x
    simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hpos : 0 < L.length := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact List.length_pos_of_mem (hmem x₀)
  have hnodup : L.Nodup := (List.nodup_finRange P.msgCap).filter _
  have hlen : L.length = (Finset.univ.image P.send).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext c
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_image, Finset.mem_univ]
  refine ⟨⟨L.length, hpos, fun x => ⟨L.idxOf (P.send x), List.idxOf_lt_length_of_mem (hmem x)⟩,
    fun i y => P.decode (L[i.val]'i.isLt) y⟩, Nat.le_of_eq hlen, fun x y => ?_⟩
  simp only [OneWayAliceProto.eval, List.getElem_idxOf]
  exact hcomp x y

/-- **Fact 1 (Lower Bound):** For any `P : OneWayAliceProto` computing `f : Fin (m + 1) → Fin (n + 1) → Alph`,
the number of distinct rows `#row(M_f)` is bounded above by the number of distinct transmitted messages
and by `P.msgCap`. -/
theorem oneWayAliceProto_numRows_le {m n : Nat} {Alph : Type} [DecidableEq Alph]
    {f : Fin (m + 1) → Fin (n + 1) → Alph} (P : OneWayAliceProto (Fin (m + 1)) (Fin (n + 1)) Alph)
    (hcomp : P.Computes f) :
    numRows (commMat f) ≤ (Finset.univ.image P.send).card ∧ numRows (commMat f) ≤ P.msgCap := by
  have hle1 : numRows (commMat f) ≤ (Finset.univ.image P.send).card := by
    rw [numRows_eq_card_image]
    let g : Fin P.msgCap → List Alph := fun c =>
      if h : c ∈ Finset.univ.image P.send then
        rowVec (commMat f) (Classical.choose (Finset.mem_image.mp h))
      else []
    have hsub : Finset.univ.image (rowVec (commMat f)) ⊆ (Finset.univ.image P.send).image g := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      have hmem : P.send x ∈ Finset.univ.image P.send :=
        Finset.mem_image_of_mem _ (Finset.mem_univ x)
      refine Finset.mem_image.mpr ⟨P.send x, hmem, ?_⟩
      simp only [g, hmem, ↓reduceDIte]
      have hx' := (Finset.mem_image.mp hmem).choose_spec.2
      apply (rowEq_iff_rowVec_eq (commMat f) _ x).mp
      intro y
      dsimp only [commMat]
      rw [← hcomp _ y, ← hcomp x y]
      simp only [OneWayAliceProto.eval, hx']
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hle2 : (Finset.univ.image P.send).card ≤ P.msgCap := by
    calc (Finset.univ.image P.send).card ≤ (Finset.univ : Finset (Fin P.msgCap)).card :=
          Finset.card_le_univ _
      _ = P.msgCap := by simp
  exact ⟨hle1, le_trans hle1 hle2⟩

/-- Explicit optimal `A → B` protocol for `f : Fin (m + 1) → Fin (n + 1) → Alph` of size `#row(M_f)`:
Alice sends the index of `rowVec (commMat f) x` in `distinctRowVectors (commMat f)`. -/
def optimalAliceProto {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) :
    OneWayAliceProto (Fin (m + 1)) (Fin (n + 1)) Alph where
  msgCap := numRows (commMat f)
  hPos := numRows_pos (commMat f)
  send x := ⟨(distinctRowVectors (commMat f)).idxOf (rowVec (commMat f) x),
    List.idxOf_lt_length_of_mem ((mem_distinctRowVectors_iff (commMat f) _).mpr ⟨x, rfl⟩)⟩
  decode c y :=
    let rows := distinctRowVectors (commMat f)
    let row := rows[c.val]'c.isLt
    have hlen : row.length = n + 1 :=
      length_eq_of_mem_distinctRowVectors (commMat f) (List.getElem_mem c.isLt)
    row[y.val]'(by omega)

/-- `optimalAliceProto f` computes `f` on every input pair `(x, y)`. -/
theorem optimalAliceProto_computes {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) : (optimalAliceProto f).Computes f := by
  intro x y
  dsimp only [OneWayAliceProto.eval, optimalAliceProto]
  let rows := distinctRowVectors (commMat f)
  let r := rowVec (commMat f) x
  have hmem : r ∈ rows := (mem_distinctRowVectors_iff (commMat f) r).mpr ⟨x, rfl⟩
  have hlt : rows.idxOf r < rows.length := List.idxOf_lt_length_of_mem hmem
  have hrow : rows[rows.idxOf r]'hlt = r := List.getElem_idxOf hlt
  have hy1 : y.val < (rows[rows.idxOf r]'hlt).length := by
    rw [hrow, rowVec_length]; exact y.isLt
  have hy2 : y.val < r.length := by simp [r, y.isLt]
  have hget := congrArg (fun xs : List Alph => xs[y.val]?) hrow
  rw [List.getElem?_eq_getElem hy1, List.getElem?_eq_getElem hy2] at hget
  injection hget with heq
  exact heq.trans (rowVec_getElem (commMat f) x y.val hy2)

/-- **Fact 1 (`A → B`):** For all `m, n` and `f : Fin (m + 1) → Fin (n + 1) → Alph`,
`S^{A → B}(f) = #row(M_f)`. -/
theorem fact1_oneWayAliceSize_eq_numRows {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) :
    oneWayAliceSize f = numRows (commMat f) := by
  apply le_antisymm
  · exact oneWayAliceSize_le ⟨optimalAliceProto f, le_rfl, optimalAliceProto_computes f⟩
  · obtain ⟨P, hle, hcomp⟩ := oneWayAliceSize_spec f
    exact le_trans (oneWayAliceProto_numRows_le P hcomp).2 hle

/-- **Fact 1 (`B → A`):** For all `m, n` and `f : Fin (m + 1) → Fin (n + 1) → Alph`,
`S^{B → A}(f) = #col(M_f)`. -/
theorem fact1_oneWayBobSize_eq_numCols {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) :
    oneWayBobSize f = numCols (commMat f) := by
  rw [oneWayBobSize_eq_swap, fact1_oneWayAliceSize_eq_numRows]
  rfl

/-- Characterization `HasOneWayAliceSize f k ↔ #row(M_f) ≤ k`. -/
theorem hasOneWayAliceSize_iff_numRows_le {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) (k : Nat) :
    HasOneWayAliceSize f k ↔ numRows (commMat f) ≤ k := by
  rw [hasOneWayAliceSize_iff_le, fact1_oneWayAliceSize_eq_numRows]

/-- Characterization `HasOneWayBobSize f k ↔ #col(M_f) ≤ k`. -/
theorem hasOneWayBobSize_iff_numCols_le {m n : Nat} {Alph : Type} [DecidableEq Alph]
    (f : Fin (m + 1) → Fin (n + 1) → Alph) (k : Nat) :
    HasOneWayBobSize f k ↔ numCols (commMat f) ≤ k := by
  rw [hasOneWayBobSize_iff_le, fact1_oneWayBobSize_eq_numCols]

end OneWayProtocols

/-! ## Section 3: Bridges to `DetCommProtocol`, `MonoRectPartition`, `IsFoolingSet`, & `OneWayNOFDet` -/

section Bridges

private def sendAliceBits {X Y α : Type} (getX : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (getX x) j)
        (sendAliceBits getX j leaf)
        (sendAliceBits getX j (fun low => leaf (2 ^ j + low)))

private theorem sendAliceBits_eval {X Y α : Type} (getX : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (sendAliceBits getX j leaf).eval x y = (leaf (getX x % 2 ^ j)).eval x y
  | 0, leaf => by simp [sendAliceBits, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [sendAliceBits, DetCommProtocol.eval]
      have hdiv : (getX x / 2 ^ j) % 2 = if Nat.testBit (getX x) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (getX x / 2 ^ j) % 2 == 1 with
        | true =>
            have h1 : (getX x / 2 ^ j) % 2 = 1 := eq_of_beq hmod
            simp [h1]
        | false =>
            have h2 : (getX x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (getX x / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : ((getX x / 2 ^ j) % 2 == 1) = true := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (getX x / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : getX x % 2 ^ (j + 1) = getX x % 2 ^ j + 2 ^ j * ((getX x / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (getX x % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (getX x % 2 ^ (j + 1)) % 2 ^ j = getX x % 2 ^ j := by
          rw [Nat.pow_succ]
          exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (getX x % 2 ^ (j + 1)) / 2 ^ j = (getX x / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_right_div_self (getX x) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (getX x / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (getX x) j = true
      · simp only [htb, ↓reduceIte]
        rw [sendAliceBits_eval getX x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv
        simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit
        rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (getX x) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [sendAliceBits_eval getX x y j leaf]
        rw [htbf] at hdiv
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit
        rw [hsplit, Nat.add_zero]

private theorem sendAliceBits_ccCost_le {X Y α : Type} (getX : X → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) →
      (sendAliceBits getX j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [sendAliceBits, DetCommProtocol.ccCost]
      have hL := sendAliceBits_ccCost_le getX j leaf d h
      have hR := sendAliceBits_ccCost_le getX j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

/-- Compile a Boolean `OneWayAliceProto X Y Bool` into a `DetCommProtocol X Y Bool`:
Alice transmits `Nat.clog 2 P.msgCap` bits and Bob outputs the answer bit in `1` bit. -/
def OneWayAliceProto.toDetCommBool {X Y : Type} (P : OneWayAliceProto X Y Bool) :
    DetCommProtocol X Y Bool :=
  sendAliceBits (fun x => (P.send x).val) (Nat.clog 2 P.msgCap) fun c =>
    .bob (fun y => if h : c < P.msgCap then P.decode ⟨c, h⟩ y else false)
      (.leaf false) (.leaf true)

/-- Exact semantic agreement between `P.toDetCommBool` and `P.eval`. -/
theorem OneWayAliceProto.toDetCommBool_eval {X Y : Type} (P : OneWayAliceProto X Y Bool)
    (x : X) (y : Y) : P.toDetCommBool.eval x y = P.eval x y := by
  dsimp only [OneWayAliceProto.toDetCommBool]
  rw [sendAliceBits_eval]
  have hlt : (P.send x).val < 2 ^ Nat.clog 2 P.msgCap :=
    Nat.lt_of_lt_of_le (P.send x).isLt (Nat.le_pow_clog (by decide) P.msgCap)
  rw [Nat.mod_eq_of_lt hlt]
  dsimp only [DetCommProtocol.eval, OneWayAliceProto.eval]
  simp only [(P.send x).isLt, ↓reduceDIte]
  cases P.decode (P.send x) y <;> rfl

/-- Communication cost of `P.toDetCommBool` is at most `Nat.clog 2 P.msgCap + 1`. -/
theorem OneWayAliceProto.toDetCommBool_ccCost_le {X Y : Type} (P : OneWayAliceProto X Y Bool) :
    P.toDetCommBool.ccCost ≤ Nat.clog 2 P.msgCap + 1 := by
  dsimp only [OneWayAliceProto.toDetCommBool]
  have hleaf : ∀ c, (@DetCommProtocol.bob X Y Bool
      (fun y : Y => if h : c < P.msgCap then P.decode ⟨c, h⟩ y else false)
      (.leaf false) (.leaf true)).ccCost ≤ 1 := fun _ => by simp [DetCommProtocol.ccCost]
  have hsb := sendAliceBits_ccCost_le (fun x => (P.send x).val) (Nat.clog 2 P.msgCap) _ 1 hleaf
  omega

/-- Anchor theorem (`DeterministicQueryLiftingCore.HasCCCost`): any Boolean function with
one-way size `HasOneWayAliceSize f S` satisfies `HasCCCost f (Nat.clog 2 S + 1)`. -/
theorem hasOneWayAliceSize_implies_hasCCCost {X Y : Type} {f : X → Y → Bool} {S : Nat}
    (h : HasOneWayAliceSize f S) : HasCCCost f (Nat.clog 2 S + 1) := by
  obtain ⟨P, hle, hcomp⟩ := h
  refine ⟨P.toDetCommBool, ?_, fun x y => by rw [P.toDetCommBool_eval, hcomp]⟩
  have hmono : Nat.clog 2 P.msgCap ≤ Nat.clog 2 S := Nat.clog_mono_right 2 hle
  exact le_trans P.toDetCommBool_ccCost_le (Nat.succ_le_succ hmono)

private def swapDetCommProto {X Y α : Type} :
    DetCommProtocol Y X α → DetCommProtocol X Y α
  | .leaf a => .leaf a
  | .alice g l r => .bob g (swapDetCommProto l) (swapDetCommProto r)
  | .bob g l r => .alice g (swapDetCommProto l) (swapDetCommProto r)

private theorem swapDetCommProto_eval {X Y α : Type} (π : DetCommProtocol Y X α)
    (x : X) (y : Y) : (swapDetCommProto π).eval x y = π.eval y x := by
  induction π with
  | leaf _ => rfl
  | alice g l r ihL ihR =>
      dsimp only [swapDetCommProto, DetCommProtocol.eval]
      cases g y <;> simp [ihL, ihR]
  | bob g l r ihL ihR =>
      dsimp only [swapDetCommProto, DetCommProtocol.eval]
      cases g x <;> simp [ihL, ihR]

private theorem swapDetCommProto_ccCost {X Y α : Type} (π : DetCommProtocol Y X α) :
    (swapDetCommProto π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [swapDetCommProto, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [swapDetCommProto, DetCommProtocol.ccCost, ihL, ihR]

/-- Anchor theorem (`DeterministicQueryLiftingCore.HasCCCost`, `B → A`): any Boolean function with
one-way `B → A` size `HasOneWayBobSize f S` satisfies `HasCCCost f (Nat.clog 2 S + 1)`. -/
theorem hasOneWayBobSize_implies_hasCCCost {X Y : Type} {f : X → Y → Bool} {S : Nat}
    (h : HasOneWayBobSize f S) : HasCCCost f (Nat.clog 2 S + 1) := by
  obtain ⟨P, hle, hcomp⟩ := (hasOneWayBobSize_iff_swap f S).mp h
  refine ⟨swapDetCommProto P.toDetCommBool, ?_, fun x y => ?_⟩
  · rw [swapDetCommProto_ccCost]
    have hmono : Nat.clog 2 P.msgCap ≤ Nat.clog 2 S := Nat.clog_mono_right 2 hle
    exact le_trans P.toDetCommBool_ccCost_le (Nat.succ_le_succ hmono)
  · rw [swapDetCommProto_eval, P.toDetCommBool_eval, hcomp]

private def aliceProtoRects {X Y : Type} (P : OneWayAliceProto X Y Bool) :
    List (MonoRect X Y Bool) :=
  (List.finRange P.msgCap).flatMap fun c =>
    [⟨fun x => P.send x == c, fun y => !(P.decode c y), false⟩,
     ⟨fun x => P.send x == c, fun y => P.decode c y, true⟩]

private theorem aliceProtoRects_length {X Y : Type} (P : OneWayAliceProto X Y Bool) :
    (aliceProtoRects P).length = 2 * P.msgCap := by
  unfold aliceProtoRects
  rw [List.length_flatMap]
  have hconst : (List.map (fun c : Fin P.msgCap => ([⟨fun x => P.send x == c,
      fun y => !(P.decode c y), false⟩,
      ⟨fun x => P.send x == c, fun y => P.decode c y, true⟩] : List (MonoRect X Y Bool)).length)
      (List.finRange P.msgCap)) = List.replicate P.msgCap 2 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hconst, List.sum_replicate, smul_eq_mul]
  omega

private theorem aliceProtoRects_filter_len {X Y : Type} (P : OneWayAliceProto X Y Bool)
    (x : X) (y : Y) :
    ((aliceProtoRects P).filter (fun rc => rc.mem x y)).length = 1 := by
  let p : Fin P.msgCap → List (MonoRect X Y Bool) := fun c =>
    [⟨fun x' => P.send x' == c, fun y' => !(P.decode c y'), false⟩,
     ⟨fun x' => P.send x' == c, fun y' => P.decode c y', true⟩]
  have haux : ∀ l : List (Fin P.msgCap), l.Nodup → P.send x ∈ l →
      ((l.flatMap p).filter (fun rc => rc.mem x y)).length = 1 := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons c cs ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append]
        have hnd' := List.nodup_cons.mp hnd
        by_cases hcx : P.send x = c
        · subst hcx
          have hc1 : ((p (P.send x)).filter (fun rc => rc.mem x y)).length = 1 := by
            dsimp only [p]
            cases hdec : P.decode (P.send x) y <;> simp [MonoRect.mem, hdec]
          have hc2 : ((cs.flatMap p).filter (fun rc => rc.mem x y)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro rc hrc
            obtain ⟨c', hc', hrc'⟩ := List.mem_flatMap.mp hrc
            have hne : P.send x ≠ c' := fun h => hnd'.1 (h ▸ hc')
            simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hrc'
            rcases hrc' with rfl | rfl <;> simp [MonoRect.mem, hne]
          omega
        · have hc1 : ((p c).filter (fun rc => rc.mem x y)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro rc hrc
            simp only [p, List.mem_cons, List.not_mem_nil, or_false] at hrc
            rcases hrc with rfl | rfl <;> simp [MonoRect.mem, hcx]
          have hmem' : P.send x ∈ cs := by
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact absurd rfl hcx
            · exact hmem'
          rw [hc1, Nat.zero_add]
          exact ih hnd'.2 hmem'
  exact haux (List.finRange P.msgCap) (List.nodup_finRange P.msgCap) (List.mem_finRange _)

/-- Anchor bridge (`DeterministicQueryLiftingCore.MonoRectPartition`): compile `P` into a
disjoint monochromatic rectangle partition of size `2 * P.msgCap`. -/
def OneWayAliceProto.toMonoRectPartition {X Y : Type} (P : OneWayAliceProto X Y Bool)
    {f : X → Y → Bool} (hcomp : P.Computes f) : MonoRectPartition f where
  parts := aliceProtoRects P
  covers x y := by
    have hlen : ((aliceProtoRects P).filter (fun rc => rc.mem x y)).length = 1 :=
      aliceProtoRects_filter_len P x y
    have hne : (aliceProtoRects P).filter (fun rc => rc.mem x y) ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    obtain ⟨rc, hrc⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨rc, (List.mem_filter.mp hrc).1, (List.mem_filter.mp hrc).2⟩
  disjoint i j hi hj hne x y hboth := by
    have hlen := aliceProtoRects_filter_len P x y
    let l := aliceProtoRects P
    have hmemi : l[i]'hi ∈ l.filter (fun rc => rc.mem x y) :=
      List.mem_filter.mpr ⟨List.getElem_mem hi, hboth.1⟩
    have hmemj : l[j]'hj ∈ l.filter (fun rc => rc.mem x y) :=
      List.mem_filter.mpr ⟨List.getElem_mem hj, hboth.2⟩
    have haux : ∀ (xs : List (MonoRect X Y Bool)) (i j : Nat) (hi : i < xs.length)
        (hj : j < xs.length), i ≠ j → (xs.filter (fun rc => rc.mem x y)).length ≤ 1 →
        ¬ (xs[i]'hi).mem x y = true ∨ ¬ (xs[j]'hj).mem x y = true := by
      intro xs
      induction xs with
      | nil => intro i _ hi; cases hi
      | cons a as ih =>
          intro i j hi hj hij hlen
          have hsub : (as.filter (fun rc => rc.mem x y)).length ≤ 1 :=
            (List.Sublist.length_le ((List.sublist_cons_self a as).filter _)).trans hlen
          cases i with
          | zero =>
              cases j with
              | zero => exact absurd rfl hij
              | succ j' =>
                  by_cases ha : a.mem x y = true
                  · right
                    intro hmem
                    have hm : as[j']'(by simpa using hj) ∈ as.filter (fun rc => rc.mem x y) :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, hmem⟩
                    have hpos := List.length_pos_of_mem hm
                    simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at hlen
                    omega
                  · exact Or.inl ha
          | succ i' =>
              cases j with
              | zero =>
                  by_cases ha : a.mem x y = true
                  · left
                    intro hmem
                    have hm : as[i']'(by simpa using hi) ∈ as.filter (fun rc => rc.mem x y) :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, hmem⟩
                    have hpos := List.length_pos_of_mem hm
                    simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons] at hlen
                    omega
                  · exact Or.inr ha
              | succ j' =>
                  exact ih i' j' (by simpa using hi) (by simpa using hj) (by omega) hsub
    rcases haux (aliceProtoRects P) i j hi hj hne (by omega) with h | h
    · exact h hboth.1
    · exact h hboth.2
  monochromatic rc hrc x y hm := by
    unfold aliceProtoRects at hrc
    obtain ⟨c, _, hrc'⟩ := List.mem_flatMap.mp hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc'
    rcases hrc' with rfl | rfl
    · simp only [MonoRect.mem, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
      rw [← hcomp x y, OneWayAliceProto.eval, hm.1, hm.2]
    · simp only [MonoRect.mem, Bool.and_eq_true, beq_iff_eq] at hm
      rw [← hcomp x y, OneWayAliceProto.eval, hm.1, hm.2]

/-- Anchor theorem (`DeterministicQueryLiftingCore.HasRectPartition`):
`HasOneWayAliceSize f S → HasRectPartition f (2 * S)`. -/
theorem hasOneWayAliceSize_implies_hasRectPartition {X Y : Type} {f : X → Y → Bool} {S : Nat}
    (h : HasOneWayAliceSize f S) : HasRectPartition f (2 * S) := by
  obtain ⟨P, hle, hcomp⟩ := h
  refine ⟨P.toMonoRectPartition hcomp, ?_⟩
  change (aliceProtoRects P).length ≤ 2 * S
  rw [aliceProtoRects_length]
  omega

private theorem isFoolingSet_length_le_numRows {m n : Nat}
    {f : Fin (m + 1) → Fin (n + 1) → Bool} {b : Bool}
    {S : List (Fin (m + 1) × Fin (n + 1))} (hS : IsFoolingSet f b S) :
    S.length ≤ numRows (commMat f) := by
  rw [numRows_eq_card_image]
  have hinj : Function.Injective (fun p : {q // q ∈ S} => rowVec (commMat f) p.1.1) := by
    intro p q hpq
    by_contra hne
    have hp_ne : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    have heq : rowEq (commMat f) p.1.1 q.1.1 := (rowEq_iff_rowVec_eq (commMat f) _ _).mpr hpq
    have hpv : f p.1.1 p.1.2 = b := hS.val p.1 p.2
    have hqv : f q.1.1 q.1.2 = b := hS.val q.1 q.2
    have h1 : f p.1.1 q.1.2 = b := (heq q.1.2).trans hqv
    have h2 : f q.1.1 p.1.2 = b := (heq p.1.2).symm.trans hpv
    rcases hS.fool p.1 p.2 q.1 q.2 hp_ne with hbad | hbad
    · exact hbad h1
    · exact hbad h2
  have hS_card : Fintype.card {q // q ∈ S} = S.length := by
    rw [Fintype.card_of_subtype S.toFinset (fun x => by simp), List.toFinset_card_of_nodup hS.nodup]
  have hsub : (Finset.univ.image (fun p : {q // q ∈ S} => rowVec (commMat f) p.1.1)).card ≤
      (Finset.univ.image (rowVec (commMat f))).card := by
    refine Finset.card_le_card ?_
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem (rowVec (commMat f)) (Finset.mem_univ p.1.1)
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, hS_card] at hsub
  exact hsub

/-- Anchor theorem (`GPWQueryToCommClassLiftingCore.IsFoolingSet`):
Every `b`-fooling set `S` for `f : Fin (m + 1) → Fin (n + 1) → Bool` satisfies
`S.length ≤ #row(M_f)` and `S.length ≤ #col(M_f)`. -/
theorem isFoolingSet_length_le_numRows_and_numCols {m n : Nat}
    {f : Fin (m + 1) → Fin (n + 1) → Bool} {b : Bool}
    {S : List (Fin (m + 1) × Fin (n + 1))} (hS : IsFoolingSet f b S) :
    S.length ≤ numRows (commMat f) ∧ S.length ≤ numCols (commMat f) := by
  refine ⟨isFoolingSet_length_le_numRows hS, ?_⟩
  let S' : List (Fin (n + 1) × Fin (m + 1)) := S.map Prod.swap
  have hS' : IsFoolingSet (fun y x => f x y) b S' := {
    nodup := hS.nodup.map (fun _ _ h => Prod.swap_inj.mp h)
    val := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hS.val q hq
    fool := fun p hp q hq hne => by
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      have hne₀ : p₀ ≠ q₀ := fun h => hne (by subst h; rfl)
      rcases hS.fool p₀ hp₀ q₀ hq₀ hne₀ with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  }
  have hrow' := isFoolingSet_length_le_numRows hS'
  rw [List.length_map] at hrow'
  exact hrow'

/-- Anchor corollary (`GPWQueryToCommClassLiftingCore.IsFoolingSet`):
`S.length ≤ oneWayAliceSize f` and `S.length ≤ oneWayBobSize f` for any `b`-fooling set `S`. -/
theorem isFoolingSet_length_le_oneWaySizes {m n : Nat}
    {f : Fin (m + 1) → Fin (n + 1) → Bool} {b : Bool}
    {S : List (Fin (m + 1) × Fin (n + 1))} (hS : IsFoolingSet f b S) :
    S.length ≤ oneWayAliceSize f ∧ S.length ≤ oneWayBobSize f := by
  rw [fact1_oneWayAliceSize_eq_numRows, fact1_oneWayBobSize_eq_numCols]
  exact isFoolingSet_length_le_numRows_and_numCols hS

/-- Compile a `OneWayAliceProto (Fin n → Alph) (Fin n) Alph` of capacity `≤ 2 ^ c` into a
two-party (`m = 0`) deterministic one-way NOF protocol `OneWayNOFDet 0 n Alph (fun _ => c)`. -/
def OneWayAliceProto.toOneWayNOFDet {n c : Nat} {Alph : Type}
    (P : OneWayAliceProto (Fin n → Alph) (Fin n) Alph) (hcap : P.msgCap ≤ 2 ^ c) :
    OneWayNOFDet 0 n Alph (fun _ => c) where
  msg _ x _ := ⟨(P.send x.2.2).val, Nat.lt_of_lt_of_le (P.send x.2.2).isLt hcap⟩
  out x tr :=
    if h : (tr 0).val < P.msgCap then P.decode ⟨(tr 0).val, h⟩ x.1
    else P.decode ⟨0, P.hPos⟩ x.1
  msg_nof p x y _ hxy := by
    have hp0 : p = 0 := Fin.ext (by omega)
    subst hp0
    simp only [SameExcept, Fin.castSucc_zero, Fin.val_zero, ↓reduceIte] at hxy
    simp [hxy.2]
  out_nof x y _ hxy := by
    simp only [SameExcept] at hxy
    simp [hxy.1]

/-- Exact evaluation agreement between `P.toOneWayNOFDet` and `P.eval`. -/
theorem OneWayAliceProto.toOneWayNOFDet_eval {n c : Nat} {Alph : Type}
    (P : OneWayAliceProto (Fin n → Alph) (Fin n) Alph) (hcap : P.msgCap ≤ 2 ^ c)
    (x : MPJInput 0 n Alph) :
    (P.toOneWayNOFDet hcap).eval x = P.eval x.2.2 x.1 := by
  dsimp only [OneWayNOFDet.eval, OneWayNOFDet.fullTrace, OneWayAliceProto.toOneWayNOFDet,
    OneWayAliceProto.eval]
  change (if h : ((P.toOneWayNOFDet hcap).trace 1 le_rfl x 0 (by decide)).val < P.msgCap
      then P.decode ⟨_, h⟩ x.1 else P.decode ⟨0, P.hPos⟩ x.1) = P.decode (P.send x.2.2) x.1
  have htr : ((P.toOneWayNOFDet hcap).trace 1 le_rfl x 0 (by decide)).val =
      (P.send x.2.2).val := rfl
  simp only [htr, (P.send x.2.2).isLt, ↓reduceDIte]

/-- Convert any two-party (`m = 0`) deterministic one-way NOF protocol `OneWayNOFDet 0 n Alph sig`
into a `OneWayAliceProto (Fin n → Alph) (Fin n) Alph` of capacity `2 ^ P.cost`. -/
def oneWayNOFDetToAliceProto {n : Nat} {Alph : Type} {sig : Fin 1 → Nat}
    (hn : 0 < n) (a₀ : Alph) (P : OneWayNOFDet 0 n Alph sig) :
    OneWayAliceProto (Fin n → Alph) (Fin n) Alph where
  msgCap := 2 ^ P.cost
  hPos := Nat.pow_pos (by decide)
  send g := ⟨(P.msg0 (⟨0, hn⟩, Fin.elim0, g)).val, by
    simp only [OneWayNOFDet.cost]
    exact (P.msg0 (⟨0, hn⟩, Fin.elim0, g)).isLt⟩
  decode c i :=
    P.evalWithMsg0 ⟨c.val, by
      simp only [OneWayNOFDet.cost] at c
      exact c.isLt⟩
      (i, Fin.elim0, fun _ => a₀)

/-- Exact semantic agreement between `oneWayNOFDetToAliceProto` and `P.eval`. -/
theorem oneWayNOFDetToAliceProto_eval {n : Nat} {Alph : Type} {sig : Fin 1 → Nat}
    (hn : 0 < n) (a₀ : Alph) (P : OneWayNOFDet 0 n Alph sig) (x : MPJInput 0 n Alph) :
    (oneWayNOFDetToAliceProto hn a₀ P).eval x.2.2 x.1 = P.eval x := by
  have hfs : x.2.1 = Fin.elim0 := funext fun i => i.elim0
  rcases x with ⟨i, fs, g⟩
  dsimp only at hfs ⊢
  subst hfs
  unfold OneWayAliceProto.eval oneWayNOFDetToAliceProto
  dsimp only
  have hmsg : P.msg0 (⟨0, hn⟩, Fin.elim0, g) = P.msg0 (i, Fin.elim0, g) := by
    unfold OneWayNOFDet.msg0
    exact P.msg_nof 0 (⟨0, hn⟩, Fin.elim0, g) (i, Fin.elim0, g) _ (by
      simp [SameExcept])
  have hcast : (⟨(P.msg0 (⟨0, hn⟩, Fin.elim0, g)).val,
      (P.msg0 (⟨0, hn⟩, Fin.elim0, g)).isLt⟩ :
      Fin (2 ^ sig 0)) = P.msg0 (i, Fin.elim0, g) := by
    apply Fin.ext
    dsimp only
    exact congrArg Fin.val hmsg
  rw [hcast]
  have hout : P.evalWithMsg0 (P.msg0 (i, Fin.elim0, g)) (i, Fin.elim0, fun _ => a₀) =
      P.evalWithMsg0 (P.msg0 (i, Fin.elim0, g)) (i, Fin.elim0, g) := by
    unfold OneWayNOFDet.evalWithMsg0
    exact P.out_nof (i, Fin.elim0, fun _ => a₀) (i, Fin.elim0, g) _ (by
      simp [SameExcept])
  rw [hout, P.evalWithMsg0_msg0]

end Bridges

end PNP.HankelDeterministicCCCore
