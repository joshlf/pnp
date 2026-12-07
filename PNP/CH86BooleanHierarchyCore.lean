/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Basic

/-!
# Cai–Hemachandra (1986) Boolean Hierarchy: Difference Hierarchy, Hausdorff Normal Form, and Boolean Closure

This module establishes the algebraic and combinatorial foundation of the Boolean hierarchy over
any set ring closed under finite union and finite intersection, following Jin-yi Cai and Lane
Hemachandra, *"The boolean hierarchy: Hardware over NP"*, *Structure in Complexity Theory*,
LNCS 223, pp. 105–124 (1986), `doi:10.1007/3-540-16486-3_93` (and the expanded journal
treatment by Cai, Gundermann, Hartmanis, Hemachandra, Sewelson, Wagner, and Wechsung,
*SIAM J. Comput.* 1988).

## Main Contents

1. **Closed Set Rings (`IsClosedClass`):**
   A bounded lattice of languages `𝒞 : Set (Set α)` containing `∅` and `Set.univ` and closed
   under binary union and intersection, with derived closure under arbitrary finite `Finset`
   unions (`finset_biUnion_mem`) and intersections (`finset_biInter_mem`).
2. **Difference Hierarchy (`BHClass`) and Co-Difference Hierarchy (`coBHClass`):**
   Recursive definition `BH_0 = {∅}`, `BH_1 = 𝒞`, `BH_{2m} = BH_{2m-1} \ 𝒞`,
   `BH_{2m+1} = BH_{2m} ∪ 𝒞` (so `BH_2 = DP`), together with exact complement duality
   (`compl_image_bh_eq_coBH`), odd-level union closure (`bh_union_closed_odd`), even-level
   difference closure (`bh_diff_closed_even`), and monotonicity (`bh_mono_succ`, `bh_mono`).
3. **Hausdorff Descending-Chain Normal Form (`bh_iff_hausdorff_chain`):**
   Proves unconditionally that `L ∈ BH_k(𝒞)` iff there exists a descending nested chain
   `A₀ ⊇ A₁ ⊇ ... ⊇ A_{k-1}` in `𝒞` such that `x ∈ L ↔ Odd |{ i : Fin k | x ∈ A i }|`,
   together with the explicit alternating union-of-differences representation
   `L = (A₀ \ A₁) ∪ (A₂ \ A₃) ∪ ...` (`hausdorffChain_eq_biUnion_diff`), exact interleaving
   (`coBH_subset_bh_succ`, `bh_subset_coBH_succ`), and level-preserving intersection with `𝒞`
   (`bh_inter_class_mem`).
4. **Computable Mind-Change Rank & Exact Boolean Closure (`bhUnion_eq_booleanClosure`):**
   Defines the computable `mindChangeRank` of any `k`-input Boolean gate on `Finset (Fin k)`,
   proves monotonicity, exact parity, and tight upper bounds (`≤ k` when `g ∅ = false`, `≤ k + 1`
   in general), derives quantitative union/intersection bounds (`bh_union_mem`, `bh_inter_mem`),
   and proves that the union `BH(𝒞) = ⋃ k, BH_k(𝒞)` equals the full Boolean closure `BC(𝒞)`.
-/

set_option autoImplicit false

namespace PNP.CH86

/-! ## Section 1: Closed Set Rings (`IsClosedClass`) -/

/-- A class `𝒞` of subsets of `α` is a bounded set ring (closed class) if it contains `∅` and
`Set.univ` and is closed under binary union and binary intersection. -/
structure IsClosedClass {α : Type*} (𝒞 : Set (Set α)) : Prop where
  -- The empty language belongs to `𝒞`.
  empty_mem : (∅ : Set α) ∈ 𝒞
  -- The universal language belongs to `𝒞`.
  univ_mem : (Set.univ : Set α) ∈ 𝒞
  -- `𝒞` is closed under binary union.
  union_mem : ∀ ⦃A B : Set α⦄, A ∈ 𝒞 → B ∈ 𝒞 → A ∪ B ∈ 𝒞
  -- `𝒞` is closed under binary intersection.
  inter_mem : ∀ ⦃A B : Set α⦄, A ∈ 𝒞 → B ∈ 𝒞 → A ∩ B ∈ 𝒞

/-- Any `IsClosedClass 𝒞` is closed under finite indexed unions over a `Finset`. -/
theorem IsClosedClass.finset_biUnion_mem {α ι : Type*} {𝒞 : Set (Set α)}
    (h𝒞 : IsClosedClass 𝒞) (s : Finset ι) (f : ι → Set α) (hf : ∀ i ∈ s, f i ∈ 𝒞) :
    (⋃ i ∈ s, f i) ∈ 𝒞 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (⋃ i ∈ (∅ : Finset ι), f i) = ∅ := by ext x; simp
      rw [heq]
      exact h𝒞.empty_mem
  | @insert a s ha ih =>
      have hfa : f a ∈ 𝒞 := hf a (Finset.mem_insert_self a s)
      have hfs : (⋃ i ∈ s, f i) ∈ 𝒞 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
        ext x
        simp
      rw [heq]
      exact h𝒞.union_mem hfa hfs

/-- Any `IsClosedClass 𝒞` is closed under finite indexed intersections over a `Finset`. -/
theorem IsClosedClass.finset_biInter_mem {α ι : Type*} {𝒞 : Set (Set α)}
    (h𝒞 : IsClosedClass 𝒞) (s : Finset ι) (f : ι → Set α) (hf : ∀ i ∈ s, f i ∈ 𝒞) :
    (⋂ i ∈ s, f i) ∈ 𝒞 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have heq : (⋂ i ∈ (∅ : Finset ι), f i) = Set.univ := by ext x; simp
      rw [heq]
      exact h𝒞.univ_mem
  | @insert a s ha ih =>
      have hfa : f a ∈ 𝒞 := hf a (Finset.mem_insert_self a s)
      have hfs : (⋂ i ∈ s, f i) ∈ 𝒞 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by
        ext x
        simp
      rw [heq]
      exact h𝒞.inter_mem hfa hfs

/-! ## Section 2: Difference Hierarchy `BH_k(𝒞)` and Co-Difference Hierarchy `co-BH_k(𝒞)` -/

/-- The `k`-th level `BH_k(𝒞)` of the Cai–Hemachandra difference hierarchy over `𝒞`:
`BH_0 = {∅}`, `BH_{2m+1} = BH_{2m} ∪ 𝒞` (so `BH_1 = 𝒞`), and `BH_{2m+2} = BH_{2m+1} \ 𝒞`
(so `BH_2 = DP`). -/
def BHClass {α : Type*} (𝒞 : Set (Set α)) : ℕ → Set (Set α)
  | 0 => {∅}
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        { L | ∃ A ∈ BHClass 𝒞 n, ∃ B ∈ 𝒞, L = A ∪ B }
      else
        { L | ∃ A ∈ BHClass 𝒞 n, ∃ B ∈ 𝒞, L = A \ B }

/-- The `k`-th co-difference level `co-BH_k(𝒞) := { L | Lᶜ ∈ BH_k(𝒞) }`. -/
def coBHClass {α : Type*} (𝒞 : Set (Set α)) (k : ℕ) : Set (Set α) :=
  { L | Lᶜ ∈ BHClass 𝒞 k }

/-- The full Boolean hierarchy `BH(𝒞) := ⋃ k : ℕ, BH_k(𝒞)`. -/
def BHUnion {α : Type*} (𝒞 : Set (Set α)) : Set (Set α) :=
  ⋃ k : ℕ, BHClass 𝒞 k

/-- The zeroth level `BH_0(𝒞)` consists solely of the empty language `∅`. -/
@[simp] theorem bh_zero_eq {α : Type*} (𝒞 : Set (Set α)) :
    BHClass 𝒞 0 = {∅} := rfl

/-- The first level `BH_1(𝒞)` equals `𝒞` itself (unconditionally, with no closure hypotheses). -/
@[simp] theorem bh_one_eq {α : Type*} (𝒞 : Set (Set α)) :
    BHClass 𝒞 1 = 𝒞 := by
  ext L
  simp only [BHClass, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, rfl, B, hB, rfl⟩
    simpa using hB
  · intro hL
    exact ⟨∅, rfl, L, hL, by simp⟩

/-- The second level `BH_2(𝒞)` is Papadimitriou–Yannakakis `DP(𝒞) = { A \ B | A, B ∈ 𝒞 }`. -/
theorem bh_two_eq_dp {α : Type*} (𝒞 : Set (Set α)) :
    BHClass 𝒞 2 = { L | ∃ A ∈ 𝒞, ∃ B ∈ 𝒞, L = A \ B } := by
  ext L
  simp [BHClass]

/-- Explicit unfolding of `BHClass 𝒞 (n + 1)` when `n + 1` is odd. -/
theorem mem_bh_succ_odd {α : Type*} {𝒞 : Set (Set α)} {n : ℕ} (hodd : (n + 1) % 2 = 1)
    {L : Set α} :
    L ∈ BHClass 𝒞 (n + 1) ↔ ∃ A ∈ BHClass 𝒞 n, ∃ B ∈ 𝒞, L = A ∪ B := by
  simp [BHClass, hodd]

/-- Explicit unfolding of `BHClass 𝒞 (n + 1)` when `n + 1` is even. -/
theorem mem_bh_succ_even {α : Type*} {𝒞 : Set (Set α)} {n : ℕ} (heven : (n + 1) % 2 = 0)
    {L : Set α} :
    L ∈ BHClass 𝒞 (n + 1) ↔ ∃ A ∈ BHClass 𝒞 n, ∃ B ∈ 𝒞, L = A \ B := by
  have hne : (n + 1) % 2 ≠ 1 := by omega
  simp [BHClass, hne]

/-- Membership characterization of `co-BH_k(𝒞)`: `L ∈ co-BH_k(𝒞)` iff `Lᶜ ∈ BH_k(𝒞)`. -/
@[simp] theorem mem_coBH_iff {α : Type*} {𝒞 : Set (Set α)} {k : ℕ} {L : Set α} :
    L ∈ coBHClass 𝒞 k ↔ Lᶜ ∈ BHClass 𝒞 k := Iff.rfl

/-- Exact complement duality: `Lᶜ ∈ co-BH_k(𝒞)` iff `L ∈ BH_k(𝒞)`. -/
@[simp] theorem compl_mem_coBH_iff {α : Type*} {𝒞 : Set (Set α)} {k : ℕ} {L : Set α} :
    Lᶜ ∈ coBHClass 𝒞 k ↔ L ∈ BHClass 𝒞 k := by
  simp [coBHClass]

/-- Set-image complement duality: taking complements maps `BH_k(𝒞)` onto `co-BH_k(𝒞)`. -/
theorem compl_image_bh_eq_coBH {α : Type*} (𝒞 : Set (Set α)) (k : ℕ) :
    ((·ᶜ) '' BHClass 𝒞 k) = coBHClass 𝒞 k := by
  ext L
  constructor
  · rintro ⟨A, hA, rfl⟩
    simpa [coBHClass] using hA
  · intro hL
    exact ⟨Lᶜ, hL, compl_compl L⟩

/-- Set-image complement duality: taking complements maps `co-BH_k(𝒞)` onto `BH_k(𝒞)`. -/
theorem compl_image_coBH_eq_bh {α : Type*} (𝒞 : Set (Set α)) (k : ℕ) :
    ((·ᶜ) '' coBHClass 𝒞 k) = BHClass 𝒞 k := by
  ext L
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA
  · intro hL
    exact ⟨Lᶜ, by simpa [coBHClass] using hL, compl_compl L⟩

/-- One-step monotonicity: `BH_k(𝒞) ⊆ BH_{k+1}(𝒞)` for every `k : ℕ`. -/
theorem bh_mono_succ {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) (k : ℕ) :
    BHClass 𝒞 k ⊆ BHClass 𝒞 (k + 1) := by
  intro L hL
  rcases Nat.mod_two_eq_zero_or_one (k + 1) with hev | hodd
  · rw [mem_bh_succ_even hev]
    exact ⟨L, hL, ∅, h𝒞.empty_mem, by simp⟩
  · rw [mem_bh_succ_odd hodd]
    exact ⟨L, hL, ∅, h𝒞.empty_mem, by simp⟩

/-- General monotonicity of the difference hierarchy: `k ≤ m → BH_k(𝒞) ⊆ BH_m(𝒞)`. -/
theorem bh_mono {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) {k m : ℕ} (hkm : k ≤ m) :
    BHClass 𝒞 k ⊆ BHClass 𝒞 m := by
  induction hkm with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (bh_mono_succ h𝒞 _)

/-- General monotonicity of the co-difference hierarchy: `k ≤ m → co-BH_k(𝒞) ⊆ co-BH_m(𝒞)`. -/
theorem coBH_mono {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) {k m : ℕ} (hkm : k ≤ m) :
    coBHClass 𝒞 k ⊆ coBHClass 𝒞 m :=
  fun _ hL => bh_mono h𝒞 hkm hL

/-- Odd levels `BH_{2m+1}(𝒞)` are closed under union with sets in `𝒞`. -/
theorem bh_union_closed_odd {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (hodd : k % 2 = 1) {L B : Set α} (hL : L ∈ BHClass 𝒞 k) (hB : B ∈ 𝒞) :
    L ∪ B ∈ BHClass 𝒞 k := by
  cases k with
  | zero => simp at hodd
  | succ n =>
      rw [mem_bh_succ_odd hodd] at hL ⊢
      rcases hL with ⟨A, hA, C, hC, rfl⟩
      exact ⟨A, hA, C ∪ B, h𝒞.union_mem hC hB, by simp [Set.union_assoc]⟩

/-- Positive even levels `BH_{2m+2}(𝒞)` are closed under set difference by sets in `𝒞`. -/
theorem bh_diff_closed_even {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (hk : 1 ≤ k) (heven : k % 2 = 0) {L B : Set α} (hL : L ∈ BHClass 𝒞 k) (hB : B ∈ 𝒞) :
    L \ B ∈ BHClass 𝒞 k := by
  cases k with
  | zero => omega
  | succ n =>
      rw [mem_bh_succ_even heven] at hL ⊢
      rcases hL with ⟨A, hA, C, hC, rfl⟩
      exact ⟨A, hA, C ∪ B, h𝒞.union_mem hC hB, by ext x; simp [not_or, and_assoc]⟩

/-! ## Section 3: Hausdorff Descending-Chain Normal Form and Exact Interleaving -/

/-- A `k`-tuple of sets `A : Fin k → Set α` is a descending (nested) chain if
`A j ⊆ A i` whenever `i ≤ j` (i.e., `A₀ ⊇ A₁ ⊇ ... ⊇ A_{k-1}`). -/
def IsDescendingChain {α : Type*} {k : ℕ} (A : Fin k → Set α) : Prop :=
  ∀ i j : Fin k, i ≤ j → A j ⊆ A i

/-- Number of sets in the family `A : Fin k → Set α` containing `x`. -/
noncomputable def chainCount {α : Type*} {k : ℕ} (A : Fin k → Set α) (x : α) : ℕ :=
  letI := Classical.decPred fun i : Fin k => x ∈ A i
  (Finset.univ.filter fun i : Fin k => x ∈ A i).card

/-- The Hausdorff parity language of a family `A : Fin k → Set α`:
`x ∈ HausdorffChain A` iff `|{ i : Fin k | x ∈ A i }|` is odd. -/
def HausdorffChain {α : Type*} {k : ℕ} (A : Fin k → Set α) : Set α :=
  { x | Odd (chainCount A x) }

/-- Basic cardinality bound: `chainCount A x ≤ k`. -/
theorem chainCount_le {α : Type*} {k : ℕ} (A : Fin k → Set α) (x : α) :
    chainCount A x ≤ k := by
  classical
  unfold chainCount
  calc
    (Finset.univ.filter fun i : Fin k => x ∈ A i).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_filter_le _ _
    _ = k := by simp

/-- On a descending chain `A₀ ⊇ A₁ ⊇ ... ⊇ A_{k-1}`, membership in `A i` is equivalent to
having `i.1 < chainCount A x`. -/
theorem mem_descending_iff_lt_chainCount {α : Type*} {k : ℕ} {A : Fin k → Set α}
    (hdesc : IsDescendingChain A) (x : α) (i : Fin k) :
    x ∈ A i ↔ i.1 < chainCount A x := by
  classical
  unfold chainCount
  set S : Finset (Fin k) := Finset.univ.filter fun j : Fin k => x ∈ A j
  have hS_down : ∀ a b : Fin k, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hdesc a b hab hb
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin k => j ≤ i) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hS_down j i hj (by simp [S, hi])
    have hcard_le : (Finset.univ.filter fun j : Fin k => j ≤ i).card ≤ S.card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin k => j ≤ i).card = i.1 + 1 := by
      have hinj : (Finset.univ.filter fun j : Fin k => j ≤ i).card =
          (Finset.range (i.1 + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ hm
      simpa using hinj
    omega
  · intro hlt
    by_contra hni
    have hsub : S ⊆ Finset.univ.filter fun j : Fin k => j.1 < i.1 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      have hiS : i ∈ S := hS_down i j hij hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
      exact hni hiS
    have hcard_le : S.card ≤ (Finset.univ.filter fun j : Fin k => j.1 < i.1).card :=
      Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter fun j : Fin k => j.1 < i.1).card = i.1 := by
      have hinj : (Finset.univ.filter fun j : Fin k => j.1 < i.1).card =
          (Finset.range i.1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_range] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      simpa using hinj
    omega

/-- Explicit alternating union-of-differences formula for a descending Hausdorff chain:
`HausdorffChain A = (A₀ \ A₁) ∪ (A₂ \ A₃) ∪ ...`. -/
theorem hausdorffChain_eq_biUnion_diff {α : Type*} {k : ℕ} {A : Fin k → Set α}
    (hdesc : IsDescendingChain A) :
    HausdorffChain A =
      ⋃ (j : Fin ((k + 1) / 2)),
        (A ⟨2 * j.1, by omega⟩ \
          if h : 2 * j.1 + 1 < k then A ⟨2 * j.1 + 1, h⟩ else ∅) := by
  ext x
  simp only [HausdorffChain, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨m, hm⟩
    have hle : chainCount A x ≤ k := chainCount_le A x
    have hm_lt : m < (k + 1) / 2 := by omega
    refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
    · rw [mem_descending_iff_lt_chainCount hdesc]
      dsimp only
      omega
    · split_ifs with h
      · rw [mem_descending_iff_lt_chainCount hdesc]
        dsimp only
        omega
      · exact Set.notMem_empty x
  · rintro ⟨⟨m, hm⟩, h1, h2⟩
    rw [mem_descending_iff_lt_chainCount hdesc] at h1
    dsimp only at h1 h2
    have hle : chainCount A x ≤ k := chainCount_le A x
    have hupper : chainCount A x ≤ 2 * m + 1 := by
      split_ifs at h2 with h
      · rw [mem_descending_iff_lt_chainCount hdesc] at h2
        dsimp only at h2
        omega
      · omega
    exact ⟨m, by omega⟩

open Classical in
/-- Splitting `chainCount` on `Fin (k + 1)` into the prefix `Fin.castSucc` and the last element
`Fin.last k`. -/
theorem chainCount_succ_last {α : Type*} {k : ℕ} (A : Fin (k + 1) → Set α) (x : α) :
    chainCount A x =
      chainCount (fun i : Fin k => A i.castSucc) x + if x ∈ A (Fin.last k) then 1 else 0 := by
  unfold chainCount
  rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    · simp only [Finset.filter_map, Finset.card_map]
      rfl
    · simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
      rintro ⟨⟨i, _, hi⟩, _⟩
      exact absurd hi (Fin.castSucc_ne_last i)
  · simp only [Finset.filter_map, Finset.card_map, Nat.add_zero]
    rfl

open Classical in
/-- Splitting `chainCount` on `Fin (k + 1)` into element `0` and the shifted tail `Fin.succ`. -/
theorem chainCount_succ_zero {α : Type*} {k : ℕ} (A : Fin (k + 1) → Set α) (x : α) :
    chainCount A x =
      (if x ∈ A 0 then 1 else 0) + chainCount (fun i : Fin k => A i.succ) x := by
  unfold chainCount
  rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    · simp only [Finset.filter_map, Finset.card_map, Nat.add_comm]
      rfl
    · simp only [Finset.mem_filter, Finset.mem_map]
      rintro ⟨⟨i, _, hi⟩, _⟩
      exact absurd hi (Fin.succ_ne_zero i)
  · simp only [Finset.filter_map, Finset.card_map, Nat.zero_add]
    rfl

/-- If every element of a family `A : Fin k → Set α` contains `x`, then `chainCount A x = k`. -/
theorem chainCount_eq_card_of_forall {α : Type*} {k : ℕ} {A : Fin k → Set α} {x : α}
    (hall : ∀ i : Fin k, x ∈ A i) : chainCount A x = k := by
  classical
  unfold chainCount
  have hfilt : (Finset.univ.filter fun i : Fin k => x ∈ A i) = Finset.univ := by
    ext i
    simp [hall i]
  rw [hfilt]
  simp

/-- Congruence of `chainCount` when two families agree pointwise at `x`. -/
theorem chainCount_congr {α : Type*} {k : ℕ} {A B : Fin k → Set α} {x : α}
    (h : ∀ i : Fin k, x ∈ A i ↔ x ∈ B i) : chainCount A x = chainCount B x := by
  classical
  unfold chainCount
  congr 1
  ext i
  simp [h i]

/-- If a `2 * m`-element family has pairwise identical membership at `x`
(`x ∈ C (2j) ↔ x ∈ C (2j+1)`), then `chainCount C x` is even. -/
private theorem even_chainCount_of_paired {α : Type*} :
    ∀ (m : ℕ) (C : Fin (2 * m) → Set α) (x : α),
      (∀ (j : ℕ) (hj : 2 * j + 1 < 2 * m),
        x ∈ C ⟨2 * j, by omega⟩ ↔ x ∈ C ⟨2 * j + 1, hj⟩) →
      Even (chainCount C x)
  | 0, C, x, _ => by
      have h0 : chainCount C x = 0 := by
        have := chainCount_le C x
        omega
      rw [h0]
      exact ⟨0, rfl⟩
  | m + 1, C, x, hpair => by
      classical
      have heq1 : chainCount C x =
          chainCount (fun i : Fin (2 * m + 1) => C i.castSucc) x +
            if x ∈ C (Fin.last (2 * m + 1)) then 1 else 0 :=
        chainCount_succ_last C x
      have heq2 : chainCount (fun i : Fin (2 * m + 1) => C i.castSucc) x =
          chainCount (fun i : Fin (2 * m) => C i.castSucc.castSucc) x +
            if x ∈ C (Fin.last (2 * m)).castSucc then 1 else 0 :=
        chainCount_succ_last (fun i : Fin (2 * m + 1) => C i.castSucc) x
      have hih : Even (chainCount (fun i : Fin (2 * m) => C i.castSucc.castSucc) x) := by
        apply even_chainCount_of_paired m
        intro j hj
        exact hpair j (by omega)
      have hlast : x ∈ C (Fin.last (2 * m)).castSucc ↔ x ∈ C (Fin.last (2 * m + 1)) := by
        simpa [Fin.last] using hpair m (by omega)
      rw [heq1, heq2]
      rcases hih with ⟨r, hr⟩
      by_cases hx : x ∈ C (Fin.last (2 * m + 1))
      · have hx' : x ∈ C (Fin.last (2 * m)).castSucc := hlast.mpr hx
        simp only [hx, hx', ↓reduceIte]
        exact ⟨r + 1, by omega⟩
      · have hx' : x ∉ C (Fin.last (2 * m)).castSucc := fun h => hx (hlast.mp h)
        simp only [hx, hx', ↓reduceIte]
        exact ⟨r, by omega⟩

/-- Every descending chain in `𝒞` of length `k` defines a language in `BH_k(𝒞)`. -/
theorem hausdorffChain_mem_bh {α : Type*} {𝒞 : Set (Set α)} :
    ∀ {k : ℕ} (A : Fin k → Set α),
      (∀ i, A i ∈ 𝒞) → IsDescendingChain A → HausdorffChain A ∈ BHClass 𝒞 k
  | 0, A, _, _ => by
      have hempty : HausdorffChain A = ∅ := by
        ext x
        simp only [HausdorffChain, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have h0 : chainCount A x = 0 := Nat.eq_zero_of_le_zero (chainCount_le A x)
        rw [h0]
        simp
      rw [hempty, bh_zero_eq]
      exact Set.mem_singleton ∅
  | n + 1, A, hA, hdesc => by
      classical
      let A' : Fin n → Set α := fun i => A i.castSucc
      have hA' : ∀ i, A' i ∈ 𝒞 := fun i => hA i.castSucc
      have hdesc' : IsDescendingChain A' := fun i j hij => hdesc i.castSucc j.castSucc hij
      have hih : HausdorffChain A' ∈ BHClass 𝒞 n := hausdorffChain_mem_bh A' hA' hdesc'
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hev | hodd
      · rw [mem_bh_succ_even hev]
        refine ⟨HausdorffChain A', hih, A (Fin.last n), hA (Fin.last n), ?_⟩
        ext x
        simp only [HausdorffChain, Set.mem_ofPred_eq, Set.mem_sdiff]
        by_cases hx : x ∈ A (Fin.last n)
        · have hall : ∀ i : Fin (n + 1), x ∈ A i := fun i =>
            hdesc i (Fin.last n) (Fin.le_last i) hx
          have hcnt : chainCount A x = n + 1 := chainCount_eq_card_of_forall hall
          rw [hcnt]
          simp only [hx, not_true_eq_false, and_false, iff_false]
          rw [Nat.odd_iff]
          omega
        · rw [chainCount_succ_last A x]
          simp [A', hx]
      · rw [mem_bh_succ_odd hodd]
        refine ⟨HausdorffChain A', hih, A (Fin.last n), hA (Fin.last n), ?_⟩
        ext x
        simp only [HausdorffChain, Set.mem_ofPred_eq, Set.mem_union]
        by_cases hx : x ∈ A (Fin.last n)
        · have hall : ∀ i : Fin (n + 1), x ∈ A i := fun i =>
            hdesc i (Fin.last n) (Fin.le_last i) hx
          have hcnt : chainCount A x = n + 1 := chainCount_eq_card_of_forall hall
          rw [hcnt]
          simp only [hx, or_true, iff_true]
          rw [Nat.odd_iff]
          exact hodd
        · rw [chainCount_succ_last A x]
          simp [A', hx]

/-- Absorbing `∪ B` into an even-length descending Hausdorff chain `A₀ ⊇ ... ⊇ A_{2m-1}` yields
a length-`(2m + 1)` descending chain `C_i = A_i ∪ B` (`i < 2m`), `C_{2m} = B`. -/
private theorem hausdorffChain_union_of_even {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {n : ℕ} (hodd : (n + 1) % 2 = 1) {A : Fin n → Set α} (hA : ∀ i, A i ∈ 𝒞)
    (hdesc : IsDescendingChain A) {B : Set α} (hB : B ∈ 𝒞) :
    ∃ C : Fin (n + 1) → Set α,
      (∀ i, C i ∈ 𝒞) ∧ IsDescendingChain C ∧ HausdorffChain A ∪ B = HausdorffChain C := by
  classical
  let C : Fin (n + 1) → Set α := fun i =>
    if h : i.1 < n then A ⟨i.1, h⟩ ∪ B else B
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp only [C]
    split_ifs with h
    · exact h𝒞.union_mem (hA _) hB
    · exact hB
  · intro i j hij x hx
    dsimp only [C] at hx ⊢
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < n
      · simp only [hj, ↓reduceDIte] at hx
        rcases hx with hAj | hBx
        · exact Or.inl (hdesc ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij hAj)
        · exact Or.inr hBx
      · simp only [hj, ↓reduceDIte] at hx
        exact Or.inr hx
    · have hj : ¬ j.1 < n := by omega
      simp only [hi, hj, ↓reduceDIte] at hx ⊢
      exact hx
  · ext x
    simp only [HausdorffChain, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hxB : x ∈ B
    · have hall : ∀ i : Fin (n + 1), x ∈ C i := by
        intro i
        dsimp only [C]
        split_ifs
        · exact Or.inr hxB
        · exact hxB
      rw [chainCount_eq_card_of_forall hall]
      simp only [hxB, or_true, true_iff]
      exact Nat.odd_iff.mpr hodd
    · rw [chainCount_succ_last C x]
      have hlast : x ∉ C (Fin.last n) := by
        dsimp only [C, Fin.last]
        simp [hxB]
      have hpref : chainCount (fun i : Fin n => C i.castSucc) x = chainCount A x := by
        apply chainCount_congr
        intro i
        dsimp only [C, Fin.castSucc]
        simp [i.2, hxB]
      simp [hlast, hpref, hxB]

/-- Absorbing `\ B` into an odd-length descending Hausdorff chain `A₀ ⊇ ... ⊇ A_{2m}` yields
a length-`(2m + 2)` descending chain `C_{2j} = A_{2j}`, `C_{2j+1} = A_{2j+1} ∪ (A_{2j} ∩ B)`
(with `C_{2m+1} = A_{2m} ∩ B`). -/
private theorem hausdorffChain_diff_of_odd {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {n : ℕ} (heven : (n + 1) % 2 = 0) {A : Fin n → Set α} (hA : ∀ i, A i ∈ 𝒞)
    (hdesc : IsDescendingChain A) {B : Set α} (hB : B ∈ 𝒞) :
    ∃ C : Fin (n + 1) → Set α,
      (∀ i, C i ∈ 𝒞) ∧ IsDescendingChain C ∧ HausdorffChain A \ B = HausdorffChain C := by
  classical
  let C : Fin (n + 1) → Set α := fun i =>
    if i.1 % 2 = 0 then
      if h : i.1 < n then A ⟨i.1, h⟩ else ∅
    else
      if h : i.1 < n then
        A ⟨i.1, h⟩ ∪ (A ⟨i.1 - 1, by omega⟩ ∩ B)
      else
        if hprev : i.1 - 1 < n then A ⟨i.1 - 1, hprev⟩ ∩ B else ∅
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    dsimp only [C]
    split_ifs
    · exact hA _
    · exact h𝒞.empty_mem
    · exact h𝒞.union_mem (hA _) (h𝒞.inter_mem (hA _) hB)
    · exact h𝒞.inter_mem (hA _) hB
    · exact h𝒞.empty_mem
  · intro i j hij x hx
    have hstep : ∀ (t : ℕ) (ht : t + 1 < n + 1),
        C ⟨t + 1, ht⟩ ⊆ C ⟨t, by omega⟩ := by
      intro t ht y hy
      dsimp only [C] at hy ⊢
      rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
      · have ht1' : (t + 1) % 2 ≠ 0 := by omega
        have ht_lt : t < n := by omega
        simp only [ht0, ht1', ↓reduceIte, ht_lt, ↓reduceDIte] at hy ⊢
        by_cases hsucc : t + 1 < n
        · simp only [hsucc, ↓reduceDIte, Nat.add_sub_cancel] at hy
          rcases hy with hA1 | ⟨hA0, _⟩
          · exact hdesc ⟨t, ht_lt⟩ ⟨t + 1, hsucc⟩ (Nat.le_succ t) hA1
          · exact hA0
        · simp only [hsucc, ↓reduceDIte, Nat.add_sub_cancel, ht_lt] at hy
          exact hy.1
      · have ht0' : (t + 1) % 2 = 0 := by omega
        have ht_ne : t % 2 ≠ 0 := by omega
        have hsucc_lt : t + 1 < n := by omega
        have ht_lt : t < n := by omega
        simp only [ht0', ht_ne, ↓reduceIte, hsucc_lt, ht_lt, ↓reduceDIte] at hy ⊢
        exact Or.inl (hdesc ⟨t, ht_lt⟩ ⟨t + 1, hsucc_lt⟩ (Nat.le_succ t) hy)
    have hmono : ∀ (d : ℕ) (hd : i.1 + d < n + 1), C ⟨i.1 + d, hd⟩ ⊆ C i := by
      intro d
      induction d with
      | zero =>
          intro _
          exact Set.Subset.rfl
      | succ d ih =>
          intro hd
          exact (hstep (i.1 + d) hd).trans (ih (by omega))
    have hdiff : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
    have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (n + 1)) = j := Fin.ext hdiff
    have hsub := hmono (j.1 - i.1) (by omega)
    rw [hj_eq] at hsub
    exact hsub hx
  · ext x
    simp only [HausdorffChain, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases hxB : x ∈ B
    · simp only [hxB, not_true_eq_false, and_false, false_iff]
      let m := (n + 1) / 2
      have hm : n + 1 = 2 * m := by dsimp [m]; omega
      let C' : Fin (2 * m) → Set α := fun i => C ⟨i.1, by omega⟩
      have hcnt_eq : chainCount C x = chainCount C' x := by
        unfold chainCount
        refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj
      have hevC : Even (chainCount C' x) := by
        apply even_chainCount_of_paired m C' x
        intro j hj
        dsimp only [C', C]
        have h2j0 : (2 * j) % 2 = 0 := by omega
        have h2j1 : (2 * j + 1) % 2 ≠ 0 := by omega
        have h2j_lt : 2 * j < n := by omega
        simp only [h2j0, h2j1, ↓reduceIte, h2j_lt, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hlt : 2 * j + 1 < n
        · simp only [hlt, ↓reduceDIte]
          constructor
          · intro hA2j
            exact Or.inr ⟨hA2j, hxB⟩
          · rintro (hA2j1 | ⟨hA2j, _⟩)
            · exact hdesc ⟨2 * j, h2j_lt⟩ ⟨2 * j + 1, hlt⟩ (Nat.le_succ _) hA2j1
            · exact hA2j
        · simp only [hlt, ↓reduceDIte]
          simp [hxB]
      rw [hcnt_eq]
      exact Nat.not_odd_iff_even.mpr hevC
    · rw [chainCount_succ_last C x]
      have hlast : x ∉ C (Fin.last n) := by
        dsimp only [C, Fin.last]
        have hn_odd : n % 2 ≠ 0 := by omega
        have hnotlt : ¬ n < n := Nat.lt_irrefl n
        simp only [hn_odd, ↓reduceIte, hnotlt, ↓reduceDIte]
        by_cases hprev : n - 1 < n
        · simp only [hprev, ↓reduceDIte]
          exact fun h => hxB h.2
        · simp only [hprev, ↓reduceDIte]
          exact Set.notMem_empty x
      have hpref : chainCount (fun i : Fin n => C i.castSucc) x = chainCount A x := by
        apply chainCount_congr
        intro i
        dsimp only [C]
        have hi_lt : i.castSucc.1 < n := i.2
        by_cases he : i.castSucc.1 % 2 = 0
        · simp only [he, ↓reduceIte, hi_lt, ↓reduceDIte]
          rfl
        · simp only [he, ↓reduceIte, hi_lt, ↓reduceDIte]
          simp [hxB]
      simp [hlast, hpref, hxB]

/-- **Hausdorff Nested-Chain Normal Form (`bh_iff_hausdorff_chain`):**
For every closed class `IsClosedClass 𝒞` and every `k : ℕ`, a language `L` belongs to
`BH_k(𝒞)` if and only if there exists a descending nested chain `A₀ ⊇ A₁ ⊇ ... ⊇ A_{k-1}`
in `𝒞` such that `L = HausdorffChain A` (`x ∈ L ↔ Odd |{ i : Fin k | x ∈ A i }|`). -/
theorem bh_iff_hausdorff_chain {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) (L : Set α) :
    L ∈ BHClass 𝒞 k ↔
      ∃ A : Fin k → Set α, (∀ i, A i ∈ 𝒞) ∧ IsDescendingChain A ∧ L = HausdorffChain A := by
  constructor
  · intro hL
    induction k generalizing L with
    | zero =>
        rw [bh_zero_eq, Set.mem_singleton_iff] at hL
        subst hL
        refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
        ext x
        simp only [HausdorffChain, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
        have h0 : chainCount (Fin.elim0 : Fin 0 → Set α) x = 0 :=
          Nat.eq_zero_of_le_zero (chainCount_le _ x)
        rw [h0]
        simp
    | succ n ih =>
        rcases Nat.mod_two_eq_zero_or_one (n + 1) with hev | hodd
        · rw [mem_bh_succ_even hev] at hL
          rcases hL with ⟨A₀, hA₀, B, hB, rfl⟩
          rcases ih A₀ hA₀ with ⟨A, hA, hdesc, rfl⟩
          exact hausdorffChain_diff_of_odd h𝒞 hev hA hdesc hB
        · rw [mem_bh_succ_odd hodd] at hL
          rcases hL with ⟨A₀, hA₀, B, hB, rfl⟩
          rcases ih A₀ hA₀ with ⟨A, hA, hdesc, rfl⟩
          exact hausdorffChain_union_of_even h𝒞 hodd hA hdesc hB
  · rintro ⟨A, hA, hdesc, rfl⟩
    exact hausdorffChain_mem_bh A hA hdesc

/-- Co-difference Hausdorff characterization: `L ∈ co-BH_k(𝒞)` iff there exists a descending
chain `A₀ ⊇ ... ⊇ A_{k-1}` in `𝒞` such that `x ∈ L ↔ Even |{ i : Fin k | x ∈ A i }|`. -/
theorem coBH_iff_hausdorff_chain_even {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) (L : Set α) :
    L ∈ coBHClass 𝒞 k ↔
      ∃ A : Fin k → Set α, (∀ i, A i ∈ 𝒞) ∧ IsDescendingChain A ∧
        L = { x | Even (chainCount A x) } := by
  rw [mem_coBH_iff, bh_iff_hausdorff_chain h𝒞 k Lᶜ]
  constructor
  · rintro ⟨A, hA, hdesc, hEq⟩
    refine ⟨A, hA, hdesc, ?_⟩
    ext x
    have hx : x ∈ Lᶜ ↔ x ∈ HausdorffChain A := by rw [hEq]
    simp only [Set.mem_compl_iff, HausdorffChain, Set.mem_ofPred_eq] at hx ⊢
    rw [← Nat.not_even_iff_odd] at hx
    tauto
  · rintro ⟨A, hA, hdesc, hEq⟩
    refine ⟨A, hA, hdesc, ?_⟩
    ext x
    have hx : x ∈ L ↔ Even (chainCount A x) := by rw [hEq]; rfl
    simp only [Set.mem_compl_iff, HausdorffChain, Set.mem_ofPred_eq]
    rw [← Nat.not_even_iff_odd]
    tauto

/-- **Exact Interleaving (`co-BH_k ⊆ BH_{k+1}`):**
Prepending `Set.univ` to a length-`k` descending chain flips the parity of `chainCount`, placing
every `co-BH_k(𝒞)` language inside `BH_{k+1}(𝒞)`. -/
theorem coBH_subset_bh_succ {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) (k : ℕ) :
    coBHClass 𝒞 k ⊆ BHClass 𝒞 (k + 1) := by
  classical
  intro L hL
  rw [coBH_iff_hausdorff_chain_even h𝒞] at hL
  rcases hL with ⟨A, hA, hdesc, rfl⟩
  rw [bh_iff_hausdorff_chain h𝒞]
  let C : Fin (k + 1) → Set α := Fin.cons Set.univ A
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases h𝒞.univ_mem hA i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
        intro x _
        exact Set.mem_univ x
    | succ i' =>
        cases j using Fin.cases with
        | zero =>
            have hle : i'.1 + 1 ≤ 0 := hij
            omega
        | succ j' =>
            exact hdesc i' j' (Fin.succ_le_succ_iff.mp hij)
  · ext x
    simp only [HausdorffChain, Set.mem_ofPred_eq]
    rw [chainCount_succ_zero C x]
    have h0 : x ∈ C 0 := Set.mem_univ x
    have htail : (fun i : Fin k => C i.succ) = A := by
      funext i
      simp [C]
    simp only [h0, ↓reduceIte, htail]
    rw [Nat.add_comm, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- **Exact Interleaving (`BH_k ⊆ co-BH_{k+1}`):**
Complementing `coBH_subset_bh_succ` places every `BH_k(𝒞)` language inside `co-BH_{k+1}(𝒞)`. -/
theorem bh_subset_coBH_succ {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) (k : ℕ) :
    BHClass 𝒞 k ⊆ coBHClass 𝒞 (k + 1) := by
  intro L hL
  rw [mem_coBH_iff]
  exact coBH_subset_bh_succ h𝒞 k (by simpa [coBHClass] using hL)

/-- Every level `BH_k(𝒞)` is closed under intersection with sets `C ∈ 𝒞`. -/
theorem bh_inter_class_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} {L C : Set α} (hL : L ∈ BHClass 𝒞 k) (hC : C ∈ 𝒞) :
    L ∩ C ∈ BHClass 𝒞 k := by
  rw [bh_iff_hausdorff_chain h𝒞] at hL ⊢
  rcases hL with ⟨A, hA, hdesc, rfl⟩
  refine ⟨fun i => A i ∩ C, fun i => h𝒞.inter_mem (hA i) hC,
    fun i j hij x hx => ⟨hdesc i j hij hx.1, hx.2⟩, ?_⟩
  ext x
  simp only [HausdorffChain, Set.mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hxC : x ∈ C
  · have hcnt : chainCount (fun i => A i ∩ C) x = chainCount A x :=
      chainCount_congr fun i => by simp [hxC]
    simp [hcnt, hxC]
  · have h0 : chainCount (fun i => A i ∩ C) x = 0 := by
      classical
      unfold chainCount
      apply Finset.card_eq_zero.mpr
      ext i
      simp [hxC]
    simp [h0, hxC]

/-! ## Section 4: Computable Mind-Change Rank and Exact Boolean Closure `BH(𝒞) = BC(𝒞)` -/

/-- The Boolean closure `BC(𝒞)` of a class `𝒞`: the smallest class containing `𝒞` and closed
under complement, binary union, and binary intersection. -/
inductive BooleanClosure {α : Type*} (𝒞 : Set (Set α)) : Set α → Prop where
  -- Every member of `𝒞` belongs to `BC(𝒞)`.
  | base {A : Set α} : A ∈ 𝒞 → BooleanClosure 𝒞 A
  -- `BC(𝒞)` is closed under complement.
  | compl {A : Set α} : BooleanClosure 𝒞 A → BooleanClosure 𝒞 Aᶜ
  -- `BC(𝒞)` is closed under binary union.
  | union {A B : Set α} : BooleanClosure 𝒞 A → BooleanClosure 𝒞 B → BooleanClosure 𝒞 (A ∪ B)
  -- `BC(𝒞)` is closed under binary intersection.
  | inter {A B : Set α} : BooleanClosure 𝒞 A → BooleanClosure 𝒞 B → BooleanClosure 𝒞 (A ∩ B)

/-- The Boolean closure `BC(𝒞)` viewed as a `Set (Set α)`. -/
def BooleanClosureSet {α : Type*} (𝒞 : Set (Set α)) : Set (Set α) :=
  { L | BooleanClosure 𝒞 L }

/-- Computable mind-change rank of a Boolean predicate `g : Finset (Fin k) → Bool` at a subset
`I : Finset (Fin k)`: the maximum number of alternations of `g` along an ascending subset chain
ending at `I` (starting at `1` if `g ∅ = true` and `0` if `g ∅ = false`). -/
def mindChangeRank {k : ℕ} (g : Finset (Fin k) → Bool) (I : Finset (Fin k)) : ℕ :=
  if _h : I = ∅ then
    if g ∅ then 1 else 0
  else
    let prev : ℕ :=
      I.attach.sup fun a =>
        have : (I.erase a.1).card < I.card := Finset.card_erase_lt_of_mem a.2
        mindChangeRank g (I.erase a.1)
    if (prev % 2 == 1) == g I then prev else prev + 1
termination_by I.card

/-- Unfolding equation for `mindChangeRank` on `∅`. -/
@[simp] theorem mindChangeRank_empty {k : ℕ} (g : Finset (Fin k) → Bool) :
    mindChangeRank g ∅ = if g ∅ then 1 else 0 := by
  rw [mindChangeRank]
  simp

/-- Single-element step monotonicity: `a ∈ I → mindChangeRank g (I.erase a) ≤ mindChangeRank g I`. -/
theorem mindChangeRank_erase_le {k : ℕ} (g : Finset (Fin k) → Bool)
    {I : Finset (Fin k)} {a : Fin k} (ha : a ∈ I) :
    mindChangeRank g (I.erase a) ≤ mindChangeRank g I := by
  have hne : I ≠ ∅ := Finset.ne_empty_of_mem ha
  conv_rhs => rw [mindChangeRank]
  simp only [hne, ↓reduceDIte]
  set prev : ℕ :=
    I.attach.sup fun b => mindChangeRank g (I.erase b.1)
  have hle : mindChangeRank g (I.erase a) ≤ prev :=
    Finset.le_sup (f := fun b : {x // x ∈ I} => mindChangeRank g (I.erase b.1))
      (Finset.mem_attach I ⟨a, ha⟩)
  split_ifs <;> omega

/-- Full subset monotonicity of `mindChangeRank`: `J ⊆ I → mindChangeRank g J ≤ mindChangeRank g I`. -/
theorem mindChangeRank_mono {k : ℕ} (g : Finset (Fin k) → Bool)
    {J I : Finset (Fin k)} (hJI : J ⊆ I) :
    mindChangeRank g J ≤ mindChangeRank g I := by
  suffices ∀ n : ℕ, ∀ I : Finset (Fin k), J ⊆ I → (I \ J).card = n →
      mindChangeRank g J ≤ mindChangeRank g I from
    this (I \ J).card I hJI rfl
  intro n
  induction n with
  | zero =>
      intro I hJI hcard
      have hsdiff : I \ J = ∅ := Finset.card_eq_zero.mp hcard
      have hIJ : I ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
      rw [Finset.Subset.antisymm hJI hIJ]
  | succ n ih =>
      intro I hJI hcard
      have hne : (I \ J).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨a, ha⟩
      rw [Finset.mem_sdiff] at ha
      have hsub : J ⊆ I.erase a := Finset.subset_erase.mpr ⟨hJI, ha.2⟩
      have hcard' : (I.erase a \ J).card = n := by
        have heq : I.erase a \ J = (I \ J).erase a := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hcard]
        omega
      exact (ih (I.erase a) hsub hcard').trans (mindChangeRank_erase_le g ha.1)

/-- Exact parity invariant: `Odd (mindChangeRank g I) ↔ g I = true` for every subset `I`. -/
theorem odd_mindChangeRank_iff {k : ℕ} (g : Finset (Fin k) → Bool) (I : Finset (Fin k)) :
    Odd (mindChangeRank g I) ↔ g I = true := by
  by_cases h0 : I = ∅
  · subst h0
    rw [mindChangeRank_empty]
    cases g ∅ <;> simp
  · rw [mindChangeRank]
    simp only [h0, ↓reduceDIte]
    set prev : ℕ :=
      I.attach.sup fun a => mindChangeRank g (I.erase a.1)
    rcases Nat.mod_two_eq_zero_or_one prev with hp | hp <;> cases hg : g I <;>
      simp [hp, Nat.odd_iff] <;> omega

/-- Tight cardinality upper bound: `mindChangeRank g I ≤ I.card + (if g ∅ then 1 else 0)`. -/
theorem mindChangeRank_le_card_add {k : ℕ} (g : Finset (Fin k) → Bool) :
    ∀ (I : Finset (Fin k)), mindChangeRank g I ≤ I.card + if g ∅ then 1 else 0 := by
  suffices ∀ n : ℕ, ∀ I : Finset (Fin k), I.card = n →
      mindChangeRank g I ≤ I.card + if g ∅ then 1 else 0 from
    fun I => this I.card I rfl
  intro n
  induction n with
  | zero =>
      intro I hI
      have hempty : I = ∅ := Finset.card_eq_zero.mp hI
      subst hempty
      simp
  | succ n ih =>
      intro I hI
      have hne : I ≠ ∅ := by
        intro h
        subst h
        simp at hI
      rw [mindChangeRank]
      simp only [hne, ↓reduceDIte]
      set prev : ℕ :=
        I.attach.sup fun a => mindChangeRank g (I.erase a.1)
      have hprev : prev ≤ n + if g ∅ then 1 else 0 := by
        refine Finset.sup_le fun a _ => ?_
        have hca : (I.erase a.1).card = n := by
          rw [Finset.card_erase_of_mem a.2, hI]
          omega
        simpa [hca] using ih (I.erase a.1) hca
      change (if ((prev % 2 == 1) == g I) = true then prev else prev + 1) ≤
        I.card + if g ∅ then 1 else 0
      rw [hI]
      cases ((prev % 2 == 1) == g I) <;> simp <;> omega

/-- Every `k`-input Boolean gate `g : (Fin k → Bool) → Bool` evaluated on predicates
`A : Fin k → Set α` in a closed class `𝒞` produces a language in `BH_m(𝒞)` whenever `m` upper-bounds
`mindChangeRank` of `g`. -/
theorem boolean_gate_mem_bh_of_bound {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k m : ℕ} (g : (Fin k → Bool) → Bool) (A : Fin k → Set α) (hA : ∀ i, A i ∈ 𝒞)
    (hbound : ∀ I : Finset (Fin k),
      mindChangeRank (fun S => g fun i => decide (i ∈ S)) I ≤ m) :
    { x : α | g (fun i => letI := Classical.dec (x ∈ A i); decide (x ∈ A i)) = true } ∈
      BHClass 𝒞 m := by
  classical
  let gS : Finset (Fin k) → Bool := fun S => g fun i => decide (i ∈ S)
  let cone : Finset (Fin k) → Set α := fun I => ⋂ i ∈ I, A i
  let D : Fin m → Set α := fun j =>
    ⋃ I ∈ Finset.univ.filter (fun S : Finset (Fin k) => j.1 + 1 ≤ mindChangeRank gS S), cone I
  rw [bh_iff_hausdorff_chain h𝒞]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro j
    refine h𝒞.finset_biUnion_mem _ _ fun I _ => ?_
    exact h𝒞.finset_biInter_mem I A fun i _ => hA i
  · intro j₁ j₂ hj x hx
    simp only [D, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨I, hI, hxI⟩
    exact ⟨I, by omega, hxI⟩
  · ext x
    let Ix : Finset (Fin k) := Finset.univ.filter fun i : Fin k => x ∈ A i
    have hD_iff : ∀ j : Fin m, x ∈ D j ↔ j.1 < mindChangeRank gS Ix := by
      intro j
      simp only [D, cone, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨I, hjI, hxI⟩
        have hsub : I ⊆ Ix := fun i hi => by
          simp only [Ix, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hxI i hi
        have hmono := mindChangeRank_mono gS hsub
        omega
      · intro hlt
        refine ⟨Ix, by omega, fun i hi => ?_⟩
        simp only [Ix, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
    have hcnt : chainCount D x = mindChangeRank gS Ix := by
      unfold chainCount
      have hrm : mindChangeRank gS Ix ≤ m := hbound Ix
      have hfilt : (Finset.univ.filter fun j : Fin m => x ∈ D j) =
          Finset.univ.filter fun j : Fin m => j.1 < mindChangeRank gS Ix := by
        ext j
        simp [hD_iff j]
      rw [hfilt]
      have hinj : (Finset.univ.filter fun j : Fin m => j.1 < mindChangeRank gS Ix).card =
          (Finset.range (mindChangeRank gS Ix)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro r hr
          simp only [Finset.mem_range] at hr
          refine ⟨⟨r, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hr
      simpa using hinj
    have hg_eq : g (fun i => decide (x ∈ A i)) = gS Ix := by
      dsimp only [gS]
      congr 1
      funext i
      simp [Ix]
    simp only [HausdorffChain, Set.mem_ofPred_eq, hcnt, odd_mindChangeRank_iff, hg_eq]

/-- Arbitrary `k`-input Boolean gate over `𝒞` lands in `BH_{k + 1}(𝒞)`. -/
theorem boolean_eval_mem_bh_succ {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (g : (Fin k → Bool) → Bool) (A : Fin k → Set α) (hA : ∀ i, A i ∈ 𝒞) :
    { x : α | g (fun i => letI := Classical.dec (x ∈ A i); decide (x ∈ A i)) = true } ∈
      BHClass 𝒞 (k + 1) := by
  refine boolean_gate_mem_bh_of_bound h𝒞 g A hA fun I => ?_
  have h1 := mindChangeRank_le_card_add (fun S => g fun i => decide (i ∈ S)) I
  have h2 : I.card ≤ k := by
    calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ I
      _ = k := by simp
  split_ifs at h1 <;> omega

/-- Any `k`-input Boolean gate `g` satisfying `g (fun _ => false) = false` evaluated over `𝒞`
lands sharply in `BH_k(𝒞)`. -/
theorem boolean_eval_mem_bh_of_false_zero {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (g : (Fin k → Bool) → Bool) (hg0 : g (fun _ => false) = false)
    (A : Fin k → Set α) (hA : ∀ i, A i ∈ 𝒞) :
    { x : α | g (fun i => letI := Classical.dec (x ∈ A i); decide (x ∈ A i)) = true } ∈
      BHClass 𝒞 k := by
  refine boolean_gate_mem_bh_of_bound h𝒞 g A hA fun I => ?_
  have h0 : (g fun i : Fin k => decide (i ∈ (∅ : Finset (Fin k)))) = false := by
    simpa using hg0
  have h1 := mindChangeRank_le_card_add (fun S => g fun i => decide (i ∈ S)) I
  rw [h0] at h1
  have h2 : I.card ≤ k := by
    calc I.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ I
      _ = k := by simp
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
  exact h1.trans h2

/-- Quantitative union closure of the Boolean hierarchy:
`A ∈ BH_k(𝒞) → B ∈ BH_m(𝒞) → A ∪ B ∈ BH_{k + m}(𝒞)`. -/
theorem bh_union_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k m : ℕ} {L₁ L₂ : Set α} (h₁ : L₁ ∈ BHClass 𝒞 k) (h₂ : L₂ ∈ BHClass 𝒞 m) :
    L₁ ∪ L₂ ∈ BHClass 𝒞 (k + m) := by
  classical
  rw [bh_iff_hausdorff_chain h𝒞] at h₁ h₂
  rcases h₁ with ⟨A, hA, _, rfl⟩
  rcases h₂ with ⟨B, hB, _, rfl⟩
  let AB : Fin (k + m) → Set α := Fin.addCases A B
  have hAB : ∀ i, AB i ∈ 𝒞 := fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [AB] using hA a
    · simpa [AB] using hB b
  let g : (Fin (k + m) → Bool) → Bool := fun v =>
    decide (Odd (Finset.univ.filter fun i : Fin k => v (Fin.castAdd m i) = true).card) ||
    decide (Odd (Finset.univ.filter fun j : Fin m => v (Fin.natAdd k j) = true).card)
  have hg0 : g (fun _ => false) = false := by
    simp [g]
  have hmem := boolean_eval_mem_bh_of_false_zero h𝒞 g hg0 AB hAB
  convert hmem using 1
  ext x
  simp only [HausdorffChain, Set.mem_union, Set.mem_ofPred_eq, g, Bool.or_eq_true,
    decide_eq_true_eq]
  have hL : (Finset.univ.filter fun i : Fin k => x ∈ AB (Fin.castAdd m i)).card =
      chainCount A x := by
    unfold chainCount
    congr 1
    ext i
    simp [AB, Fin.addCases_left]
  have hR : (Finset.univ.filter fun j : Fin m => x ∈ AB (Fin.natAdd k j)).card =
      chainCount B x := by
    unfold chainCount
    congr 1
    ext j
    simp [AB, Fin.addCases_right]
  rw [hL, hR]

/-- Quantitative intersection closure of the Boolean hierarchy:
`A ∈ BH_k(𝒞) → B ∈ BH_m(𝒞) → A ∩ B ∈ BH_{k + m}(𝒞)`. -/
theorem bh_inter_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k m : ℕ} {L₁ L₂ : Set α} (h₁ : L₁ ∈ BHClass 𝒞 k) (h₂ : L₂ ∈ BHClass 𝒞 m) :
    L₁ ∩ L₂ ∈ BHClass 𝒞 (k + m) := by
  classical
  rw [bh_iff_hausdorff_chain h𝒞] at h₁ h₂
  rcases h₁ with ⟨A, hA, _, rfl⟩
  rcases h₂ with ⟨B, hB, _, rfl⟩
  let AB : Fin (k + m) → Set α := Fin.addCases A B
  have hAB : ∀ i, AB i ∈ 𝒞 := fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [AB] using hA a
    · simpa [AB] using hB b
  let g : (Fin (k + m) → Bool) → Bool := fun v =>
    decide (Odd (Finset.univ.filter fun i : Fin k => v (Fin.castAdd m i) = true).card) &&
    decide (Odd (Finset.univ.filter fun j : Fin m => v (Fin.natAdd k j) = true).card)
  have hg0 : g (fun _ => false) = false := by
    simp [g]
  have hmem := boolean_eval_mem_bh_of_false_zero h𝒞 g hg0 AB hAB
  convert hmem using 1
  ext x
  simp only [HausdorffChain, Set.mem_inter_iff, Set.mem_ofPred_eq, g, Bool.and_eq_true,
    decide_eq_true_eq]
  have hL : (Finset.univ.filter fun i : Fin k => x ∈ AB (Fin.castAdd m i)).card =
      chainCount A x := by
    unfold chainCount
    congr 1
    ext i
    simp [AB, Fin.addCases_left]
  have hR : (Finset.univ.filter fun j : Fin m => x ∈ AB (Fin.natAdd k j)).card =
      chainCount B x := by
    unfold chainCount
    congr 1
    ext j
    simp [AB, Fin.addCases_right]
  rw [hL, hR]

/-- Every level `BH_k(𝒞)` lies inside `BooleanClosure 𝒞`. -/
theorem bh_subset_booleanClosure {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) :
    ∀ k : ℕ, BHClass 𝒞 k ⊆ BooleanClosureSet 𝒞
  | 0 => by
      intro L hL
      rw [bh_zero_eq, Set.mem_singleton_iff] at hL
      subst hL
      exact BooleanClosure.base h𝒞.empty_mem
  | n + 1 => by
      intro L hL
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hev | hodd
      · rw [mem_bh_succ_even hev] at hL
        rcases hL with ⟨A, hA, B, hB, rfl⟩
        exact BooleanClosure.inter (bh_subset_booleanClosure h𝒞 n hA)
          (BooleanClosure.compl (BooleanClosure.base hB))
      · rw [mem_bh_succ_odd hodd] at hL
        rcases hL with ⟨A, hA, B, hB, rfl⟩
        exact BooleanClosure.union (bh_subset_booleanClosure h𝒞 n hA)
          (BooleanClosure.base hB)

/-- **Exact Boolean Closure Theorem (`bhUnion_eq_booleanClosure`):**
For every closed set ring `IsClosedClass 𝒞`, the full Boolean hierarchy `BH(𝒞) = ⋃_k BH_k(𝒞)`
coincides with the Boolean closure `BC(𝒞)` of `𝒞`. -/
theorem bhUnion_eq_booleanClosure {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) :
    BHUnion 𝒞 = BooleanClosureSet 𝒞 := by
  ext L
  constructor
  · simp only [BHUnion, Set.mem_iUnion]
    rintro ⟨k, hk⟩
    exact bh_subset_booleanClosure h𝒞 k hk
  · intro hL
    change BooleanClosure 𝒞 L at hL
    induction hL with
    | base hA =>
        exact Set.mem_iUnion.mpr ⟨1, by simpa [bh_one_eq] using hA⟩
    | compl _ ih =>
        rcases Set.mem_iUnion.mp ih with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k + 1, coBH_subset_bh_succ h𝒞 k (by simpa [coBHClass] using hk)⟩
    | union _ _ ih₁ ih₂ =>
        rcases Set.mem_iUnion.mp ih₁ with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp ih₂ with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨k + m, bh_union_mem h𝒞 hk hm⟩
    | inter _ _ ih₁ ih₂ =>
        rcases Set.mem_iUnion.mp ih₁ with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp ih₂ with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨k + m, bh_inter_mem h𝒞 hk hm⟩

/-- `BH(𝒞)` is closed under complement. -/
theorem bhUnion_compl_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {L : Set α} (hL : L ∈ BHUnion 𝒞) : Lᶜ ∈ BHUnion 𝒞 := by
  rw [bhUnion_eq_booleanClosure h𝒞] at hL ⊢
  exact BooleanClosure.compl hL

/-- `BH(𝒞)` is closed under union. -/
theorem bhUnion_union_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {L₁ L₂ : Set α} (h₁ : L₁ ∈ BHUnion 𝒞) (h₂ : L₂ ∈ BHUnion 𝒞) : L₁ ∪ L₂ ∈ BHUnion 𝒞 := by
  rw [bhUnion_eq_booleanClosure h𝒞] at h₁ h₂ ⊢
  exact BooleanClosure.union h₁ h₂

/-- `BH(𝒞)` is closed under intersection. -/
theorem bhUnion_inter_mem {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {L₁ L₂ : Set α} (h₁ : L₁ ∈ BHUnion 𝒞) (h₂ : L₂ ∈ BHUnion 𝒞) : L₁ ∩ L₂ ∈ BHUnion 𝒞 := by
  rw [bhUnion_eq_booleanClosure h𝒞] at h₁ h₂ ⊢
  exact BooleanClosure.inter h₁ h₂

end PNP.CH86
