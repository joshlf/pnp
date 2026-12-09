/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AKS83ComparatorAndHalverCore
import PNP.AKS83LogDepthSortingTheorem

/-!
# General-Arity `k`-Comparator Sorting Networks, Access Stability, and General-Depth Bounds (`DKP '23`)

This module develops the general-arity `k`-comparator sorting-network model, Boolean-to-linear-order
equivalences, threshold-circuit compilation, and access-stability lower bounds from Natalia
Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir V. Podolskii (*"Constant-Depth Sorting
Networks"*, *ITCS 2023*, LIPIcs Vol. 251, pp. 43:1–43:19,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.43`):

1. **`k`-Comparator Layers and Networks (`Section 1`):**
   - `KCompLayer n` partitions `Fin n` into disjoint comparators via `block : Fin n → ℕ`, sorting
     each block in non-decreasing wire-index order.
   - `KCompNet n := List (KCompLayer n)` tracks exact `depth` and `arity`, proving permutation
     conservation (`eval_perm_conservation`), pointwise monotonicity (`eval_monotone`), monotone
     commutation (`eval_comp_monotone`), restriction (`KCompNet.restrict`), and **Knuth's Zero–One
     Principle** (`k_zero_one_principle`, `Lemma 1`).
2. **Bridges to `AKS83` (`k = 2`) and Monotone Threshold Circuits (`Section 2`):**
   - `compNet_to_kCompNet` embeds any standard `2`-comparator network `CompNet n` into `KCompNet n`
     of identical depth and `arity ≤ 2`.
   - `MonoThreshCircuit` and `kCompNet_to_monoThreshold` compile any depth-`d`, arity-`k` sorting
     network into a depth-`d` fan-in-`k` monotone threshold circuit computing `Th_t^n` / `MAJ_n`.
3. **Access Stability, General-Depth Lower Bound, and Depth `≤ 2` (`Section 3`):**
   - `HasAccess` and `dkp23_lemma3_access_stability` (`Lemma 3`).
   - `dkp23_theorem4_general_arity_lb` (`Theorem 4`): `⌈n / 2⌉ ≤ k ^ ⌈d / 2⌉`, incorporating the
     odd-`n` witness-range fix (`i < ⌈n / 2⌉`) ensuring `n - k ^ ⌊d / 2⌋ ≥ ⌈n / 2⌉`.
   - `dkp23_lemma6_growing_branch` (`Lemma 6`) and `dkp23_prop7_depth_le_two_eq_n` (`Prop 7`).
-/

set_option autoImplicit false

namespace PNP.DKP23KComparatorNetAndAccessCore

open Finset PNP.AKS83ComparatorAndHalverCore PNP.AKS83LogDepthSortingTheorem

/-! ## Section 1: `k`-Comparator Networks and the Zero–One Principle -/

/-- A single parallel layer of disjoint multi-wire comparators on `n` wires, encoded by a partition
identifier `block : Fin n → ℕ`. Two wires share a comparator iff they share the same `block` ID. -/
structure KCompLayer (n : ℕ) where
  -- Partition identifier assigning each wire `i : Fin n` to a comparator block.
  block : Fin n → ℕ

namespace KCompLayer

/-- The identity (trivial arity-`≤ 1`) comparator layer putting every wire in its own block. -/
def id (n : ℕ) : KCompLayer n where
  block i := i.val

/-- Strictly increasing list of wires belonging to block `b` in layer `L`. -/
def blockList {n : ℕ} (L : KCompLayer n) (b : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (L.block j = b))

/-- `Finset` of wires belonging to block `b` in layer `L`. -/
def blockWires {n : ℕ} (L : KCompLayer n) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => L.block j = b)

/-- Number of wires in block `b` of layer `L`. -/
def blockSize {n : ℕ} (L : KCompLayer n) (b : ℕ) : ℕ :=
  (L.blockWires b).card

/-- Number of wires in the same block of `L` strictly preceding `i`. -/
def rankInBlock {n : ℕ} (L : KCompLayer n) (i : Fin n) : ℕ :=
  ((List.finRange n).filter (fun j => decide (L.block j = L.block i ∧ j < i))).length

/-- Maximum comparator arity across all wires in layer `L` (`0` when `n = 0`). -/
def arity {n : ℕ} (L : KCompLayer n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => L.blockSize (L.block i))

/-- Membership characterization for `L.blockList b`. -/
@[simp] theorem mem_blockList {n : ℕ} (L : KCompLayer n) (b : ℕ) (j : Fin n) :
    j ∈ L.blockList b ↔ L.block j = b := by
  simp [blockList, List.mem_finRange]

/-- Membership characterization for `L.blockWires b`. -/
@[simp] theorem mem_blockWires {n : ℕ} (L : KCompLayer n) (b : ℕ) (j : Fin n) :
    j ∈ L.blockWires b ↔ L.block j = b := by
  simp [blockWires]

/-- `L.blockList b` has no duplicate wires. -/
theorem blockList_nodup {n : ℕ} (L : KCompLayer n) (b : ℕ) : (L.blockList b).Nodup :=
  (List.nodup_finRange n).filter _

/-- `L.blockList b` is strictly increasing. -/
theorem blockList_pairwise_lt {n : ℕ} (L : KCompLayer n) (b : ℕ) :
    (L.blockList b).Pairwise (· < ·) := by
  have hfr : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  exact hfr.filter _

/-- The length of `L.blockList b` equals `L.blockSize b`. -/
theorem blockList_length {n : ℕ} (L : KCompLayer n) (b : ℕ) :
    (L.blockList b).length = L.blockSize b := by
  have hto : (L.blockList b).toFinset = L.blockWires b := by
    ext j
    simp
  rw [blockSize, ← hto, List.toFinset_card_of_nodup (L.blockList_nodup b)]

/-- `L.blockSize (L.block i) ≤ L.arity` for every wire `i`. -/
theorem blockSize_le_arity {n : ℕ} (L : KCompLayer n) (i : Fin n) :
    L.blockSize (L.block i) ≤ L.arity := by
  unfold arity
  exact Finset.le_sup (f := fun j : Fin n => L.blockSize (L.block j)) (Finset.mem_univ i)

/-- Every block `b` has size `L.blockSize b ≤ L.arity`. -/
theorem blockSize_all_le_arity {n : ℕ} (L : KCompLayer n) (b : ℕ) :
    L.blockSize b ≤ L.arity := by
  by_cases hne : (L.blockWires b).Nonempty
  · rcases hne with ⟨i, hi⟩
    rw [mem_blockWires] at hi
    rw [← hi]
    exact L.blockSize_le_arity i
  · rw [blockSize, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- `L.arity ≤ k` iff every block has size at most `k`. -/
theorem arity_le_iff {n : ℕ} (L : KCompLayer n) (k : ℕ) :
    L.arity ≤ k ↔ ∀ b : ℕ, L.blockSize b ≤ k := by
  constructor
  · intro h b
    exact le_trans (L.blockSize_all_le_arity b) h
  · intro h
    exact Finset.sup_le fun i _ => h (L.block i)

/-- Every block has size at most `n`. -/
theorem blockSize_le_n {n : ℕ} (L : KCompLayer n) (b : ℕ) : L.blockSize b ≤ n := by
  simpa [blockSize] using (Finset.card_le_univ (L.blockWires b))

/-- `L.arity ≤ n`. -/
theorem arity_le_n {n : ℕ} (L : KCompLayer n) : L.arity ≤ n :=
  (L.arity_le_iff n).mpr L.blockSize_le_n

/-- `rankInBlock L i` equals `(L.blockWires (L.block i) |>.filter (· < i)).card`. -/
theorem rankInBlock_eq_card {n : ℕ} (L : KCompLayer n) (i : Fin n) :
    L.rankInBlock i = ((L.blockWires (L.block i)).filter (fun j => j < i)).card := by
  have hnd : ((List.finRange n).filter (fun j => decide (L.block j = L.block i ∧ j < i))).Nodup :=
    (List.nodup_finRange n).filter _
  have hto : ((List.finRange n).filter
      (fun j => decide (L.block j = L.block i ∧ j < i))).toFinset =
      (L.blockWires (L.block i)).filter (fun j => j < i) := by
    ext j
    simp
  unfold rankInBlock
  rw [← hto, List.toFinset_card_of_nodup hnd]

/-- `L.rankInBlock i < L.blockSize (L.block i)`. -/
theorem rankInBlock_lt_blockSize {n : ℕ} (L : KCompLayer n) (i : Fin n) :
    L.rankInBlock i < L.blockSize (L.block i) := by
  rw [rankInBlock_eq_card, blockSize]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨i, by simp, by simp⟩

/-- Distinct wires in the same block have distinct `rankInBlock` values. -/
theorem rankInBlock_injOn {n : ℕ} (L : KCompLayer n) (b : ℕ) :
    Set.InjOn L.rankInBlock (L.blockWires b) := by
  intro i hi j hj hij
  have hi' : L.block i = b := (mem_blockWires L b i).mp (Finset.mem_coe.mp hi)
  have hj' : L.block j = b := (mem_blockWires L b j).mp (Finset.mem_coe.mp hj)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsub : (L.blockWires (L.block i)).filter (· < i) ⊂
        (L.blockWires (L.block j)).filter (· < j) := by
      rw [hi', hj', Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp [hi', hlt], by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
    have hlt_card : L.rankInBlock i < L.rankInBlock j := by
      rw [rankInBlock_eq_card, rankInBlock_eq_card]
      exact Finset.card_lt_card hsub
    omega
  · rfl
  · have hsub : (L.blockWires (L.block j)).filter (· < j) ⊂
        (L.blockWires (L.block i)).filter (· < i) := by
      rw [hi', hj', Finset.ssubset_iff_of_subset]
      · exact ⟨j, by simp [hj', hgt], by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
    have hlt_card : L.rankInBlock j < L.rankInBlock i := by
      rw [rankInBlock_eq_card, rankInBlock_eq_card]
      exact Finset.card_lt_card hsub
    omega

/-- `L.rankInBlock` maps `L.blockWires b` bijectively onto `Fin (L.blockSize b)`. -/
theorem rankInBlock_surj_on_block {n : ℕ} (L : KCompLayer n) (b : ℕ) :
    ∀ k < L.blockSize b, ∃ i ∈ L.blockWires b, L.rankInBlock i = k := by
  let s := L.blockWires b
  let img := s.image L.rankInBlock
  have hinj : ∀ i ∈ s, ∀ j ∈ s, L.rankInBlock i = L.rankInBlock j → i = j :=
    fun i hi j hj h => L.rankInBlock_injOn b hi hj h
  have himg_card : img.card = L.blockSize b :=
    Finset.card_image_of_injOn (fun i hi j hj h => hinj i hi j hj h)
  have himg_sub : img ⊆ Finset.range (L.blockSize b) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
    rw [Finset.mem_range]
    have hbi : L.block i = b := (mem_blockWires L b i).mp hi
    simpa [hbi] using L.rankInBlock_lt_blockSize i
  have himg_eq : img = Finset.range (L.blockSize b) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, Finset.card_range])
  intro k hk
  have hk' : k ∈ img := by rw [himg_eq, Finset.mem_range]; exact hk
  rcases Finset.mem_image.mp hk' with ⟨i, hi, hrik⟩
  exact ⟨i, hi, hrik⟩

/-- Strictly monotone bijection between `L.rankInBlock` and wire order within a block. -/
theorem rankInBlock_lt_iff {n : ℕ} (L : KCompLayer n) {i j : Fin n}
    (hij : L.block i = L.block j) :
    L.rankInBlock i < L.rankInBlock j ↔ i < j := by
  constructor
  · intro hlt
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · omega
    · have hsub : (L.blockWires (L.block j)).filter (· < j) ⊆
          (L.blockWires (L.block i)).filter (· < i) := by
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨by simpa [hij] using hx.1, lt_trans hx.2 h⟩
      have hle : L.rankInBlock j ≤ L.rankInBlock i := by
        rw [rankInBlock_eq_card, rankInBlock_eq_card]
        exact Finset.card_le_card hsub
      omega
  · intro hlt
    have hsub : (L.blockWires (L.block i)).filter (· < i) ⊂
        (L.blockWires (L.block j)).filter (· < j) := by
      rw [hij, Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp [hij, hlt], by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
    rw [rankInBlock_eq_card, rankInBlock_eq_card]
    exact Finset.card_lt_card hsub

/-- Evaluation of a `k`-comparator layer `L` on `v : Fin n → α`: sorts the values inside each
block in non-decreasing wire-index order. -/
def eval {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n) (v : Fin n → α) : Fin n → α :=
  fun i =>
    let wires := L.blockList (L.block i)
    let sorted := (wires.map v).mergeSort (fun x y => decide (x ≤ y))
    sorted[L.rankInBlock i]?.getD (v i)

/-- Sorted list corresponding to block `b` under vector `v`. -/
def sortedBlock {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n) (v : Fin n → α)
    (b : ℕ) : List α :=
  ((L.blockList b).map v).mergeSort (fun x y => decide (x ≤ y))

/-- Length of `sortedBlock L v b` equals `L.blockSize b`. -/
theorem sortedBlock_length {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) (b : ℕ) : (L.sortedBlock v b).length = L.blockSize b := by
  simp [sortedBlock, List.length_mergeSort, L.blockList_length b]

/-- `sortedBlock L v b` is a permutation of `(L.blockList b).map v`. -/
theorem sortedBlock_perm {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) (b : ℕ) : (L.sortedBlock v b).Perm ((L.blockList b).map v) :=
  List.mergeSort_perm _ _

/-- `sortedBlock L v b` is non-decreasing (`Pairwise (· ≤ ·)`). -/
theorem sortedBlock_pairwise {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) (b : ℕ) : (L.sortedBlock v b).Pairwise (· ≤ ·) := by
  have hpw := List.pairwise_mergeSort (le := fun (x y : α) => decide (x ≤ y))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases le_total a b with h | h
      · simp [h]
      · simp [h])
    ((L.blockList b).map v)
  exact hpw.imp (fun h => of_decide_eq_true h)

/-- Evaluation formula using `sortedBlock` indexing with proven bounds. -/
theorem eval_eq_getElem {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) (i : Fin n) :
    L.eval v i = (L.sortedBlock v (L.block i))[L.rankInBlock i]'(by
      rw [sortedBlock_length]
      exact L.rankInBlock_lt_blockSize i) := by
  have hlt : L.rankInBlock i < (L.sortedBlock v (L.block i)).length := by
    rw [sortedBlock_length]
    exact L.rankInBlock_lt_blockSize i
  unfold eval
  change (L.sortedBlock v (L.block i))[L.rankInBlock i]?.getD (v i) =
    (L.sortedBlock v (L.block i))[L.rankInBlock i]'hlt
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-- Two `Pairwise (· ≤ ·)` lists that are permutations of each other in a linear order are equal. -/
theorem eq_of_perm_of_pairwise_le {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil (a := a) (hp.subset List.mem_cons_self))
    | cons b t₂ =>
      have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      have ha_le_b : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hbt
        · exact le_rfl
        · exact (List.pairwise_cons.mp h₁).1 b hbt
      have hb_le_a : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | hat
        · exact le_rfl
        · exact (List.pairwise_cons.mp h₂).1 a hat
      have hab : a = b := le_antisymm ha_le_b hb_le_a
      subst hab
      congr 1
      exact ih (hp.cons_inv) (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

/-- Monotonicity of `L.eval v` within each block of `L`. -/
theorem eval_monotone_in_block {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) {i j : Fin n} (hij_b : L.block i = L.block j) (hij : i ≤ j) :
    L.eval v i ≤ L.eval v j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hr_lt : L.rankInBlock i < L.rankInBlock j := (L.rankInBlock_lt_iff hij_b).mpr hlt
    rw [eval_eq_getElem, eval_eq_getElem]
    have hpw := L.sortedBlock_pairwise v (L.block i)
    rw [List.pairwise_iff_getElem] at hpw
    have hi_len : L.rankInBlock i < (L.sortedBlock v (L.block i)).length := by
      rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i
    have hj_len : L.rankInBlock j < (L.sortedBlock v (L.block i)).length := by
      rw [sortedBlock_length, hij_b]; exact L.rankInBlock_lt_blockSize j
    have heq_b : (L.sortedBlock v (L.block j))[L.rankInBlock j]'(by
        rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize j) =
        (L.sortedBlock v (L.block i))[L.rankInBlock j]'hj_len := by
      congr 1; simp [hij_b]
    rw [heq_b]
    exact hpw (L.rankInBlock i) (L.rankInBlock j) hi_len hj_len hr_lt

/-- The identity layer `KCompLayer.id n` acts as the identity on all input vectors. -/
@[simp] theorem eval_id {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    (KCompLayer.id n).eval v = v := by
  funext i
  rw [eval_eq_getElem]
  have h1 : (KCompLayer.id n).blockList ((KCompLayer.id n).block i) = [i] := by
    have hperm : ((KCompLayer.id n).blockList ((KCompLayer.id n).block i)).Perm [i] := by
      refine List.perm_of_nodup_nodup_toFinset_eq ((KCompLayer.id n).blockList_nodup _)
        (by simp) ?_
      ext j
      simp [KCompLayer.id, Fin.ext_iff]
    have hlen : ((KCompLayer.id n).blockList ((KCompLayer.id n).block i)).length = 1 := by
      simpa using hperm.length_eq
    rcases List.length_eq_one_iff.mp hlen with ⟨a, ha⟩
    rw [ha] at hperm ⊢
    rcases List.mem_singleton.mp (hperm.subset List.mem_cons_self) with rfl
    rfl
  have hr : (KCompLayer.id n).rankInBlock i = 0 := by
    have hlt := (KCompLayer.id n).rankInBlock_lt_blockSize i
    have hsz : (KCompLayer.id n).blockSize ((KCompLayer.id n).block i) = 1 := by
      rw [← blockList_length, h1]; rfl
    omega
  simp only [sortedBlock, h1, List.map_cons, List.map_nil]
  have hms : ([v i].mergeSort (fun x y => decide (x ≤ y))) = [v i] := by
    refine eq_of_perm_of_pairwise_le (List.mergeSort_perm _ _) ?_ (List.pairwise_singleton _ _)
    have := List.pairwise_mergeSort (le := fun (x y : α) => decide (x ≤ y))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by rcases le_total a b with h | h <;> simp [h])
      [v i]
    exact this.imp (fun h => of_decide_eq_true h)
  simp [hr, hms]

/-- `KCompLayer` evaluation commutes with every monotone map `f : α → β`. -/
theorem eval_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (L : KCompLayer n) {f : α → β} (hf : Monotone f) (v : Fin n → α) :
    L.eval (f ∘ v) = f ∘ L.eval v := by
  funext i
  rw [eval_eq_getElem, Function.comp_apply, eval_eq_getElem]
  have hmap : ((L.sortedBlock v (L.block i)).map f) = L.sortedBlock (f ∘ v) (L.block i) := by
    refine eq_of_perm_of_pairwise_le ?_ ?_ (L.sortedBlock_pairwise (f ∘ v) (L.block i))
    · have hp1 := (L.sortedBlock_perm v (L.block i)).map f
      have hp2 := (L.sortedBlock_perm (f ∘ v) (L.block i)).symm
      rw [List.map_map] at hp1
      exact hp1.trans hp2
    · exact (L.sortedBlock_pairwise v (L.block i)).map f (fun a b hab => hf hab)
  have hi_len : L.rankInBlock i < (L.sortedBlock v (L.block i)).length := by
    rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i
  have hget : ((L.sortedBlock v (L.block i)).map f)[L.rankInBlock i]'(by
      simpa using hi_len) =
      f ((L.sortedBlock v (L.block i))[L.rankInBlock i]'hi_len) := by simp
  rw [← hget]
  congr 1
  exact hmap.symm

/-- Counting elements satisfying `≤ a` in a `Pairwise (· ≤ ·)` list equals index threshold. -/
private theorem count_le_sorted {α : Type*} [LinearOrder α] (l : List α)
    (hpw : l.Pairwise (· ≤ ·)) (pos : ℕ) (hpos : pos < l.length) :
    pos + 1 ≤ (l.filter (fun x => decide (x ≤ l[pos]))).length := by
  have hcard : pos + 1 ≤ ((List.finRange l.length).filter (fun idx =>
      decide (l[idx.val] ≤ l[pos]))).length := by
    let p := fun idx : Fin l.length => decide (l[idx.val] ≤ l[pos])
    have hle_filt : (List.finRange (pos + 1)).length ≤
        ((List.finRange l.length).filter p).length := by
      have hsub_fin : (List.finRange (pos + 1)).map
          (fun k : Fin (pos + 1) => (⟨k.val, by omega⟩ : Fin l.length)) ⊆
          (List.finRange l.length).filter p := by
        intro idx hidx
        rcases List.mem_map.mp hidx with ⟨k, _, rfl⟩
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        dsimp only [p]
        rw [decide_eq_true_eq]
        rcases eq_or_lt_of_le (show k.val ≤ pos by omega) with heq | hlt
        · simp [heq]
        · rw [List.pairwise_iff_getElem] at hpw
          exact hpw k.val pos (by omega) hpos hlt
      have hnd : ((List.finRange (pos + 1)).map
          (fun k : Fin (pos + 1) => (⟨k.val, by omega⟩ : Fin l.length))).Nodup := by
        refine (List.nodup_finRange (pos + 1)).map ?_
        intro a b hab
        exact Fin.ext (by simpa using congrArg (@Fin.val l.length) hab)
      have hlen : ((List.finRange (pos + 1)).map
          (fun k : Fin (pos + 1) => (⟨k.val, by omega⟩ : Fin l.length))).length ≤
          ((List.finRange l.length).filter p).toFinset.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub_fin (List.mem_toFinset.mp hx))
      have hlen2 : ((List.finRange l.length).filter p).toFinset.card ≤
          ((List.finRange l.length).filter p).length := List.toFinset_card_le _
      simpa using le_trans hlen hlen2
    simpa [p] using hle_filt
  have heq_filt : (l.filter (fun x => decide (x ≤ l[pos]))).length =
      ((List.finRange l.length).filter (fun idx => decide (l[idx.val] ≤ l[pos]))).length := by
    clear hcard hpw
    have hfilt_gen : ∀ (P : α → Bool),
        (l.filter P).length = ((List.finRange l.length).filter (fun idx => P l[idx.val])).length := by
      intro P
      have hmap : l = (List.finRange l.length).map (fun idx => l[idx.val]) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      conv_lhs => rw [hmap, List.filter_map]
      simp [Function.comp_def]
    exact hfilt_gen (fun x => decide (x ≤ l[pos]))
  omega

/-- If `u j ≤ v j` on every wire `j`, then `L.eval u i ≤ L.eval v i` (`eval_monotone`). -/
theorem eval_monotone {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    {u v : Fin n → α} (huv : ∀ j : Fin n, u j ≤ v j) :
    ∀ i : Fin n, L.eval u i ≤ L.eval v i := by
  intro i
  rw [eval_eq_getElem, eval_eq_getElem]
  set b := L.block i
  set pos := L.rankInBlock i
  set su := L.sortedBlock u b
  set sv := L.sortedBlock v b
  have hpos_u : pos < su.length := by rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i
  have hpos_v : pos < sv.length := by rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i
  by_contra hgt
  have hlt : sv[pos] < su[pos] := not_le.mp hgt
  -- Number of elements ≤ sv[pos] in sv is ≥ pos + 1, hence in (wires.map v) is ≥ pos + 1,
  -- hence in (wires.map u) is ≥ pos + 1, hence in su is ≥ pos + 1, contradicting sv[pos] < su[pos].
  have hsv_cnt : pos + 1 ≤ (sv.filter (fun x => decide (x ≤ sv[pos]))).length :=
    count_le_sorted sv (L.sortedBlock_pairwise v b) pos hpos_v
  have hperm_v : (sv.filter (fun x => decide (x ≤ sv[pos]))).length =
      (((L.blockList b).map v).filter (fun x => decide (x ≤ sv[pos]))).length :=
    ((L.sortedBlock_perm v b).filter _).length_eq
  have hperm_u : (su.filter (fun x => decide (x ≤ sv[pos]))).length =
      (((L.blockList b).map u).filter (fun x => decide (x ≤ sv[pos]))).length :=
    ((L.sortedBlock_perm u b).filter _).length_eq
  have hle_uv : (((L.blockList b).map v).filter (fun x => decide (x ≤ sv[pos]))).length ≤
      (((L.blockList b).map u).filter (fun x => decide (x ≤ sv[pos]))).length := by
    clear hsv_cnt hperm_v hperm_u hpos_u hlt
    induction (L.blockList b) with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hv : v w ≤ sv[pos]
      · have hu : u w ≤ sv[pos] := le_trans (huv w) hv
        simp only [decide_eq_true hv, decide_eq_true hu, ↓reduceIte, List.length_cons]
        omega
      · simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
        by_cases hu : u w ≤ sv[pos]
        · simp only [decide_eq_true hu, ↓reduceIte, List.length_cons]; omega
        · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]; exact ih
  have hsu_cnt : pos + 1 ≤ (su.filter (fun x => decide (x ≤ sv[pos]))).length := by omega
  -- In `su`, all elements at index `≥ pos` are `≥ su[pos] > sv[pos]`, so filter only keeps `< pos`.
  have hsu_sub : (su.filter (fun x => decide (x ≤ sv[pos]))).length ≤ pos := by
    let p := fun idx : Fin su.length => decide (su[idx.val] ≤ sv[pos])
    have heq_su : (su.filter (fun x => decide (x ≤ sv[pos]))).length =
        ((List.finRange su.length).filter p).length := by
      have hmap : su = (List.finRange su.length).map (fun idx => su[idx.val]) :=
        List.ext_getElem (by simp) fun k _ _ => by simp
      conv_lhs => rw [hmap, List.filter_map]
      simp [p, Function.comp_def]
    rw [heq_su]
    have hsub_pos : ((List.finRange su.length).filter p).toFinset ⊆
        (Finset.univ : Finset (Fin su.length)).filter (fun idx => idx.val < pos) := by
      intro idx hidx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, p,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ] at hidx ⊢
      by_contra hge
      have hpos_le : pos ≤ idx.val := Nat.le_of_not_lt hge
      have hle_su : su[pos] ≤ su[idx.val] := by
        rcases eq_or_lt_of_le hpos_le with heq | hlt_idx
        · have heq_el : su[pos] = su[idx.val] := by congr 1
          exact le_of_eq heq_el
        · have hpw := L.sortedBlock_pairwise u b
          rw [List.pairwise_iff_getElem] at hpw
          exact hpw pos idx.val hpos_u idx.isLt hlt_idx
      exact absurd (le_trans hle_su hidx) (not_le.mpr hlt)
    have hnd : ((List.finRange su.length).filter p).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hcard_pos : ((Finset.univ : Finset (Fin su.length)).filter (fun idx => idx.val < pos)).card ≤
        pos := by
      have hinj : (Finset.univ.filter (fun idx : Fin su.length => idx.val < pos)).card =
          ((Finset.univ.filter (fun idx : Fin su.length => idx.val < pos)).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hinj]
      have himg_sub : (Finset.univ.filter (fun idx : Fin su.length => idx.val < pos)).image Fin.val ⊆
          Finset.range pos := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨idx, hidx, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2
      exact le_trans (Finset.card_le_card himg_sub) (by simp)
    exact le_trans (Finset.card_le_card hsub_pos) hcard_pos
  omega

/-- At index `L.rankInBlock i`, `L.blockList (L.block i)` equals `i`. -/
theorem blockList_getElem_rankInBlock {n : ℕ} (L : KCompLayer n) (i : Fin n) :
    (L.blockList (L.block i))[L.rankInBlock i]'(by
      rw [blockList_length]; exact L.rankInBlock_lt_blockSize i) = i := by
  set w := L.blockList (L.block i)
  have hlen : L.rankInBlock i < w.length := by
    rw [blockList_length]; exact L.rankInBlock_lt_blockSize i
  set j := w[L.rankInBlock i]'hlen
  have hj_mem : j ∈ w := List.getElem_mem hlen
  have hbj : L.block j = L.block i := (mem_blockList L (L.block i) j).mp hj_mem
  have hpw := L.blockList_pairwise_lt (L.block i)
  rw [List.pairwise_iff_getElem] at hpw
  have hrank_j : L.rankInBlock j = L.rankInBlock i := by
    rw [rankInBlock_eq_card, hbj]
    have hbij : ((L.blockWires (L.block i)).filter (fun x => x < j)).card =
        (Finset.univ : Finset (Fin (L.rankInBlock i))).card := by
      refine Finset.card_bij (fun x hx => by
          have hx_mem : x ∈ w := (mem_blockList L (L.block i) x).mpr
            ((mem_blockWires L (L.block i) x).mp (Finset.mem_filter.mp hx).1)
          exact ⟨w.idxOf x, by
            have hx_lt : x < j := (Finset.mem_filter.mp hx).2
            have hidx_len : w.idxOf x < w.length := List.idxOf_lt_length_of_mem hx_mem
            by_contra hge
            have hle : L.rankInBlock i ≤ w.idxOf x := Nat.le_of_not_lt hge
            rcases eq_or_lt_of_le hle with heq_idx | hlt_idx
            · have : x = j := by
                have hg : w[L.rankInBlock i]'(by omega) = x := by
                  have h0 := List.getElem_idxOf hidx_len
                  calc w[L.rankInBlock i]'(by omega) = w[w.idxOf x]'hidx_len := by congr 1
                    _ = x := h0
                exact hg.symm
              subst this; exact lt_irrefl _ hx_lt
            · have hget := List.getElem_idxOf hidx_len
              have := hpw (L.rankInBlock i) (w.idxOf x) hlen hidx_len hlt_idx
              rw [hget] at this
              exact lt_asymm hx_lt this⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have h1 : x₁ ∈ w := (mem_blockList L (L.block i) x₁).mpr
            ((mem_blockWires L (L.block i) x₁).mp (Finset.mem_filter.mp hx₁).1)
          have h2 : x₂ ∈ w := (mem_blockList L (L.block i) x₂).mpr
            ((mem_blockWires L (L.block i) x₂).mp (Finset.mem_filter.mp hx₂).1)
          have hv := congrArg Fin.val h
          dsimp only at hv
          rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h1),
              ← List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)]
          congr 1)
        (fun k _ => by
          have hk_len : k.val < w.length := lt_trans k.isLt hlen
          refine ⟨w[k.val]'hk_len, Finset.mem_filter.mpr ⟨(mem_blockWires L (L.block i) _).mpr
            ((mem_blockList L (L.block i) _).mp (List.getElem_mem hk_len)),
            hpw k.val (L.rankInBlock i) hk_len hlen k.isLt⟩, ?_⟩
          apply Fin.ext
          exact (L.blockList_nodup (L.block i)).idxOf_getElem (i := k.val) hk_len)
    simpa [Fintype.card_fin] using hbij
  exact L.rankInBlock_injOn (L.block i) ((mem_blockWires L _ _).mpr hbj)
    (by simp) hrank_j

/-- If `v` is monotone on every block of `L`, then `L.eval v = v`. -/
theorem eval_of_block_monotone {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) (hv : ∀ i j : Fin n, L.block i = L.block j → i ≤ j → v i ≤ v j) :
    L.eval v = v := by
  funext i
  rw [eval_eq_getElem]
  set b := L.block i
  have hpw_raw : ((L.blockList b).map v).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    have hp' : p < (L.blockList b).length := by simpa using hp
    have hq' : q < (L.blockList b).length := by simpa using hq
    simp only [List.getElem_map]
    have hbp := (L.mem_blockList b _).mp (List.getElem_mem hp')
    have hbq := (L.mem_blockList b _).mp (List.getElem_mem hq')
    have hlt := (List.pairwise_iff_getElem.mp (L.blockList_pairwise_lt b)) p q hp' hq' hpq
    exact hv _ _ (hbp.trans hbq.symm) (le_of_lt hlt)
  have heq_list : L.sortedBlock v b = (L.blockList b).map v :=
    eq_of_perm_of_pairwise_le (L.sortedBlock_perm v b) (L.sortedBlock_pairwise v b) hpw_raw
  have hi_len : L.rankInBlock i < (L.blockList b).length := by
    rw [blockList_length]; exact L.rankInBlock_lt_blockSize i
  have hget : (L.sortedBlock v b)[L.rankInBlock i]'(by
      rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i) =
      v ((L.blockList b)[L.rankInBlock i]'hi_len) := by
    simp [heq_list]
  rw [hget, L.blockList_getElem_rankInBlock i]

/-- Every `KCompLayer` fixes every globally monotone vector. -/
theorem eval_of_monotone {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    {v : Fin n → α} (hv : Monotone v) : L.eval v = v :=
  L.eval_of_block_monotone v (fun _ _ _ hij => hv hij)

-- Lexicographic index comparator `(v x < v y) ∨ (v x = v y ∧ x ≤ y)`.
private def idxLe {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) (x y : Fin n) : Bool :=
  decide (v x < v y ∨ (v x = v y ∧ x ≤ y))

private theorem idxLe_trans {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    ∀ a b c : Fin n, idxLe v a b = true → idxLe v b c = true → idxLe v a c = true := by
  intro a b c hab hbc
  simp only [idxLe, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

private theorem idxLe_total {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    ∀ a b : Fin n, (idxLe v a b || idxLe v b a) = true := by
  intro a b
  simp only [Bool.or_eq_true, idxLe, decide_eq_true_eq]
  rcases lt_trichotomy (v a) (v b) with h | heq | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
  · exact Or.inr (Or.inl h)

/-- Evaluating `L` on `v` permutes `v` within its comparator blocks (`eval_eq_comp_perm`). -/
theorem eval_eq_comp_perm {n : ℕ} {α : Type*} [LinearOrder α] (L : KCompLayer n)
    (v : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), L.eval v = v ∘ σ ∧ ∀ i : Fin n, L.block (σ i) = L.block i := by
  let sIdx : ℕ → List (Fin n) := fun b => (L.blockList b).mergeSort (idxLe v)
  have hsPerm : ∀ b, (sIdx b).Perm (L.blockList b) := fun b => List.mergeSort_perm _ _
  have hsLen : ∀ b, (sIdx b).length = L.blockSize b := fun b => by
    rw [(hsPerm b).length_eq, L.blockList_length b]
  have hsNodup : ∀ b, (sIdx b).Nodup := fun b => (hsPerm b).nodup_iff.mpr (L.blockList_nodup b)
  have hsMapEq : ∀ b, (sIdx b).map v = L.sortedBlock v b := by
    intro b
    refine eq_of_perm_of_pairwise_le ?_ ?_ (L.sortedBlock_pairwise v b)
    · exact ((hsPerm b).map v).trans (L.sortedBlock_perm v b).symm
    · have hpw := List.pairwise_mergeSort (idxLe_trans v) (idxLe_total v) (L.blockList b)
      rw [List.pairwise_map]
      refine hpw.imp fun {x y} hxy => ?_
      simp only [idxLe, decide_eq_true_eq] at hxy
      rcases hxy with h | ⟨heq, _⟩
      · exact le_of_lt h
      · exact le_of_eq heq
  let f : Fin n → Fin n := fun i =>
    (sIdx (L.block i))[L.rankInBlock i]'(by rw [hsLen]; exact L.rankInBlock_lt_blockSize i)
  have hf_block : ∀ i : Fin n, L.block (f i) = L.block i := fun i => by
    have hmem : f i ∈ sIdx (L.block i) := List.getElem_mem _
    exact (L.mem_blockList (L.block i) (f i)).mp ((hsPerm (L.block i)).subset hmem)
  have hf_inj : Function.Injective f := fun i j hij => by
    have hb : L.block i = L.block j := by rw [← hf_block i, hij, hf_block j]
    have hr : L.rankInBlock i = L.rankInBlock j := by
      have hi_len : L.rankInBlock i < (sIdx (L.block i)).length := by
        rw [hsLen]; exact L.rankInBlock_lt_blockSize i
      have hj_len : L.rankInBlock j < (sIdx (L.block i)).length := by
        rw [hsLen, hb]; exact L.rankInBlock_lt_blockSize j
      have hij' : (sIdx (L.block i))[L.rankInBlock i]'hi_len =
          (sIdx (L.block i))[L.rankInBlock j]'hj_len := by
        dsimp only [f] at hij
        convert hij using 1
        simp [hb]
      exact (List.Nodup.getElem_inj_iff (hsNodup (L.block i))).mp hij'
    exact L.rankInBlock_injOn (L.block i) (by simp) (by simp [hb]) hr
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_, hf_block⟩
  funext i
  rw [eval_eq_getElem, Function.comp_apply]
  change (L.sortedBlock v (L.block i))[L.rankInBlock i]'(by
      rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i) = v (f i)
  have hget_m : (L.sortedBlock v (L.block i))[L.rankInBlock i]'(by
      rw [sortedBlock_length]; exact L.rankInBlock_lt_blockSize i) =
      ((sIdx (L.block i)).map v)[L.rankInBlock i]'(by
        rw [List.length_map, hsLen]; exact L.rankInBlock_lt_blockSize i) := by
    congr 1
    exact (hsMapEq (L.block i)).symm
  rw [hget_m]
  simp [f]

/-- Closed-form Boolean evaluation of `KCompLayer`: wire `i` outputs `true` iff the number of
`false` inputs in `L.block i` is at most `L.rankInBlock i`. -/
theorem eval_bool_eq_decide {n : ℕ} (L : KCompLayer n) (v : Fin n → Bool) (i : Fin n) :
    L.eval v i = decide (((L.blockWires (L.block i)).filter (fun j => v j = false)).card ≤
      L.rankInBlock i) := by
  set b := L.block i
  set zs := ((L.blockWires b).filter (fun j => v j = false)).card
  have hzs_le : zs ≤ L.blockSize b := Finset.card_filter_le _ _
  have hlen : (L.blockList b).length = L.blockSize b := L.blockList_length b
  let target : List Bool := List.replicate zs false ++ List.replicate (L.blockSize b - zs) true
  have htarget_pw : target.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.pairwise_replicate.mpr (Or.inr le_rfl)
    · refine List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      exact Bool.false_le true
  have hcnt_f : ((L.blockList b).map v).count false = zs := by
    have hcf : ∀ (l : List (Fin n)), (l.map v).count false =
        (l.filter (fun j => decide (v j = false))).length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, List.count_cons]
        cases ha : v a <;> simp [ih]
    rw [hcf]
    have hnd : ((L.blockList b).filter (fun j => decide (v j = false))).Nodup :=
      (L.blockList_nodup b).filter _
    have hto : ((L.blockList b).filter (fun j => decide (v j = false))).toFinset =
        (L.blockWires b).filter (fun j => v j = false) := by
      ext j
      simp
    change ((L.blockList b).filter (fun j => decide (v j = false))).length =
      ((L.blockWires b).filter (fun j => v j = false)).card
    rw [← hto, List.toFinset_card_of_nodup hnd]
  have hcnt_t : ((L.blockList b).map v).count true = L.blockSize b - zs := by
    have hlen_m : ((L.blockList b).map v).length = L.blockSize b := by
      simp [hlen]
    have hsum : ((L.blockList b).map v).count false + ((L.blockList b).map v).count true =
        ((L.blockList b).map v).length := by
      clear hcnt_f hlen_m hlen hzs_le htarget_pw
      induction ((L.blockList b).map v) with
      | nil => simp
      | cons a as ih => cases a <;> simp <;> omega
    omega
  have hperm_t : ((L.blockList b).map v).Perm target := by
    rw [List.perm_iff_count]
    intro x
    cases x
    · simp [target, List.count_append, List.count_replicate, hcnt_f]
    · simp [target, List.count_append, List.count_replicate, hcnt_t]
  have heq_sorted : L.sortedBlock v b = target :=
    eq_of_perm_of_pairwise_le ((L.sortedBlock_perm v b).trans hperm_t)
      (L.sortedBlock_pairwise v b) htarget_pw
  rw [eval_eq_getElem]
  have hr_lt : L.rankInBlock i < L.blockSize b := L.rankInBlock_lt_blockSize i
  have hget : (L.sortedBlock v b)[L.rankInBlock i]'(by rw [sortedBlock_length]; exact hr_lt) =
      target[L.rankInBlock i]'(by
        simp [target, Nat.add_sub_cancel' hzs_le, hr_lt]) := by
    congr 1
  rw [hget]
  dsimp only [target]
  by_cases hle : zs ≤ L.rankInBlock i
  · rw [List.getElem_append_right (by simp [hle]), List.getElem_replicate, decide_eq_true hle]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate, decide_eq_false hle]

end KCompLayer

/-- A multi-layer `k`-comparator network on `n` wires. -/
abbrev KCompNet (n : ℕ) := List (KCompLayer n)

namespace KCompNet

/-- Parallel depth (number of layers) of a `KCompNet`. -/
def depth {n : ℕ} (N : KCompNet n) : ℕ := N.length

/-- Maximum comparator arity of `N` (defaulting to `min n 1` for empty networks so `n = 1, d = 0`
has arity `1 = n` and `n = 0` has arity `0 = n`). -/
def arity {n : ℕ} (N : KCompNet n) : ℕ :=
  N.foldr (fun L acc => max L.arity acc) (min n 1)

/-- Sequential evaluation of a `KCompNet` on `v : Fin n → α`. -/
def eval {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n) (v : Fin n → α) : Fin n → α :=
  N.foldl (fun w L => L.eval w) v

/-- Intermediate wire vector after applying the first `a` layers of `N`. -/
def evalPrefix {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n) (a : ℕ)
    (v : Fin n → α) : Fin n → α :=
  KCompNet.eval (N.take a) v

/-- Evaluating the empty network returns the input unchanged. -/
@[simp] theorem eval_nil {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    KCompNet.eval ([] : KCompNet n) v = v := rfl

/-- Evaluating `L :: N` applies `L` then `N`. -/
@[simp] theorem eval_cons {n : ℕ} {α : Type*} [LinearOrder α]
    (L : KCompLayer n) (N : KCompNet n) (v : Fin n → α) :
    KCompNet.eval (L :: N) v = KCompNet.eval N (L.eval v) := rfl

/-- Evaluating `N₁ ++ N₂` applies `N₁` then `N₂`. -/
@[simp] theorem eval_append {n : ℕ} {α : Type*} [LinearOrder α]
    (N₁ N₂ : KCompNet n) (v : Fin n → α) :
    KCompNet.eval (N₁ ++ N₂) v = KCompNet.eval N₂ (KCompNet.eval N₁ v) := List.foldl_append

/-- `evalPrefix N 0 v = v`. -/
@[simp] theorem evalPrefix_zero {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    (v : Fin n → α) : N.evalPrefix 0 v = v := rfl

/-- `evalPrefix N N.depth v = N.eval v`. -/
@[simp] theorem evalPrefix_depth {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    (v : Fin n → α) : N.evalPrefix N.depth v = N.eval v := by
  simp [evalPrefix, depth]

/-- Single-layer step lemma for `evalPrefix`. -/
theorem evalPrefix_succ {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    {a : ℕ} (ha : a < N.depth) (v : Fin n → α) :
    N.evalPrefix (a + 1) v = (N[a]'ha).eval (N.evalPrefix a v) := by
  simp only [evalPrefix]
  rw [List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some, eval_append]
  rfl

/-- Every layer `L ∈ N` satisfies `L.arity ≤ N.arity`. -/
theorem layer_arity_le {n : ℕ} {N : KCompNet n} {L : KCompLayer n} (hL : L ∈ N) :
    L.arity ≤ N.arity := by
  induction N with
  | nil => cases hL
  | cons L₀ rest ih =>
    simp only [arity, List.foldr_cons]
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- `N.arity ≤ k` when `min n 1 ≤ k` and every layer has `L.arity ≤ k`. -/
theorem arity_le_of_layers {n k : ℕ} {N : KCompNet n} (hk : min n 1 ≤ k)
    (hL : ∀ L ∈ N, L.arity ≤ k) : N.arity ≤ k := by
  induction N with
  | nil => exact hk
  | cons L₀ rest ih =>
    simp only [arity, List.foldr_cons]
    exact max_le (hL L₀ List.mem_cons_self) (ih fun L h => hL L (List.mem_cons_of_mem _ h))

/-- `N.arity ≤ n` for every `k`-comparator network on `n` wires. -/
theorem arity_le_n {n : ℕ} (N : KCompNet n) : N.arity ≤ n :=
  arity_le_of_layers (Nat.min_le_left n 1) (fun L _ => L.arity_le_n)

/-- If `n ≥ 1`, then `1 ≤ N.arity`. -/
theorem one_le_arity {n : ℕ} (hn : 1 ≤ n) (N : KCompNet n) : 1 ≤ N.arity := by
  induction N with
  | nil => simp [arity]; omega
  | cons L₀ rest ih =>
    simp only [arity, List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

/-- Every `KCompNet` permutes its input vector (`eval_perm_conservation`). -/
theorem eval_perm_conservation {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    (v : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), N.eval v = v ∘ σ := by
  induction N generalizing v with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons L rest ih =>
    rcases L.eval_eq_comp_perm v with ⟨σL, hσL, _⟩
    rcases ih (L.eval v) with ⟨σR, hσR⟩
    refine ⟨σL * σR, ?_⟩
    rw [eval_cons, hσR, hσL]
    rfl

/-- Evaluating `N` preserves the count of wires satisfying any predicate `P`. -/
theorem eval_card_filter_eq {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    (v : Fin n → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => P (N.eval v i))).card =
      (Finset.univ.filter (fun i : Fin n => P (v i))).card := by
  rcases N.eval_perm_conservation v with ⟨σ, hσ⟩
  rw [hσ]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro _ _ _ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- `KCompNet` evaluation commutes with every monotone function `f : α → β`. -/
theorem eval_comp_monotone {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (N : KCompNet n) {f : α → β} (hf : Monotone f) (v : Fin n → α) :
    N.eval (f ∘ v) = f ∘ N.eval v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih => simp only [eval_cons, L.eval_comp_monotone hf v, ih]

/-- `KCompNet` evaluation is pointwise monotone (`eval_monotone`). -/
theorem eval_monotone {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    {u v : Fin n → α} (huv : ∀ j : Fin n, u j ≤ v j) :
    ∀ i : Fin n, N.eval u i ≤ N.eval v i := by
  induction N generalizing u v with
  | nil => exact huv
  | cons L rest ih =>
    intro i
    simp only [eval_cons]
    exact ih (L.eval_monotone huv) i

/-- Every `KCompNet` fixes every monotone vector. -/
theorem eval_of_monotone {n : ℕ} {α : Type*} [LinearOrder α] (N : KCompNet n)
    {v : Fin n → α} (hv : Monotone v) : N.eval v = v := by
  induction N with
  | nil => rfl
  | cons L rest ih => rw [eval_cons, L.eval_of_monotone hv, ih]

/-- Restrict a layer on `M` wires to the first `n ≤ M` wires. -/
def restrictLayer {M : ℕ} (L : KCompLayer M) (n : ℕ) (hn : n ≤ M) : KCompLayer n where
  block i := L.block ⟨i.val, lt_of_lt_of_le i.isLt hn⟩

/-- Restricting a layer preserves or decreases its comparator arity. -/
theorem arity_restrictLayer_le {M : ℕ} (L : KCompLayer M) (n : ℕ) (hn : n ≤ M) :
    (restrictLayer L n hn).arity ≤ L.arity := by
  rw [KCompLayer.arity_le_iff]
  intro b
  have hinj : ((restrictLayer L n hn).blockWires b).card ≤ (L.blockWires b).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)
      (fun i hi => by
        exact (KCompLayer.mem_blockWires L b _).mpr
          ((KCompLayer.mem_blockWires (restrictLayer L n hn) b i).mp (Finset.mem_coe.mp hi)))
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (@Fin.val M) h))
  exact le_trans hinj (L.blockSize_all_le_arity b)

/-- Restrict a `KCompNet M` to the first `n ≤ M` wires. -/
def restrict {M : ℕ} (N : KCompNet M) (n : ℕ) (hn : n ≤ M) : KCompNet n :=
  N.map (fun L => restrictLayer L n hn)

/-- Restricting a `KCompNet` preserves depth exactly. -/
@[simp] theorem depth_restrict {M : ℕ} (N : KCompNet M) (n : ℕ) (hn : n ≤ M) :
    (N.restrict n hn).depth = N.depth := List.length_map _

/-- Restricting a `KCompNet` never increases its arity. -/
theorem arity_restrict_le {M : ℕ} (N : KCompNet M) (n : ℕ) (hn : n ≤ M) :
    (N.restrict n hn).arity ≤ N.arity := by
  induction N with
  | nil =>
    simp only [restrict, List.map_nil, arity, List.foldr_nil]
    omega
  | cons L rest ih =>
    simp only [restrict, List.map_cons, arity, List.foldr_cons]
    exact max_le (le_trans (arity_restrictLayer_le L n hn) (le_max_left _ _))
      (le_trans ih (le_max_right _ _))

/-- Pad a Boolean vector `v : Fin n → Bool` with `true` on wires `n, ..., M - 1`. -/
def padTrue {n M : ℕ} (_hn : n ≤ M) (v : Fin n → Bool) : Fin M → Bool :=
  fun i => if hi : i.val < n then v ⟨i.val, hi⟩ else true

/-- On `true`-padded Boolean inputs, `L : KCompLayer M` simulates `restrictLayer L n hn`. -/
theorem eval_padTrue_layer {n M : ℕ} (L : KCompLayer M) (hn : n ≤ M) (v : Fin n → Bool) :
    L.eval (padTrue hn v) = padTrue hn ((restrictLayer L n hn).eval v) := by
  funext i
  by_cases hi : i.val < n
  · have hi' : (⟨i.val, lt_of_lt_of_le hi hn⟩ : Fin M) = i := Fin.ext rfl
    simp only [padTrue, hi, ↓reduceDIte]
    rw [KCompLayer.eval_bool_eq_decide, KCompLayer.eval_bool_eq_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hb_eq : (restrictLayer L n hn).block ⟨i.val, hi⟩ = L.block i := by
      simp [restrictLayer, hi']
    have hzs : (((restrictLayer L n hn).blockWires ((restrictLayer L n hn).block ⟨i.val, hi⟩)).filter
        (fun j => v j = false)).card =
        ((L.blockWires (L.block i)).filter (fun j => padTrue hn v j = false)).card := by
      refine Finset.card_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hn⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, KCompLayer.mem_blockWires, restrictLayer] at hj ⊢
        exact ⟨by simpa [hb_eq] using hj.1, by simp [padTrue, j.isLt, hj.2]⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val M) h)
      · intro w hw
        simp only [Finset.mem_filter, KCompLayer.mem_blockWires] at hw
        by_cases hwn : w.val < n
        · refine ⟨⟨w.val, hwn⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, KCompLayer.mem_blockWires, restrictLayer]
          refine ⟨by simpa [hb_eq] using hw.1, ?_⟩
          simpa [padTrue, hwn] using hw.2
        · exfalso
          simp [padTrue, hwn] at hw
    have hrk : (restrictLayer L n hn).rankInBlock ⟨i.val, hi⟩ = L.rankInBlock i := by
      rw [KCompLayer.rankInBlock_eq_card, KCompLayer.rankInBlock_eq_card]
      refine Finset.card_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hn⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, KCompLayer.mem_blockWires, restrictLayer] at hj ⊢
        exact ⟨by simpa [hb_eq] using hj.1, hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (@Fin.val M) h)
      · intro w hw
        simp only [Finset.mem_filter, KCompLayer.mem_blockWires] at hw
        have hwn : w.val < n := lt_trans hw.2 hi
        exact ⟨⟨w.val, hwn⟩, by simp [restrictLayer, hw.1, hw.2, hi'], Fin.ext rfl⟩
    rw [hzs, hrk]
  · simp only [padTrue, hi, ↓reduceDIte]
    rw [KCompLayer.eval_bool_eq_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, iff_true]
    have hsub : (L.blockWires (L.block i)).filter (fun j => padTrue hn v j = false) ⊆
        (L.blockWires (L.block i)).filter (fun j => j < i) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      by_cases hjn : j.val < n
      · exact Nat.lt_of_lt_of_le hjn (Nat.le_of_not_lt hi)
      · exfalso; simp [padTrue, hjn] at hj
    rw [KCompLayer.rankInBlock_eq_card]
    exact Finset.card_le_card hsub

/-- On `true`-padded Boolean inputs, `N : KCompNet M` simulates `N.restrict n hn`. -/
theorem eval_padTrue {n M : ℕ} (N : KCompNet M) (hn : n ≤ M) (v : Fin n → Bool) :
    N.eval (padTrue hn v) = padTrue hn ((N.restrict n hn).eval v) := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    simp only [restrict, List.map_cons, eval_cons, eval_padTrue_layer L hn v]
    exact ih ((restrictLayer L n hn).eval v)

end KCompNet

/-- A `KCompNet n` is a `k`-sorting network if it sorts every vector over every `[LinearOrder α]`. -/
def IsKSortingNet {n : ℕ} (N : KCompNet n) : Prop :=
  ∀ {α : Type} [LinearOrder α] (v : Fin n → α), Monotone (N.eval v)

/-- **Lemma 1 (`k_zero_one_principle`, universe-polymorphic):**
a `KCompNet n` sorts every linear order in `Type u` iff it sorts every `Fin n → Bool`. -/
theorem k_zero_one_principle_univ.{u} {n : ℕ} (N : KCompNet n) :
    (∀ {α : Type u} [LinearOrder α] (v : Fin n → α), Monotone (N.eval v)) ↔
      (∀ v : Fin n → Bool, Monotone (N.eval v)) := by
  constructor
  · intro h v
    let f : Bool → ULift.{u} Bool := ULift.up
    have hf : Monotone f := fun _ _ hab => hab
    have hmono := h (f ∘ v)
    rw [N.eval_comp_monotone hf v] at hmono
    intro i j hij
    exact hmono hij
  · intro hbool α _ v i j hij
    by_contra hlt
    have hgt : N.eval v j < N.eval v i := not_le.mp hlt
    let f : α → Bool := fun x => decide (N.eval v i ≤ x)
    have hf : Monotone f := by
      intro a b hab
      simp only [f]
      by_cases ha : N.eval v i ≤ a
      · simp [ha, le_trans ha hab]
      · simp [ha]
    have hmono := hbool (f ∘ v) hij
    rw [N.eval_comp_monotone hf v] at hmono
    simp only [Function.comp_apply, f, le_refl, decide_true,
      decide_eq_false_iff_not.mpr (not_le.mpr hgt)] at hmono
    exact Bool.noConfusion (le_antisymm hmono (Bool.false_le true))

/-- **Lemma 1 (Knuth Zero–One Principle for `k`-sorting networks, `k_zero_one_principle`):**
`IsKSortingNet N ↔ ∀ v : Fin n → Bool, Monotone (N.eval v)`. -/
theorem k_zero_one_principle {n : ℕ} (N : KCompNet n) :
    IsKSortingNet N ↔ ∀ v : Fin n → Bool, Monotone (N.eval v) :=
  k_zero_one_principle_univ.{0} N

/-- A `k`-sorting network sorts vectors over any linear order in any universe `Type u`. -/
theorem IsKSortingNet.eval_monotone.{u} {n : ℕ} {N : KCompNet n} (hN : IsKSortingNet N)
    {α : Type u} [LinearOrder α] (v : Fin n → α) : Monotone (N.eval v) :=
  (k_zero_one_principle_univ.{u} N).mpr ((k_zero_one_principle N).mp hN) v

/-- Restricting a `k`-sorting network on `M` wires to `n ≤ M` wires yields an `n`-wire sorting
network of identical depth and no larger arity. -/
theorem IsKSortingNet.restrict {n M : ℕ} {N : KCompNet M} (hN : IsKSortingNet N) (hn : n ≤ M) :
    IsKSortingNet (N.restrict n hn) := by
  rw [k_zero_one_principle]
  intro v i j hij
  have hmono := (k_zero_one_principle N).mp hN (KCompNet.padTrue hn v)
    (show (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin M) ≤ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ from hij)
  rw [N.eval_padTrue hn v] at hmono
  simpa [KCompNet.padTrue, i.isLt, j.isLt] using hmono

/-- In a `k`-sorting network on `Bool`, output wire `i` is `true` iff `n - hammingWeight v ≤ i.val`. -/
theorem kSortingNet_bool_apply_eq_true_iff {n : ℕ} {N : KCompNet n} (hN : IsKSortingNet N)
    (v : Fin n → Bool) (i : Fin n) :
    N.eval v i = true ↔ n - hammingWeight v ≤ i.val := by
  have hmono : Monotone (N.eval v) := (k_zero_one_principle N).mp hN v
  have hwt : hammingWeight (N.eval v) = hammingWeight v :=
    N.eval_card_filter_eq v (fun b => b = true)
  rw [← hwt]
  exact monotone_bool_apply_eq_true_iff hmono i

/-! ## Section 2: Bridges to `AKS83` (`k = 2`) and Monotone Threshold Circuits -/

/-- Embed a standard `2`-comparator layer `L : CompLayer n` into a `KCompLayer n` by assigning
every matched pair `{i, L.partner i}` the block ID `min i.val (L.partner i).val`. -/
def compLayer_to_kCompLayer {n : ℕ} (L : CompLayer n) : KCompLayer n where
  block i := min i.val (L.partner i).val

-- Helper: two wires share a `compLayer_to_kCompLayer` block iff they are equal or `L.partner`s.
private theorem compLayer_kBlock_eq {n : ℕ} (L : CompLayer n) (i j : Fin n)
    (hj : (compLayer_to_kCompLayer L).block j = (compLayer_to_kCompLayer L).block i) :
    j = i ∨ j = L.partner i := by
  have hi_eq : (compLayer_to_kCompLayer L).block i = i.val ∨
      (compLayer_to_kCompLayer L).block i = (L.partner i).val :=
    min_choice i.val (L.partner i).val
  have hj_eq : (compLayer_to_kCompLayer L).block i = j.val ∨
      (compLayer_to_kCompLayer L).block i = (L.partner j).val := by
    rw [← hj]
    exact min_choice j.val (L.partner j).val
  rcases hi_eq with hi1 | hi2 <;> rcases hj_eq with hj1 | hj2
  · exact Or.inl (Fin.ext (hj1.symm.trans hi1))
  · right
    have hpn : L.partner j = i := Fin.ext (hj2.symm.trans hi1)
    calc j = L.partner (L.partner j) := (L.involutive j).symm
      _ = L.partner i := congrArg L.partner hpn
  · right
    exact Fin.ext (hj1.symm.trans hi2)
  · left
    exact L.involutive.injective (Fin.ext (hj2.symm.trans hi2))

/-- Every block of `compLayer_to_kCompLayer L` has cardinality at most `2` (`arity ≤ 2`). -/
theorem compLayer_to_kCompLayer_arity_le {n : ℕ} (L : CompLayer n) :
    (compLayer_to_kCompLayer L).arity ≤ 2 := by
  rw [KCompLayer.arity_le_iff]
  intro b
  by_cases hne : ((compLayer_to_kCompLayer L).blockWires b).Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    rw [KCompLayer.mem_blockWires] at hi₀
    have hsub : (compLayer_to_kCompLayer L).blockWires b ⊆ {i₀, L.partner i₀} := by
      intro j hj
      rw [KCompLayer.mem_blockWires] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact compLayer_kBlock_eq L i₀ j (hj.trans hi₀.symm)
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · rw [KCompLayer.blockSize, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- `compLayer_to_kCompLayer L` evaluates identically to `L` on every vector over every
`[LinearOrder α]`. -/
theorem compLayer_to_kCompLayer_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (L : CompLayer n) (v : Fin n → α) :
    (compLayer_to_kCompLayer L).eval v = L.eval v := by
  let kL := compLayer_to_kCompLayer L
  have hblk_self : ∀ i : Fin n, kL.block (L.partner i) = kL.block i := fun i => by
    simp [kL, compLayer_to_kCompLayer, L.involutive i, min_comm]
  have hmem_pair : ∀ i j : Fin n, kL.block j = kL.block i → j = i ∨ j = L.partner i :=
    compLayer_kBlock_eq L
  funext i
  change kL.eval v i = L.eval v i
  rw [KCompLayer.eval_eq_getElem]
  by_cases hlt : i < L.partner i
  · have hlist : kL.blockList (kL.block i) = [i, L.partner i] := by
      refine KCompLayer.eq_of_perm_of_pairwise_le ?_
        ((kL.blockList_pairwise_lt _).imp fun h => le_of_lt h)
        (List.pairwise_pair.mpr (le_of_lt hlt))
      refine List.perm_of_nodup_nodup_toFinset_eq (kL.blockList_nodup _)
        (by simp [ne_of_lt hlt]) ?_
      ext j
      simp only [List.mem_toFinset, KCompLayer.mem_blockList, List.mem_cons, List.not_mem_nil,
        or_false]
      exact ⟨hmem_pair i j, fun h => by
        rcases h with rfl | rfl
        · rfl
        · exact hblk_self i⟩
    have hrk : kL.rankInBlock i = 0 := by
      rw [KCompLayer.rankInBlock_eq_card]
      have hemp : (kL.blockWires (kL.block i)).filter (fun j => j < i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [Finset.mem_filter, KCompLayer.mem_blockWires] at hj
        rcases hmem_pair i j hj.1 with rfl | rfl
        · exact lt_irrefl _ hj.2
        · exact lt_asymm hlt hj.2
      simp [hemp]
    have hms : kL.sortedBlock v (kL.block i) =
        [min (v i) (v (L.partner i)), max (v i) (v (L.partner i))] := by
      refine KCompLayer.eq_of_perm_of_pairwise_le ?_ (kL.sortedBlock_pairwise v _)
        (List.pairwise_pair.mpr min_le_max)
      have hp : List.Perm (kL.sortedBlock v (kL.block i)) [v i, v (L.partner i)] := by
        simpa [KCompLayer.sortedBlock, hlist] using kL.sortedBlock_perm v (kL.block i)
      rcases le_total (v i) (v (L.partner i)) with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hp
      · rw [min_eq_right hle, max_eq_left hle]
        exact hp.trans (List.Perm.swap _ _ _)
    have hget : (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
        rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i) =
        min (v i) (v (L.partner i)) := by
      apply Option.some.inj
      have hget? : some ((kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
          rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i)) =
          (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]? := (getElem?_pos _ _ _).symm
      rw [hget?, hms, hrk]
      rfl
    rw [hget]
    simp [CompLayer.eval, hlt]
  · by_cases hgt : L.partner i < i
    · have hlist : kL.blockList (kL.block i) = [L.partner i, i] := by
        refine KCompLayer.eq_of_perm_of_pairwise_le ?_
          ((kL.blockList_pairwise_lt _).imp fun h => le_of_lt h)
          (List.pairwise_pair.mpr (le_of_lt hgt))
        refine List.perm_of_nodup_nodup_toFinset_eq (kL.blockList_nodup _)
          (by simp [ne_of_lt hgt]) ?_
        ext j
        simp only [List.mem_toFinset, KCompLayer.mem_blockList, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨fun hj => by
            rcases hmem_pair i j hj with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl,
          fun h => by
            rcases h with rfl | rfl
            · exact hblk_self i
            · rfl⟩
      have hrk : kL.rankInBlock i = 1 := by
        rw [KCompLayer.rankInBlock_eq_card]
        have hsing : (kL.blockWires (kL.block i)).filter (fun j => j < i) = {L.partner i} := by
          ext j
          simp only [Finset.mem_filter, KCompLayer.mem_blockWires, Finset.mem_singleton]
          exact ⟨fun ⟨hj1, hj2⟩ => by
              rcases hmem_pair i j hj1 with rfl | rfl
              · exact absurd hj2 (lt_irrefl _)
              · rfl,
            by rintro rfl; exact ⟨hblk_self i, hgt⟩⟩
        rw [hsing, Finset.card_singleton]
      have hms : kL.sortedBlock v (kL.block i) =
          [min (v (L.partner i)) (v i), max (v (L.partner i)) (v i)] := by
        refine KCompLayer.eq_of_perm_of_pairwise_le ?_ (kL.sortedBlock_pairwise v _)
          (List.pairwise_pair.mpr min_le_max)
        have hp : List.Perm (kL.sortedBlock v (kL.block i)) [v (L.partner i), v i] := by
          simpa [KCompLayer.sortedBlock, hlist] using kL.sortedBlock_perm v (kL.block i)
        rcases le_total (v (L.partner i)) (v i) with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using hp
        · rw [min_eq_right hle, max_eq_left hle]
          exact hp.trans (List.Perm.swap _ _ _)
      have hget : (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
          rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i) =
          max (v (L.partner i)) (v i) := by
        apply Option.some.inj
        have hget? : some ((kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
            rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i)) =
            (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]? := (getElem?_pos _ _ _).symm
        rw [hget?, hms, hrk]
        rfl
      rw [hget]
      simp [CompLayer.eval, hlt, hgt]
    · have hp_eq : L.partner i = i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
      have hlist : kL.blockList (kL.block i) = [i] := by
        refine KCompLayer.eq_of_perm_of_pairwise_le ?_
          ((kL.blockList_pairwise_lt _).imp fun h => le_of_lt h) (List.pairwise_singleton _ _)
        refine List.perm_of_nodup_nodup_toFinset_eq (kL.blockList_nodup _)
          (List.nodup_singleton i) ?_
        ext j
        simp only [List.mem_toFinset, KCompLayer.mem_blockList, List.mem_cons, List.not_mem_nil,
          or_false]
        exact ⟨fun hj => by rcases hmem_pair i j hj with rfl | rfl <;> [rfl; exact hp_eq],
          by rintro rfl; rfl⟩
      have hrk : kL.rankInBlock i = 0 := by
        have hlt_sz := kL.rankInBlock_lt_blockSize i
        have hsz : kL.blockSize (kL.block i) = 1 := by
          rw [← KCompLayer.blockList_length, hlist]; rfl
        omega
      have hms : kL.sortedBlock v (kL.block i) = [v i] := by
        refine KCompLayer.eq_of_perm_of_pairwise_le ?_ (kL.sortedBlock_pairwise v _)
          (List.pairwise_singleton _ _)
        simp [KCompLayer.sortedBlock, hlist]
      have hget : (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
          rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i) = v i := by
        apply Option.some.inj
        have hget? : some ((kL.sortedBlock v (kL.block i))[kL.rankInBlock i]'(by
            rw [KCompLayer.sortedBlock_length]; exact kL.rankInBlock_lt_blockSize i)) =
            (kL.sortedBlock v (kL.block i))[kL.rankInBlock i]? := (getElem?_pos _ _ _).symm
        rw [hget?, hms, hrk]
        rfl
      rw [hget]
      simp [CompLayer.eval, hlt, hgt]

-- Universe-polymorphic helper for `compNet_to_kCompNet_spec` so `Type*` does not introduce
-- an extra local universe variable inside the theorem body.
private theorem compNet_to_kCompNet_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (N : CompNet n) (v : Fin n → α) :
    KCompNet.eval (N.map compLayer_to_kCompLayer) v = N.eval v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih =>
    simp only [List.map_cons, KCompNet.eval_cons, CompNet.eval_cons, compLayer_to_kCompLayer_eval]
    exact ih (L.eval v)

/-- Embed any `2`-comparator network `N : CompNet n` into `KCompNet n` (`compNet_to_kCompNet`),
preserving depth, evaluation, sorting validity, and bounding arity by `≤ 2`. -/
def compNet_to_kCompNet {n : ℕ} (N : CompNet n) : KCompNet n :=
  N.map compLayer_to_kCompLayer

/-- Exact depth, arity `≤ 2`, evaluation, and sorting equivalence for `compNet_to_kCompNet`. -/
theorem compNet_to_kCompNet_spec {n : ℕ} (N : CompNet n) :
    (compNet_to_kCompNet N).depth = N.depth ∧
    (compNet_to_kCompNet N).arity ≤ min n 2 ∧
    (∀ {α : Type*} [LinearOrder α] (v : Fin n → α),
      (compNet_to_kCompNet N).eval v = N.eval v) ∧
    (IsKSortingNet (compNet_to_kCompNet N) ↔ IsSortingNet N) := by
  have hdepth : (compNet_to_kCompNet N).depth = N.depth := List.length_map _
  have harity : (compNet_to_kCompNet N).arity ≤ min n 2 := by
    refine le_min (KCompNet.arity_le_n _) ?_
    refine KCompNet.arity_le_of_layers (Nat.min_le_right n 1 |>.trans (by omega)) ?_
    intro L hL
    rcases List.mem_map.mp hL with ⟨L₀, _, rfl⟩
    exact compLayer_to_kCompLayer_arity_le L₀
  refine ⟨hdepth, harity, fun v => compNet_to_kCompNet_eval N v, ?_⟩
  constructor
  · intro hK α _ v
    have hK' := hK v
    dsimp only [compNet_to_kCompNet] at hK'
    rw [compNet_to_kCompNet_eval N v] at hK'
    exact hK'
  · intro hS α _ v
    dsimp only [compNet_to_kCompNet]
    rw [compNet_to_kCompNet_eval N v]
    exact hS v

/-- A monotone Boolean threshold gate on `n` wires: outputs `true` iff at least `threshold`
wires in `wires` evaluate to `true`. -/
structure MonoThreshGate (n : ℕ) where
  -- Input wires read by this threshold gate.
  wires : Finset (Fin n)
  -- Activation threshold `t` (`t ≤ |wires| + 1`).
  threshold : ℕ

/-- Evaluate a `MonoThreshGate n` on wire assignment `v : Fin n → Bool`. -/
def MonoThreshGate.eval {n : ℕ} (g : MonoThreshGate n) (v : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ (g.wires.filter (fun i => v i = true)).card)

/-- Fan-in (number of distinct input wires) of a `MonoThreshGate n`. -/
def MonoThreshGate.fanIn {n : ℕ} (g : MonoThreshGate n) : ℕ := g.wires.card

/-- Every `MonoThreshGate` computes a monotone Boolean function. -/
theorem MonoThreshGate.eval_monotone {n : ℕ} (g : MonoThreshGate n) {u v : Fin n → Bool}
    (huv : ∀ i : Fin n, u i ≤ v i) : g.eval u ≤ g.eval v := by
  simp only [MonoThreshGate.eval]
  by_cases hu : g.threshold ≤ (g.wires.filter (fun i => u i = true)).card
  · have hsub : g.wires.filter (fun i => u i = true) ⊆ g.wires.filter (fun i => v i = true) := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, Bool.eq_true_of_true_le (hi.2 ▸ huv i)⟩
    have hv : g.threshold ≤ (g.wires.filter (fun i => v i = true)).card :=
      le_trans hu (Finset.card_le_card hsub)
    simp [hu, hv]
  · simp [hu]

/-- A parallel layer of `n` monotone threshold gates. -/
abbrev MonoThreshLayer (n : ℕ) := Fin n → MonoThreshGate n

/-- Parallel evaluation of a `MonoThreshLayer n`. -/
def MonoThreshLayer.eval {n : ℕ} (L : MonoThreshLayer n) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => (L i).eval v

/-- Maximum gate fan-in in a `MonoThreshLayer n`. -/
def MonoThreshLayer.maxFanIn {n : ℕ} (L : MonoThreshLayer n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => (L i).fanIn)

/-- A layered monotone threshold circuit on `n` wires with designated output wire. -/
structure MonoThreshCircuit (n : ℕ) where
  -- Sequence of parallel monotone threshold layers.
  layers : List (MonoThreshLayer n)
  -- Designated output wire.
  outWire : Fin n

/-- Depth (number of parallel threshold layers) of a `MonoThreshCircuit`. -/
def MonoThreshCircuit.depth {n : ℕ} (C : MonoThreshCircuit n) : ℕ := C.layers.length

/-- Maximum gate fan-in across all layers of `C` (defaulting to `min n 1` when empty). -/
def MonoThreshCircuit.maxFanIn {n : ℕ} (C : MonoThreshCircuit n) : ℕ :=
  C.layers.foldr (fun L acc => max L.maxFanIn acc) (min n 1)

/-- Sequential evaluation of a `MonoThreshCircuit n`. -/
def MonoThreshCircuit.eval {n : ℕ} (C : MonoThreshCircuit n) (v : Fin n → Bool) : Bool :=
  (C.layers.foldl (fun acc L => L.eval acc) v) C.outWire

/-- Every `MonoThreshCircuit` computes a monotone Boolean function. -/
theorem MonoThreshCircuit.eval_monotone {n : ℕ} (C : MonoThreshCircuit n) {u v : Fin n → Bool}
    (huv : ∀ i : Fin n, u i ≤ v i) : C.eval u ≤ C.eval v := by
  suffices h : ∀ (Ls : List (MonoThreshLayer n)) (a b : Fin n → Bool),
      (∀ i, a i ≤ b i) → ∀ i, (Ls.foldl (fun acc L => L.eval acc) a) i ≤
        (Ls.foldl (fun acc L => L.eval acc) b) i from
    h C.layers u v huv C.outWire
  intro Ls
  induction Ls with
  | nil => intro a b hab i; exact hab i
  | cons L rest ih =>
    intro a b hab i
    exact ih (L.eval a) (L.eval b) (fun j => (L j).eval_monotone hab) i

/-- Compile a single `KCompLayer n` into a `MonoThreshLayer n` of fan-in `≤ L.arity`:
wire `i` outputs the `(s - rankInBlock L i)`-threshold of `L.blockWires (L.block i)`. -/
def kCompLayerToMonoThreshLayer {n : ℕ} (L : KCompLayer n) : MonoThreshLayer n :=
  fun i =>
    { wires := L.blockWires (L.block i)
      threshold := L.blockSize (L.block i) - L.rankInBlock i }

/-- Exact Boolean semantics of `kCompLayerToMonoThreshLayer`. -/
theorem kCompLayerToMonoThreshLayer_eval {n : ℕ} (L : KCompLayer n) (v : Fin n → Bool) :
    (kCompLayerToMonoThreshLayer L).eval v = L.eval v := by
  funext i
  rw [KCompLayer.eval_bool_eq_decide]
  simp only [MonoThreshLayer.eval, kCompLayerToMonoThreshLayer, MonoThreshGate.eval]
  set S := L.blockWires (L.block i)
  let F := S.filter (fun j => v j = false)
  let T := S.filter (fun j => v j = true)
  have hdisj : Disjoint F T := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
  have hunion : F ∪ T = S := by
    ext j; simp only [F, T, Finset.mem_union, Finset.mem_filter]; cases v j <;> simp
  have hcard : F.card + T.card = L.blockSize (L.block i) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, KCompLayer.blockSize]
  have hrk : L.rankInBlock i < L.blockSize (L.block i) := L.rankInBlock_lt_blockSize i
  change decide (L.blockSize (L.block i) - L.rankInBlock i ≤ T.card) =
    decide (F.card ≤ L.rankInBlock i)
  by_cases h1 : L.blockSize (L.block i) - L.rankInBlock i ≤ T.card <;>
    by_cases h2 : F.card ≤ L.rankInBlock i
  · simp [h1, h2]
  · exfalso; omega
  · exfalso; omega
  · simp [h1, h2]

/-- Compile a `KCompNet n` and output wire `out` into a `MonoThreshCircuit n` (`kCompNet_to_monoThreshold`). -/
def kCompNet_to_monoThreshold {n : ℕ} (N : KCompNet n) (out : Fin n) : MonoThreshCircuit n where
  layers := N.map kCompLayerToMonoThreshLayer
  outWire := out

/-- Compiling a depth-`d`, arity-`k` `KCompNet n` produces a `MonoThreshCircuit n` of exact depth
`d`, max fan-in `≤ k`, and matching Boolean semantics (so any sorting network computes `Th_t^n`
and `MAJ_n` in the same depth and fan-in). -/
theorem kCompNet_to_monoThreshold_spec {n : ℕ} (N : KCompNet n) (out : Fin n) :
    (kCompNet_to_monoThreshold N out).depth = N.depth ∧
    (kCompNet_to_monoThreshold N out).maxFanIn ≤ N.arity ∧
    (∀ v : Fin n → Bool, (kCompNet_to_monoThreshold N out).eval v = N.eval v out) := by
  have hdepth : (kCompNet_to_monoThreshold N out).depth = N.depth := List.length_map _
  have hfan : (kCompNet_to_monoThreshold N out).maxFanIn ≤ N.arity := by
    clear hdepth
    induction N with
    | nil => simp [kCompNet_to_monoThreshold, MonoThreshCircuit.maxFanIn, KCompNet.arity]
    | cons L rest ih =>
      simp only [kCompNet_to_monoThreshold, MonoThreshCircuit.maxFanIn, List.map_cons,
        List.foldr_cons, KCompNet.arity] at ih ⊢
      refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ih (le_max_right _ _))
      refine Finset.sup_le fun i _ => ?_
      exact L.blockSize_le_arity i
  have heval : ∀ v : Fin n → Bool, (kCompNet_to_monoThreshold N out).eval v = N.eval v out := by
    intro v
    suffices h : ∀ (M : KCompNet n) (u : Fin n → Bool),
        ((M.map kCompLayerToMonoThreshLayer).foldl (fun acc L => L.eval acc) u) = M.eval u from
      congrFun (h N v) out
    intro M
    induction M with
    | nil => intro _; rfl
    | cons L rest ih =>
      intro u
      simp only [List.map_cons, List.foldl_cons, KCompNet.eval_cons, kCompLayerToMonoThreshLayer_eval]
      exact ih (L.eval u)
  exact ⟨hdepth, hfan, heval⟩

/-- Any depth-`d`, arity-`k` sorting network yields a depth-`d`, fan-in-`≤ k` monotone threshold
circuit computing `Th_t^n` (`1 ≤ t ≤ n`) and `MAJ_n` (`1 ≤ n`). -/
theorem kSortingNet_to_monoThreshold_maj {n : ℕ} {N : KCompNet n} (hN : IsKSortingNet N) :
    (∀ (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n),
      let C := kCompNet_to_monoThreshold N ⟨n - t, by omega⟩
      C.depth = N.depth ∧ C.maxFanIn ≤ N.arity ∧ ∀ v, C.eval v = thresholdFn n t v) ∧
    (∀ (hn : 1 ≤ n),
      let C := kCompNet_to_monoThreshold N ⟨n - (n / 2 + 1), by omega⟩
      C.depth = N.depth ∧ C.maxFanIn ≤ N.arity ∧ ∀ v, C.eval v = majorityFn n v) := by
  have hth : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htn : t ≤ n),
      (kCompNet_to_monoThreshold N ⟨n - t, by omega⟩).depth = N.depth ∧
      (kCompNet_to_monoThreshold N ⟨n - t, by omega⟩).maxFanIn ≤ N.arity ∧
      ∀ v, (kCompNet_to_monoThreshold N ⟨n - t, by omega⟩).eval v = thresholdFn n t v := by
    intro t ht1 htn
    have hs := kCompNet_to_monoThreshold_spec N ⟨n - t, by omega⟩
    refine ⟨hs.1, hs.2.1, fun v => ?_⟩
    rw [hs.2.2 v]
    apply Bool.eq_iff_iff.mpr
    rw [kSortingNet_bool_apply_eq_true_iff hN v ⟨n - t, by omega⟩]
    have hw_le : hammingWeight v ≤ n := by
      have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => v j = true))
      simpa [hammingWeight] using this
    simp only [thresholdFn, decide_eq_true_eq]
    omega
  exact ⟨hth, fun hn => hth (n / 2 + 1) (by omega) (by omega)⟩

/-! ## Section 3: Access Stability, General-Depth Lower Bound, and Depth `≤ 2` -/

/-- Access predicate (`Definition 2`): we have access to wire `c` after `a` layers on input
`x : Fin n → Bool` iff `evalPrefix a x c = false` and flipping some `0`-coordinate `j` of `x`
to `true` flips wire `c` after `a` layers to `true`. -/
def HasAccess {n : ℕ} (N : KCompNet n) (a : ℕ) (c : Fin n) (x : Fin n → Bool) : Prop :=
  N.evalPrefix a x c = false ∧
    ∃ j : Fin n, x j = false ∧ N.evalPrefix a (Function.update x j true) c = true

/-- **Lemma 3 (Access Stability, `dkp23_lemma3_access_stability`):**
if we have access to `c` after `a` layers on `x`, and flipping `0`-bit `j` of `x` to `true`
keeps `c = false`, then we still have access to `c` on `Function.update x j true`. -/
theorem dkp23_lemma3_access_stability {n : ℕ} (N : KCompNet n) (a : ℕ) (c j : Fin n)
    {x : Fin n → Bool} (hacc : HasAccess N a c x) (_hj : x j = false)
    (hc0 : N.evalPrefix a (Function.update x j true) c = false) :
    HasAccess N a c (Function.update x j true) := by
  refine ⟨hc0, ?_⟩
  rcases hacc with ⟨_, i, hi0, hi1⟩
  have hij : i ≠ j := by
    rintro rfl
    rw [hi1] at hc0
    cases hc0
  refine ⟨i, ?_, ?_⟩
  · simp [Function.update, hij, hi0]
  · let y := Function.update x i true
    let z := Function.update (Function.update x j true) i true
    have hyz : ∀ k : Fin n, y k ≤ z k := fun k => by
      by_cases hki : k = i
      · subst hki; simp [y, z]
      · by_cases hkj : k = j
        · subst hkj; simp [y, z, hij.symm]
        · simp [y, z, hki, hkj]
    have hmono := KCompNet.eval_monotone (N.take a) hyz c
    change N.evalPrefix a y c ≤ N.evalPrefix a z c at hmono
    rw [hi1] at hmono
    exact Bool.eq_true_of_true_le hmono

/-- Backward one-layer cone of influence on a `KCompLayer n`. -/
def backLayerCone {n : ℕ} (L : KCompLayer n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion (fun c => L.blockWires (L.block c))

/-- Backward cone of influence at input layer `0` from wire set `S` after `a` layers. -/
def backCone {n : ℕ} (N : KCompNet n) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | a + 1, S =>
    if ha : a < N.depth then backCone N a (backLayerCone (N[a]'ha) S)
    else backCone N a S

/-- Cardinality of `backLayerCone L S` is at most `L.arity * S.card`. -/
theorem card_backLayerCone_le {n : ℕ} (L : KCompLayer n) (S : Finset (Fin n)) :
    (backLayerCone L S).card ≤ L.arity * S.card := by
  unfold backLayerCone
  calc (S.biUnion (fun c => L.blockWires (L.block c))).card
      ≤ ∑ c ∈ S, (L.blockWires (L.block c)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ S, L.arity := Finset.sum_le_sum fun c _ => L.blockSize_le_arity c
    _ = L.arity * S.card := by simp [Finset.sum_const, mul_comm]

/-- Cardinality bound for `backCone`: `(backCone N a S).card ≤ N.arity ^ a * S.card`. -/
theorem card_backCone_le {n : ℕ} (N : KCompNet n) (a : ℕ) (S : Finset (Fin n)) :
    (backCone N a S).card ≤ N.arity ^ a * S.card := by
  induction a generalizing S with
  | zero => simp [backCone]
  | succ a ih =>
    unfold backCone
    split_ifs with ha
    · have hL : (N[a]'ha).arity ≤ N.arity := KCompNet.layer_arity_le (List.getElem_mem ha)
      calc (backCone N a (backLayerCone (N[a]'ha) S)).card
          ≤ N.arity ^ a * (backLayerCone (N[a]'ha) S).card := ih _
        _ ≤ N.arity ^ a * ((N[a]'ha).arity * S.card) :=
            Nat.mul_le_mul_left _ (card_backLayerCone_le _ _)
        _ ≤ N.arity ^ a * (N.arity * S.card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
        _ = N.arity ^ (a + 1) * S.card := by rw [Nat.pow_succ]; ring
    · by_cases hn : n = 0
      · subst hn
        have h0 : S = ∅ := Subsingleton.elim _ _
        subst h0
        have hbc : backCone N a ∅ = ∅ := by
          have := ih ∅
          simp only [Finset.card_empty, mul_zero, Nat.le_zero, Finset.card_eq_zero] at this
          exact this
        simp [hbc]
      · have har : 1 ≤ N.arity := KCompNet.one_le_arity (Nat.pos_of_ne_zero hn) N
        calc (backCone N a S).card
            ≤ N.arity ^ a * S.card := ih S
          _ ≤ (N.arity ^ a * N.arity) * S.card := by
              refine Nat.mul_le_mul_right _ ?_
              exact Nat.le_mul_of_pos_right _ har
          _ = N.arity ^ (a + 1) * S.card := by rw [Nat.pow_succ]

/-- One-layer locality: agreeing on `backLayerCone L S` preserves `L.eval` on `S`. -/
theorem kCompLayer_eval_eq_on_of_cone {n : ℕ} {α : Type*} [LinearOrder α]
    (L : KCompLayer n) (S : Finset (Fin n)) {u v : Fin n → α}
    (h : ∀ j ∈ backLayerCone L S, u j = v j) :
    ∀ c ∈ S, L.eval u c = L.eval v c := by
  intro c hc
  rw [KCompLayer.eval_eq_getElem, KCompLayer.eval_eq_getElem]
  have heq : L.sortedBlock u (L.block c) = L.sortedBlock v (L.block c) := by
    simp only [KCompLayer.sortedBlock]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    apply h
    rw [backLayerCone, Finset.mem_biUnion]
    exact ⟨c, hc, (KCompLayer.mem_blockWires _ _ _).mpr ((KCompLayer.mem_blockList _ _ _).mp hj)⟩
  simp [heq]

/-- Multi-layer locality: agreeing on `backCone N a S` preserves `N.evalPrefix a` on `S`. -/
theorem evalPrefix_eq_on_of_backCone {n : ℕ} {α : Type*} [LinearOrder α]
    (N : KCompNet n) (a : ℕ) (S : Finset (Fin n)) {u v : Fin n → α}
    (h : ∀ j ∈ backCone N a S, u j = v j) :
    ∀ c ∈ S, N.evalPrefix a u c = N.evalPrefix a v c := by
  induction a generalizing S with
  | zero => exact h
  | succ a ih =>
    unfold backCone at h
    split_ifs at h with ha
    · rw [KCompNet.evalPrefix_succ N ha, KCompNet.evalPrefix_succ N ha]
      exact kCompLayer_eval_eq_on_of_cone (N[a]'ha) S (ih (backLayerCone (N[a]'ha) S) h)
    · have ha1 : N.depth ≤ a := Nat.le_of_not_lt ha
      have htake1 : N.take (a + 1) = N.take a := by
        rw [List.take_of_length_le (by simpa [KCompNet.depth] using Nat.le_succ_of_le ha1),
            List.take_of_length_le (by simpa [KCompNet.depth] using ha1)]
      simpa [KCompNet.evalPrefix, htake1] using ih S h

/-- Forward cone of influence over `steps` layers starting from layer `a₀`. -/
def fwdCone {n : ℕ} (N : KCompNet n) (a₀ : ℕ) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | k + 1, S =>
    if h : a₀ + k < N.depth then backLayerCone (N[a₀ + k]'h) (fwdCone N a₀ k S)
    else fwdCone N a₀ k S

/-- Cardinality bound for `fwdCone`: `(fwdCone N a₀ k S).card ≤ N.arity ^ k * S.card`. -/
theorem card_fwdCone_le {n : ℕ} (N : KCompNet n) (a₀ k : ℕ) (S : Finset (Fin n)) :
    (fwdCone N a₀ k S).card ≤ N.arity ^ k * S.card := by
  induction k with
  | zero => simp [fwdCone]
  | succ k ih =>
    unfold fwdCone
    split_ifs with h
    · have hL : (N[a₀ + k]'h).arity ≤ N.arity := KCompNet.layer_arity_le (List.getElem_mem h)
      calc (backLayerCone (N[a₀ + k]'h) (fwdCone N a₀ k S)).card
          ≤ (N[a₀ + k]'h).arity * (fwdCone N a₀ k S).card := card_backLayerCone_le _ _
        _ ≤ N.arity * (N.arity ^ k * S.card) := Nat.mul_le_mul hL ih
        _ = N.arity ^ (k + 1) * S.card := by rw [Nat.pow_succ]; ring
    · by_cases hn : n = 0
      · subst hn
        have h0 : S = ∅ := Subsingleton.elim _ _
        subst h0
        have hfc : fwdCone N a₀ k ∅ = ∅ := by
          have := ih
          simp only [Finset.card_empty, mul_zero, Nat.le_zero, Finset.card_eq_zero] at this
          exact this
        simp [hfc]
      · have har : 1 ≤ N.arity := KCompNet.one_le_arity (Nat.pos_of_ne_zero hn) N
        calc (fwdCone N a₀ k S).card
            ≤ N.arity ^ k * S.card := ih
          _ ≤ (N.arity ^ k * N.arity) * S.card := by
              refine Nat.mul_le_mul_right _ ?_
              exact Nat.le_mul_of_pos_right _ har
          _ = N.arity ^ (k + 1) * S.card := by rw [Nat.pow_succ]

/-- Single-bit flip conservation: flipping `x j` from `false` to `true` increases the Hamming
weight of `N.evalPrefix a` by exactly `1`, yielding a unique changed wire `w` at layer `a`. -/
theorem evalPrefix_singleFlip_unique {n : ℕ} (N : KCompNet n) (a : ℕ)
    {x : Fin n → Bool} {j : Fin n} (hj : x j = false) :
    ∃! w : Fin n,
      N.evalPrefix a x w = false ∧ N.evalPrefix a (Function.update x j true) w = true := by
  let y := Function.update x j true
  have hxy : ∀ i : Fin n, x i ≤ y i := fun i => by
    by_cases h : i = j
    · subst h; simp [y, hj]
    · simp [y, h]
  have hmono : ∀ i : Fin n, N.evalPrefix a x i ≤ N.evalPrefix a y i :=
    KCompNet.eval_monotone (N.take a) hxy
  let Tx := Finset.univ.filter (fun i : Fin n => N.evalPrefix a x i = true)
  let Ty := Finset.univ.filter (fun i : Fin n => N.evalPrefix a y i = true)
  have hsub : Tx ⊆ Ty := fun i hi => by
    simp only [Tx, Ty, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Bool.eq_true_of_true_le (hi ▸ hmono i)
  have hwx : Tx.card = hammingWeight x :=
    KCompNet.eval_card_filter_eq (N.take a) x (fun b => b = true)
  have hwy : Ty.card = hammingWeight y :=
    KCompNet.eval_card_filter_eq (N.take a) y (fun b => b = true)
  have hwy_eq : hammingWeight y = hammingWeight x + 1 := by
    let Fx := Finset.univ.filter (fun i : Fin n => x i = true)
    let Fy := Finset.univ.filter (fun i : Fin n => y i = true)
    have hFeq : Fy = insert j Fx := by
      ext i
      simp only [Fy, Fx, y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : i = j
      · subst h; simp [Function.update]
      · simp [Function.update, h]
    have hj_not : j ∉ Fx := by simp [Fx, hj]
    change Fy.card = Fx.card + 1
    rw [hFeq, Finset.card_insert_of_notMem hj_not]
  have hdiff : (Ty \ Tx).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hwy, hwx, hwy_eq]
    omega
  rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ Ty \ Tx := by rw [hw]; exact Finset.mem_singleton_self w
    simp only [Finset.mem_sdiff, Tx, Ty, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · intro w' ⟨hw0, hw1⟩
    have hmem : w' ∈ Ty \ Tx := by
      simp only [Finset.mem_sdiff, Tx, Ty, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true]
      exact ⟨hw1, hw0⟩
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem

/-- Layer-to-layer propagation of a single-bit flip: if `w` changes at layer `a` and `w'`
changes at layer `a + k`, then `w' ∈ fwdCone N a k {w}`. -/
theorem evalPrefix_flip_mem_fwdCone {n : ℕ} (N : KCompNet n) (a₀ k : ℕ)
    {x : Fin n → Bool} {j w₀ wₖ : Fin n} (hj : x j = false)
    (h0_f : N.evalPrefix a₀ x w₀ = false)
    (h0_t : N.evalPrefix a₀ (Function.update x j true) w₀ = true)
    (hk_f : N.evalPrefix (a₀ + k) x wₖ = false)
    (hk_t : N.evalPrefix (a₀ + k) (Function.update x j true) wₖ = true) :
    wₖ ∈ fwdCone N a₀ k {w₀} := by
  induction k generalizing wₖ with
  | zero =>
    have heq := (evalPrefix_singleFlip_unique N a₀ hj).unique ⟨hk_f, hk_t⟩ ⟨h0_f, h0_t⟩
    subst heq
    simp [fwdCone]
  | succ k ih =>
    unfold fwdCone
    split_ifs with hlt
    · rcases (evalPrefix_singleFlip_unique N (a₀ + k) hj).exists with ⟨w_mid, hm_f, hm_t⟩
      have hmid_mem : w_mid ∈ fwdCone N a₀ k {w₀} := ih hm_f hm_t
      have hk_eq : a₀ + (k + 1) = (a₀ + k) + 1 := by omega
      rw [hk_eq, KCompNet.evalPrefix_succ N hlt] at hk_f hk_t
      have hblk_eq : (N[a₀ + k]'hlt).block w_mid = (N[a₀ + k]'hlt).block wₖ := by
        by_contra hne
        have hag : ∀ i ∈ backLayerCone (N[a₀ + k]'hlt) {wₖ},
            N.evalPrefix (a₀ + k) x i = N.evalPrefix (a₀ + k) (Function.update x j true) i := by
          intro i hi
          rw [backLayerCone, Finset.mem_biUnion] at hi
          rcases hi with ⟨c, hc, hcw⟩
          rw [Finset.mem_singleton] at hc; subst hc
          rw [KCompLayer.mem_blockWires] at hcw
          by_contra hdiff
          have hpair : N.evalPrefix (a₀ + k) x i = false ∧
              N.evalPrefix (a₀ + k) (Function.update x j true) i = true := by
            have hxy : ∀ u : Fin n, x u ≤ Function.update x j true u := fun u => by
              by_cases hu : u = j <;> simp [Function.update, hu, hj]
            have hle := KCompNet.eval_monotone (N.take (a₀ + k)) hxy i
            change N.evalPrefix (a₀ + k) x i ≤
              N.evalPrefix (a₀ + k) (Function.update x j true) i at hle
            cases ha1 : N.evalPrefix (a₀ + k) x i <;>
              cases ha2 : N.evalPrefix (a₀ + k) (Function.update x j true) i <;>
              (simp_all; try exact absurd hle (by decide))
          have hiw := (evalPrefix_singleFlip_unique N (a₀ + k) hj).unique hpair ⟨hm_f, hm_t⟩
          rw [hiw] at hcw
          exact hne hcw
        have heq_out := kCompLayer_eval_eq_on_of_cone (N[a₀ + k]'hlt) {wₖ} hag wₖ
          (Finset.mem_singleton_self wₖ)
        rw [hk_f, hk_t] at heq_out
        cases heq_out
      rw [backLayerCone, Finset.mem_biUnion]
      exact ⟨w_mid, hmid_mem, (KCompLayer.mem_blockWires _ _ _).mpr hblk_eq.symm⟩
    · have ha1 : N.depth ≤ a₀ + k := Nat.le_of_not_lt hlt
      have htake : N.take (a₀ + (k + 1)) = N.take (a₀ + k) := by
        rw [List.take_of_length_le (by simpa [KCompNet.depth] using (by omega : N.depth ≤ a₀ + (k + 1))),
            List.take_of_length_le (by simpa [KCompNet.depth] using ha1)]
      have heq_pre : N.evalPrefix (α := Bool) (a₀ + (k + 1)) = N.evalPrefix (α := Bool) (a₀ + k) := by
        funext u; simp [KCompNet.evalPrefix, htake]
      rw [heq_pre] at hk_f hk_t
      exact ih hk_f hk_t

/-- **Theorem 4 (`dkp23_theorem4_general_arity_lb`, with odd-`n` witness-range fix):**
every depth-`d` `k`-sorting network on `n ≥ 1` wires satisfies `⌈n / 2⌉ ≤ k ^ ⌈d / 2⌉`, and
hence `n ≤ 2 * k ^ ⌈d / 2⌉`. Uses `i < ⌈n / 2⌉` switches from `n - k ^ ⌊d / 2⌋ ≥ ⌈n / 2⌉`
disconnected input cells so odd-`n` boundaries (`k ^ ⌈d / 2⌉ = ⌊n / 2⌋`) are ruled out. -/
theorem dkp23_theorem4_general_arity_lb {n : ℕ} (hn : 1 ≤ n)
    {N : KCompNet n} (hN : IsKSortingNet N) :
    (n + 1) / 2 ≤ N.arity ^ ((N.depth + 1) / 2) ∧
    n ≤ 2 * N.arity ^ ((N.depth + 1) / 2) := by
  have hmain : (n + 1) / 2 ≤ N.arity ^ ((N.depth + 1) / 2) := by
    by_contra hlt
    have hlt' : N.arity ^ ((N.depth + 1) / 2) < (n + 1) / 2 := not_le.mp hlt
    have hd_pos : 1 ≤ N.depth := by
      by_contra hd0
      have hd_eq : N.depth = 0 := by omega
      rw [hd_eq] at hlt'
      simp at hlt'
      have hn2 : 2 ≤ n := by omega
      rw [KCompNet.depth] at hd_eq
      have hnil : N = [] := List.eq_nil_of_length_eq_zero hd_eq
      let v : Fin n → Bool := fun i => decide (i.val = 0)
      have hmono := (k_zero_one_principle N).mp hN v (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩ by
        simp)
      simp only [hnil, KCompNet.eval_nil, v, decide_true, Nat.one_ne_zero, decide_false] at hmono
      exact absurd hmono (by decide)
    let a : ℕ := N.depth / 2
    let b : ℕ := (N.depth + 1) / 2
    have hab_sum : a + b = N.depth := by omega
    have ha_le_b : a ≤ b := by omega
    have har_pos : 1 ≤ N.arity := KCompNet.one_le_arity hn N
    have hpow_ab : N.arity ^ a ≤ N.arity ^ b := Nat.pow_le_pow_right har_pos ha_le_b
    have hex_c : ∃ c : Fin n, HasAccess N a c (fun _ => false) := by
      let j0 : Fin n := ⟨0, by omega⟩
      rcases (evalPrefix_singleFlip_unique N a (x := fun _ => false) (j := j0) rfl).exists with
        ⟨c, hc0, hc1⟩
      exact ⟨c, hc0, j0, rfl, hc1⟩
    rcases hex_c with ⟨c, hc_acc⟩
    let B := backCone N a {c}
    have hB_card : B.card ≤ N.arity ^ a := by
      simpa using card_backCone_le N a {c}
    let D := Finset.univ \ B
    have hD_card : (n + 1) / 2 ≤ D.card := by
      have hsub : B ⊆ Finset.univ := Finset.subset_univ B
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin]
      have hBa : B.card ≤ N.arity ^ b := le_trans hB_card hpow_ab
      have hpow_eq : N.arity ^ b = N.arity ^ ((N.depth + 1) / 2) := rfl
      omega
    let dList : List (Fin n) := D.toList
    have hdList_nd : dList.Nodup := Finset.nodup_toList D
    have hdList_len : (n + 1) / 2 ≤ dList.length := by simpa [dList] using hD_card
    let xVec : ℕ → Fin n → Bool := fun i k => decide (k ∈ dList.take i)
    have hx_agree_zero : ∀ i : ℕ, ∀ w ∈ B, xVec i w = false := by
      intro i w hw
      have hw_not_D : w ∉ D := fun h => (Finset.mem_sdiff.mp h).2 hw
      have hw_not_dList : w ∉ dList := fun h => hw_not_D (Finset.mem_toList.mp h)
      have hw_not_take : w ∉ dList.take i := fun h => hw_not_dList (List.mem_of_mem_take h)
      simp [xVec, hw_not_take]
    have hx_prefix0 : ∀ i : ℕ, N.evalPrefix a (xVec i) c = false := by
      intro i
      have hag := evalPrefix_eq_on_of_backCone N a {c}
        (u := xVec i) (v := fun _ => false) (fun w hw => hx_agree_zero i w hw) c
        (Finset.mem_singleton_self c)
      rw [hag]
      exact hc_acc.1
    have hx_acc : ∀ i : ℕ, i ≤ dList.length → HasAccess N a c (xVec i) := by
      intro i hi
      induction i with
      | zero =>
        have hx0 : xVec 0 = fun _ => false := by funext k; simp [xVec]
        rw [hx0]
        exact hc_acc
      | succ i ih =>
        have hi_lt : i < dList.length := Nat.lt_of_succ_le hi
        let dᵢ := dList[i]'hi_lt
        have hdᵢ_not : xVec i dᵢ = false := by
          simp only [xVec, decide_eq_false_iff_not]
          intro hmem
          rcases List.mem_take_iff_getElem.mp hmem with ⟨p, hp, hpeq⟩
          have hp_lt : p < dList.length := by omega
          have heq_idx : p = i := (List.Nodup.getElem_inj_iff hdList_nd).mp (by
            simpa [dᵢ] using hpeq)
          omega
        have hx_upd : xVec (i + 1) = Function.update (xVec i) dᵢ true := by
          funext k
          by_cases hk : k = dᵢ
          · subst hk
            rw [Function.update_self]
            simp only [xVec, decide_eq_true_eq]
            exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
          · rw [Function.update_of_ne hk]
            simp only [xVec]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
              List.mem_append, List.mem_singleton]
            constructor
            · rintro (h | h); exact h; exact absurd h hk
            · exact Or.inl
        rw [hx_upd]
        exact dkp23_lemma3_access_stability N a c dᵢ (ih (Nat.le_of_lt hi_lt)) hdᵢ_not
          (by rw [← hx_upd]; exact hx_prefix0 (i + 1))
    have hx_wt : ∀ i : ℕ, i ≤ dList.length → hammingWeight (xVec i) = i := by
      intro i hi
      have hto : Finset.univ.filter (fun k : Fin n => xVec i k = true) = (dList.take i).toFinset := by
        ext k; simp [xVec]
      rw [hammingWeight, hto, List.toFinset_card_of_nodup (hdList_nd.take (i := i)), List.length_take,
        Nat.min_eq_left hi]
    have hout_mem : ∀ i : ℕ, i < (n + 1) / 2 →
        (⟨n - 1 - i, by omega⟩ : Fin n) ∈ fwdCone N a b {c} := by
      intro i hi
      have hi_le : i ≤ dList.length := le_trans (le_of_lt hi) hdList_len
      rcases hx_acc i hi_le with ⟨hci0, j, hj0, hj1⟩
      let outW : Fin n := ⟨n - 1 - i, by omega⟩
      have hj_wt : hammingWeight (Function.update (xVec i) j true) = i + 1 := by
        have hF : Finset.univ.filter (fun k : Fin n => Function.update (xVec i) j true k = true) =
            insert j (Finset.univ.filter (fun k : Fin n => xVec i k = true)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hk : k = j <;> simp [Function.update, hk]
        have hj_not : j ∉ Finset.univ.filter (fun k : Fin n => xVec i k = true) := by
          simp [hj0]
        rw [hammingWeight, hF, Finset.card_insert_of_notMem hj_not, ← hammingWeight, hx_wt i hi_le]
      have hout_f : N.evalPrefix (a + b) (xVec i) outW = false := by
        rw [hab_sum, KCompNet.evalPrefix_depth]
        by_contra hne
        have htrue : N.eval (xVec i) outW = true := Bool.eq_true_of_not_eq_false hne
        rw [kSortingNet_bool_apply_eq_true_iff hN (xVec i) outW, hx_wt i hi_le] at htrue
        dsimp only [outW] at htrue
        omega
      have hout_t : N.evalPrefix (a + b) (Function.update (xVec i) j true) outW = true := by
        rw [hab_sum, KCompNet.evalPrefix_depth, kSortingNet_bool_apply_eq_true_iff hN, hj_wt]
        dsimp only [outW]
        omega
      exact evalPrefix_flip_mem_fwdCone N a b hj0 hci0 hj1 hout_f hout_t
    have hinj : Set.InjOn (fun i : ℕ => (⟨n - 1 - i, by omega⟩ : Fin n))
        (Finset.range ((n + 1) / 2)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    have hcard_ge : (n + 1) / 2 ≤ (fwdCone N a b {c}).card := by
      have himg : ((Finset.range ((n + 1) / 2)).image
          (fun i : ℕ => (⟨n - 1 - i, by omega⟩ : Fin n))).card = (n + 1) / 2 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [← himg]
      refine Finset.card_le_card ?_
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
      exact hout_mem i (Finset.mem_range.mp hi)
    have hcard_le : (fwdCone N a b {c}).card ≤ N.arity ^ b := by
      simpa using card_fwdCone_le N a b {c}
    have hpow_eq : N.arity ^ b = N.arity ^ ((N.depth + 1) / 2) := rfl
    omega
  exact ⟨hmain, by omega⟩

/-- Set of cells after `a` layers to which we have access on `x : Fin n → Bool`. -/
noncomputable def accessCells {n : ℕ} (N : KCompNet n) (a : ℕ) (x : Fin n → Bool) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun c => HasAccess N a c x)

/-- Two inputs differ by a single `0 → 1` bit flip (`x j = false` and `x' = Function.update x j true`). -/
def IsZeroToOneStep {n : ℕ} (x x' : Fin n → Bool) : Prop :=
  ∃ j : Fin n, x j = false ∧ x' = Function.update x j true

-- In a sorting network on `Bool`, at most one output cell has access on any input `x`.
private theorem sortingNet_at_most_one_output_access {n : ℕ} {N : KCompNet n}
    (hN : IsKSortingNet N) (x : Fin n → Bool) {w₁ w₂ : Fin n}
    (h1 : HasAccess N N.depth w₁ x) (h2 : HasAccess N N.depth w₂ x) : w₁ = w₂ := by
  have hwt_unique : ∀ w : Fin n, HasAccess N N.depth w x → w.val = n - 1 - hammingWeight x := by
    intro w ⟨hw0, j, hj0, hw1⟩
    rw [KCompNet.evalPrefix_depth] at hw0 hw1
    have hnot : ¬ (n - hammingWeight x ≤ w.val) := by
      intro hle
      have := (kSortingNet_bool_apply_eq_true_iff hN x w).mpr hle
      rw [hw0] at this; cases this
    have hwt2 : hammingWeight (Function.update x j true) = hammingWeight x + 1 := by
      let Fx := Finset.univ.filter (fun k : Fin n => x k = true)
      let Fy := Finset.univ.filter (fun k : Fin n => Function.update x j true k = true)
      have hFeq : Fy = insert j Fx := by
        ext k; simp only [Fy, Fx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hk : k = j <;> simp [Function.update, hk]
      have hj_not : j ∉ Fx := by simp [Fx, hj0]
      change Fy.card = Fx.card + 1
      rw [hFeq, Finset.card_insert_of_notMem hj_not]
    rw [kSortingNet_bool_apply_eq_true_iff hN, hwt2] at hw1
    omega
  exact Fin.ext ((hwt_unique w₁ h1).trans (hwt_unique w₂ h2).symm)

-- If `HasAccess N a c x` with `a < N.depth`, we gain access to the unique flipped cell in
-- block `(N[a]).block c` at layer `a + 1`.
private theorem access_propagates_to_block_last_zero {n : ℕ} (N : KCompNet n)
    {a : ℕ} (ha : a < N.depth) {c : Fin n} {x : Fin n → Bool} (hacc : HasAccess N a c x) :
    ∃ w : Fin n, (N[a]'ha).block w = (N[a]'ha).block c ∧ HasAccess N (a + 1) w x := by
  rcases hacc with ⟨hc0, j, hj0, hc1⟩
  rcases (evalPrefix_singleFlip_unique N (a + 1) hj0).exists with ⟨w, hw0, hw1⟩
  have hmem := evalPrefix_flip_mem_fwdCone N a 1 hj0 hc0 hc1 hw0 hw1
  simp only [fwdCone, Nat.add_zero, ha, ↓reduceDIte, backLayerCone, Finset.mem_biUnion,
    Finset.mem_singleton, exists_eq_left, KCompLayer.mem_blockWires] at hmem
  exact ⟨w, hmem, hw0, j, hj0, hw1⟩

/-- **Lemma 6 (`dkp23_lemma6_growing_branch`):**
if a sorting network `N : KCompNet n` admits a nonempty growing branch `xs` of length `m` such
that every `x ∈ xs` has access to at least `2` cells before the last layer (`N.depth - 1`),
then `1 ≤ N.depth` and the last layer has a comparator of size at least `m + 1` (hence
`m + 1 ≤ N.arity`). -/
theorem dkp23_lemma6_growing_branch {n : ℕ} {N : KCompNet n} (hN : IsKSortingNet N)
    {xs : List (Fin n → Bool)} (hne : xs ≠ [])
    (hbranch : ∀ i (hi : i + 1 < xs.length),
      IsZeroToOneStep (xs[i]'(by omega)) (xs[i + 1]'hi))
    (hacc2 : ∀ i (hi : i < xs.length), 2 ≤ (accessCells N (N.depth - 1) (xs[i]'hi)).card) :
    ∃ (hd : 1 ≤ N.depth) (bStar : ℕ),
      xs.length + 1 ≤ (N[N.depth - 1]'(by
        simpa [KCompNet.depth] using Nat.sub_lt hd Nat.zero_lt_one)).blockSize bStar ∧
      xs.length + 1 ≤ N.arity := by
  have hlen_pos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hd : 1 ≤ N.depth := by
    by_contra hd0
    have hd_eq : N.depth = 0 := by omega
    rw [KCompNet.depth] at hd_eq
    have hnil : N = [] := List.eq_nil_of_length_eq_zero hd_eq
    have hn2 : 2 ≤ n := by
      have h2 := hacc2 0 hlen_pos
      have hle := Finset.card_le_univ (accessCells N (N.depth - 1) (xs[0]'hlen_pos))
      simp only [Fintype.card_fin] at hle
      omega
    let v : Fin n → Bool := fun i => decide (i.val = 0)
    have hmono := (k_zero_one_principle N).mp hN v (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩ by
      simp)
    simp only [hnil, KCompNet.eval_nil, v, decide_true, Nat.one_ne_zero, decide_false] at hmono
    exact absurd hmono (by decide)
  set a : ℕ := N.depth - 1
  have ha_eq : a = N.depth - 1 := rfl
  have ha_lt : a < N.depth := Nat.sub_lt hd Nat.zero_lt_one
  have ha_len : a < N.length := by simpa [KCompNet.depth] using ha_lt
  let L : KCompLayer n := N[a]'ha_len
  have hS_block : ∀ i (hi : i < xs.length) {c₁ c₂ : Fin n},
      c₁ ∈ accessCells N a (xs[i]'hi) → c₂ ∈ accessCells N a (xs[i]'hi) →
      L.block c₁ = L.block c₂ := by
    intro i hi c₁ c₂ hc₁ hc₂
    simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    rcases access_propagates_to_block_last_zero N ha_lt hc₁ with ⟨w₁, hw₁_b, hw₁_acc⟩
    rcases access_propagates_to_block_last_zero N ha_lt hc₂ with ⟨w₂, hw₂_b, hw₂_acc⟩
    have ha_succ : a + 1 = N.depth := by omega
    rw [ha_succ] at hw₁_acc hw₂_acc
    have hw_eq := sortingNet_at_most_one_output_access hN (xs[i]'hi) hw₁_acc hw₂_acc
    have hb₁ : L.block c₁ = (N[a]'ha_lt).block w₁ := hw₁_b.symm
    have hb₂ : (N[a]'ha_lt).block w₂ = L.block c₂ := hw₂_b
    exact hb₁.trans ((congrArg (N[a]'ha_lt).block hw_eq).trans hb₂)
  have hS_overlap : ∀ i (hi : i + 1 < xs.length),
      (accessCells N a (xs[i]'(by omega)) ∩ accessCells N a (xs[i + 1]'hi)).Nonempty := by
    intro i hi
    rcases hbranch i hi with ⟨j, hj0, hx_eq⟩
    rcases (evalPrefix_singleFlip_unique N a hj0).exists with ⟨w_flip, hw0, hw1⟩
    have hcard : 2 ≤ (accessCells N a (xs[i]'(by omega))).card := by
      simpa [ha_eq] using hacc2 i (by omega)
    have hex_other : ∃ c ∈ accessCells N a (xs[i]'(by omega)), c ≠ w_flip := by
      by_contra hnone
      push Not at hnone
      have hsub : accessCells N a (xs[i]'(by omega)) ⊆ {w_flip} := fun c hc =>
        Finset.mem_singleton.mpr (hnone c hc)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    rcases hex_other with ⟨c, hc_mem, hc_ne⟩
    have hc_acc : HasAccess N a c (xs[i]'(by omega)) := by
      simpa [accessCells] using hc_mem
    have hc_stays0 : N.evalPrefix a (xs[i + 1]'hi) c = false := by
      rw [hx_eq]
      by_contra hne_f
      have hc_t : N.evalPrefix a (Function.update (xs[i]'(by omega)) j true) c = true :=
        Bool.eq_true_of_not_eq_false hne_f
      have heq_w := (evalPrefix_singleFlip_unique N a hj0).unique ⟨hc_acc.1, hc_t⟩ ⟨hw0, hw1⟩
      exact hc_ne heq_w
    refine ⟨c, Finset.mem_inter.mpr ⟨hc_mem, ?_⟩⟩
    simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hx_eq]
    exact dkp23_lemma3_access_stability N a c j hc_acc hj0 (by simpa [hx_eq] using hc_stays0)
  -- Pick `c₀ ∈ accessCells N a xs[0]` and set `bStar := L.block c₀`.
  have h0_ne : (accessCells N a (xs[0]'hlen_pos)).Nonempty :=
    Finset.card_pos.mp (by
      have h0c : 2 ≤ (accessCells N a (xs[0]'hlen_pos)).card := by
        simpa [ha_eq] using hacc2 0 hlen_pos
      omega)
  rcases h0_ne with ⟨c₀, hc₀⟩
  let bStar : ℕ := L.block c₀
  have hall_bStar : ∀ i (hi : i < xs.length), ∀ c ∈ accessCells N a (xs[i]'hi),
      L.block c = bStar := by
    intro i hi
    induction i with
    | zero =>
      intro c hc
      exact hS_block 0 hlen_pos hc hc₀
    | succ i ih =>
      rcases hS_overlap i hi with ⟨c_ov, hcov_mem⟩
      rcases Finset.mem_inter.mp hcov_mem with ⟨hc_prev, hc_cur⟩
      have hprev_b : L.block c_ov = bStar := ih (by omega) c_ov hc_prev
      intro c hc
      exact (hS_block (i + 1) hi hc hc_cur).trans hprev_b
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin xs.length)).biUnion
    (fun i => accessCells N a (xs[i.val]'i.isLt))
  have hU_sub : U ⊆ L.blockWires bStar := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    rcases hc with ⟨i, _, hci⟩
    exact (KCompLayer.mem_blockWires L bStar c).mpr (hall_bStar i.val i.isLt c hci)
  -- Monotonicity along the growing branch: `i ≤ k → xs[i] ≤ xs[k]`.
  have hbranch_mono : ∀ i k (hi : i < xs.length) (hk : k < xs.length),
      i ≤ k → ∀ w : Fin n, (xs[i]'hi) w ≤ (xs[k]'hk) w := by
    intro i k hi hk hik
    induction k generalizing i with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; intro _; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hik with rfl | hlt
      · intro _; exact le_rfl
      · have hik' : i ≤ k := Nat.lt_succ_iff.mp hlt
        rcases hbranch k hk with ⟨j, hj0, hupd⟩
        intro w
        have hstep : (xs[k]'(by omega)) w ≤ (xs[k + 1]'hk) w := by
          rw [hupd]
          by_cases hw : w = j <;> simp [Function.update, hw, hj0]
        exact le_trans (ih i hi (by omega) hik' w) hstep
  -- Distinct witnesses `c_i ∈ accessCells N a (xs[i])` for `i + 1 < xs.length` that turn `true`
  -- at `xs[i + 1]` and hence never re-appear in `xs[r]` for `r > i`.
  have hex_step_cell : ∀ i (hi : i + 1 < xs.length), ∃ c : Fin n,
      c ∈ accessCells N a (xs[i]'(by omega)) ∧
      N.evalPrefix a (xs[i + 1]'hi) c = true := by
    intro i hi
    rcases hbranch i hi with ⟨j, hj0, hupd⟩
    rcases (evalPrefix_singleFlip_unique N a hj0).exists with ⟨c, hc0, hc1⟩
    refine ⟨c, ?_, by rw [hupd]; exact hc1⟩
    simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc0, j, hj0, hc1⟩
  let Slast := accessCells N a (xs[xs.length - 1]'(by omega))
  have hU_card : xs.length + 1 ≤ U.card := by
    -- Lower bound `U` by `((range (xs.length - 1)).image stepCell) ∪ Slast`.
    let stepCell : ℕ → Fin n := fun i =>
      if hi : i + 1 < xs.length then Classical.choose (hex_step_cell i hi) else c₀
    let P := (Finset.range (xs.length - 1)).image stepCell
    have hP_prop : ∀ i (hi : i + 1 < xs.length),
        stepCell i ∈ accessCells N a (xs[i]'(by omega)) ∧
        N.evalPrefix a (xs[i + 1]'hi) (stepCell i) = true := by
      intro i hi
      simp only [stepCell, hi, ↓reduceDIte]
      exact Classical.choose_spec (hex_step_cell i hi)
    have hP_inj : Set.InjOn stepCell (Finset.range (xs.length - 1)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have h1 := (hP_prop i₁ (by omega)).2
        have h2 := (hP_prop i₂ (by omega)).1
        simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have hmono := KCompNet.eval_monotone (N.take a) (hbranch_mono (i₁ + 1) i₂ (by omega) (by omega)
          (by omega)) (stepCell i₂)
        change N.evalPrefix a (xs[i₁ + 1]'(by omega)) (stepCell i₂) ≤
          N.evalPrefix a (xs[i₂]'(by omega)) (stepCell i₂) at hmono
        have h2a : N.evalPrefix a (xs[i₂]'(by omega)) (stepCell i₂) = false := h2.1
        rw [← heq] at h2a
        rw [← heq, h1, h2a] at hmono
        exact absurd hmono (by decide)
      · rfl
      · exfalso
        have h1 := (hP_prop i₂ (by omega)).2
        have h2 := (hP_prop i₁ (by omega)).1
        simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        have hmono := KCompNet.eval_monotone (N.take a) (hbranch_mono (i₂ + 1) i₁ (by omega) (by omega)
          (by omega)) (stepCell i₁)
        change N.evalPrefix a (xs[i₂ + 1]'(by omega)) (stepCell i₁) ≤
          N.evalPrefix a (xs[i₁]'(by omega)) (stepCell i₁) at hmono
        have h2a : N.evalPrefix a (xs[i₁]'(by omega)) (stepCell i₁) = false := h2.1
        rw [heq] at h2a
        rw [heq, h1, h2a] at hmono
        exact absurd hmono (by decide)
    have hdisj : Disjoint P Slast := by
      rw [Finset.disjoint_left]
      intro c hcP hcS
      rcases Finset.mem_image.mp hcP with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have h1 := (hP_prop i (by omega)).2
      simp only [Slast, accessCells, Finset.mem_filter, Finset.mem_univ, true_and] at hcS
      have hmono := KCompNet.eval_monotone (N.take a) (hbranch_mono (i + 1) (xs.length - 1)
        (by omega) (by omega) (by omega)) (stepCell i)
      change N.evalPrefix a (xs[i + 1]'(by omega)) (stepCell i) ≤
        N.evalPrefix a (xs[xs.length - 1]'(by omega)) (stepCell i) at hmono
      rw [h1, hcS.1] at hmono
      exact absurd hmono (by decide)
    have hPS_sub : P ∪ Slast ⊆ U := by
      intro c hc
      rcases Finset.mem_union.mp hc with hcP | hcS
      · rcases Finset.mem_image.mp hcP with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rw [Finset.mem_biUnion]
        exact ⟨⟨i, by omega⟩, Finset.mem_univ _, (hP_prop i (by omega)).1⟩
      · rw [Finset.mem_biUnion]
        exact ⟨⟨xs.length - 1, by omega⟩, Finset.mem_univ _, hcS⟩
    have hP_card : P.card = xs.length - 1 := by
      rw [Finset.card_image_of_injOn hP_inj, Finset.card_range]
    have hS_card : 2 ≤ Slast.card := hacc2 (xs.length - 1) (by omega)
    have hunion_card : xs.length + 1 ≤ (P ∪ Slast).card := by
      rw [Finset.card_union_of_disjoint hdisj, hP_card]
      omega
    exact le_trans hunion_card (Finset.card_le_card hPS_sub)
  have hb_card : xs.length + 1 ≤ L.blockSize bStar :=
    le_trans hU_card (Finset.card_le_card hU_sub)
  have har_le : xs.length + 1 ≤ N.arity :=
    le_trans hb_card (le_trans (L.blockSize_all_le_arity bStar)
      (KCompNet.layer_arity_le (List.getElem_mem ha_len)))
  exact ⟨hd, bStar, hb_card, har_le⟩

/-- **Proposition 7 (`dkp23_prop7_depth_le_two_eq_n`):**
every sorting network `N : KCompNet n` of depth `d ≤ 2` satisfies `N.arity = n`. -/
theorem dkp23_prop7_depth_le_two_eq_n {n : ℕ} {N : KCompNet n} (hN : IsKSortingNet N)
    (hd : N.depth ≤ 2) : N.arity = n := by
  refine le_antisymm (N.arity_le_n) ?_
  by_contra hlt
  have hlt' : N.arity < n := not_le.mp hlt
  have hn2 : 2 ≤ n := by
    by_cases hn0 : n = 0
    · subst hn0; omega
    · have := N.one_le_arity (Nat.pos_of_ne_zero hn0)
      omega
  rcases Nat.lt_or_eq_of_le hd with hd1 | hd2
  · -- Case `N.depth ≤ 1`.
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd1) with hd0 | hd1'
    · -- Case `N.depth = 0`: `[]` cannot sort `[true, false, ...]`.
      rw [KCompNet.depth] at hd0
      have hnil : N = [] := List.eq_nil_of_length_eq_zero (by omega)
      let v : Fin n → Bool := fun i => decide (i.val = 0)
      have hmono := (k_zero_one_principle N).mp hN v (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩ by
        simp)
      simp only [hnil, KCompNet.eval_nil, v, decide_true, Nat.one_ne_zero, decide_false] at hmono
      exact absurd hmono (by decide)
    · -- Case `N.depth = 1`: `N = [L₀]` with `L₀.arity < n`.
      rw [KCompNet.depth] at hd1'
      have hNlen : N.length = 1 := hd1'
      let L₀ := N[0]'(by rw [hNlen]; decide)
      have hL₀_le : L₀.arity ≤ N.arity :=
        N.layer_arity_le (List.getElem_mem (by rw [hNlen]; decide))
      have hex_diff : ∃ i : Fin n, L₀.block i ≠ L₀.block ⟨0, by omega⟩ := by
        by_contra hall
        push Not at hall
        have hfull : L₀.blockWires (L₀.block ⟨0, by omega⟩) = Finset.univ := by
          ext i; simp [hall i]
        have hsz : L₀.blockSize (L₀.block ⟨0, by omega⟩) = n := by
          rw [KCompLayer.blockSize, hfull, Finset.card_univ, Fintype.card_fin]
        have hle := L₀.blockSize_le_arity ⟨0, by omega⟩
        omega
      rcases hex_diff with ⟨i₀, hi₀⟩
      have hi₀_pos : (⟨0, by omega⟩ : Fin n) < i₀ := by
        rcases Nat.eq_zero_or_pos i₀.val with hz | hpos
        · exact absurd (congrArg L₀.block (Fin.ext hz)) hi₀
        · exact hpos
      let v : Fin n → Bool := fun j => decide (j ≠ i₀)
      have hmono := (k_zero_one_principle N).mp hN v (le_of_lt hi₀_pos)
      have hN_eq : N = [L₀] := by
        cases N with
        | nil => simp at hd1'
        | cons L rest =>
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hd1')
          subst hrest; rfl
      have hv_false : (Finset.univ.filter (fun j : Fin n => v j = false)).card = 1 := by
        have hsing : Finset.univ.filter (fun j : Fin n => v j = false) = {i₀} := by
          ext j; simp [v]
        rw [hsing, Finset.card_singleton]
      have hout0 : L₀.eval v ⟨0, by omega⟩ = true := by
        rw [KCompLayer.eval_bool_eq_decide, decide_eq_true_eq]
        have hemp : (L₀.blockWires (L₀.block ⟨0, by omega⟩)).filter (fun j => v j = false) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          simp only [Finset.mem_filter, KCompLayer.mem_blockWires, v, decide_eq_false_iff_not,
            ne_eq, not_not] at hj
          exact hi₀ (hj.2 ▸ hj.1)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      have houti : L₀.eval v i₀ = false := by
        by_contra hne
        have ht : L₀.eval v i₀ = true := Bool.eq_true_of_not_eq_false hne
        have hwt : hammingWeight (N.eval v) = n - 1 := by
          unfold hammingWeight
          rw [N.eval_card_filter_eq v (fun b => b = true)]
          have hF : Finset.univ.filter (fun j : Fin n => v j = true) = Finset.univ.erase i₀ := by
            ext j; simp [v, Finset.mem_erase]
          rw [hF, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
        have h0_t : N.eval v ⟨0, by omega⟩ = true := by simpa [hN_eq] using hout0
        have hall_t : ∀ j : Fin n, N.eval v j = true := fun j =>
          Bool.eq_true_of_true_le
            (h0_t ▸ (k_zero_one_principle N).mp hN v (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _))
        have hfull : Finset.univ.filter (fun j : Fin n => N.eval v j = true) = Finset.univ := by
          ext j; simp [hall_t j]
        change (Finset.univ.filter (fun j : Fin n => N.eval v j = true)).card = n - 1 at hwt
        rw [hfull, Finset.card_univ, Fintype.card_fin] at hwt
        omega
      have hmono' : L₀.eval v ⟨0, by omega⟩ ≤ L₀.eval v i₀ := by
        have h1 : N.eval v ⟨0, by omega⟩ = L₀.eval v ⟨0, by omega⟩ := by
          rw [congrFun (congrArg (fun M : KCompNet n => M.eval v) hN_eq) ⟨0, by omega⟩]
          rfl
        have h2 : N.eval v i₀ = L₀.eval v i₀ := by
          rw [congrFun (congrArg (fun M : KCompNet n => M.eval v) hN_eq) i₀]
          rfl
        rw [← h1, ← h2]
        exact hmono
      rw [hout0, houti] at hmono'
      exact absurd hmono' (by decide)
  · -- Case `N.depth = 2`: build a growing branch of length `n - 1` of proper inputs.
    have hNlen : N.length = 2 := hd2
    let L₀ := N[0]'(by omega)
    have hL₀_lt : L₀.arity < n := lt_of_le_of_lt (N.layer_arity_le (List.getElem_mem (by omega))) hlt'
    let i₁ : Fin n := ⟨0, by omega⟩
    have hex_i₂ : ∃ i₂ : Fin n, L₀.block i₂ ≠ L₀.block i₁ := by
      by_contra hall
      push Not at hall
      have hfull : L₀.blockWires (L₀.block i₁) = Finset.univ := by ext i; simp [hall i]
      have hsz : L₀.blockSize (L₀.block i₁) = n := by
        rw [KCompLayer.blockSize, hfull, Finset.card_univ, Fintype.card_fin]
      have hle := L₀.blockSize_le_arity i₁
      omega
    rcases hex_i₂ with ⟨i₂, hi₂⟩
    have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h => hi₂ (congrArg L₀.block h.symm)
    let restList : List (Fin n) := (Finset.univ.erase i₁ |>.erase i₂).toList
    have hrest_nd : restList.Nodup := Finset.nodup_toList _
    have hrest_len : restList.length = n - 2 := by
      have hc1 : (Finset.univ.erase i₁ : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi₁_ne_i₂.symm, Finset.mem_univ _⟩
      have hc2 : ((Finset.univ.erase i₁).erase i₂).card = n - 2 := by
        rw [Finset.card_erase_of_mem hi₂_mem, hc1]; omega
      simpa [restList] using hc2
    let xs : List (Fin n → Bool) := (List.range (n - 1)).map (fun k j => decide (j ∈ restList.take k))
    have hxs_len : xs.length = n - 1 := by simp [xs]
    have hxs_ne : xs ≠ [] := by
      intro h; rw [h] at hxs_len; simp at hxs_len; omega
    have hxs_branch : ∀ i (hi : i + 1 < xs.length),
        IsZeroToOneStep (xs[i]'(by omega)) (xs[i + 1]'hi) := by
      intro i hi
      have hi_lt : i < restList.length := by rw [hrest_len]; rw [hxs_len] at hi; omega
      let dᵢ := restList[i]'hi_lt
      refine ⟨dᵢ, ?_, ?_⟩
      · simp only [xs, List.getElem_map, List.getElem_range, decide_eq_false_iff_not]
        intro hmem
        rcases List.mem_take_iff_getElem.mp hmem with ⟨p, hp, hpeq⟩
        have heq_idx : p = i := (List.Nodup.getElem_inj_iff hrest_nd).mp (by simpa [dᵢ] using hpeq)
        omega
      · funext k
        simp only [xs, List.getElem_map, List.getElem_range]
        by_cases hk : k = dᵢ
        · subst hk
          rw [Function.update_self, decide_eq_true_eq]
          exact List.mem_take_iff_getElem.mpr
            ⟨i, by simp; omega, rfl⟩
        · rw [Function.update_of_ne hk]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
            List.mem_append, List.mem_singleton]
          constructor
          · rintro (h | h); exact h; exact absurd h hk
          · exact Or.inl
    -- On every `x ∈ xs`, both `i₁` and `i₂` remain `false` (so both `L₀` blocks produce `0`-outputs
    -- with access at layer `1 = N.depth - 1`).
    have hxs_acc2 : ∀ i (hi : i < xs.length), 2 ≤ (accessCells N (N.depth - 1) (xs[i]'hi)).card := by
      intro i hi
      set x := xs[i]'hi
      have hi₁_0 : x i₁ = false := by
        simp only [x, xs, List.getElem_map, List.getElem_range, decide_eq_false_iff_not]
        intro hmem
        have hmem' := Finset.mem_toList.mp (List.mem_of_mem_take hmem)
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem').2).1 rfl
      have hi₂_0 : x i₂ = false := by
        simp only [x, xs, List.getElem_map, List.getElem_range, decide_eq_false_iff_not]
        intro hmem
        have hmem' := Finset.mem_toList.mp (List.mem_of_mem_take hmem)
        exact (Finset.mem_erase.mp hmem').1 rfl
      have ha1 : N.depth - 1 = 1 := by omega
      rw [ha1]
      rcases (evalPrefix_singleFlip_unique N 1 hi₁_0).exists with ⟨w₁, hw₁0, hw₁1⟩
      rcases (evalPrefix_singleFlip_unique N 1 hi₂_0).exists with ⟨w₂, hw₂0, hw₂1⟩
      have hw₁_b : L₀.block w₁ = L₀.block i₁ := by
        have hm := evalPrefix_flip_mem_fwdCone N 0 1 hi₁_0 (by simpa using hi₁_0)
          (by simp [Function.update]) hw₁0 hw₁1
        have h0lt : 0 < N.depth := by omega
        simpa [fwdCone, h0lt, backLayerCone, KCompLayer.mem_blockWires, L₀] using hm
      have hw₂_b : L₀.block w₂ = L₀.block i₂ := by
        have hm := evalPrefix_flip_mem_fwdCone N 0 1 hi₂_0 (by simpa using hi₂_0)
          (by simp [Function.update]) hw₂0 hw₂1
        have h0lt : 0 < N.depth := by omega
        simpa [fwdCone, h0lt, backLayerCone, KCompLayer.mem_blockWires, L₀] using hm
      have hw_ne : w₁ ≠ w₂ := fun heq => hi₂ (by rw [← hw₂_b, ← heq, hw₁_b])
      have hw₁_mem : w₁ ∈ accessCells N 1 x := by
        simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw₁0, i₁, hi₁_0, hw₁1⟩
      have hw₂_mem : w₂ ∈ accessCells N 1 x := by
        simp only [accessCells, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw₂0, i₂, hi₂_0, hw₂1⟩
      have hpair_sub : ({w₁, w₂} : Finset (Fin n)) ⊆ accessCells N 1 x := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hw₁_mem
        · rcases Finset.mem_singleton.mp hw with rfl; exact hw₂_mem
      have hcard2 : ({w₁, w₂} : Finset (Fin n)).card = 2 := Finset.card_pair hw_ne
      exact hcard2 ▸ Finset.card_le_card hpair_sub
    rcases dkp23_lemma6_growing_branch hN hxs_ne hxs_branch hxs_acc2 with ⟨_, _, _, har_ge⟩
    rw [hxs_len] at har_ge
    omega

end PNP.DKP23KComparatorNetAndAccessCore

